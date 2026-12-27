import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s11063 : Store4 := (node (node (node (node (node (lf 155659) (lf 122060489244826) (lf 1116978477548830748) (lf 828744798566531092)) (node (lf 30239724216359) (lf 1859763) (lf 954857684640202796) (lf 8781478932684030279718)) (node (lf 1515577) (lf 3375413) (lf 963872580610555962) (lf 1515577)) (node (lf 44535120453701) (lf 3506553) (lf 1117012562409111624) (lf 44535120453701))) (node (node (lf 5704491029) (lf 15504023779) (lf 1035926877187244072) (lf 891813885987192852)) (node (lf 15704883371) (lf 206716307161144) (lf 98960878862388) (lf 8781541992974418231352)) (node (lf 12416630964) (lf 3440961) (lf 128649974579264) (lf 12416630964)) (node (lf 7449747535) (lf 954848888546983964) (lf 1144030862041284692) (lf 7449747535))) (node (node (lf 1269787) (lf 16577847527) (lf 116553870213160) (lf 909809593470238742)) (node (lf 35737416605737) (lf 794689) (lf 1144013269854912564) (lf 35737416605737)) (node (lf 35738356244535) (lf 3342673) (lf 1053959967663112256) (lf 35738356244535)) (node (lf 14698586323) (lf 8412526031313100505116) (lf 91262015406092) (lf 14698586323))) (node (node (lf 2214846487) (lf 130857656139946) (lf 963886874261880872) (lf 101158828245028)) (node (lf 11363446580124630417428) (lf 3227927) (lf 100060658925622) (lf 11363446580124630417428)) (node (lf 4765294659) (lf 3391845) (lf 128650377510976) (lf 4765294659)) (node (lf 122609976631447) (lf 1116978477548437532) (lf 891797393312530444) (lf 122609976631447)))) (node (node (node (lf 319495) (lf 140202833862875) (lf 963864884028997672) (lf 891797393312530452)) (node (lf 88859811120685952352403462) (lf 8121147479) (lf 1116987273641459756) (lf 855785088431358000)) (node (lf 35737953558569) (lf 3522869) (lf 102262098165818) (lf 35737953558569)) (node (lf 99739700883462732043010058) (lf 3383707) (lf 1117018059967332424) (lf 99739700883462732043010058))) (node (node (lf 5838921751) (lf 195719848542276) (lf 837769590141796392) (lf 111056043720724)) (node (lf 26941055131685) (lf 140204243271902) (lf 981883680853590068) (lf 26941055131685)) (node (lf 1414164371814629402) (lf 3162439) (lf 7516815424) (lf 1414164371814629402)) (node (lf 53331750395977) (lf 1053928081825529884) (lf 1117010363386036310) (lf 53331750395977))) (node (node (lf 14631010459) (lf 131407143526599) (lf 125351036977192) (lf 84667764310042)) (node (lf 11215908654132681343016) (lf 3383707) (lf 8486457135990288580660) (lf 11215908654132681343016)) (node (lf 34638576148511) (lf 3473749) (lf 1008926169741606976) (lf 34638576148511)) (node (lf 1531270608053633044) (lf 6863008536317934354460) (lf 104457765552140) (lf 1531270608053633044))) (node (node (lf 6375596055) (lf 16040935654) (lf 1008926169741606952) (lf 891813885987192868)) (node (lf 34638307581975) (lf 3440925) (lf 1116992771199598646) (lf 34638307581975)) (node (lf 55530505183301) (lf 3539301) (lf 1144050653250650176) (lf 55530505183301)) (node (lf 16711868629) (lf 954848888547278876) (lf 108856349032460) (lf 16711868629)))) (node (node (node (lf 352267) (lf 139653010940122) (lf 98960341893160) (lf 4563664916)) (node (lf 26940786663461) (lf 17114800375) (lf 963864885774172204) (lf 104458168549424)) (node (lf 35737953542185) (lf 3506487) (lf 1116994970223247418) (lf 35737953542185)) (node (lf 44535388921925) (lf 7516782603) (lf 1117021358502264904) (lf 44535388921925))) (node (node (lf 14362787991) (lf 195719848296484) (lf 1144014369366392872) (lf 7453250300183650320406)) (node (lf 1351106279510458404) (lf 1040497) (lf 1053941275965259828) (lf 1351106279510458404)) (node (lf 105015911211163) (lf 3293511) (lf 1008922871206674496) (lf 105015911211163)) (node (lf 12396644407632502292552) (lf 6641602571436743295004) (lf 1117015860944175200) (lf 12396644407632502292552))) (node (node (lf 1286173) (lf 16644882660) (lf 136347495432232) (lf 828753594659684384)) (node (lf 3959857203) (lf 3260685) (lf 9371909858729212428340) (lf 3959857203)) (node (lf 12819316918) (lf 3490135) (lf 1117012562409111616) (lf 12819316918)) (node (lf 52232641372183) (lf 837755296893321244) (lf 5368872972) (lf 52232641372183))) (node (node (lf 6510092321) (lf 974931) (lf 1117021358502264872) (lf 7453250308979743342630)) (node (lf 105015777091751) (lf 3260711) (lf 1144014369366540342) (lf 105015777091751)) (node (lf 47834058006599) (lf 3285391) (lf 139646433067080) (lf 47834058006599)) (node (lf 16644751572) (lf 85769423781916) (lf 828755793682972684) (lf 16644751572)))) (node (node (node (lf 1207006484530044938) (lf 53332689952801) (lf 963869282075574312) (lf 828753594659684372)) (node (lf 1400875) (lf 17114783927) (lf 1144008871808729132) (lf 909828284765208632)) (node (lf 4362543145) (lf 3522875) (lf 119852807815232) (lf 4362543145)) (node (lf 1495239061920104516) (lf 837755296490520604) (lf 136347495825484) (lf 1495239061920104516))) (node (node (lf 3825475605) (lf 13208400242012121219110) (lf 102262098051112) (lf 7305739397988488773654)) (node (lf 4228259887) (lf 991329) (lf 98961147363380) (lf 4228259887)) (node (lf 1482925) (lf 3244363) (lf 981902372551442496) (lf 1482925)) (node (lf 1728595) (lf 6715425576528734748700) (lf 82464848642060) (lf 1728595))) (node (node (lf 18143888187405) (lf 1925227) (lf 125351037042728) (lf 101160438923296)) (node (lf 1482805) (lf 3244303) (lf 1053941276368257076) (lf 1482805)) (node (lf 139650796044470) (lf 3318163) (lf 1117015860944044096) (lf 139650796044470)) (node (lf 14430134423) (lf 954848888547180572) (lf 909809593067159564) (lf 14430134423))) (node (node (lf 29140078370853) (lf 679987) (lf 7822230229749414133804) (lf 7305739406784581795878)) (node (lf 9076653869361651925158) (lf 3457321) (lf 1116992771199991862) (lf 9076653869361651925158)) (node (lf 98531217821735768159698950) (lf 3252619) (lf 1144030862041055304) (lf 98531217821735768159698950)) (node (lf 1558297154224275482) (lf 9371900838335818137628) (lf 891813885987192844) (lf 1558297154224275482))))) (node (node (node (node (lf 286731) (lf 1826911) (lf 810742494416699432) (lf 855766396733407252)) (node (lf 56628540153895) (lf 1728691) (lf 963864884029161516) (lf 828755793683021866)) (node (lf 35737953558581) (lf 3391797) (lf 102262098100282) (lf 35737953558581)) (node (lf 1477224663142154308) (lf 3187075) (lf 1035951066443415624) (lf 1477224663142154308))) (node (node (lf 5704687637) (lf 15772459235) (lf 98963563118632) (lf 101160438923284)) (node (lf 128655344107691) (lf 2039993) (lf 98961147297844) (lf 909828285167910968)) (node (lf 16644513974) (lf 3547567) (lf 7516782656) (lf 16644513974)) (node (lf 5302214727) (lf 963856087935942684) (lf 981902374027870294) (lf 5302214727))) (node (node (lf 50031738724379) (lf 16040911047) (lf 117653516058664) (lf 828746997589868570)) (node (lf 62125695672361) (lf 3318163) (lf 954862082686812212) (lf 62125695672361)) (node (lf 69823350956091) (lf 3375445) (lf 117655261069376) (lf 69823350956091)) (node (lf 14698602707) (lf 8486313007608072929308) (lf 93461307097100) (lf 14698602707))) (node (node (lf 4228128799) (lf 1957999) (lf 1026937269984591912) (lf 4563796004)) (node (lf 1387139475112755220) (lf 3277079) (lf 963870381587300406) (lf 1387139475112755220)) (node (lf 5033730115) (lf 3424613) (lf 1117021358502264896) (lf 5033730115)) (node (lf 122609976533143) (lf 1144000075715313692) (lf 84667764260876) (lf 122609976533143)))) (node (node (node (lf 581639) (lf 140202833862871) (lf 94565516541992) (lf 84667764260884)) (node (lf 1491111) (lf 8121147447) (lf 1144008871808335916) (lf 101159633616944)) (node (lf 4362543159) (lf 3359031) (lf 1144016568389795898) (lf 4362543159)) (node (lf 1786059) (lf 4832165899) (lf 126451354222664) (lf 1786059))) (node (node (lf 84023517546408279781031942) (lf 195719848542244) (lf 100059853537320) (lf 828744798566613014)) (node (lf 26941055131661) (lf 140204243271870) (lf 1008905279020466228) (lf 26941055131661)) (node (lf 1414162721943142426) (lf 3211591) (lf 139646433067072) (lf 1414162721943142426)) (node (lf 62127843418185) (lf 85769423487004) (lf 1008926170815397978) (lf 62127843418185))) (node (node (lf 119859250954395) (lf 135805726941383) (lf 126450682822696) (lf 84665616859162)) (node (lf 11216124826914795126824) (lf 3178765) (lf 954862084565925940) (lf 11216124826914795126824)) (node (lf 69823216705591) (lf 3490133) (lf 1026940568519524416) (lf 69823216705591)) (node (lf 186922681532436) (lf 819740898383806492) (lf 4563566604) (lf 186922681532436))) (node (node (lf 4362346527) (lf 7584211025) (lf 119854284357672) (lf 101160438923300)) (node (lf 93696104730989123407855654) (lf 3277089) (lf 1144014369366474806) (lf 93696104730989123407855654)) (node (lf 55531042054213) (lf 3457383) (lf 116553870311496) (lf 55531042054213)) (node (lf 16711950551) (lf 1008892084881031196) (lf 5368971276) (lf 16711950551)))) (node (node (node (lf 614411) (lf 139653010940118) (lf 98960878764072) (lf 108856349032468)) (node (lf 31339370061861) (lf 16712130743) (lf 981879284283686956) (lf 855785088834060344)) (node (lf 4362543157) (lf 3359035) (lf 5100863552) (lf 4362543157)) (node (lf 44535388921869) (lf 774704900767809564) (lf 136347495825480) (lf 44535388921869))) (node (node (lf 2214780949) (lf 1876194) (lf 102258876825640) (lf 828744798566744086)) (node (lf 1417386) (lf 1040481) (lf 98963563216948) (lf 1417386)) (node (lf 1532085) (lf 3342663) (lf 116555749425216) (lf 1532085)) (node (lf 12396716465226540220488) (lf 774704902915325980) (lf 1144037459111051360) (lf 12396716465226540220488))) (node (node (lf 18143888236565) (lf 1884388) (lf 139646432968744) (lf 855785088431357984)) (node (lf 3959873587) (lf 3326221) (lf 981883682330198068) (lf 3959873587)) (node (lf 139650796044470) (lf 3359067) (lf 1144034160575987776) (lf 139650796044470)) (node (lf 12618104422856248672278) (lf 837755297698627612) (lf 122052099080204) (lf 12618104422856248672278))) (node (node (lf 10625756967207516225564) (lf 974899) (lf 136347495825448) (lf 828753594659766310)) (node (lf 105015777091735) (lf 3309863) (lf 1144014369366573110) (lf 105015777091735)) (node (lf 56630687899719) (lf 3309935) (lf 1035944469373550664) (lf 56630687899719)) (node (lf 1794139) (lf 8412670146501176623132) (lf 101158828245004) (lf 1794139)))) (node (node (node (lf 9961593105864873558022) (lf 1843422) (lf 981883680853491752) (lf 101158828245012)) (node (lf 58827831877675) (lf 16577781943) (lf 819754092523339828) (lf 101160439021624)) (node (lf 8120705081) (lf 3277119) (lf 123151745351744) (lf 8120705081)) (node (lf 5436465227) (lf 85766202261532) (lf 9371909876321398472788) (lf 5436465227))) (node (node (lf 153935386165268) (lf 13208400242012120989734) (lf 1116994970222805032) (lf 828744800177422358)) (node (lf 7449485359) (lf 991297) (lf 954862082686779444) (lf 7449485359)) (node (lf 1482909) (lf 3490125) (lf 1008923970718318656) (lf 1482909)) (node (lf 5839167571) (lf 810733699129049116) (lf 84664140333068) (lf 5839167571))) (node (node (lf 1279039888305635348) (lf 1630363545429098570) (lf 7516782632) (lf 104458168549408)) (node (lf 31339638579237) (lf 3260687) (lf 837769591081353270) (lf 31339638579237)) (node (lf 35738356162593) (lf 3342687) (lf 1144037459110920256) (lf 35738356162593)) (node (lf 14967038151) (lf 963856087936139292) (lf 82468740972556) (lf 14967038151))) (node (node (lf 55528357437477) (lf 2023635) (lf 810742498443296812) (lf 7453313359374526644262)) (node (lf 9076626847213796245654) (lf 3457325) (lf 102259413745722) (lf 9076626847213796245654)) (node (lf 1753287) (lf 3375481) (lf 117655261069384) (lf 1753287)) (node (lf 1558295504352788506) (lf 981870488190664732) (lf 909828284765110284) (lf 1558295504352788506))))) (node (node (node (node (lf 286739) (lf 105784551419033653416149022) (lf 94562295316520) (lf 828746997589819412)) (node (lf 88858040197222780681601030) (lf 135255098540210) (lf 1053936877918748716) (lf 855777392252665898)) (node (lf 31339772813353) (lf 3473717) (lf 1116994970222854202) (lf 31339772813353)) (node (lf 1663051) (lf 3219847) (lf 123152819290184) (lf 1663051))) (node (node (lf 46732801187861) (lf 15772475619) (lf 1116991671687872552) (lf 111055641018388)) (node (lf 15704998059) (lf 2089087) (lf 954862082686713908) (lf 999900278654894136)) (node (lf 1531963) (lf 3178821) (lf 136347495497792) (lf 1531963)) (node (lf 6375989323) (lf 981870486713860124) (lf 9371972927815693402198) (lf 6375989323))) (node (node (lf 85232590831888008332066826) (lf 16040911015) (lf 119852807749672) (lf 84666959003674)) (node (lf 62126769446957) (lf 3350935) (lf 98963563315252) (lf 62126769446957)) (node (lf 69823350956087) (lf 3391829) (lf 1117010363385823296) (lf 69823350956087)) (node (lf 186922681647172) (lf 810733702350274588) (lf 3221389324) (lf 186922681647172))) (node (node (lf 6375612447) (lf 110620845065368920025317422) (lf 116555749425192) (lf 855785088431357988)) (node (lf 12349513906) (lf 3490073) (lf 1026920777310011446) (lf 12349513906)) (node (lf 5033746499) (lf 3457381) (lf 136347495825472) (lf 5033746499)) (node (lf 9076798001593970114710) (lf 1008892084880998428) (lf 101158828113932) (lf 9076798001593970114710)))) (node (node (node (lf 106507) (lf 140202699612375) (lf 1116987273641295912) (lf 101158828113940)) (node (lf 1884327) (lf 7986798647) (lf 94565516771372) (lf 891813885987192880)) (node (lf 3825655849) (lf 3408183) (lf 1144016568389828666) (lf 3825655849)) (node (lf 1917131) (lf 117653516124167) (lf 1144040757645852744) (lf 1917131))) (node (node (lf 1491095) (lf 1603336999258325028) (lf 100063074762792) (lf 855766396733489174)) (node (lf 24741897609229) (lf 140204243140798) (lf 1026919677798383668) (lf 24741897609229)) (node (lf 12819325099) (lf 3227975) (lf 963886874261880896) (lf 12819325099)) (node (lf 62128917192781) (lf 1116978477548240924) (lf 1117012562409291866) (lf 62128917192781))) (node (node (lf 119859250954395) (lf 9076870067985174806694) (lf 128649974513704) (lf 6789149501329412243482)) (node (lf 11216124835161333678120) (lf 3195149) (lf 9371900851529957670964) (lf 11216124835161333678120)) (node (lf 96111964126363120197550110) (lf 3539285) (lf 1035947767908483136) (lf 96111964126363120197550110)) (node (lf 1745106) (lf 7822239228152575868956) (lf 108856348934156) (lf 1745106))) (node (node (lf 4362346525) (lf 62129856716849) (lf 1117012562409111592) (lf 104458168549412)) (node (lf 93696104730989123407855638) (lf 3211559) (lf 1035927976699035702) (lf 93696104730989123407855638)) (node (lf 55531042086981) (lf 3441003) (lf 7516815432) (lf 55531042086981)) (node (lf 16711950549) (lf 1026906483658948636) (lf 101158828146700) (lf 16711950549)))) (node (node (node (lf 1206988891270258698) (lf 139652943790294) (lf 98961147199528) (lf 5368971284)) (node (lf 10920724719606218145828) (lf 17114783975) (lf 1026915280557473836) (lf 7305766438277950718008)) (node (lf 3825639465) (lf 3391803) (lf 116553870278720) (lf 3825639465)) (node (lf 42336231399437) (lf 810733698323644444) (lf 139646433361992) (lf 42336231399437))) (node (node (lf 3825393685) (lf 1892455) (lf 954865381221548072) (lf 7010591492808599076886)) (node (lf 3288719403) (lf 1040449) (lf 1116991671687970868) (lf 3288719403)) (node (lf 1532077) (lf 3408201) (lf 1117009263874179136) (lf 1532077)) (node (lf 12396716473473078771788) (lf 7822194192156302082076) (lf 1117021358502314090) (lf 12396716473473078771788))) (node (node (lf 18143888236557) (lf 2031846) (lf 5100863528) (lf 101159633616928)) (node (lf 12282405043) (lf 3162383) (lf 1008905280094470196) (lf 12282405043)) (node (lf 17047216314) (lf 3490139) (lf 1026943867054456896) (lf 17047216314)) (node (lf 12618104419007622332438) (lf 9371783744745506291740) (lf 130849265844236) (lf 12618104419007622332438))) (node (node (lf 2617548835) (lf 811091) (lf 139646433361960) (lf 7010591501604692099110)) (node (lf 105015642841255) (lf 3326247) (lf 981884781841825846) (lf 105015642841255)) (node (lf 98530627489893313900199942) (lf 3342703) (lf 116555749425224) (lf 98530627489893313900199942)) (node (lf 52232909840411) (lf 8486457122796149047324) (lf 855785088431357964) (lf 52232909840411)))) (node (node (node (lf 1812111379) (lf 6913040483) (lf 1008905279020367912) (lf 855785088431357972)) (node (lf 129205167038635) (lf 16577650871) (lf 7822239241346715402292) (lf 1071957873766465592)) (node (lf 8120639529) (lf 3350935) (lf 125351037042752) (lf 8120639529)) (node (lf 5436465223) (lf 85766739132444) (lf 981901274516242516) (lf 5436465223))) (node (node (lf 153935386247190) (lf 16040911075) (lf 4832362536) (lf 909809593067536406)) (node (lf 3154468903) (lf 925793) (lf 1035926877187407924) (lf 3154468903)) (node (lf 1417373) (lf 3178833) (lf 1026938369496236096) (lf 1417373)) (node (lf 6107603027) (lf 7896017197248293535772) (lf 2147647500) (lf 6107603027))) (node (node (lf 1286298) (lf 131407411765419) (lf 116553870311464) (lf 828753594659684388)) (node (lf 1387139475112869924) (lf 3293455) (lf 837769591349788726) (lf 1387139475112869924)) (node (lf 35737953509409) (lf 3514795) (lf 125351842578496) (lf 35737953509409)) (node (lf 14967038103) (lf 1026906483658850332) (lf 828746997589819404) (lf 14967038103))) (node (node (lf 55528894308389) (lf 2023603) (lf 837764096207568940) (lf 828753596270444582)) (node (lf 9076653869361651826838) (lf 3522861) (lf 102259682181178) (lf 9076653869361651826838)) (node (lf 1884359) (lf 3408249) (lf 1035947767908483144) (lf 1884359)) (node (lf 122610245001371) (lf 8412724189696705167388) (lf 101160438923276) (lf 122610245001371))))) (node (node (node (node (lf 188423) (lf 123710025195735) (lf 954857684640038952) (lf 84666958954516)) (node (lf 88859811084653856798556166) (lf 8121147495) (lf 94565516705836) (lf 7453340383171314171946)) (node (lf 3825655861) (lf 3506485) (lf 1035930175722291258) (lf 3825655861)) (node (lf 58829979623499) (lf 3416479) (lf 125351842578504) (lf 58829979623499))) (node (node (lf 1237015) (lf 1876069) (lf 1144013269854748712) (lf 5369266196)) (node (lf 1417261) (lf 140203773386943) (lf 963869282075672628) (lf 1071957873766563896)) (node (lf 1414164371814629418) (lf 3227973) (lf 139646433034304) (lf 1414164371814629418)) (node (lf 6375989319) (lf 1035913683047612444) (lf 1035945569556414550) (lf 6375989319))) (node (node (lf 12483526811) (lf 15503777959) (lf 123151745286184) (lf 891797393312579610)) (node (lf 62126769446953) (lf 3514795) (lf 8412670159695316156468) (lf 62126769446953)) (node (lf 34638576148527) (lf 3424597) (lf 1144031961552699456) (lf 34638576148527)) (node (lf 186922681647124) (lf 9371756723147742019612) (lf 101158828015628) (lf 186922681647124))) (node (node (lf 4228112407) (lf 140203773485287) (lf 117655261069352) (lf 101159633616932)) (node (lf 1499191) (lf 3277083) (lf 100063074844726) (lf 1499191)) (node (lf 46734412161093) (lf 3506533) (lf 139646433361984) (lf 46734412161093)) (node (lf 15101255893) (lf 85769423749148) (lf 4563664908) (lf 15101255893)))) (node (node (node (lf 221195) (lf 123160269373654) (lf 819754091852234792) (lf 104457765650452)) (node (lf 15436529831) (lf 7986667575) (lf 954857686519414828) (lf 101160438923312)) (node (lf 8120639543) (lf 3424567) (lf 981886980865081402) (lf 8120639543)) (node (lf 15705260235) (lf 7516782599) (lf 128650377510984) (lf 15705260235))) (node (node (lf 1753239) (lf 1603336999258325028) (lf 1116992771199516712) (lf 6789149499130388987926)) (node (lf 26941055082509) (lf 1040505) (lf 1035926877187342388) (lf 26941055082509)) (node (lf 105015911276699) (lf 3260743) (lf 981901273039798336) (lf 105015911276699)) (node (lf 62128917192777) (lf 1144000075715117084) (lf 1144034160576168026) (lf 62128917192777))) (node (node (lf 14631256219) (lf 16711999717) (lf 7516717096) (lf 765696602269892634)) (node (lf 3691421747) (lf 3244301) (lf 8043744285419708792884) (lf 3691421747)) (node (lf 140200551866551) (lf 3359063) (lf 119854284357696) (lf 140200551866551)) (node (lf 1761367) (lf 9371765730346996776988) (lf 111055640625164) (lf 1761367))) (node (node (lf 6509830173) (lf 974947) (lf 123152819290152) (lf 6789167522324991524902)) (node (lf 93696104703966975552176150) (lf 3227943) (lf 100063074910262) (lf 93696104703966975552176150)) (node (lf 11953940561512800755778) (lf 3539307) (lf 136347495530568) (lf 11953940561512800755778)) (node (lf 15034138836) (lf 1053928081825824796) (lf 828753594659684364) (lf 15034138836)))) (node (node (node (lf 1207006483456303114) (lf 1843297) (lf 954862082686615592) (lf 101158828146708)) (node (lf 1333096279248805924) (lf 17114783959) (lf 1116987273641852972) (lf 855785089639366712)) (node (lf 8120639541) (lf 3506491) (lf 117653516124224) (lf 8120639541)) (node (lf 44535388872717) (lf 819740897712603164) (lf 116555749425228) (lf 44535388872717))) (node (node (lf 3825475607) (lf 61029808136231) (lf 963872580610506792) (lf 828744799372115990)) (node (lf 3288719399) (lf 991345) (lf 1144013269854847028) (lf 3288719399)) (node (lf 1532061) (lf 3195211) (lf 1144030862041055296) (lf 1532061)) (node (lf 12396716473473078771784) (lf 774704905331245084) (lf 1144050653250650224) (lf 12396716473473078771784))) (node (node (lf 15944730714125) (lf 2031844) (lf 116553870278696) (lf 891813885987192864)) (node (lf 12550856883) (lf 3211535) (lf 1026919678603984948) (lf 12550856883)) (node (lf 17047216310) (lf 3277151) (lf 123152819290176) (lf 17047216310)) (node (lf 14967038163) (lf 85767007764508) (lf 82467935666188) (lf 14967038163))) (node (node (lf 2886000675) (lf 811059) (lf 810742495222071340) (lf 828753595465138214)) (node (lf 7010591510958326464662) (lf 3408169) (lf 1026920778115612726) (lf 7010591510958326464662)) (node (lf 98531217785703672605851654) (lf 3482023) (lf 1117009263874179144) (lf 98531217785703672605851654)) (node (lf 1558297154224275530) (lf 954848890426392604) (lf 101159633616908) (lf 1558297154224275530)))) (node (node (node (lf 3557007381) (lf 7181475939) (lf 1026919677798285352) (lf 101159633616916)) (node (lf 12483657899) (lf 2039929) (lf 837768491032854580) (lf 891813886658396216)) (node (lf 136901614297269) (lf 3408193) (lf 126450682888256) (lf 136901614297269)) (node (lf 6376005711) (lf 85767007567900) (lf 1008922872280514644) (lf 6376005711))) (node (node (lf 153935386247188) (lf 15504007335) (lf 5100797992) (lf 82468741349398)) (node (lf 7449468967) (lf 925761) (lf 98963563282484) (lf 7449468967)) (node (lf 1564735) (lf 3211601) (lf 1035945568885194816) (lf 1564735)) (node (lf 6107619411) (lf 8043591149838238384156) (lf 2416082956) (lf 6107619411))) (node (node (lf 2214846491) (lf 130857656139978) (lf 125351037075496) (lf 828755793682972708)) (node (lf 1387139475112869908) (lf 3326223) (lf 100060390490166) (lf 1387139475112869908)) (node (lf 11806208975238511067168) (lf 3375461) (lf 126451354222656) (lf 11806208975238511067168)) (node (lf 14430036119) (lf 85769423683612) (lf 84666958954508) (lf 14430036119))) (node (node (lf 55528894341157) (lf 1859795) (lf 94562832351276) (lf 8191183122324250886182)) (node (lf 9076653868811560468630) (lf 3244337) (lf 954865381221597242) (lf 9076653868811560468630)) (node (lf 15436792007) (lf 3449251) (lf 119854284357704) (lf 15436792007)) (node (lf 122060489244874) (lf 1008892085954936860) (lf 104458168549388) (lf 122060489244874))))))
set_option maxRecDepth 524288 in
private def p11063 : Prog := (q (q (ReplayFast.packedGroup 6 0x12fa245c48b056a0ac4243448b89320afc245404180820a822b0c2b70ac11b960de81bb0b451b8e15d82b7090d1b7e0de81bb0a710b4e2ca82b50a4506d616981b48b5f0ad415f85ae8dbb0a8c31b46b98d721542354c2030dbd1686014862a896b046c25a42fd85fa1aa20fcc1f90601118e0b6816b0ad90d7e06781070bc50b26164835e85f70af416085328037006c17d8204845f008c117436982261b7217ec46305fa0da211cc0830471167e2d082308a6314c415f859e869f06ec1a746e184c6080c369447f818e11fa0fcc6b503f115ae2cb81af0ad51b5606780790da9178e01185e28dbf098c15441ad835a06bc25c46dd820e045421546db827e0ab236cc07901b91b0636080e28d87035c14982848d7b05ac35e83678d860d9a36bc07f00fa101236ac10501b91b460b686d106920712137c26f0b810a6e14d80fa8bc7178c13946d385220aa2368c35b06751b3608286cc8c37053c14c82ac8b6705b435845b180de0f7218bc317025515662ac82bf05760b042d845598ab20ae415b85568ab3159415e85588ac30aec2b045a186960d9a088c5a10222040c21645a1889e041427345678c36186404886168a6f159c29b82b10a65159e15a82bf0b41156e2ad82bf058216ca2adc55b05660ac42ab455b8ace0af42ad46cf82d61ac22d9c5b3056a155a366c07703951b2e15e82c10965081e14882ac8237046c1034671837619c20b1c19b02c508ae03e822a84230a9c10841c3841a070a22ac16d02d611520b1c16303220622364c24302f91aae02c80148c8f06f40e2426f80ea09ba2f4c1fd0091005e02c80168bc309fc0e64019815e0062162c2c50369157e03a8084869b026c3554309826e012203bc34d0612038a004c077001109be048826e8a53099c15544c784ae109612a8221844208ca1f9c3f30c8e015c2f443f380b2014c2f043d182ca06221b7c137009d0db603f82308633087411442dd87a21ab2015c08905ba00aa144c02306660c1c1a5836c850f16dc199427380460db20a6c063029909be05b8008817f077c017408780ea02fc043425b85320aaa103c11902261092020c28705120a2c139826f05720adc15d820706de0c642ab854304b60dd409f820b0a9e139c0e1814f008204a4281425b86ea0b0c09f855f09ce099c0a785610a06049c094809b0086121c09e83de840f155c2a182070586098c2af82670ac2096c0c38528840f0b0c131855f0a9e099c1038561030a096a1e0c3c1003e008c1f943c18782008426346c7852a0aa214ec29d050908be0b581cb06920d341ad8309045e09dc07046bd82d60cee10f822884e309c413986bc8333066419d83668647087c191825a8d8b087c11583d187a20da21a7c343069e074a31fc02106d9176e03d82308baf18fc2ed81910bad18fe0c981950c7d1b0e1a581c48c0b183430280550b8d1b0611586bf86b60c12359c0cf01bd1a1e03d8462868f0a3c1a34671851e00a401081d30d66071a318c09b030e1a1c31880e90ce11af60e385e381be16de184834c8ad3080c156423d847a0a12231c21f0455117602c80530bc5115e231845d02d2115a157c2af0ad20ac415a85648ad316dc15f8568855f0adc15782bb0acd1aee0c981910b951ae615f85ac85cf07d40c442d185ce0b4400b40cd84da033235bc1db02fd1ab610e822a86db06ec0e341c383860802191c22906460db21e8c30901b90e0e0e081cc86ff0354072435586aa0cca04ec09d04c10566098815886f30b34195414d8172056c0a6425f844a097a103c1c3040e07fa125c19700310926124824b05090dde0cf82d486eb0a5c10582ac86e705840ba4371832e005a1b5c2a30245083e0e7820e86c705840bb40c981960afc06442c3852e082c15440fd8546095207bc0f704fa03f2004c00905850d7605c8378810b00240424019801a0062022c00f008905de005817682eb002c0ba4179801605e2044c0090111021e00480868057001c01541898026062200bc00d002d0c3e1bf830e86470dfc1b142d587060b5218cc32306310c26191830885fb0c8c17e435186ba0d421a5c35d06950cee1ae833a86cb0ddc1b5435b86ee0d9218ec31d06e90d6618e835a86af0d641b942fb86e20d5a175c37105d50b6e182837705f5005600680af0029006e16d801a87930f240a283d0836709b40d94429848a02321c2c32b066f0e1419b42df85be006a0dbc219036d0b5616a801a85870b0c0434387828610a21bcc15b01990c6e1b8831a86830774017432786f20c9a16bc2d7003506de00d81b70d5a0b5218ac38706290b4e1a0831d05a50b16162834087130c1417cc37705f10d161c383448667034406f432d81a204a2194c0d101b90bbe1bc82ee85c3001c00d82e100550c4e1c48312859b0e1416642f386660b1600d82c505bd0b6616c801a85e30de419642e185c20de416c42e786e20b9a171c38306510b76171837105e103ce079802c85870bcc00d82c305b90d561aa831280b7010c02d4303870e0c0a185c38906150d561c4830086a706f40e34347805203b2174c2e906fe0d1a172c291055500fe183803f058f0b1c17242c985920d4c0fb431786aa0d7418b46b587120d4a359c343069f0e241a746b183760712357c3290d5b0e0c19e4361870e0d82355c0d30282049a354c0c50161025604181090129) (q (ReplayFast.packedGroup 6 0x5b41aa818706760c8c135819886ab0adc2c8435381921aa41914129827e04a219ac2bf0a350cc60c5812d04a50cbe14a8528865b15b415f8512863b15fc15f8518863715d417fc2bf0a290bd62c382bf0a390bae2b782b70ad90b9e15b85808553162415b8586813b099c04e414784120aa2075c131009502060698081028e03aa115c283039903761b0830301ba08aa02bc2a30cc10156173805700aa1852173c00100a617aa054c0a90bd90b861708523056e1492170c2bb057e164a142c19703020584065828502dd0b7e158854285b306fc29740a78bae029c2ec81970c810b5e239840d018a1142123c00506f2092a097c12f008d083e123820f07a90b4601780fe858b00a41de42a78c7600cc32c41a5834a0e142f042878712025a0c1c6b1066a060a137c5b706a5099625483bb0086127a0ebc2bd0409026604c81d6849b10ac285402b84ce096c015824c84bf0f7c00f84b284b30f1c1fc801f0999091e1e4820f841e0f8c0a583ca846f16bc2a9422d857e144210fc28706a5083e0a18141079d0046068801083bb0774256811508910816102844f022a12ca102c1190226108a0f1c61d0ca600cc31a41c3808e070a0eec1190226107a0e8c10909b506ce0d081b2834b068c1e84005833a00120bac10b028205d20bbc28d043d05d6069834682b7136415f84b082b300940e540af812202ba0a6c07900f6135a096c26704bd00ae09f802a8237017409b811a824b118c2ba81690b2d03c60ee803081d3007c01183d8814f175c31e40938126029c22f40ab81561312066c119021a137a05ec4b902da12ea053c4570126059c22c409388aa115a044c3c30042007c264408782a20ab2039c1410296149a033c1a505cd018603e86c0802701f400980e2808b015416880448057026409340138d7e08b2008c07d0d89003e007802100460f12007c3f7003e132a004c02100460efa001c0bd0011000600085d500061b242e64003800217542e285dd0ba216f400985b900c2001c0ce85f10b9616fc0c0800305b20bc403380ca80070e2c04880e88003171400085cd0ba2029c2e0836f010d00062e881a104c617142ee85bd002616e403081d10b8200ac008800f0b8616ec0bd817d039e08d400080030b920b240738158805717440d085c500e600ac2e940738ba2068400985b9000e17142ee85bd00c20b7c1ac826d04320b1403985cf02f602240c540738d761742009c5d1005e16f403980650ba6078c2e68013065a173a039c5c500e602fc2e640738b96067400585dd0b7a06040b08341005e16fc2e981cf043205d403982f10b8e0b64049838a80e7002c2de802f005a03cc0e780e70b9205d40ad832f05e20bac18d82d900e6053400780510249032e0ce818106c5029e2de80130b9e067407885c5066202ec136808d06ae08d41aa40878b9a09b405d85bd033a03342e082370b7e021c17a82ef063a0bfc13280cb06ba0ed412c80a70b92170c09680a2819b033417f82f101e306742e5818102c2023411a8176819b09b42de80cd06ba05742e485c701e20daa0dbc22304650566363815883370a9c10a40fd80ca06da074c4290b8102260e781f30409019e11a80fc805716f40cd826f0b7d00160c083728007019c00380e900020b6417082ef000a0222000c001000600aa0dbc19f036d0746123817c80c7018c05c82d4824b16ec0928046802711e4009419b80c2083a009c00b0336004c2e285dd03a20b6403280610ba6083e1a085b883a30bc42f081cf041e174c0e882d6841f0bc42f081cf041e018416bc02f0b71083e2ee800b0026066c16b833705aa0bc40cd80130b7e09bc2e685e5042e172c0c081630bc207cc107426f8d6e08d4123826e8bcb066c19e85cb0d7606040d845dd816e02ec2e084290ba911e60c085ca876b02a404880ca80130044004436f812216fa1aac26504b20632196c05f0b7607f41b785e884830d54196423d848208f202cc0590c090ec623c83b500460ec223cc01f004211e22bbc6bb0c4d0fd61fa8629032a17421fac1970322173a1e1c3f500460f0a1d7c2b5075d0f1e0118021078d10ae0a2842a87e7104436b844885b706f401081c6816313a416d80b0864b0fcc2f240dd84ee0372171c575056e15da142c2e30649098604d812a849b08941304239851a08e20ebc22504ce098207ac24d03ae022c07a828485fb026c17e42c983b605ea13dc2670da5087e04180d301d503260de821f02da08a40c382c880b301642ee80570c8502be05782ef05fe032202cc0590bb903e613d80f889b70a3404184da8bbf177c02b80530bcd177e2ef80590c8917962f285cc8c0f181c02a86108bcb184c02a86088bbb179402985dc809307cc02445f1806600dc2e34201841208022f0c1a302ca05d219ac345066915a609f8568813b089404e425d84ba063226dc0d3028203aa174c5e10465033605d80cc80b701b40de8021038e0ba402d44b58412086a0e0c09f04c1046e0e0804e822f12d408d81168163026c05844c58d06197c05785f0823b1a242fa80af0cc903ee01780fa822f045c08e8410853b035414e442b8286136a1c3c4c5070e10aa274c079065113160a2814b086503e614180f8884f044c21344b5896a046c08a8450885f13140858119085d1316274810d08a1103e1b4840f0216104224cc4c50352) (ReplayFast.packedGroup 6 0x16c130409982360732004c0090146045c004c10106fe026412881ed02b2016c0b580d5027a09440808009044e094c10281eb056209a40a3812f01f10356102822b00f6030c33140998012040412881eb044e094c04c80d501f2051c07640f98526091407d40ed81f211d406dc2b5089d02661288101044e094c00481ed03d6081414b826102d60ac413481470412098c133824503b207fc15f81850646113202dc11903c5002612880db00b604e4102825103d6036c02d80ed044e094c09e8183044e0ac413480c9026a05ac35e800906920d0c15f835b062608a4118827700fa09940ad849f013204aa0c1c1bd0376045426740ed84a207b40ac405b844e094c0f681eb035604ec09981f101da0a6c372816b038a0d241ad85db076e11f4249805b090d03b61138133049a03240e082bf01da1af424281830a81093611382b1057e122c2a382a1030701ec0c141f1827604cc14e81f100960afc1ec84ff0902010c03d80c30c9507c608c852e835707b40f582270456081415c807b02b206f415882690192060c0b5828306ce0db20acc1150515036e080837f01b504a602d843881f30ac415f845281b709440ac813d04a20564113825303da08140f882b9052e09840de816b0d7a03e41a4834306b60c4c15f82310822113406d82b104d204d41978433049a04a20acc1ed03d6089c102829705620afc15081ab02b10ae615c8115023212a2089c43f0226105215cc4450226106a0f8c1f1072a044c1cd4297852e105a150c0c90a4d0a7608c853285370464291425f84be112a14bc11308810a2e08c84a484af046412b427f84fe1062141c119094d09fe089844284d309a408a8119096d09a6213845284c310f4089841284bf044c2104257822a12ba0acc183088501fe03f8159081501fe03d807f084509460eb824982020dfa116c22d08de08f615f8446845b0b0415e844e8457046408a847683af075c10ac215023204542554215883a044c22341f1823204541dd41e3822a12820ecc293050603ea0e5c16b0985072615f84aa837f0d8435641ab844e0c6a0c3c16d039101de13382c280bf008c03b404580be01120acc07d08f500260e586470011048e332867501221a2207cc64702b2106a051c2af007304ec01c403b887a0afc22d4039807600e409182250ab100e62ac803904aa048c12282c2807304e42ac81230076095406a803904fe08f416140398246095401d80d5053a00e408081d9053500e6212855904aa048c0e1804b0586099c051803881e70a6407c80f301fd00e60c380390459061e15d804106fa0d8437182b70ac206fc343844e8247095c17481f0807704cc09d855903c600ea04dc2c108dd00ee09c803a8073026c09180388137125c28884010b6a15942d6809b00860304327412381860afc1f085050ac608ac2a8403b8ab200ec10a8255052a028c173804b045a048c217818703560afc24485630186026c341422d881a11c421d83ad05ae11b4115c09b0086193a01dc03b042b09540e0c2670381078e0a88374835708b428240f1835e06ac1f5408781e2021a0f0c5df0c0e00020c3c5b50b3213e42d48497080216b40c385108297054412840f383c203cc1564039857e122201bc1e3029600e401b86028297183c01a862c8287050c0a5814509f9050e26e814309c1082e342866d015a17fa0f3c2bf056a16520f2c3f50aee18920c1c16b0b3e1b3a0b3c1ab02ce060a0a3c299028d071e06484c0837308ac072410f84ea0722076c6df05b1014e0fe8214807b148c15885268077158418c82b705760cb419d828b021e0a841c082c706f60c2c1be8345062a0c0c14f83df04be121c15c8557007614cc157863f00420b6c0e385430a9e06e413c829704d20b0c105812f01da09240f2403b821e079c2a18029007600f4029813304c2140a19dc32d021e0a2c150837d06060aec19d435380da09f219dc13904bd0cd606084908663030c241432d85760adc09d828b021e0a841be8303089e12cc36a813d090d03b601380f10db603b218dc6d707e601ec23b431985760adc2734269853e0abc134855884bf12cc12f86b2862f03242bc427d87be01c41ff4201840201b42d88554825f09f409740af816e02ba17fc06506ed08061ee807107f904be141812f04010bae0f3855885cf082404342d985b214b2130c0d304c109a613482c285c714ac0a0850c8553080c338412f841204bc156427b8576113a126c39b0866010c22241fb853209420fcc1f9066506fe15b82bb0ab901ce0df84df037e01cc27d41bf849a050421584f0830f034c04d8187037e010c18b81fa83f3010c0fc425184d20aaa0cac06d0b4106460ca8251032606442fb42518d32065c2fd41958bfa1a8c0ca869a8193066417081ed019106660cc826a844b053c1ba407784e6044c03b4125857e0942064c2e101920bd41128575024a148c128856d041207ac2bd81bb0b660d241ad86d106320aa2112c0c9044a08240cc422585ea0b840cc81eb05fe0afc289851702da06ec2d9834906b60c6428f827b0da214820e0c22503810aa62c7827b0b1509ae2918251858216120ccc2bd06690326196831d05ea066412880c906350946198858f057e1482064c16d030e0324370832283330bac171833104a20a5415481990afe163c0c3816d06a5066617383310552))) (q (q (ReplayFast.packedGroup 6 0x6c111801c818f0afc2a540c3857e14e2060c2bf088902ee15e8548815b0afc2a640ab898a02ac056866080e301c429840b9857e14ba051c531004602c2005c009001501fe03f849480f7047c051401787820ec403d8016813712f42b9835f09d9025615e8468801b00341e68023077101a604a827900d102560b6859f030d020601d8031018611fa035c10d0232139a01cc2bd09cd00d601c806b007202040998035052206dc0a540818072093c01ac03905460dfc01a8252809f0af4058401380fa038c0098081060d0076046801c802f025401080230729001e1e0816902d60fa400f84c28007113c04d844f018e005c21680030846001c06781eb08ce07b42f184648007005c216844f018204cc0014027896a013a00bc44f019a005c23281ed0171005e069842301b611d414c80c1075611ac0048025008610e406b814f0c36089412d820308ce09c400b80270175010e01281bd008607e42b4824081a7036c23a80c1075600e409981ed0201030622780c703d607b4232813b08ce108c10282890181033615a84b508e9031e15d8472818304dc21c40bb885203fa05cc27b08e502d61588030813b099c04e81168163072426a40af836e094a047c0c300f20a1c36c406980fa08c435f80e080cf01f4063809701ba0bda032c07d037d018e07483ba808b04840478004803b1b0c0a780d701e602ba00dc14f03f5006600484eb023210c200bc34f04e50036010801f0939002e1b4840f021a046424d40078222108a002c007003619e42f786770cfa065c33980c1000a1a040d9833f059a0062002c00b0cfa06740cb800d0cea030400b82110336085c0e781b10d5e0012006c6510ce6003403182cb0031005e33e819702c203040f9801d0c9a07f433d8163034a0ce40e78327002e02c40b7401d8cfa065c3288045003a186200bc6510cfa06740608213042e06c419f82cd002e186200dc2c9000f001c33e867f04321942003c67f000e19e42f78651001a002c33e819f0182006c17f80648037006c33e819f0ce602e405a86750cde01a419f833704ba19ec0b2819300ce062432681f30262013a034c0c10cfa06c40c9825d0cf5006e3408673001a002c33e80c1017609b407e8650800f19fc003801b0cf619cc05d80b50d020974337401b8cfa067c00d833f066e0b34339867d017202d433a866f0bde19dc0b1837103e607d402880eb0c99006e060867d0362064c2f740078bde19f433f819f0182003400d862f000e01a416a80648037194400d81cf02f5019619e81b1032e19da00dc67f00ca003433e819f0182034c16a801b067a07cc0d881930199034e06081df071903360c5867a8183030436486810cee033433f867d034219cc2f7865104da065c00c82190369033616480c18cfa19e40c086768033006432e40b1844e0322057c29905a102561d0801f082d02061a5810e80ef01dc15f803080ef0024066843c80630b8416980310a1201dc09984be80ef148c22d8095091a020406c8076812b00c409a8508810300c4284845b0a46049411280870162017c03c8135091900c601880f909dd00c6064824f0b16116c01884bf05220a34041810501a20e441c78095060a0c041b286b5061605dc0778081027e052401482ab055a021c1318203041a08ec11c857f04ea07dc2f081a305e5025608380d280ef13bc25f80c90daa01e40608305049e0be404a858a8063116c291803107ce03e42778109028203c42c2806d02721234060815f063e0c8418a830f069a07440ba858f0b1601dc04340318a4600c40f581248063148c22d808701e21614057813d09de0dac01880cd091a00a4060863281f302bc13540f18582148a069c4e90666123400f813d07cd02be05780b183da15d2057c0af00d612fa057c00901a207ac2f18086814f047c1b540878a2e0afc2bd4085818601e40584075816e02442af406f80ea024405780b7010900de3498697023a17d401b802f017e073c1238694809b09f403783530aad00d601c824f027604cc02681c3009603240a8818b005a0b94121805501e20a8c01a404d827600e4069824f019204e4099836b01ca021c0f7812f009a05ec02a81510382063c052808b01f200d41f683b307de0f5c1e9807b05fa0fc201ac19103ca00d405340d386d606e2043c291010d01ae08f837e800707b40f580e7000604fc0a08115040e0e6421b82a90869000e08581eb01ce0a8c0018399086e01b401480310c55000e08581ed03d6039c1518031000611840ca83a0800704a40858003074601b4010860c8007034c0858029051e0d1c0dd862b061a0c44035806d062a0d441ce812703aa074c0b8817304060e9c00186d3048a18ba094c10b01ce054c329806d075d032e065832b059a092c03d82848237046c06380c30901046e24780c10a650406235844f02521192062c1010812110c0628466820304041988542822f05441724115870e044e22982bf08e900f606481e7019200f2080c0c7066903e61d48399074a0e4c1cf8631072d03c61eb82bf07e10356311861f03021882004c249001101560f0832503020154324805508ba182a02dc3e501e20ffa004c1d70012045c0f581ed022a093c06a820500b603e40b9816702260464080411584fe045414141018226045425140f984ae097a004c00903b903560ac829680b7) (ReplayFast.packedGroup 6 0x2c00d86670d1609b403b401380c20094009813d003e0f02000c55b01da00640018253046a019c004861702f60004310861f019600d200cc0030012008200ac0b700060024073855f05da0b3400a85f90bee006c01a400d8062000c0048025001a01d430f40138006002431b861f00661952007c00300ca003a008c00300ca0234007c02f01f6016c07b4003805a000a005c025001618e432b80330c4100360128031040a003a001c00d045a00340018011004a085404c808b0146159a001c2c100720044001809900a9000e00980190052000c11080450ab9006601a802500160044006804d04a606dc035818d0046064404c856b014500460068011002f0094005801d006a012402c802a802300340088017003200940078027014600a60218034804f0064010c2210099005e001800d00e50046012800b001a0042009c0250d950046012800f007e1834100804f0076187a006c02500c2003400580210c02019c1108007004e004400b861f007613dc15f84e4802300a400881450226169426880130b35009e01080250016001c0ab861c80430094006800b00c2019c1108027000e09641e08021002e017c01d8070801b0094005806702fe0032010c2b501d100360308025004e01340038259001a019c010800702ae1a52010c0890082012a006c02500c2009c003800d00ae0132006c259001a0514031802100a9009e0338007004a002c10d805d02ae04dc0298191004e00da03bc14d00fd016e06b81548057016c015804307e101d602180a2804f009c0a184f280e70af411e4007800e131a038c6dd098d01b636984c680d30b94263406783d6131a032c293098d01860f684c680bf0084162800c80af00940054035804a002c2fe86590c461a6c335868f054e1aac01680bf068200bc16780e70d3e1a940e782f105de05840d3817900ea08d40468004802f131c17d80170a61003e0078034808b01f401d8044809b187c311801b02fa1882009c0190076004a023c2a3098d00fe15e80a2807b1a74353801b0d4100d6026860c804b00f403680350266054c09d813901ca06e4140808b013e011c1198025022a083c00c8058804b00fc049820b004a1012027c07100a900c60f482ea803f00ec0338031003e0fa2025c2b50021006e0c0801a808706bc00d404182e6006a01fc019024500c60b4801a805706a400d401d87060072013c0e702860b8a00bc537000f006c0f6802b006a0a8c01880270016023c06a803f014206dc00b8006807f04dc04f403183d605ea013c2a303da00ac01a80270036002c201840700460352013c01b03da00ac01a801901aa0ec402e84b50612009a015c0b3096a062c09a80a5025a02ba012c6930d22057432d40118086150c02f80250a7a00c4253804f088601f40208011018a015a008c07d009e04d4280801101a20ca42a0830100960c4c015809c804b00fc253804f0a8606dc221806507b60b7c2a3802500c20152012c02500bd01962a08543027a04dc24180850a0101860f6805f857a14ea027c543056e1512021c0190885010629e807d003201ec021854505ba033c271804100ca0df2021c53d008607b402a404b85be151a021c07b043a00640118060804b009404a84b5003a010c2808443009609bc071404b80f204d4241403f8a8600c601a82b10a8d0076025854f003a1524158803e803b0acc018801c809716bc00e82a500bd00fe00e81eb009d00f6036836a807705ac00d401d803a1ae2018c2bd007d006e018801b00da00d4099815300e604e401d801901021a22018c01b014e0b8200dc0b5033200f401882e1003607ac04b403185c2093c04d803080370b840cc80090096085c01e80690152163401180c9096a006c2be821f0a0d01a60cc82e103da00ec12780c905ea0c5c01180690ae1012e170803d097a02d412781c6808b008c366403d807600c415f80ab00ee08d401e804509bd00f6170803d00620afc1588527033202ac2508077046a07ac043801b09f60a240f6804a808b020c02240ab80620afc15880350a4d02a6170858303da15ca04dc2bf0541025e0f6809b010d01ae03580b0800f199c0038616803b0adc00e409585220a5412a408f898a02ac05485f280f714fc15f85a680ab14dc025c533056e0af429a8531009601ec220404b888200d425284ff01a2002c025813d0902023c299404b896a14541ec804b03d605ec02a407b826a120408d8035094a01e400c809705ee0c0c071813701d1010614f800900820aba036c07b06fd01ae0d6849880d305b403e80690033043400c4067817a05a40e5401980320024158806a8033002c01a801880bf0afc01f404f80be013c063803e80bf093c1518237007e00d415c808d000a0c7411b817f006a0ae406080ad00be05cc061405f8cd20244346403f846e11ac01a84d30a9e00fc249807900ce168c02f859d058207b42d5406783d6034a01fc237006a002c269803f026a143a01fc0d1027a0fec036801f007e037a027c067012a08dc01a84d301720c74027859d045e01f400140b98012040c27a4095857e019e2a78445009e08dc01a84a9046e00d405c800b063a01f4117404f819a019c0f68237006a013a033c067019a07b404a406783da033411b80350016019c05d40cd83da0332069c2c10b5503362d582c10a9d007615d854e8037)) (q (ReplayFast.packedGroup 2 0x400381ef001600040018065001200340028429011a01b4034823f01e9003601a800d0036003a006c001000e00d40018009001a199c345805101220052007c0030012039c346866900de17e2005c00102fa090c0ed806c8003000c2ad806700120094076800102f60044110800f006a00bc122803d0026) (ReplayFast.packedGroup 0 0x2380030002001c04c80168007))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11063 : (runProg 5 (evenMask 217) (s11063,get4 s11063 0) p11063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  intro h12 h64 h68 h76 h84 h94 h96 h108 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84) u100 100)
  have u72 := (R (R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u102 := (R (R (R (R (R Z1976 u70 70) u98 98) u104 104) u110 110) u118 118)
  have good : Claims4 f s11063 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z2344 u110 110) u125 125),(R Z5054 u120 120),(R Z7043 u74 74)⟩,⟨Z922,(R u121 Z2962 121),(R Z5237 u96 96),Z7596⟩,⟨Z1394,Z3563,(R Z5512 u96 96),Z1394⟩,⟨Z1819,Z3863,(R Z5685 u100 100),Z1819⟩⟩,⟨⟨(R u12 Z453 12),(R u121 Z2535 121),(R Z5083 u84 84),(R Z7130 u74 74)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R Z5340 u96 96) u100 100),Z7753⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z3616,(R (R Z5594 u96 96) u100 100),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u7 Z1987 7),(R Z4911 u84 84),(R Z5787 u120 120),(R u7 Z1987 7)⟩⟩,⟨⟨Z599,(R u116 Z2644 116),(R (R Z5117 u84 84) u96 96),(R Z7278 u104 104)⟩,⟨Z1193,(R u64 (R u62 Z3280 62) 64),(R Z5362 u100 100),Z1193⟩,⟨Z1554,Z3696,(R Z5621 u96 96),Z1554⟩,⟨(R u121 Z2115 121),Z4946,(R (R Z6888 u70 70) u74 74),(R u121 Z2115 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z2767 u118 118) u125 125),(R Z5148 u84 84),(R (R Z7512 u82 82) u88 88)⟩,⟨(R Z1312 u58 58),Z3425,(R (R Z5432 u96 96) u102 102),(R Z1312 u58 58)⟩,⟨(R u1 Z1663 1),Z3776,(R (R Z5647 u96 96) u120 120),(R u1 Z1663 1)⟩,⟨Z2228,(R Z4989 u96 96),(R Z6925 u70 70),Z2228⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2430,(R Z5064 u84 84),(R Z7061 u74 74)⟩,⟨Z943,(R u57 Z3021 57),(R Z5245 u96 96),(R Z7688 u88 88)⟩,⟨Z1399,Z3570,(R (R Z5529 u100 100) u120 120),Z1399⟩,⟨Z1893,Z3881,(R Z5696 u100 100),Z1893⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5088 u84 84),(R (R Z7158 u74 74) u104 104)⟩,⟨Z1077,(R (R Z3258 u125 125) u128 128),(R Z5344 u96 96),Z1077⟩,⟨(R (R Z1470 u30 30) u61 61),Z3642,(R (R (R Z5605 u96 96) u102 102) u120 120),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2041,(R Z4917 u84 84),(R Z5814 u120 120),Z2041⟩⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z2651,(R (R Z5121 u84 84) u96 96),(R (R Z7302 u80 80) u104 104)⟩,⟨(R Z1203 u8 8),Z3341,Z5377,(R Z1203 u8 8)⟩,⟨Z1565,Z3712,(R Z5625 u96 96),Z1565⟩,⟨(R (R Z2161 u46 46) u58 58),Z4952,(R (R Z6892 u70 70) u74 74),(R (R Z2161 u46 46) u58 58)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z2874 u87 87) u103 103) u120 120),(R Z5165 u84 84),(R Z7524 u82 82)⟩,⟨Z1358,Z3454,(R Z5441 u96 96),Z1358⟩,⟨Z1724,Z3783,(R Z5652 u96 96),Z1724⟩,⟨(R u108 Z2271 108),(R Z5002 u102 102),(R (R Z6939 u70 70) u80 80),(R u108 Z2271 108)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z2451 u79 79) u103 103),(R (R Z5075 u84 84) u96 96),(R (R (R Z7074 u74 74) u80 80) u98 98)⟩,⟨Z971,(R u121 Z3045 121),(R Z5282 u120 120),(R (R Z7697 u88 88) u98 98)⟩,⟨Z1405,Z3578,(R Z5584 u120 120),Z1405⟩,⟨Z1925,(R (R Z4503 u100 100) u120 120),(R Z5703 u100 100),Z1925⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5101 u84 84),Z7232⟩,⟨(R (R Z1098 u30 30) u54 54),(R u64 (R u62 Z3266 62) 64),(R Z5348 u96 96),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1487,Z3649,(R Z5610 u96 96),Z1487⟩,⟨(R Z2052 u8 8),Z4921,(R Z5850 u120 120),(R Z2052 u8 8)⟩⟩,⟨⟨Z652,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R Z5125 u84 84) u96 96),(R Z7413 u80 80)⟩,⟨(R u57 Z1242 57),Z3376,Z5389,(R u57 Z1242 57)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z3722,(R Z5630 u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2207,(R Z4966 u96 96),(R (R (R Z6896 u70 70) u74 74) u104 104),Z2207⟩⟩,⟨⟨(R u12 Z777 12),(R u57 Z2940 57),(R Z5188 u84 84),Z7572⟩,⟨Z1372,Z3503,(R Z5453 u100 100),Z1372⟩,⟨Z1770,Z3823,(R (R Z5662 u100 100) u102 102),Z1770⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z5009 u102 102) u120 120),(R Z6972 u70 70),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z2463,(R Z5079 u84 84),(R Z7097 u74 74)⟩,⟨Z1023,(R u121 Z3057 121),(R Z5311 u120 120),(R Z7742 u98 98)⟩,⟨(R u12 Z1411 12),Z3596,(R (R Z5590 u96 96) u100 100),(R u12 Z1411 12)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z4907 u84 84),(R (R Z5750 u102 102) u120 120),(R (R Z1945 u46 46) u54 54)⟩⟩,⟨⟨(R u12 Z558 12),(R Z2635 u52 52),(R (R Z5112 u84 84) u120 120),Z7250⟩,⟨(R u7 Z1137 7),(R u64 (R u62 Z3276 62) 64),(R (R Z5352 u100 100) u102 102),(R u7 Z1137 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z3665,(R Z5617 u96 96),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2083,Z4937,(R (R Z6884 u70 70) u74 74),Z2083⟩⟩,⟨⟨Z663,Z2719,(R (R Z5132 u84 84) u100 100),(R (R Z7448 u80 80) u104 104)⟩,⟨Z1288,Z3385,(R Z5412 u120 120),Z1288⟩,⟨(R (R Z1605 u79 79) u87 87),Z3756,(R Z5636 u96 96),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u108 Z2219 108),(R Z4981 u96 96),(R Z6911 u70 70),(R u108 Z2219 108)⟩⟩,⟨⟨Z875,(R u57 Z2947 57),Z5198,Z7590⟩,⟨Z1389,Z3512,(R Z5506 u120 120),Z1389⟩,⟨Z1791,Z3854,(R Z5671 u100 100),Z1791⟩,⟨(R (R Z2318 u46 46) u61 61),Z5020,(R Z6994 u70 70),(R (R Z2318 u46 46) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z2401,(R Z5057 u84 84),(R Z7044 u74 74)⟩,⟨Z926,(R u121 Z2963 121),(R Z5238 u96 96),(R Z7633 u88 88)⟩,⟨Z1395,Z3564,(R (R Z5518 u96 96) u120 120),Z1395⟩,⟨(R (R Z1839 u44 44) u52 52),Z3866,(R Z5688 u100 100),(R (R Z1839 u44 44) u52 52)⟩⟩,⟨⟨(R u12 Z456 12),(R u121 Z2538 121),(R (R Z5085 u84 84) u120 120),(R (R Z7132 u74 74) u104 104)⟩,⟨(R (R Z1073 u69 69) u87 87),(R u116 (R u108 Z3117 108) 116),(R (R Z5341 u96 96) u102 102),(R Z7754 u104 104)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z3620,(R (R (R Z5595 u96 96) u100 100) u120 120),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u7 Z1990 7),(R Z4912 u84 84),(R Z5793 u120 120),(R u7 Z1990 7)⟩⟩,⟨⟨Z609,(R u116 Z2645 116),(R (R Z5118 u84 84) u96 96),(R Z7297 u80 80)⟩,⟨Z1195,Z3326,(R Z5363 u102 102),Z1195⟩,⟨Z1557,Z3707,(R (R Z5622 u96 96) u120 120),Z1557⟩,⟨(R u121 Z2121 121),Z4947,(R (R Z6889 u70 70) u74 74),(R u121 Z2121 121)⟩⟩,⟨⟨(R u7 Z713 7),Z2825,(R Z5151 u84 84),(R (R (R Z7514 u82 82) u88 88) u98 98)⟩,⟨(R (R Z1314 u30 30) u58 58),Z3427,(R Z5434 u96 96),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u1 Z1666 1),Z3778,(R Z5648 u96 96),(R u1 Z1666 1)⟩,⟨Z2233,(R Z4990 u96 96),(R (R Z6927 u70 70) u104 104),Z2233⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2433,(R (R Z5070 u84 84) u120 120),(R (R Z7063 u74 74) u104 104)⟩,⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R u57 Z3022 57),(R Z5246 u96 96),(R (R Z7689 u88 88) u98 98)⟩,⟨(R u12 Z1400 12),Z3572,(R Z5531 u100 100),(R u12 Z1400 12)⟩,⟨(R (R (R (R Z1919 u69 69) u97 97) u102 102) u103 103),(R (R Z4143 u84 84) u100 100),(R (R Z5699 u100 100) u120 120),(R (R (R (R Z1919 u69 69) u97 97) u102 102) u103 103)⟩⟩,⟨⟨Z519,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5089 u84 84) u96 96),(R Z7192 u80 80)⟩,⟨Z1079,(R (R Z3259 u125 125) u128 128),(R Z5345 u96 96),Z1079⟩,⟨(R (R Z1472 u30 30) u61 61),Z3644,(R (R Z5607 u96 96) u102 102),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2042,(R (R Z4918 u84 84) u120 120),(R Z5820 u120 120),Z2042⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z2656,(R (R Z5122 u84 84) u96 96),(R (R Z7309 u82 82) u88 88)⟩,⟨(R Z1205 u8 8),Z3372,(R Z5379 u120 120),(R Z1205 u8 8)⟩,⟨Z1566,Z3713,(R Z5626 u96 96),Z1566⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z4953 u96 96),(R (R (R Z6893 u70 70) u74 74) u98 98),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u12 Z764 12),(R u64 Z2886 64),(R (R Z5169 u84 84) u120 120),(R (R Z7526 u82 82) u104 104)⟩,⟨Z1363,Z3472,(R Z5442 u96 96),Z1363⟩,⟨Z1726,Z3789,(R (R Z5653 u100 100) u102 102),Z1726⟩,⟨(R u108 Z2274 108),(R Z5005 u102 102),(R (R (R Z6941 u70 70) u80 80) u104 104),(R u108 Z2274 108)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z2452 u79 79) u103 103),(R (R Z5076 u84 84) u100 100),(R (R Z7075 u74 74) u80 80)⟩,⟨Z981,(R u121 Z3048 121),(R Z5289 u120 120),(R Z7733 u98 98)⟩,⟨(R u12 Z1406 12),Z3589,(R (R (R Z5587 u96 96) u100 100) u102 102),(R u12 Z1406 12)⟩,⟨Z1928,(R Z4904 u84 84),(R (R Z5705 u100 100) u120 120),Z1928⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R (R Z2611 u82 82) u98 98) u118 118) u122 122),(R (R Z5102 u84 84) u96 96),(R Z7238 u88 88)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R u64 (R u62 Z3267 62) 64),(R (R Z5349 u96 96) u120 120),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z3651,(R (R Z5614 u96 96) u120 120),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R Z2053 u8 8),(R Z4926 u102 102),(R Z5851 u120 120),(R Z2053 u8 8)⟩⟩,⟨⟨Z653,(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R Z5126 u84 84) u96 96),(R Z7444 u80 80)⟩,⟨(R u57 Z1248 57),Z3380,(R Z5394 u120 120),(R u57 Z1248 57)⟩,⟨(R (R Z1602 u79 79) u96 96),Z3733,(R Z5631 u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2212 u44 44),(R Z4968 u102 102),(R (R Z6898 u70 70) u74 74),(R Z2212 u44 44)⟩⟩,⟨⟨(R Z782 u8 8),(R u57 Z2941 57),(R (R Z5190 u84 84) u120 120),(R Z7578 u88 88)⟩,⟨Z1373,Z3505,(R Z5463 u102 102),Z1373⟩,⟨Z1773,Z3824,(R Z5667 u100 100),Z1773⟩,⟨Z2295,Z5015,(R (R Z6982 u70 70) u88 88),Z2295⟩⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z5080 u84 84),(R (R Z7118 u74 74) u88 88)⟩,⟨Z1032,(R u121 Z3059 121),(R Z5314 u96 96),(R (R Z7743 u98 98) u104 104)⟩,⟨(R u12 Z1413 12),Z3610,(R (R Z5591 u96 96) u100 100),(R u12 Z1413 12)⟩,⟨(R u7 Z1981 7),(R (R Z4908 u84 84) u96 96),Z5760,(R u7 Z1981 7)⟩⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u44 44),(R Z2638 u52 52),(R Z5113 u84 84),(R Z7252 u104 104)⟩,⟨(R u7 Z1139 7),(R u64 (R u62 Z3277 62) 64),(R Z5353 u100 100),(R u7 Z1139 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z3677,(R Z5618 u96 96),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u57 Z2086 57),(R Z4939 u96 96),(R (R Z6885 u70 70) u74 74),(R u57 Z2086 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z2740 u54 54) u61 61),(R (R (R Z5135 u84 84) u100 100) u120 120),(R (R Z7453 u80 80) u98 98)⟩,⟨Z1290,Z3386,(R Z5419 u100 100),Z1290⟩,⟨Z1614,Z3757,(R Z5637 u96 96),Z1614⟩,⟨(R u108 Z2220 108),(R Z4982 u96 96),(R (R Z6912 u70 70) u104 104),(R u108 Z2220 108)⟩⟩,⟨⟨Z877,(R u121 Z2956 121),(R Z5205 u120 120),Z7591⟩,⟨Z1391,Z3531,(R (R Z5509 u96 96) u100 100),Z1391⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3858,(R (R Z5677 u100 100) u120 120),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5033 u120 120),(R Z6995 u70 70),(R (R Z2320 u46 46) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2423,(R (R Z5060 u84 84) u96 96),(R Z7058 u74 74)⟩,⟨Z938,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5243 u96 96),(R Z7652 u98 98)⟩,⟨Z1396,Z3568,(R Z5519 u96 96),Z1396⟩,⟨Z1871,Z3868,(R (R Z5690 u100 100) u120 120),Z1871⟩⟩,⟨⟨Z459,(R u121 Z2544 121),(R Z5086 u84 84),(R (R Z7146 u74 74) u98 98)⟩,⟨(R (R (R Z1075 u69 69) u81 81) u87 87),Z3211,(R Z5342 u96 96),(R Z7760 u104 104)⟩,⟨Z1447,Z3632,(R (R Z5596 u96 96) u100 100),Z1447⟩,⟨(R u7 Z1992 7),(R Z4913 u84 84),Z5806,(R u7 Z1992 7)⟩⟩,⟨⟨Z621,(R u116 Z2646 116),(R (R Z5119 u84 84) u96 96),(R (R Z7299 u80 80) u98 98)⟩,⟨Z1197,Z3328,(R (R Z5370 u102 102) u120 120),Z1197⟩,⟨Z1560,Z3708,(R Z5623 u96 96),Z1560⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z4949 u120 120),(R (R (R Z6890 u70 70) u74 74) u88 88),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u7 Z714 7),Z2848,(R (R Z5154 u84 84) u120 120),(R Z7522 u82 82)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),Z3437,(R Z5437 u96 96),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,⟨(R u1 Z1672 1),Z3780,(R (R Z5650 u96 96) u120 120),(R u1 Z1672 1)⟩,⟨Z2241,(R Z4995 u100 100),(R (R Z6936 u70 70) u80 80),Z2241⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z2439,(R Z5071 u84 84),(R (R Z7072 u74 74) u80 80)⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R u57 Z3033 57),(R (R Z5255 u100 100) u120 120),(R Z7690 u88 88)⟩,⟨(R u12 Z1402 12),Z3574,(R Z5541 u102 102),(R u12 Z1402 12)⟩,⟨(R (R (R (R Z1920 u69 69) u97 97) u102 102) u103 103),(R Z4477 u100 100),(R Z5701 u100 100),(R (R (R (R Z1920 u69 69) u97 97) u102 102) u103 103)⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R Z2584 u52 52) u58 58),(R (R Z5099 u84 84) u120 120),(R Z7193 u80 80)⟩,⟨Z1082,(R (R Z3260 u125 125) u128 128),(R Z5346 u96 96),Z1082⟩,⟨(R u94 Z1475 94),Z3645,(R Z5608 u96 96),(R u94 Z1475 94)⟩,⟨Z2044,(R Z4919 u84 84),(R Z5835 u120 120),Z2044⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z2665,(R (R Z5123 u84 84) u96 96),Z7322⟩,⟨(R Z1207 u8 8),Z3373,Z5381,(R Z1207 u8 8)⟩,⟨Z1574,Z3715,(R Z5627 u96 96),Z1574⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),Z4956,(R (R Z6894 u70 70) u74 74),(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122)⟩⟩,⟨⟨(R u12 Z770 12),Z2888,(R Z5170 u84 84),(R (R Z7531 u82 82) u98 98)⟩,⟨Z1364,Z3500,(R Z5449 u100 100),Z1364⟩,⟨Z1729,Z3805,(R (R (R Z5660 u100 100) u102 102) u120 120),Z1729⟩,⟨(R u108 Z2280 108),(R Z5006 u102 102),(R (R Z6949 u70 70) u82 82),(R u108 Z2280 108)⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R (R Z2453 u79 79) u103 103),(R (R Z5077 u84 84) u102 102),(R (R (R Z7077 u74 74) u80 80) u104 104)⟩,⟨(R Z992 u52 52),(R u121 Z3055 121),(R Z5300 u120 120),Z7734⟩,⟨(R u12 Z1408 12),Z3591,(R (R Z5588 u96 96) u100 100),(R u12 Z1408 12)⟩,⟨Z1931,(R Z4905 u84 84),(R (R Z5706 u100 100) u120 120),Z1931⟩⟩,⟨⟨(R u12 Z549 12),Z2613,(R Z5105 u84 84),Z7248⟩,⟨(R u7 Z1132 7),(R u64 (R u62 Z3268 62) 64),(R Z5350 u96 96),(R u7 Z1132 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z3653,(R Z5615 u96 96),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R Z2054 u8 8),Z4927,(R Z5869 u120 120),(R Z2054 u8 8)⟩⟩,⟨⟨Z654,(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R (R Z5127 u84 84) u100 100) u102 102),(R (R Z7445 u80 80) u98 98)⟩,⟨(R u121 Z1265 121),Z3382,(R Z5400 u120 120),(R u121 Z1265 121)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z3739,(R Z5632 u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R Z2213 u44 44),Z4978,(R (R Z6900 u70 70) u74 74),(R Z2213 u44 44)⟩⟩,⟨⟨(R u1 Z814 1),(R u57 Z2945 57),(R (R Z5191 u84 84) u120 120),Z7588⟩,⟨Z1378,Z3506,(R Z5485 u120 120),Z1378⟩,⟨Z1787,Z3825,(R (R Z5669 u100 100) u120 120),Z1787⟩,⟨Z2310,Z5016,(R Z6992 u70 70),Z2310⟩⟩⟩,⟨⟨⟨(R u1 Z392 1),(R u57 Z2509 57),(R Z5081 u84 84),(R Z7128 u74 74)⟩,⟨Z1058,(R u121 Z3060 121),Z5317,(R Z7747 u98 98)⟩,⟨(R u12 Z1414 12),Z3613,(R (R Z5592 u96 96) u100 100),(R u12 Z1414 12)⟩,⟨(R u7 Z1984 7),(R (R Z4909 u84 84) u100 100),(R Z5765 u120 120),(R u7 Z1984 7)⟩⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u44 44),(R u116 Z2640 116),(R (R (R Z5115 u84 84) u96 96) u100 100),(R Z7266 u98 98)⟩,⟨(R u7 Z1141 7),(R u64 (R u62 Z3278 62) 64),(R Z5358 u100 100),(R u7 Z1141 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z3689,(R Z5619 u96 96),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u57 Z2089 57),Z4943,(R (R (R Z6886 u70 70) u74 74) u80 80),(R u57 Z2089 57)⟩⟩,⟨⟨(R (R (R (R Z700 u70 70) u74 74) u80 80) u110 110),Z2761,(R (R Z5138 u84 84) u102 102),(R Z7491 u82 82)⟩,⟨(R (R Z1310 u30 30) u58 58),Z3388,(R Z5420 u102 102),(R (R Z1310 u30 30) u58 58)⟩,⟨Z1623,Z3763,(R (R Z5640 u96 96) u120 120),Z1623⟩,⟨(R u108 Z2222 108),(R Z4985 u96 96),(R Z6922 u70 70),(R u108 Z2222 108)⟩⟩,⟨⟨Z879,(R u121 Z2957 121),(R Z5232 u120 120),(R Z7592 u104 104)⟩,⟨Z1392,Z3534,(R (R Z5510 u96 96) u102 102),Z1392⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3859,(R Z5682 u100 100),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,⟨Z2336,Z5036,(R (R Z6996 u70 70) u104 104),Z2336⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2428,(R Z5063 u84 84),(R (R Z7060 u74 74) u98 98)⟩,⟨Z940,(R u57 Z3020 57),(R (R Z5244 u96 96) u120 120),Z7654⟩,⟨(R u12 Z1397 12),Z3569,(R Z5527 u100 100),(R u12 Z1397 12)⟩,⟨Z1879,Z3875,(R (R Z5695 u100 100) u120 120),Z1879⟩⟩,⟨⟨Z493,Z2560,(R Z5087 u84 84),(R (R (R Z7147 u74 74) u98 98) u104 104)⟩,⟨Z1076,Z3257,(R Z5343 u96 96),(R Z7762 u104 104)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3635,(R (R Z5597 u96 96) u100 100),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u7 Z1995 7),(R Z4916 u84 84),(R Z5808 u120 120),(R u7 Z1995 7)⟩⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R u116 Z2649 116),(R (R Z5120 u84 84) u96 96),(R Z7300 u80 80)⟩,⟨Z1200,Z3337,Z5376,Z1200⟩,⟨Z1564,Z3710,(R Z5624 u96 96),Z1564⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z4951,(R (R Z6891 u70 70) u74 74),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u7 Z722 7),Z2862,(R (R Z5162 u84 84) u120 120),(R (R Z7523 u82 82) u98 98)⟩,⟨Z1341,Z3446,(R (R Z5440 u96 96) u120 120),Z1341⟩,⟨Z1723,Z3782,(R (R Z5651 u96 96) u120 120),Z1723⟩,⟨(R u108 Z2269 108),(R (R Z4999 u100 100) u120 120),(R (R (R Z6938 u70 70) u80 80) u98 98),(R u108 Z2269 108)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z2449 u79 79) u103 103),(R Z5073 u84 84),(R (R Z7073 u74 74) u80 80)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R u57 Z3034 57),(R Z5274 u120 120),(R (R Z7692 u88 88) u104 104)⟩,⟨(R u12 Z1404 12),Z3575,(R Z5563 u120 120),(R u12 Z1404 12)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u103 103),(R (R Z4501 u100 100) u120 120),(R (R Z5702 u100 100) u120 120),(R (R (R Z1923 u69 69) u97 97) u103 103)⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R Z2585 u54 54) u58 58),(R Z5100 u84 84),Z7217⟩,⟨Z1088,(R u64 (R u62 Z3265 62) 64),(R Z5347 u96 96),Z1088⟩,⟨Z1485,Z3647,(R Z5609 u96 96),Z1485⟩,⟨Z2047,(R Z4920 u84 84),(R Z5836 u120 120),Z2047⟩⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u116 Z2694 116),(R (R (R Z5124 u84 84) u96 96) u120 120),(R Z7332 u88 88)⟩,⟨(R u57 Z1239 57),Z3375,Z5382,(R u57 Z1239 57)⟩,⟨Z1592,Z3716,(R (R Z5629 u96 96) u120 120),Z1592⟩,⟨Z2189,Z4965,(R (R Z6895 u70 70) u74 74),Z2189⟩⟩,⟨⟨(R u12 Z771 12),(R u57 Z2939 57),(R (R Z5175 u84 84) u120 120),Z7568⟩,⟨Z1365,Z3501,(R (R Z5451 u100 100) u120 120),Z1365⟩,⟨(R Z1735 u2 2),Z3809,(R (R Z5661 u100 100) u102 102),(R Z1735 u2 2)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z5008 u102 102),(R Z6961 u70 70),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),Z2454,(R Z5078 u84 84),(R (R Z7085 u74 74) u82 82)⟩,⟨(R (R Z996 u4 4) u52 52),(R u121 Z3056 121),(R Z5310 u120 120),(R Z7736 u104 104)⟩,⟨(R u12 Z1410 12),Z3595,(R (R Z5589 u96 96) u100 100),(R u12 Z1410 12)⟩,⟨Z1937,(R Z4906 u84 84),(R (R Z5714 u102 102) u120 120),Z1937⟩⟩,⟨⟨(R u12 Z552 12),Z2632,(R Z5106 u84 84),(R Z7249 u98 98)⟩,⟨(R u7 Z1135 7),(R u64 (R u62 Z3275 62) 64),(R Z5351 u96 96),(R u7 Z1135 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z3663,(R Z5616 u96 96),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R Z2055 u8 8),(R Z4934 u120 120),(R Z5872 u120 120),(R Z2055 u8 8)⟩⟩,⟨⟨Z657,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R Z5128 u84 84) u100 100),(R Z7446 u80 80)⟩,⟨(R u121 Z1274 121),Z3384,(R Z5405 u120 120),(R u121 Z1274 121)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z3754,(R (R Z5635 u96 96) u120 120),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u108 Z2216 108),(R (R Z4980 u96 96) u102 102),(R (R Z6909 u70 70) u98 98),(R u108 Z2216 108)⟩⟩,⟨⟨(R u1 Z823 1),(R u57 Z2946 57),(R Z5195 u96 96),(R Z7589 u98 98)⟩,⟨Z1388,Z3509,(R Z5496 u120 120),Z1388⟩,⟨Z1788,Z3830,(R Z5670 u100 100),Z1788⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5018 u120 120),(R (R Z6993 u70 70) u98 98),(R (R Z2316 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨(R u12 Z452 12),(R u57 Z2512 57),(R Z5082 u84 84),(R (R Z7129 u74 74) u98 98)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),Z3071,(R Z5327 u96 96),(R Z7749 u104 104)⟩,⟨Z1424,Z3615,(R (R Z5593 u96 96) u100 100),Z1424⟩,⟨(R u7 Z1986 7),(R (R Z4910 u84 84) u102 102),(R Z5771 u120 120),(R u7 Z1986 7)⟩⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u44 44),(R u116 Z2643 116),(R (R (R Z5116 u84 84) u96 96) u102 102),(R (R Z7267 u98 98) u104 104)⟩,⟨(R u7 Z1148 7),(R u64 (R u62 Z3279 62) 64),(R (R Z5360 u100 100) u120 120),(R u7 Z1148 7)⟩,⟨Z1553,Z3690,(R Z5620 u96 96),Z1553⟩,⟨(R u57 Z2095 57),Z4944,(R (R (R Z6887 u70 70) u74 74) u82 82),(R u57 Z2095 57)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z2766 u118 118) u125 125),(R (R Z5142 u84 84) u102 102),(R Z7502 u82 82)⟩,⟨(R (R Z1311 u30 30) u58 58),Z3390,(R (R Z5431 u96 96) u100 100),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z1627 u30 30),Z3775,(R (R Z5644 u96 96) u120 120),(R Z1627 u30 30)⟩,⟨(R u108 Z2224 108),(R (R Z4988 u96 96) u120 120),(R (R Z6924 u70 70) u98 98),(R u108 Z2224 108)⟩⟩,⟨⟨Z882,(R u121 Z2961 121),(R (R Z5235 u96 96) u100 100),Z7594⟩,⟨Z1393,Z3547,(R Z5511 u96 96),Z1393⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z3861,(R (R Z5684 u100 100) u120 120),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5039 u120 120),(R (R Z7001 u70 70) u98 98),(R (R Z2342 u110 110) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11063 ok11063)
