import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s19691 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9371972893730832941080) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 9150593979034708475980) (lf 99517413499013) (lf 99517413499013)) (lf 14966972615) (lf 140754603065534)) (node (node (lf 918820095555379332) (lf 8855256902879259574312) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 103915728511117) (lf 7969687068957837836296) (lf 103915728511117) (lf 103915728511117)) (lf 119311441764505) (lf 3260743)) (node (node (lf 99516339626117) (lf 6863008549512073887796) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421721) (lf 8781505945485701529622) (lf 3691421721) (lf 3691421721)) (lf 193520556769312) (lf 1008900883591462956)) (node (node (lf 1279039888305635348) (lf 9150666023434607001652) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15369674949) (lf 972881980096708670) (lf 15369674949) (lf 15369674949)) (lf 69826572574823) (lf 8855193843688383250456))) (node (node (node (lf 1409392645) (lf 7527082315773431414812) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 8855446078252865290324) (lf 100617059377319) (lf 100617059377319)) (lf 16175079569) (lf 3178761)) (node (node (lf 1140957193) (lf 8265105207707556298792) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 6493947545257412608012) (lf 11879702695) (lf 11879702695)) (lf 9150593986187843240088) (lf 3244383)) (node (node (lf 84023517546408279781031942) (lf 8633913994989921583156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 172627486793754) (lf 7969849208440028119066) (lf 172627486793754) (lf 172627486793754)) (lf 7047258211) (lf 1026920779659116598)) (node (node (lf 2080595991) (lf 7896161326730020814902) (lf 2080595991) (lf 2080595991)) (lf 127007486173379) (lf 140203773452495) (lf 8486313005409049673752))) (node (node (node (lf 319495) (lf 8412724189696705167388) (lf 319495) (lf 319495)) (node (lf 3288670245) (lf 9150612001129799385178) (lf 3288670245) (lf 3288670245)) (lf 120960574849172) (lf 3227927)) (node (node (lf 1204243) (lf 7527082324569524437036) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 7010483405318030360596) (lf 132503030833321) (lf 132503030833321)) (lf 15101305037) (lf 3375481)) (node (node (lf 18143619751945) (lf 8634031088580233429044) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216705591) (lf 8191327234213792120864) (lf 69823216705591) (lf 69823216705591)) (lf 15973802150) (lf 1117010364392734806)) (node (node (lf 88521223381137) (lf 9150593966940080570422) (lf 88521223381137) (lf 88521223381137)) (lf 120410282221763) (lf 8121147495) (lf 9371765728147973521432))) (node (node (node (lf 11342651529) (lf 8264952085320225423400) (lf 11342651529) (lf 11342651529)) (node (lf 90068884532267569981440010) (lf 9372026979807314968678) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 999917878962077846) (lf 3375413)) (node (node (lf 46731190542357) (lf 8855355984270085161004) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557072917) (lf 6493947550754970746902) (lf 3557072917) (lf 3557072917)) (lf 123710025195727) (lf 819738704125280280)) (node (node (lf 1269787) (lf 9371927873127721943092) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 8781650069469870669862) (lf 13356277955) (lf 13356277955)) (lf 15973834922) (lf 6715317487938654404632)) (node (node (lf 11476983971) (lf 9150503897146556252218) (lf 11476983971) (lf 11476983971)) (lf 112713566560397) (lf 2040024) (lf 9371900836136794882072)))) (node (node (node (node (lf 1106053) (lf 9150638986443679940632) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 8855491109851092566092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16174932173) (lf 17249067249)) (node (node (lf 253969) (lf 9150422822457658785832) (lf 253969) (lf 253969)) (node (lf 846773498580123788) (lf 747672311913824264) (lf 846773498580123788) (lf 846773498580123788)) (lf 16711885015) (lf 3391829)) (node (node (lf 6641530511650192507012) (lf 8043600170231632674868) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 991287) (lf 6125039693076896153626) (lf 991287) (lf 991287)) (lf 123709890961569) (lf 918833289090400308)) (node (node (lf 88521223348365) (lf 8412553067204515938358) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289221) (lf 999907975907491910) (lf 117111747289221) (lf 117111747289221)) (lf 140203907735787) (lf 8264916047727113371672))) (node (node (node (lf 9463472261) (lf 8412526031313100505116) (lf 9463472261) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 9150666041026793046100) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6107619411) (lf 3293449)) (node (node (lf 3288473609) (lf 8855419032465845207080) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 7969714092754625363980) (lf 12819226795) (lf 12819226795)) (lf 1558297154224275482) (lf 3375457)) (node (node (lf 819738705199775878) (lf 7822338320538517733428) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 855787295844155546) (lf 7969903251635556663322) (lf 855787295844155546) (lf 855787295844155546)) (lf 6778560549) (lf 1116994971229945914)) (node (node (lf 6375596055) (lf 9150539923744552026166) (lf 6375596055) (lf 6375596055)) (lf 14564253893) (lf 9372026984762365821102) (lf 9371756720948718764056))) (node (node (node (lf 1368199) (lf 6641602578033813061672) (lf 1368199) (lf 1368199)) (node (lf 7046766601) (lf 9150666047623862812768) (lf 7046766601) (lf 7046766601)) (lf 52232775720983) (lf 3375389)) (node (node (lf 10134659219) (lf 9150395803058917769260) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026295952) (lf 7969759133148945661972) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14832738461) (lf 3506553)) (node (node (lf 2214797321) (lf 8265105214304626065460) (lf 2214797321) (lf 2214797321)) (node (lf 139650796044470) (lf 855774096133701668) (lf 139650796044470) (lf 139650796044470)) (lf 66527500755045) (lf 1026943869403299936)) (node (node (lf 88521156264080) (lf 9150611981338590085174) (lf 88521156264080) (lf 88521156264080)) (lf 129207314800843) (lf 8523800663) (lf 9150422813661565763608))) (node (node (node (lf 614411) (lf 8855247895680004816936) (lf 614411) (lf 614411)) (node (lf 129204361715875) (lf 9372063010803357253738) (lf 129204361715875) (lf 129204361715875)) (lf 66526426882133) (lf 3359035)) (node (node (lf 46732801122309) (lf 9150539918246993887276) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148056213) (lf 7010483406417541988374) (lf 12148056213) (lf 12148056213)) (lf 140202833862863) (lf 1116976279532273688)) (node (node (lf 102814874558611) (lf 9150593965840568942644) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 7969903260431649685546) (lf 1613893) (lf 1613893)) (lf 876645) (lf 8412417942723020161048)) (node (node (lf 88253503491431971867082756) (lf 9150593969139103825978) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 990904631520952460) (lf 1810621) (lf 9150548914451132366872)))) (node (node (node (node (lf 1204359) (lf 6641584557038233780252) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 9372062994310682837068) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1843405) (lf 17248952545)) (node (node (lf 1187975) (lf 8633995053186144632872) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 855758702970912776) (lf 3288719403) (lf 3288719403)) (lf 123709622493337) (lf 3359063)) (node (node (lf 7822230220957683957892) (lf 8633895980591412068404) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 991285) (lf 7969714100451206758426) (lf 991285) (lf 991285)) (lf 17248821409) (lf 1026919680147488820)) (node (node (lf 8117288054694580748428) (lf 7822338321638029361206) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1630279) (lf 132507192058031) (lf 6715425574329711493144))) (node (node (node (lf 10000375941) (lf 9371756723147742019612) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 8412724221582542372950) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1531272257522515988) (lf 3162383)) (node (node (lf 11879456909) (lf 9150593959243499175976) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 8191327223218675843084) (lf 16040583343) (lf 16040583343)) (lf 122060556427418) (lf 3514795)) (node (node (lf 963870385950048390) (lf 8633995059783214399540) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058221) (lf 7969741125347505913888) (lf 12685058221) (lf 12685058221)) (lf 15369535652) (lf 1008922873824018516)) (node (node (lf 2214846493) (lf 9150548930943806783542) (lf 2214846493) (lf 2214846493)) (lf 1777861) (lf 17248952559) (lf 7896026202248525037592))) (node (node (node (lf 9740061023700435124228) (lf 8855211866882985787432) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96768366002340) (lf 9371981942711529554020) (lf 96768366002340) (lf 96768366002340)) (lf 103367511432038939215151126) (lf 3211553)) (node (node (lf 1237139) (lf 8633895976193365557292) (lf 1237139) (lf 1237139)) (node (lf 1482899) (lf 8781505944386189901844) (lf 1482899) (lf 1482899)) (lf 53332690034767) (lf 3359103)) (node (node (lf 84122774184073) (lf 8855401024664405458996) (lf 84122774184073) (lf 84122774184073)) (node (lf 516129) (lf 792724800862027814) (lf 516129) (lf 516129)) (lf 62129454227497) (lf 1117018059967332359)) (node (node (lf 123156108083344) (lf 9371981917422762115126) (lf 123156108083344) (lf 123156108083344)) (lf 1053962173398221003) (lf 7986667575) (lf 9150503878454858579992))) (node (node (node (lf 81000834017453136398098442) (lf 7527091329569755938856) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 7010429355525432049672) (lf 1417261) (lf 1417261)) (lf 66526426882073) (lf 3522875)) (node (node (lf 99516339626131) (lf 9150593961442522431532) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309031) (lf 7305658333195195957270) (lf 4228309031) (lf 4228309031)) (lf 1144037465621479638) (lf 954848891969896476)) (node (node (lf 119859250954395) (lf 9150611980239078457396) (lf 119859250954395) (lf 119859250954395)) (node (lf 14295802051) (lf 8191327243009885143088) (lf 14295802051) (lf 14295802051)) (lf 925773) (lf 6641584554839210524696)) (node (node (lf 99517413499043) (lf 9150666026733141884986) (lf 99517413499043) (lf 99517413499043)) (lf 7449731143) (lf 1720444884563640414) (lf 8412724187497681911832)))) (node (node (node (node (lf 873787397950718084) (lf 9150341751067296202780) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 9150548947436481200212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16174915729) (lf 3260675)) (node (node (lf 1695879) (lf 8265096200508301541416) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 972852293282758664) (lf 4228243499) (lf 4228243499)) (lf 16711950553) (lf 3391835)) (node (node (lf 84022336846697872777953286) (lf 7822257255745224917044) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 991273) (lf 7969759136447480545306) (lf 991273) (lf 991273)) (lf 7181492323) (lf 1144013270459334708)) (node (node (lf 8117414157133615890572) (lf 8486421108292781178934) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 14430036163) (lf 131407411994831) (lf 7896017195049270280216))) (node (node (node (lf 13221666949) (lf 7822257242551085383708) (lf 13221666949) (lf 13221666949)) (node (lf 3288670247) (lf 9371972927815693402198) (lf 3288670247) (lf 3288670247)) (lf 119311307415701) (lf 3293455)) (node (node (lf 1187977) (lf 9150666016837537234984) (lf 1187977) (lf 1187977)) (node (lf 97318524526761) (lf 7969669061156398088212) (lf 97318524526761) (lf 97318524526761)) (lf 14832853205) (lf 3424627)) (node (node (lf 18143619768329) (lf 7896161325630509187124) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228341815) (lf 855771897110446112) (lf 4228341815) (lf 4228341815)) (lf 57731273252903) (lf 981902375571374166)) (node (node (lf 6509830173) (lf 9150566945342316298294) (lf 6509830173) (lf 6509830173)) (lf 118760544960648) (lf 140753663541424) (lf 8486322012608304431128))) (node (node (node (lf 11342520453) (lf 7527082322370501181480) (lf 11342520453) (lf 11342520453)) (node (lf 96768365985928) (lf 9372026978707803340900) (lf 96768365985928) (lf 96768365985928)) (lf 122060287959238) (lf 3260711)) (node (node (lf 29139004465171) (lf 8412553061706957799468) (lf 29139004465171) (lf 29139004465171)) (node (lf 1532067) (lf 7969903248337021779988) (lf 1532067) (lf 1532067)) (lf 69825364451407) (lf 3506559)) (node (node (lf 972865490711134356) (lf 8412697181293080428596) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1597507) (lf 7969885243834116915238) (lf 1597507) (lf 1597507)) (lf 7181262891) (lf 1117024658043895920)) (node (node (lf 2886000675) (lf 9372026953419035902006) (lf 2886000675) (lf 2886000675)) (lf 42336231399437) (lf 1693419988264484952) (lf 8412670144302153367576))) (node (node (node (lf 112710479093893) (lf 8264961092519480180776) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 7969669054559328321544) (lf 97318390292621) (lf 97318390292621)) (lf 66526963769369) (lf 3547567)) (node (node (lf 117108525703317) (lf 8855491092258906521644) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544503480342) (lf 7305766419586253045782) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 193520556818520) (lf 819747500218302504)) (node (node (lf 18143888236565) (lf 9150620987438333214772) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 7969885257028256448574) (lf 125908377182403) (lf 125908377182403)) (lf 630829) (lf 7895963151853741735960)) (node (node (lf 125905692598437) (lf 9150548943038434689100) (lf 125905692598437) (lf 125905692598437)) (lf 1958095) (lf 141304358887647) (lf 8486529178191163850776))))) (node (node (node (node (node (lf 286725) (lf 8855473066865280729112) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 8634103159368411021388) (lf 125906229502117) (lf 125906229502117)) (lf 16040714439) (lf 140754602934462)) (node (node (lf 918828891648401540) (lf 9150404808059149271080) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460010125) (lf 7010483398720960593928) (lf 103915460010125) (lf 103915460010125)) (lf 15101272279) (lf 3293511)) (node (node (lf 117108525670533) (lf 7527091336166825705524) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120623157) (lf 7969903249436533407766) (lf 8120623157) (lf 8120623157)) (lf 15101321437) (lf 1116987274648551468)) (node (node (lf 1279038238836817932) (lf 9372026952319524274228) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14295801989) (lf 8781623061066245931070) (lf 14295801989) (lf 14295801989)) (lf 69826572574799) (lf 9150341748868272947224))) (node (node (node (lf 2483200005) (lf 7822230220953321111580) (lf 2483200005) (lf 2483200005)) (node (lf 127005338443943) (lf 9150593983432754987092) (lf 127005338443943) (lf 127005338443943)) (lf 1080987069697327248) (lf 3211529)) (node (node (lf 2214731789) (lf 8855401018067335692328) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 7010456379322219577356) (lf 12819243183) (lf 12819243183)) (lf 1794139) (lf 3277151)) (node (node (lf 100615582834835) (lf 8855274923874838855732) (lf 100615582834835) (lf 100615582834835)) (node (lf 1414164371814563866) (lf 8191210137324945391642) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 6778806341) (lf 1035927978913873974)) (node (node (lf 4228112411) (lf 8265096208204882935862) (lf 4228112411) (lf 4228112411)) (lf 127008023044291) (lf 9372026984762366017742) (lf 8633886957998994522136))) (node (node (node (lf 581639) (lf 9150611967044938924060) (lf 581639) (lf 581639)) (node (lf 2751766537) (lf 9150666044325327929434) (lf 2751766537) (lf 2751766537)) (lf 990910679573102740) (lf 3277079)) (node (node (lf 1543675923) (lf 8412526040109193527340) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 7969714097152671875092) (lf 132503030833297) (lf 132503030833297)) (lf 15101304989) (lf 3408249)) (node (node (lf 2214797333) (lf 8855392017465150701620) (lf 2214797333) (lf 2214797333)) (node (lf 140200551866543) (lf 972865487422292000) (lf 140200551866543) (lf 140200551866543)) (lf 15503769766) (lf 1144031962157006934)) (node (node (lf 123705863938201) (lf 8486529194683838267446) (lf 123705863938201) (lf 123705863938201)) (lf 129206375243971) (lf 8121147479) (lf 7822257240352062128152))) (node (node (node (lf 106507) (lf 8412526037910170271784) (lf 106507) (lf 106507)) (node (lf 129204361732267) (lf 9372063008604333998182) (lf 129204361732267) (lf 129204361732267)) (lf 122060220711062) (lf 3424565)) (node (node (lf 46732801155093) (lf 9150503889449974857772) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347742228) (lf 7010456384819777716246) (lf 169328347742228) (lf 169328347742228)) (lf 140202833862875) (lf 954846692946640920)) (node (node (lf 32437673631771) (lf 8412724202890844700724) (lf 32437673631771) (lf 32437673631771)) (node (lf 13624713411) (lf 7969849217236121141290) (lf 13624713411) (lf 13624713411)) (lf 130857655943338) (lf 6862891440528599253016)) (node (node (lf 1368227) (lf 9150539925943575281722) (lf 1368227) (lf 1368227)) (lf 121509793849485) (lf 17181909208) (lf 8265105198911463276568)))) (node (node (node (node (lf 1204357) (lf 9150666008041444212760) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 9150639015030982262860) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1843407) (lf 17249067233)) (node (node (lf 385041) (lf 9371783751342576058408) (lf 385041) (lf 385041)) (node (lf 846771849111306380) (lf 7969786148149640167432) (lf 846771849111306380) (lf 846771849111306380)) (lf 14564384921) (lf 3424597)) (node (node (lf 7822122132367603810436) (lf 8264961099116549947444) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120623129) (lf 6493974574551758274586) (lf 8120623129) (lf 8120623129)) (lf 15101304993) (lf 954862086109429812)) (node (node (lf 121506840682645) (lf 8486340043499488362550) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907840311429) (lf 8781650087062056714310) (lf 125907840311429) (lf 125907840311429)) (lf 132507192090831) (lf 8412490000317058220056))) (node (node (node (lf 10000343173) (lf 8633886960198017777692) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 9372026969911710318676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1744981) (lf 3178765)) (node (node (lf 3288604689) (lf 9150566937645734903848) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 7969786150348663422988) (lf 16040452267) (lf 16040452267)) (lf 1558295504352788506) (lf 3408225)) (node (node (lf 963853893275631750) (lf 7896125296833490157620) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685107381) (lf 8191327230915257237530) (lf 12685107381) (lf 12685107381)) (lf 1876164) (lf 1144016568994218042)) (node (node (lf 6375858207) (lf 9371900852629469298742) (lf 6375858207) (lf 6375858207)) (lf 13356277897) (lf 9372026984762097385646) (lf 6863008534118911098904))) (node (node (node (lf 1630343) (lf 6715389554328785485864) (lf 1630343) (lf 1630343)) (node (lf 92919941079177) (lf 9372026976508780085344) (lf 92919941079177) (lf 92919941079177)) (lf 48934106488855) (lf 3391773)) (node (node (lf 10403094675) (lf 6863008545114027376684) (lf 10403094675) (lf 10403094675)) (node (lf 1499317) (lf 7969786154746709934100) (lf 1499317) (lf 1499317)) (lf 8265136760400524181660) (lf 3187075)) (node (node (lf 5972959257) (lf 8412679166894570913844) (lf 5972959257) (lf 5972959257)) (node (lf 139650796044462) (lf 8781505953182282924068) (lf 139650796044462) (lf 139650796044462)) (lf 66528037642343) (lf 1035951068658057312)) (node (node (lf 1008894837687255184) (lf 9371972910223507357750) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 129207314768067) (lf 8523800631) (lf 9371783742546483036184))) (node (node (node (lf 1155085) (lf 9150395800859894513704) (lf 1155085) (lf 1155085)) (node (lf 837765199746654370) (lf 9372063014101892137072) (lf 837765199746654370) (lf 837765199746654370)) (lf 48934106603545) (lf 3391803)) (node (node (lf 83417800140907063963435012) (lf 9150548925446248644652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 7969714098252183502870) (lf 103915996881045) (lf 103915996881045)) (lf 122610245099727) (lf 1143997877296545816)) (node (node (lf 120407060603027) (lf 8486529193584326639668) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042086981) (lf 8191327239711350259754) (lf 55531042086981) (lf 55531042086981)) (lf 876621) (lf 8855139800492854706200)) (node (node (lf 95119098552483) (lf 9150611983537613340730) (lf 95119098552483) (lf 95119098552483)) (lf 5302214727) (lf 17181671612) (lf 8634058094784834912280)))) (node (node (node (node (lf 1335443) (lf 6715371533333206204444) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 8265105231896812109908) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1974477) (lf 1157564758855909600)) (node (node (lf 1433745) (lf 8855355982071061905448) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 8781505937789120135176) (lf 3288719399) (lf 3288719399)) (lf 16711885013) (lf 3424599)) (node (node (lf 7822230220957885309060) (lf 8855256909476329340980) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120606761) (lf 720660609754202138) (lf 8120606761) (lf 8120606761)) (lf 9445746397716005191840) (lf 1053941277911760948)) (node (node (lf 8117414157133615939732) (lf 7896125297933001785398) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12027736546106338197510) (lf 140203907735759) (lf 6862999526919656341528))) (node (node (node (lf 11074117765) (lf 6863008536317934354460) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 8855446079352376918102) (lf 1384489) (lf 1384489)) (lf 1531270608053633044) (lf 3211535)) (node (node (lf 1187981) (lf 9150611973642008690728) (lf 1187981) (lf 1187981)) (node (lf 1450033) (lf 972854492306014220) (lf 1450033) (lf 1450033)) (lf 120960977551514) (lf 3285391)) (node (node (lf 1253401) (lf 8855355988668131672116) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 7969759139746015428640) (lf 12685058205) (lf 12685058205)) (lf 1892455) (lf 1035944471588290644)) (node (node (lf 2214830105) (lf 8412697182392592056374) (lf 2214830105) (lf 2214830105)) (lf 1613961) (lf 141303419363505) (lf 8043600154838469885976))) (node (node (node (lf 9740061028098481635332) (lf 9150359772062875484200) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 792726454291169416) (lf 8855491123045232099428) (lf 792726454291169416) (lf 792726454291169416)) (lf 122610110881943) (lf 3178789)) (node (node (lf 1269907) (lf 8855256905078282829868) (lf 1269907) (lf 1269907)) (node (lf 1532087) (lf 7969876226739257507860) (lf 1532087) (lf 1532087)) (lf 69825498701915) (lf 3383707)) (node (node (lf 88520954929289) (lf 9150548929844295155764) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228259873) (lf 7969849215037097885734) (lf 4228259873) (lf 4228259873)) (lf 66527500738601) (lf 1117018060974129252)) (node (node (lf 1335331) (lf 8855491097756464660534) (lf 1335331) (lf 1335331)) (lf 1053962173398212802) (lf 2039929) (lf 7896161310237346398232))) (node (node (node (lf 95118293082253) (lf 7822239234749645635624) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 7969660047360073564168) (lf 24741897609229) (lf 24741897609229)) (lf 66526963769429) (lf 3350935)) (node (node (lf 117110136283283) (lf 8634103141776224976940) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309015) (lf 7969741119849947774998) (lf 4228309015) (lf 4228309015)) (lf 1144037465621479630) (lf 963856091224653852)) (node (node (lf 981886983818403986) (lf 9371972909123995729972) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15369543875) (lf 7969876249829001691198) (lf 15369543875) (lf 15369543875)) (lf 925741) (lf 6715371531134182948888)) (node (node (lf 125905692565667) (lf 9372026955618059157562) (lf 125905692565667) (lf 125905692565667)) (lf 1695947) (lf 1720444884563640382) (lf 8486511163792654336024)))) (node (node (node (node (lf 872488965) (lf 8412490002516081475612) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 9150566961834990714964) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1974497) (lf 3293443)) (node (node (lf 1695919) (lf 8634031081983163662376) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 7010429357724455305228) (lf 4228243495) (lf 4228243495)) (lf 15101272217) (lf 3440987)) (node (node (lf 84023517438318590189256710) (lf 8043618184630142189620) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 991257) (lf 7969786158045244817434) (lf 991257) (lf 991257)) (lf 6913024067) (lf 954863185621057590)) (node (node (lf 2214846491) (lf 8633995060882726027318) (lf 2214846491) (lf 2214846491)) (lf 15503777987) (lf 131407411994799) (lf 8043591147639215128600))) (node (node (node (lf 13221798021) (lf 9150503880653881835548) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 9150621006130030886998) (lf 26940786663433) (lf 26940786663433)) (lf 120960776315076) (lf 3195157)) (node (node (lf 11879587985) (lf 9372026945722454507560) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 8191029990041315360788) (lf 132503030849709) (lf 132503030849709)) (lf 14832853197) (lf 3506547)) (node (node (lf 2214797335) (lf 8043735278220454035508) (lf 2214797335) (lf 2214797335)) (node (lf 4228341791) (lf 7969876233336327274528) (lf 4228341791) (lf 4228341791)) (lf 61029808136231) (lf 1008923973335646294)) (node (node (lf 2214797329) (lf 9371927874227233570870) (lf 2214797329) (lf 2214797329)) (lf 1663051) (lf 974931) (lf 8633895965198249279512))) (node (node (node (lf 92919001391241) (lf 7822230227550390878248) (lf 92919001391241) (lf 92919001391241)) (node (lf 1400875) (lf 9372063007504822370404) (lf 1400875) (lf 1400875)) (lf 999917878962077846) (lf 3309863)) (node (node (lf 46731190509587) (lf 9371783753541599313964) (lf 46731190509587) (lf 46731190509587)) (node (lf 1532051) (lf 8191327227616722354196) (lf 1532051) (lf 1532051)) (lf 69825364451359) (lf 3539327)) (node (node (lf 972861642219094152) (lf 8634058110177997701172) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4765294659) (lf 8191246172719034187814) (lf 4765294659) (lf 4765294659)) (lf 61030076604459) (lf 1144050653854679160)) (node (node (lf 11208532131) (lf 9372062982216054931510) (lf 11208532131) (lf 11208532131)) (lf 5167996941) (lf 17181909208) (lf 8486457120597125791768))) (node (node (node (lf 112711552835717) (lf 8412535045109425029160) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460059277) (lf 8191029983444245594120) (lf 103915460059277) (lf 103915460059277)) (lf 123709622509781) (lf 3178821)) (node (node (lf 99516071190661) (lf 9150638997438796218412) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642742935) (lf 7969849206241004863510) (lf 105015642742935) (lf 105015642742935)) (lf 1585320401457315872) (lf 1008898684568207400)) (node (node (lf 18143888236557) (lf 8855491096656953032756) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295867589) (lf 891817186803892286) (lf 14295867589) (lf 14295867589)) (lf 1957999) (lf 8264898033328603856920)) (node (node (lf 99517145063557) (lf 9371909871923351961676) (lf 99517145063557) (lf 99517145063557)) (lf 13893198023) (lf 141304358887615) (lf 8634103130781108699160))))) (node (node (node (node (node (lf 286739) (lf 9150620972045170425880) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 8855464088253328293964) (lf 125905692565637) (lf 125905692565637)) (lf 16040845519) (lf 1153061708313116862)) (node (node (lf 918828892453732493) (lf 9371765736944066543656) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 846773498580123812) (lf 7969714090555602108424) (lf 846773498580123812) (lf 846773498580123812)) (lf 136904298930391) (lf 3244363)) (node (node (lf 117110136348821) (lf 7822239241346715402292) (lf 117110136348821) (lf 117110136348821)) (node (lf 450601) (lf 8191327228716233981974) (lf 450601) (lf 450601)) (lf 17248821471) (lf 819754097288069172)) (node (node (lf 88521223397525) (lf 9372062981116543303732) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369543813) (lf 1071961172301643838) (lf 15369543813) (lf 15369543813)) (lf 69826438324327) (lf 9371702677753190219800))) (node (node (node (lf 4630683653) (lf 8043591149838238384156) (lf 4630683653) (lf 4630683653)) (node (lf 127005875314855) (lf 8634103163766457532500) (lf 127005875314855) (lf 127005875314855)) (lf 5839167571) (lf 3227913)) (node (node (lf 3288473613) (lf 9150548923247225389096) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 7969687071156861091852) (lf 16040468655) (lf 16040468655)) (lf 52232909840411) (lf 3318163)) (node (node (lf 118207768879251) (lf 9150422829054728552500) (lf 118207768879251) (lf 118207768879251)) (node (lf 172627285327898) (lf 855768598575562778) (lf 172627285327898) (lf 172627285327898)) (lf 7047258181) (lf 1116992772206690358)) (node (node (lf 6375596059) (lf 8412670160794827784246) (lf 6375596059) (lf 6375596059)) (lf 8486466157489704943750) (lf 9372026984762366017710) (lf 8855247886883911794712))) (node (node (node (lf 1122439) (lf 9150666010240467468316) (lf 1122439) (lf 1122439)) (node (lf 3288670217) (lf 9372063002007264231514) (lf 3288670217) (lf 3288670217)) (lf 1761367) (lf 3293463)) (node (node (lf 1812111379) (lf 8633886968994110799916) (lf 1812111379) (lf 1812111379)) (node (lf 132503030800529) (lf 7969732111551181389844) (lf 132503030800529) (lf 132503030800529)) (lf 14832804045) (lf 3424633)) (node (node (lf 1677893641) (lf 9150539922645040398388) (lf 1677893641) (lf 1677893641)) (node (lf 140200551833775) (lf 8781623044573571514400) (lf 140200551833775) (lf 140200551833775)) (lf 130857387475110) (lf 1117012563415990362)) (node (node (lf 123705863938193) (lf 8634103147273783115830) (lf 123705863938193) (lf 123705863938193)) (lf 129207314784459) (lf 8121147447) (lf 8412553050711841521688))) (node (node (node (lf 221195) (lf 8486313014205142695976) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 9150666053121420951658) (lf 129204227498147) (lf 129204227498147)) (lf 1777753) (lf 3522869)) (node (node (lf 46731190509573) (lf 8265096202707324796972) (lf 46731190509573) (lf 46731190509573)) (node (lf 12685058213) (lf 7969687076654419230742) (lf 12685058213) (lf 12685058213)) (lf 123710025162959) (lf 963853892201398296)) (node (node (lf 32437539397651) (lf 8634085131775761973300) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624729795) (lf 855777394668585002) (lf 13624729795) (lf 13624729795)) (lf 15772237994) (lf 7822122132363240767512)) (node (node (lf 1400995) (lf 9371900854828492554298) (lf 1400995) (lf 1400995)) (lf 13758931085) (lf 2105565) (lf 8412679151501408124952)))) (node (node (node (node (lf 1335429) (lf 9372026936926361485336) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 9150666036628746534988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1974479) (lf 17249018097)) (node (node (lf 385055) (lf 8043699242826365239336) (lf 385055) (lf 385055)) (node (lf 846773498580074636) (lf 792708308187611144) (lf 846773498580074636) (lf 846773498580074636)) (lf 136903762043033) (lf 3490133)) (node (node (lf 7822230220957885309074) (lf 8412535051706494795828) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 434217) (lf 7010483408616565243930) (lf 434217) (lf 434217)) (lf 15101272225) (lf 963869285364187188)) (node (node (lf 121506572181645) (lf 8855274924974350483510) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182341) (lf 999917871512141912) (lf 125908377182341) (lf 125908377182341)) (lf 132507192090799) (lf 8855211858086892765208))) (node (node (node (lf 11074084997) (lf 8855247889082935050268) (lf 11074084997) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 9372062998708729348180) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 48933972254741) (lf 3195149)) (node (node (lf 9731940489) (lf 9371927866530652176424) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 7969849200743446724620) (lf 12819226791) (lf 12819226791)) (lf 122610245001371) (lf 3440993)) (node (node (lf 7896026202252887867526) (lf 8265060178308352278580) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685107373) (lf 8781623041275036631066) (lf 12685107373) (lf 12685107373)) (lf 1876132) (lf 1117004866834595916)) (node (node (lf 1318945) (lf 8265105215404137693238) (lf 1318945) (lf 1318945)) (lf 1630345) (lf 9372022478413690945710) (lf 7527091320773662916632))) (node (node (node (lf 79790579942186610048679940) (lf 7527046293573482151976) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121808009) (lf 9372063005305799114848) (lf 97318121808009) (lf 97318121808009)) (lf 52232641372183) (lf 3440925)) (node (node (lf 1220755) (lf 7527091331768779194412) (lf 1220755) (lf 1220755)) (node (lf 1532085) (lf 7969849205141493235732) (lf 1532085) (lf 1532085)) (lf 1826911) (lf 3219847)) (node (node (lf 5972893705) (lf 8486466143189543338036) (lf 5972893705) (lf 5972893705)) (node (lf 139650796011694) (lf 7969903257133114802212) (lf 139650796011694) (lf 139650796011694)) (lf 66527500754985) (lf 1117015861950873696)) (node (node (lf 123156108116120) (lf 8634112154473037873206) (lf 123156108116120) (lf 123156108116120)) (lf 981897982156300482) (lf 7986798679) (lf 8412634115505134338072))) (node (node (node (lf 80999653353768227677749252) (lf 9371756729744811786280) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053944578930204834) (lf 5534689829625983565832) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 66526963769431) (lf 3440955)) (node (node (lf 86321931657363) (lf 8412697176895033917484) (lf 86321931657363) (lf 86321931657363)) (node (lf 103366241058964) (lf 8191075027137100775446) (lf 103366241058964) (lf 103366241058964)) (lf 140202699612375) (lf 810733703893778460)) (node (node (lf 120409073885339) (lf 8634103146174271488052) (lf 120409073885339) (lf 120409073885339)) (node (lf 11953940561512599404548) (lf 7969849220534656024624) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 876589) (lf 9150287705672744402968)) (node (node (lf 99517145063587) (lf 9371972912422530613306) (lf 99517145063587) (lf 99517145063587)) (lf 6375989323) (lf 2089087) (lf 9150566928849641881624)))) (node (node (node (node (lf 1597587) (lf 8264898035527627112476) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 8412679184486756958292) (lf 1368103) (lf 1368103)) (lf 1679505) (lf 3162371)) (node (node (lf 1695889) (lf 9150503887250951602216) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 8191246156226359771144) (lf 7449485359) (lf 7449485359)) (lf 14564368537) (lf 3490135)) (node (node (lf 1237015) (lf 9150404814656219037748) (lf 1237015) (lf 1237015)) (node (lf 8120606745) (lf 7969732114849716273178) (lf 8120606745) (lf 8120606745)) (lf 6913040483) (lf 1116991671687872519)) (node (node (lf 8117414157133615939724) (lf 8043699250522946633782) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12027736550504854511622) (lf 140203907735727) (lf 7527082313574408159256))) (node (node (node (lf 13221601413) (lf 8412535038512355262492) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 9150593984532266614870) (lf 26940786663461) (lf 26940786663461)) (lf 1531272257522401300) (lf 3244303)) (node (node (lf 10805715081) (lf 9150620980841263448104) (lf 10805715081) (lf 10805715081)) (node (lf 7583703085) (lf 5903633724897170210836) (lf 7583703085) (lf 7583703085)) (lf 122060489179290) (lf 3359091)) (node (node (lf 18143619768341) (lf 9150503893848021368884) (lf 18143619768341) (lf 18143619768341)) (node (lf 12684992669) (lf 7969786161343779700768) (lf 12684992669) (lf 12684992669)) (lf 61029942616135) (lf 1117009264881107028)) (node (node (lf 53328528777241) (lf 8634058111277509328950) (lf 53328528777241) (lf 53328528777241)) (lf 14564237449) (lf 16175194289) (lf 8264961083723387158552))) (node (node (node (lf 92919001325701) (lf 6715425583125804515368) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919873962120) (lf 9150639028225121796196) (lf 92919873962120) (lf 92919873962120)) (lf 119311441649815) (lf 3195173)) (node (node (lf 1220629) (lf 9150404810258172526636) (lf 1220629) (lf 1220629)) (node (lf 1499299) (lf 7969885233938512265236) (lf 1499299) (lf 1499299)) (lf 69825498701911) (lf 3408255)) (node (node (lf 720660063086346376) (lf 9371909858729212428340) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 401441) (lf 855775195645329446) (lf 401441) (lf 401441)) (lf 66528037642281) (lf 1117018059967332363)) (node (node (lf 2617548835) (lf 9150639002936354357302) (lf 2617548835) (lf 2617548835)) (lf 1679437) (lf 8121147497) (lf 8043735262827291246616))) (node (node (node (lf 112711552868493) (lf 7896026211044618059816) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 5903633718300100444168) (lf 97318390292645) (lf 97318390292645)) (lf 53332287332377) (lf 3408193)) (node (node (lf 86321931657349) (lf 8855464070661142249516) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691307031) (lf 7969759134248457289750) (lf 3691307031) (lf 3691307031)) (lf 1144037465621446862) (lf 1116978478555529244)) (node (node (lf 119859250946194) (lf 8634112153373526245428) (lf 119859250946194) (lf 119859250946194)) (node (lf 117111747289283) (lf 882809987549134910) (lf 117111747289283) (lf 117111747289283)) (lf 827469) (lf 7527028270378879615000)) (node (node (lf 99517413531813) (lf 9372062984415078187066) (lf 99517413531813) (lf 99517413531813)) (lf 1695943) (lf 1720444884563509310) (lf 8855446045267516456984)))) (node (node (node (node (lf 1409359877) (lf 6715425576528734748700) (lf 1409359877) (lf 1409359877)) (node (lf 100616656707747) (lf 8412724220483030745172) (lf 100616656707747) (lf 100616656707747)) (lf 1843345) (lf 3318163)) (node (node (lf 113261375783046) (lf 8855392010868080934952) (lf 113261375783046) (lf 113261375783046)) (node (lf 7449468967) (lf 7969660049559096819724) (lf 7449468967) (lf 7449468967)) (lf 136904298930329) (lf 3490139)) (node (node (lf 84023517546404981246148614) (lf 8264979113515059462196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638576050203) (lf 7231979445490303877146) (lf 34638576050203) (lf 34638576050203)) (lf 6913024035) (lf 963870384875814966)) (node (node (lf 2214846487) (lf 8855355989767643299894) (lf 2214846487) (lf 2214846487)) (lf 14430101703) (lf 140203773485263) (lf 8264952076524132401176))) (node (node (node (lf 73735) (lf 8043735265026314502172) (lf 73735) (lf 73735)) (node (lf 2751782921) (lf 9150666042126304673878) (lf 2751782921) (lf 2751782921)) (lf 120960776315028) (lf 3162391)) (node (node (lf 1319057) (lf 9372062974519473537064) (lf 1319057) (lf 1319057)) (node (lf 132503030849705) (lf 7010456383720266088468) (lf 132503030849705) (lf 132503030849705)) (lf 14832853149) (lf 3539315)) (node (node (lf 1677910025) (lf 8265096207105371308084) (lf 1677910025) (lf 1677910025)) (node (lf 8523341883) (lf 7969885240535582031904) (lf 8523341883) (lf 8523341883)) (lf 131407143297191) (lf 1035945571099918422)) (node (node (lf 6509830169) (lf 8412724203990356328502) (lf 6509830169) (lf 6509830169)) (lf 99740291179273090748661770) (lf 203417570787410) (lf 8855256894083166552088))) (node (node (node (lf 10268844169) (lf 7896017203845363302440) (lf 10268844169) (lf 10268844169)) (node (lf 58827831877675) (lf 9150639029324633423974) (lf 58827831877675) (lf 58827831877675)) (lf 122060287959190) (lf 3195179)) (node (node (lf 46732801122323) (lf 8412634126500250615852) (lf 46732801122323) (lf 46732801122323)) (node (lf 837769598329962642) (lf 8781623037976501747732) (lf 837769598329962642) (lf 837769598329962642)) (lf 105784551419033653416149022) (lf 702645113813434392)) (node (node (lf 972865490711134344) (lf 8855419039062914973748) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5033730115) (lf 8191327237512327004198) (lf 5033730115) (lf 5033730115)) (lf 131407411765419) (lf 6198808653873847435288)) (node (node (lf 11476967587) (lf 8043699252721969889338) (lf 11476967587) (lf 11476967587)) (lf 13758980293) (lf 2097401) (lf 8855392002071987912728))) (node (node (node (lf 112711552966797) (lf 8486322021404397453352) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511141) (lf 5903651732698609958920) (lf 103915728511141) (lf 103915728511141)) (lf 14564384981) (lf 3227973)) (node (node (lf 117108257235077) (lf 9150666019036560490540) (lf 117108257235077) (lf 117108257235077)) (node (lf 104465886920854) (lf 8191210135125922136086) (lf 104465886920854) (lf 104465886920854)) (lf 193520556818464) (lf 1116985075625295912)) (node (node (lf 15944730714125) (lf 9150639001836842729524) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369609413) (lf 7969903271426765963326) (lf 15369609413) (lf 15369609413)) (lf 62129856929895) (lf 8412471985918548705304)) (node (node (lf 125906229469349) (lf 9150566957436944203852) (lf 125906229469349) (lf 125906229469349)) (lf 14966972619) (lf 140203773386943) (lf 8855464059666025971736))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855491081263790243864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 9150611993433217990732) (lf 125906229436549) (lf 125906229436549)) (lf 1695949) (lf 17249067257)) (node (node (lf 918828892453707908) (lf 8855274917277769089064) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 792728653582860428) (lf 6494001586253917896712) (lf 792728653582860428) (lf 792728653582860428)) (lf 123709622509721) (lf 3375445)) (node (node (lf 117110136283269) (lf 7896026217641687826484) (lf 117110136283269) (lf 117110136283269)) (node (lf 450585) (lf 972859989864153110) (lf 450585) (lf 450585)) (lf 15101321377) (lf 837768495797583924)) (node (node (lf 121506572230805) (lf 7822257256844736544822) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377247941) (lf 8191327255104513048646) (lf 125908377247941) (lf 125908377247941)) (lf 132507192090855) (lf 7822194189957278826520))) (node (node (node (lf 4630814725) (lf 8264952078723155656732) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 9150611997831264501844) (lf 127005875364007) (lf 127005875364007)) (lf 6107603027) (lf 3260681)) (node (node (lf 2214731785) (lf 8412697174696010661928) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 7010483400919983849484) (lf 11745452199) (lf 11745452199)) (lf 1558297154224275530) (lf 3342687)) (node (node (lf 118209782161559) (lf 9371783757939645825076) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325099) (lf 7969885237237047148570) (lf 12819325099) (lf 12819325099)) (lf 57731139018789) (lf 1144014369970962486)) (node (node (lf 4228112407) (lf 8634031089679745056822) (lf 4228112407) (lf 4228112407)) (lf 1630405) (lf 8855513644349823500462) (lf 9150395792063801491480))) (node (node (node (lf 1237127) (lf 9372026939125384740892) (lf 1237127) (lf 1237127)) (node (lf 7046832169) (lf 9150612004428334268512) (lf 7046832169) (lf 7046832169)) (lf 52232775721031) (lf 3326231)) (node (node (lf 1812127763) (lf 8855247897879028072492) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 7969741118750436147220) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14832803997) (lf 3449251)) (node (node (lf 5972893717) (lf 8043744285419708792884) (lf 5972893717) (lf 5972893717)) (node (lf 105015844192430) (lf 7969849213937586257956) (lf 105015844192430) (lf 105015844192430)) (lf 62129454243941) (lf 1144034161180262490)) (node (node (lf 123705863905425) (lf 8855464076158700388406) (lf 123705863905425) (lf 123705863905425)) (lf 129206509461699) (lf 8523800679) (lf 8633913979596758794264))) (node (node (node (lf 352267) (lf 8633886966795087544360) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 9372026982006338224234) (lf 129205167038635) (lf 129205167038635)) (lf 53332287348821) (lf 3424567)) (node (node (lf 46732801187861) (lf 8412670155297269645356) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058197) (lf 8191048005539336503318) (lf 12685058197) (lf 12685058197)) (lf 140202833862871) (lf 1008889888475185176)) (node (node (lf 50031738724379) (lf 8855446060660679245876) (lf 50031738724379) (lf 50031738724379)) (node (lf 111063963566275) (lf 8781505956480817807402) (lf 111063963566275) (lf 111063963566275)) (lf 925803) (lf 8264843990133075312664)) (node (node (lf 1351717) (lf 9150566947541339553850) (lf 1351717) (lf 1351717)) (lf 14832738445) (lf 2105533) (lf 8855401009271242670104)))) (node (node (node (node (lf 1597573) (lf 9372062965723380514840) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 9372026965513663807564) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16175079631) (lf 17249018081)) (node (node (lf 81605370723245044590002182) (lf 8412634124301227360296) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 7969849198544423469064) (lf 1433647) (lf 1433647)) (lf 15101272277) (lf 3539285)) (node (node (lf 7822230218758660702340) (lf 8486322028001467220020) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 434201) (lf 7305631313796454940698) (lf 434201) (lf 434201)) (lf 141302345441441) (lf 1008905281637974068)) (node (node (lf 6936696433977169445004) (lf 9150422830154240180278) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8412670172895966150788) (lf 1071978764487688286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203907735783) (lf 9150359763266782461976))) (node (node (node (lf 13221568645) (lf 9150395794262824747036) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707362447494) (lf 9150566962934502342742) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1531272257522516036) (lf 3244301)) (node (node (lf 10805715085) (lf 8855446054063609479208) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 855760901994168332) (lf 16040452263) (lf 16040452263)) (lf 122060556427466) (lf 3490145)) (node (node (lf 963870386017198214) (lf 8412634130898297126964) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685107357) (lf 7969732118148251156512) (lf 12685107357) (lf 12685107357)) (lf 15369535652) (lf 963886877550231636)) (node (node (lf 18144022470681) (lf 8486466144289054965814) (lf 18144022470681) (lf 18144022470681)) (lf 14564253833) (lf 1974385) (lf 7822239225953552613400))) (node (node (node (lf 9739988966106397196292) (lf 8412490009113151242280) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 792726454291169416) (lf 9150621013826612281444) (lf 792726454291169416) (lf 792726454291169416)) (lf 103367511432038939215151174) (lf 3490077)) (node (node (lf 10403111059) (lf 8412535047308448284716) (lf 10403111059) (lf 10403111059)) (node (lf 1482915) (lf 855765300040679444) (lf 1482915) (lf 1482915)) (lf 53332690034775) (lf 3416479)) (node (node (lf 88520954929301) (lf 8634040095779488186420) (lf 88520954929301) (lf 88520954929301)) (node (lf 516145) (lf 8191327236412815376420) (lf 516145) (lf 516145)) (lf 66528037642341) (lf 1144037459715145824)) (node (node (lf 123156108116112) (lf 9150620988537844842550) (lf 123156108116112) (lf 123156108116112)) (lf 1053955576194228418) (lf 7986798647) (lf 8855355973274968883224))) (node (node (node (lf 81000834017446539126980612) (lf 6863008542915004121128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944579064422562) (lf 5903624711100845686792) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 53332287348761) (lf 3506491)) (node (node (lf 117108257235091) (lf 8412724198492798189612) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 7969732112650693017622) (lf 1499191) (lf 1499191)) (lf 140202699579599) (lf 819740903148535836)) (node (node (lf 102265051635858) (lf 8855464075059188760628) (lf 102265051635858) (lf 102265051635858)) (node (lf 13758931139) (lf 7969903263730184568880) (lf 13758931139) (lf 13758931139)) (lf 925797) (lf 9371648634557661675544)) (node (node (lf 125905424130211) (lf 9371981919621785370682) (lf 125905424130211) (lf 125905424130211)) (lf 7449731147) (lf 69826975227999) (lf 9371927857734559154200)))) (node (node (node (node (lf 1597603) (lf 8855193845887406506012) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 8855401042256591503444) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 16175079629) (lf 3195139)) (node (node (lf 1433735) (lf 7896161319033439420456) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 8191327221019652587528) (lf 3154468903) (lf 3154468903)) (lf 136903762026649) (lf 3359067)) (node (node (lf 47832447000599) (lf 9371765743541136310324) (lf 47832447000599) (lf 47832447000599)) (node (lf 335897) (lf 7969741122048971030554) (lf 335897) (lf 335897)) (lf 7181475939) (lf 1116991672695062580)) (node (node (lf 8117414155484147122316) (lf 8412634131997808754742) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 13893165251) (lf 140203773485287) (lf 7822230218754297856024))) (node (node (node (lf 11074183301) (lf 9150404801462079504412) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 9150611998930776129622) (lf 22542605918217) (lf 22542605918217)) (lf 121510599237781) (lf 3260687)) (node (node (lf 11879456905) (lf 9150638995239772962856) (lf 11879456905) (lf 11879456905)) (node (lf 7583703081) (lf 7010438369321756573716) (lf 7583703081) (lf 7583703081)) (lf 15101305051) (lf 3391859)) (node (node (lf 1677910037) (lf 9371864822732938641460) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 7969849211738563002400) (lf 1564735) (lf 1564735)) (lf 61029942616103) (lf 1144030862645379156)) (node (node (lf 2214830097) (lf 8855419040162426601526) (lf 2214830097) (lf 2214830097)) (lf 1777801) (lf 17248952497) (lf 8412535036313332006936))) (node (node (node (lf 10268778629) (lf 6862999535715749363752) (lf 10268778629) (lf 10268778629)) (node (lf 96768366002312) (lf 9150666049822886068324) (lf 96768366002312) (lf 96768366002312)) (lf 122609976533143) (lf 3162407)) (node (node (lf 15944596496403) (lf 9371765739143089799212) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499283) (lf 8191246162823429537812) (lf 1499283) (lf 1499283)) (lf 69825498701903) (lf 3441023)) (node (node (lf 7969714099905612644488) (lf 8265123228703135580212) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926021586976) (lf 8781505954281794551846) (lf 175926021586976) (lf 175926021586976)) (lf 7181459499) (lf 1144042957273284714)) (node (node (lf 2885984291) (lf 9150666024534118629430) (lf 2885984291) (lf 2885984291)) (lf 5167996997) (lf 8121032793) (lf 8265096191712208519192))) (node (node (node (lf 95118293049477) (lf 8043600163634562908200) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511147) (lf 7010438362724686807048) (lf 103915728511147) (lf 103915728511147)) (lf 66526426865689) (lf 3522881)) (node (node (lf 99516339658901) (lf 9150611975841031946284) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638307581975) (lf 7969786155846221561878) (lf 34638307581975) (lf 34638307581975)) (lf 1843297) (lf 810740300963545128)) (node (node (lf 1286173) (lf 8855473082258443518004) (lf 1286173) (lf 1286173)) (node (lf 125907840311491) (lf 8781532989073698357310) (lf 125907840311491) (lf 125907840311491)) (lf 827437) (lf 7822176175558769311768)) (node (node (lf 95119098552453) (lf 9150539935839179931724) (lf 95119098552453) (lf 95119098552453)) (lf 1827023) (lf 1720444884026638398) (lf 9150593950447406153752)))) (node (node (node (node (lf 2483101701) (lf 6862999529118679597084) (lf 2483101701) (lf 2483101701)) (node (lf 127004935774371) (lf 8486511196778003169364) (lf 127004935774371) (lf 127004935774371)) (lf 1974417) (lf 3514795)) (node (node (lf 1187857) (lf 9150539916047970631720) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 7969669056758351577100) (lf 11879702699) (lf 11879702699)) (lf 16711884953) (lf 3539291)) (node (node (lf 84023517546408279848181766) (lf 8412553066105004310580) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 172627486793770) (lf 7453340374375221149722) (lf 172627486793770) (lf 172627486793770)) (lf 1876069) (lf 1008906381149601846)) (node (node (lf 6375612447) (lf 9150503894947532996662) (lf 6375612447) (lf 6375612447)) (lf 15503909063) (lf 140203773485231) (lf 8412526029114077249560))) (node (node (node (lf 188423) (lf 9150539909450900865052) (lf 188423) (lf 188423)) (node (lf 7046766631) (lf 9150593986731289870426) (lf 7046766631) (lf 7046766631)) (lf 118761551593620) (lf 3211543)) (node (node (lf 1450129) (lf 6715425585324827770924) (lf 1450129) (lf 1450129)) (node (lf 97318390276241) (lf 7969687075554907602964) (lf 97318390276241) (lf 97318390276241)) (lf 15101305045) (lf 3252619)) (node (node (lf 5972893719) (lf 8412670159695316156468) (lf 5972893719) (lf 5972893719)) (node (lf 8523341879) (lf 7969903254934091546656) (lf 8523341879) (lf 8523341879)) (lf 15973802182) (lf 1053959969609433174)) (node (node (lf 87046200935750735069642768) (lf 8634085132875273601078) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 113813212455107) (lf 8523817079) (lf 9150404799263056248856))) (node (node (node (lf 11342585993) (lf 8043591156435308150824) (lf 11342585993) (lf 11342585993)) (node (lf 90067113590792198824411146) (lf 9150666050922397696102) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 118761685827734) (lf 3309867)) (node (node (lf 29139004497941) (lf 8633995055385167888428) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 5903651740395191353366) (lf 1482805) (lf 1482805)) (lf 123710025195735) (lf 810731504870522904)) (node (node (lf 972865490711117960) (lf 9150566944242804670516) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 5033746499) (lf 999890383721447462) (lf 5033746499) (lf 5033746499)) (lf 15973834954) (lf 6641530511643681980440)) (node (node (lf 1351843) (lf 8855355991966666555450) (lf 1351843) (lf 1351843)) (lf 13758980237) (lf 17181909208) (lf 9150539907251877609496))) (node (node (node (lf 774704907479523460) (lf 8633895973994342301736) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390243469) (lf 6493947543058389352456) (lf 97318390243469) (lf 97318390243469)) (lf 136903762043093) (lf 3162439)) (node (node (lf 117110136316053) (lf 9372062976718496792620) (lf 117110136316053) (lf 117110136316053)) (node (lf 450613) (lf 855766399552307222) (lf 450613) (lf 450613)) (lf 1585320401457315872) (lf 819749699241558060)) (node (node (lf 18143888187405) (lf 9371999930721760002100) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931077) (lf 8191327250706466537534) (lf 13758931077) (lf 13758931077)) (lf 69826572574827) (lf 8633832914803465977880)) (node (node (lf 125905424130181) (lf 9371927886321861476428) (lf 125905424130181) (lf 125905424130181)) (lf 16040714443) (lf 140754603065566) (lf 9150611964845915668504))))))
set_option maxRecDepth 524288 in
private def p19691 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10fa62ec3810885316e30885ea98b301840af4c57891e10ea62ac3870a5d314e25d83c5095d311e25e8c4698a3049c245845c989f1a24626c4d518971aac27c4c49824e120422e4c4782da12c2622c3810a552f265e4869a8207040c2204c438d561402620c473086203540cc81ad0a011afe15d86be987f165404e4c3d838a02722d3c2b10b4d060e0738182987711ec22c83a7087530e63348648983b099c2b04b23820a0bb2210c42101392b9e21384aa95c702bc04e4297897612ca0d4c1a903420a5a0d4cae715c606a45914ae7834e068c0d58ae695fb02f460e4297834a068c57e405186be0e4c14b8050986f130c0cc4c3580520202619c4eb095d30c6067816e985f0bcc08c4bf180da2fc40df4c2d81a60b340b74c2b9756073a614c4b709be12ba321c4c70bd509860338299063a09820ecc2f7018607643218118984f164c2ff4c258c16139c3014c238b6617aa610c5b5058d307e023809c983b141c0e74c1b898a17aa60cc34b05a60d322dbc5b70bd5305e151862a982b03340854c138aca16a2608c47d17c5303e206809c8b17162c04e4bf5819204c232cc0470cb12fc6316865097df109c5f7400795b6001a106c1df04192fbe33885bc8da7077c10846cf86921b361a382b10bfd0e961fa83a48d97032409446c786fa14aa1cac53907291af60a2804c8d7701345f78bf48bf70ac42fd834c8bbf181c2ef46b98c161302359c60b09ce17fa358c50703a11a0e341839280df018c037425f80ce097a075c0c501d51abe05d81ce8c53012c5f8423b833a08ea000c19d0001085e031862880a300f4028404d807a0132029c03d00a5010602082168727010c1c9406d80c601b21dec06907790e5602183948433010410c421b8082086a08dc03f0235047601f811c823f00fc08f4119807e0462038c06300e11a4e36386b88cf31b1c34946678d8e199a325c6cf0c95185636586148cef19e433b46718cf219c2332c6790cc91a9e35886ae8d3b1ac434e468d8d621a32327c6b10c9d186636986188ce719cc35346a38d661a8a32ac6cd0ca916f635e85bc8d6b1aec2de46198d6a16f2003c619000d185630a800683b301040ec4bf5818e00fc5fa4229809208a2118c049046108b6024822c84570124115422f809208ba094c047025104be023812e8263011c098412d808e04b2095c04702552e4e0248b9297ff182c2f5465985622ffa24cc60f0931053e023814f0cb1064602380d10251063e0c885e9031d196e24485da874b012c1d246058c12181230dc0070c36196a32ec015071d18de1cf845e84c3197413045ad855616b2047c637011d2fc605f83f5013918ae05f83f7013901be315806e816f02dc04e42978cfe18820ecc29703b121be14f809c8d7f0b0c04e46b7806a020231ac08f0c6a046a352c0490542027233ec033010d18ce05d809c8c53006c0374293855609ba11dc03d0272046a027c6cf0d6e16f2002c33d10dd000609c80a704760a4c0004003807a013a000c03d00021a9432d8217000a000c5f84001807a18a432280008c2f001c04786330c2d197e352865e8c771afc33e462b8c56023a317c1dd041103ae00e803d014e05e4027863b01d51896312862e84bf0c7412f4c0d8852133c2544c0b80ce097a604c6d50cd71b3c3354c0783c20a9c137461b8d4a186a30fc61f0d191a6636786988d8b1b1c36246398c72023a34ac6950d621b62344c6cf0d1130162e484d50be9300e065817498030d0419046d18da61b445ed463b8c761b343114bff87f202725fcc0ad17f1197604786330cb9189635f8624824300fc0478635024119a636986688c5b1b343164bfd83d60942318c6cd0cb918ae31886cb0c552fee01a808297f300a403f46838cb61a943414001809a000408c4bf787e60272320c6bf0c8118d632086bf0c6918f6365863c97d701340478beb0c41195e154834a8c3b187432b4bf58342046233fc6cb0cfd18ce366863297e70a8c1a54659819204a2321c6430d6619625f8c119009a2fbe31e861d8d961882170c2e1004607a2109c61d0cb5082e105800d042507660ec821697db033c0ba4beb8d9618c25f4c09306952f9e2df85f3172f2e5c2ec4be58c12163c3004be386f62f86262843a88ff11fc2ef461f8c3e1b225efc06104ad2f760b3818097b716fc2fa4bd9883e02725ebc4cd09f12f5605e81ce97a712242f04bd18c1a176a5e7c31111852f360ef8018979713ec21286ad17931a2c2184bc78b9617d25e2c4811787131c07c843c9783109c21846b98d7216f25dfc64d0d171b1c3454bbd8d3a1ac433746978da61a5a5ddc4a90b7a1a6c36386b88d231b4c34846638d8e198a5dcc5d108de045c2284bb7855209aa5dac4f917671b1436386ac9763181c2ee4baf819a0422288c3650a210f4e1fd836507a52eb606481089757183c2f146818d022b6e359864295af02d40a981c895772b6c55d844b15ad2ea604881ce893312642f14ba781760b1a288c3fb0799142e288850b0bd5140e28285030bd52e960fe853088b70e9c22d4ba186c62e825d1c50707ee13ca5d0c3dd173f0fcc1e64b9d89920cd42f54b9b899217aa5ccc1e104d5130626085ea8817102c20e809c972f1b04519c6d30da1285e50b8a2108d228ca50bc46d08e6285a5cac339063d2e4e0f082a704612e4618483191101) (ReplayFast.packedGroup 6 0x22e2698c31910b522f618688bc9a5f003c1074d2d8612271a695c161032934a6187880e9a4f15a452c4d2586122712691c30f1011183e30785ea9a43172c19f85f29a3f0c244824d1d86122422620c4c90d861b2434486a71881346e16082509a330d8c2954d17890e116268ac37d0a61344e0fc852c9a230cfc4884d0f8612242a686c2d319b9342e0fc85309a13171c2c085f09a0f02fc1644d05861a0bfc440476f81ce038c3b74d0385b60062430c861063225a2680c30d062222da67fc31910c533f618c881099f71a5c3544c03980625f2097c12f02b9322e645831119f30bfc3924cf7867a27aa4aaccab0bb2170c4aa4cf5862227aa679c46701ce06e431a8c7c99c315a46704cf186220bfc4e44cef980a253a676c38b040a14ba675c31113e933a61888a5699cf0c4452d4ce586221d6a671c31910d114e629c8b9699c3159c52b4cdf8612207266ec3091221336e489830913011f4e23687d299b305542504cd78372060266ac3411802302660485f2996b1e9c1848790995f0c44654ca650ade2952649c47308ce254a645c71706121c1262bc309122d300e18c886697eb11cc23a87a697e32fc44b6856712dd2fc62b7856912f52e662618c0284c3028c5f841a3834609820ecc3f709e9069e0d381d88d7b0c6c65a4645897632a211bc01f046d0a66151863284bf182c64941418532097a075c14101d5187625f8c568a7b0abc29e44858166322a116c60f0909086e3048cae84270a9c5cc411988fa10ea046c48b08c1022e009800b041d02260ed822c803b0bd409e823d018600740458119011a022410d861d0099022e00e823d0c8a2b6c10986270436022c35e412f825e2fd40af4cd389da1162668c4ed0961333e01b8110999b0c6c18887929923324466685710ade280a666cc9114a615d45044c918ace15ac2b48a04954f2a9c5904b8b971632445884ccb897e10f2536c14714d9332618c888e8537039c63a406d803601b2020c1d50536010261ac0ad18692e5e2df8b970be101b6050806d0099029e0a480a7009912b61fe84ad09e5321e1e1855e9887130c19a8c5a8b4b076c11845a38b46026c2d24c0b94e604f455c473188d611bc2388a228e5f302c398846d0e5d302e23984690e75086629d821897d713240cc4b8f898a110232fc427085d18d63448c42833b067405586348c73302c32f8638971705fc0bc8aa4971318242f5400185ee00025b0c4dd0ce6191a5afc1b90de92d6e00d8bea95db0f142af4ab58342321a54bc091026607443914a959762330253dc1ad02a91c8e02380450e4529d6212842e94df0264025804708be13d23a5c04b008e117a225c04b008e011454b8a7b08962a5227fc4ff0bc11cf609f8a748e4714cc39181430e6704ec5364723808e14cc022853794ea04dc53745338292051409e8ab489ff31ac6648bb10132122427a849308ca011c02285331982330c391874b0e661cf45768425035a13fa299c099012e012c02485330b5614dc5af8b5b0a6a2d8229bcb8f171214dc5c54b8f8a7214ec5c74cc9893e2ec466086e10dce2ec43758465067e2f1c36c86a709f1330604b80491773011c17e82d306952eae19a8baa89ff13fc6608bb89737012c024858f0a891bc61998b9a8dbb1bc436e4cc7897a17aa662c2030a5d330e02580490a85330634886a8997f038c63e468581a603340c9429d897a066210cc29d043118ee31d8684984f18246134cbd8eda0c443af4cbb8b3214fa1f0c3e119730d8c1e641e383c608a265bc32f173530be0d380c3026e30ba65ac317061e21aa659c4831906102a658c31b0f79300e19a8195180630da61dc4e718751b8e0b083208dbb1b7437180e70dbd1bc665886ed01c61bc2658c0e101be1c2a3dcc7b90a921eda5ddc167177532be2c785fe995b17042ec43a5874a0ee2655c5bf0bb132a61e283e8994f098c2b04ca5866a01f4144465d86e60e1400c40878016197201ac035010d328e030825899430d7c30b4aed822e2bb40a48a7a890b12142ed46b58d6a1a342174c9f892a10f264ec5870b71326e030815c993312fc23d843c84e72abc1398b48992f19943474c958c4e006c0264abd891a176a028c3eb00a12a6e54d8abc954f2b340be8aac95372a6c560817d154d2c362eb8b24957b2af45864c9389ce144a312c4d30951085e5908b3702f62ab2001c01b0006189410b461f8c3e10c255ecabd02fe2a8a54dc17902f62a6a648c17d1551323e15381e10455323634c86ab09f518e603382910c71322e63383350101322605f8422990f031c31a4237846e07540f44b5181f60bb2546c5c70be509d614f827515130774135423984722a3411e8b508473091c11c824515111b4636886c09907011c6414c858a2a14644e24c8380961182201c4030bfd14f629e823080db18940364635807e18d2640c0cf026131fe058808284bb09742bf8b669757132403e81988aa32eac63f886b0aa225c263fc5550a9e218a5d5c98110d2154c4b7449d893a2eaa179c2f315e531f62128467086131d62128c7498f713546028c7989f631de35386d898eb119c60284310d161b5a639c33f178d31c62a985d898df12fc2f54c6d897e10ea635c60d0bb9044e065816e821b044c005810c98d318342f54c678166020a632c4b90879318e1e28c2898c30da42954c5f8702)) (q (ReplayFast.packedGroup 6 0x1084634c3111af5302619e8c090645091e69082470be530f66d085d898470d3c1a88b3498330cf418f4b9986721f2a35ecd290d7a369a543c6bd06321dc2436c86d060a0c1c3c1486d8f7e0c5c441485586360c2418c87728ccf227c186894484930cfc123c33d131d08fe33386d6847308e41248247047e2a1a342cdc510aa0c1c3b845b38b7e3752282c09503a112360e0809c87c321b44c2432989920fa20e2c4bd095d032e0b483350aca0ffc295852d06c607e410181f30196161c2c6822b038a0ca41e684bd0bd616cc14483e100e602721f0c5fd02d90ca619a84c9184632920e2cdcd18d212f41e640cb8a5a07cc0fc852b007615941b183ff066a032c0e284bd0b36330c00c80cd0d0a034c5718196838b071419a85650a5614b401d81f903e6032c25e85eb0c260d8c1ff85ab012e00640b584b109ea03342468d9481970d8c1ff8335079a0f842648ca5054a0b2404880bb00322eac0658194838b15941ff8169066a130c2f586110a5a07e40f98205038a14ac1b183cd0a0a166c66183288a0b1844295836307fe0f3426185ab012e00640b58505096117f6023834b05f90ca62618335187a006404e816b00e606520e2c07d194a0f1415282c9038a2e620b6cdad196d05a619a82670ac205a40b684bd09620ca415885fd183105a613385610aca0ffc0b48d19079932de6c88d3e856f260415b886a82d3099c2b28561066a01f42648cb719da32941e1828b054a16cc0fc81f30592024405d801902d206526d6c3111b5937ce094845e9be315242a78976996b174c18d8cb49a531af43d344219a522612207c40f0841356e1888d5a9bdf15a46af4cf999f21c5a6eac5c90b9626c26e4c3070fc10d0e1a185950c0135be2bb88c89a1b109c2148a1885b30b4c16c8dc91a1a35bc52a89c5059a0c0c4b64d6f9ade343416c8dd49bdb0c444b94a1588da28526eac2d3059a37626b7cd0d1b920b646b74d0d9a1a0c446ea4c9f81f2327a686c569059a3724686897c9bd70dd422046958d2a11426f4cbc51281367e03082549b2f365c6cf4de788fa10f26f2c1ed03f600626f1c2250736150a6f0c30910ed315e1888c569bbf261417f89da9bbb0c444b14ddb8612233a6ecc309062224326ebc311127d35ae47b856d14a9350e6a189689a3b0c446b54c178622347210dc6090b1e086c60b85b89abb357449a4d419a82257a469c30911a537566e488fb8aee15a447d4639852218e23f1c47708d21f8a6e9c08f0d4613726e8c49f17a1373e183879c98f331e42fa4dcd899231a26e4c2d91b92280a6e5c2ff13952006400830f12e5372626482d9065e31a4479c8f30ace15b42b488f49b8f0c3c3f74dc5861e0bfc18687729b4b36942594dbb861e1ff23d9c2ff0f65363e1bd8d8e9b3305b46cc44f388ba117c20084f283c70abc0f14db78a5600ec1044d69893e177a246c48d0bc10b6616c82cd176236da39fc31910e10b666dd8d6905b20b344b242d98d8e35a46e288df0c1a196c39f82d89b8b0b346db4d698d8e35a26e1c56b141935a66dd82cd1ad1370634b84a89b770b7c6dd4dbf89aa34226dec2ff137536ee6db8c6b0d8e237a39fc73f09fd36e6306865a87fb0ff41e74db78d8e36dc6a242d98a560b6416d865c9b6f1b1c1888d648cf7185433d836c9b6b0e7c29f4db3873e150a6a2cd691a8936c621384a88327064c0cb80af0105189621386249b5f0ddc2974dad86120c6442a4dab829e116a6d4ca3f084e288a6d3c30d0f0532d66cb8cb49b4b0ff427a4da3808e01140ad4da18b7e17142e089d09b3f1e9c18389149b3b150c29f82230b51366e18d879c9b330cbc6ca4c8199020552681c2d91a05365e18882ff061e1efa6cac193032e02bc0e84d938622364617f830d110507fe0ff852e9adb0d8c1e748df91be15ac2b6856711c1294e529856d0ace23f26b2cd6d1ac9363e26380f9092a110a6c6c3111a85362e0b084aa97970bfc18787b49413127c2f048f988ce2f2a46fc8f90ae215cc46f48f9941215e447c4a5394ca15cc47d48f394a615cc2b788f294a7294c2bb88f89b1304a42314d878c1a124c2f14d8593720cfc52247a186361e8242ec31910b9360e1c3852a9b0307bc2964d7f83e614b2680c2ff11a92ed65da8caa945f10945174c039a02300a6bec31112d935ee18d87a89af30c34455486d863221b26bbc473137935d607087a89ae70c4441b419d818606726b8c12708b935be2b688f69ac70bfc4e24a039ac6280a6b6c56b0ada238a518c46908e628c26b5c309117d35a62b6856b1181359e1ff809c9407280c2bb857511bd280e47985791405359647d85791415358e2b585690ada23726a2c8c50af224c2019c0330101083e295820e9a3f347c6a289449a3f0c4468f4d4385fe2702430c8610622350a6a5cd4b14a935862b58569140d357e1888cdc9abb0bfc4cf4d5b8ad60c244814d598582355e12c8d55986a0a326a9c30d1129216618c88589aa30fcc68c83ce9a9f19742954d4d925e15ac4b64bcb89aa2f2a6a5c575141535261b58a749a2334444bf4d4786ca0fec1e74d4585fe26a26a1c30d1161350617f89b89a7f21ac18289149a7b0c3440c4d3b837206cc3f84d3983722d0269bc30f0ffd34d62dd85f4976713ec5d985d88eaf0c4452a4103898a0e24081473f8e7e13543ab4d33861a) (q (ReplayFast.packedGroup 6 0x1a3c33282e303ce095200ec0991ad2007204bc0970e0a026400e83090309025e04c801d012e1bdc18c81859ad21c5a04bc099012e1c2c087c495021d025e3868117003a026454a87170b8611b416987070092011c17e8337008a109404b8c7d14ea03541b48155030a1aac02785230a561c420c2c1ad022e11b42804097812e024402480450d0e1a3433486190d920c7c2ec855704b61484389825504ae1c442b081f90b120b1a087c047008a05745e18ba88133007404c86df021e1c1418d8a950e2d043e00e80990dbe0c2c5d8871681330264181810f06022ec4374410f97621c9204cc30f06222a5437440518142014200ec01d0622025c024830917721c1200ec01d01321d040c280110012124c24f810e830b02643a0801d152e127c3724099822e026438b871909aa13fa04cc1850602112c0c2801d047a026427a811709fe1bec223811709fe135409980910e46072c25e81890cda1a2c65f84930e6d112e0c28133003a045c0088009021e112c249844c8897061427f823d8e2e330418087248313012402382fd066e0b4c25886e30e5506160c2818919f20b4c6454189893e00720c2c44b022d007604c84f5022e011c022818502b600740c4823d08971ba437384fe847b11bc6054189808e01140ad8a970dc90076023804502b60074372847918150076023804502b6012c024846d18161bac373844b170e2d745828abb0a7200720c2c18503121c6411e84ff19c908f608b87470122011c022872e830b06243a180d5013213d408b8047008a004400488bd0e6e04440878c7d0d121aac0ae81ad030a062c27d84b10df5062604c84f5022e0044004853b0222043c37984d5089613fc30d8047160a01245ae8133008a057411e82f5030a06245958ab10142006c35d46f38022002429d810f0222026427a870d0de612f4023804502ba061425846f38df613fc3a6453b8de61bec27f87390de61bec27f809909ea045c0488047008a112c29d86f50dd21cbe07c875a8deb11bc09e8b048a770c4422584ff022e011c38b846d160a1bd437680f90a751bd608b81770e911bce08b809909ea12e425886f309fe1d3c22586f50e2e11b439786ed0e932ea469c472f808e2c145e1818515e21b7a37ac44b09fe12e4258804706221d2437a872f1786061458286e915e304e45a04749802200243a4475b839e05723a7c4ff0e731ce43a046f3822e004400484d50e1a1bcc3a4c1770e9204223a6c3110e811d26023804517520572379c4d50de62f0c3a3c30f0dcd1cee3278cd68e730c44386472f88ca045c30d846f17861ba21f8c3390641086625e8d9883ab0fc40ea82188e4f15741e7471f82ce303218ac4c7193d0c0e18183150dc11c3e24a8c648e031094227453b827a1b7a29cc53b0a711bee08b874709aa134c39c46e78dd61354372444d8eb613543a044478e3a1354393434d8222056a08bc1170e9a1cbc37d809701220124022825704aa111c16381f50699111e024872f0df6011412a825705821c0422385770e91111e08b872f0df607f42234449897212ba223c74d069b0c443874117822e0124023834d09fe13343a7873b00962bc42238af3093e38dc3734117952a1c7c27f84cd0e9e1cec1a6804b0092113422481171c5e2d621a6c34d152a1c7a1a6c2f506991d3e2448c82869b13fc26680970096011c71b86e7152a2ec438f874f15f2127c046873b069a111c19f8afa95f32a5438f8bb1012e012c02382f1069a2be271bca95060e1c7a30fc61f0bb138d630486009c6716242af4e3181020a32717c49f0dcd1cbe18683050e1e0b2c38f461b888a1cbc39a84670e9901060ea861b008103c625e80f0868718241a1432980fa0ca265bc333196d384e25b8e129c1312f47044c3b897210ea341c4bf1875086629d868304312ad60328ab49c5b13e463b85f49c570b040fa82589c5306cc5df425f890e097a713c21b17c938962958d810cb9388e19885ea8f770c6c3dd4e218ade271261fc2b506ad164e2c98c3e977f109c0708431177e2f7270fc2a50c6538760dc84fa9c3701840938dc38916056a505cdc314ca15c45054dc38ace370a368c6d119552f1e2698bc68717024c04a85a883ff0e2c0ff40ad815a020a645c5fd1915308e6118b6d06aa2cda687cd8d1a1d30ce25e8c329b2f32d46cb4c819902063a70cc4cd0a251eae19e87aa986730cc04e4e178b0e16441374a8785160a3415d826e8d7b1af41888a869c2b081c6bd4d539aa624d2709c4df096138462c385609c1f0c1446a4e0d8bce16e2465c33f067a232a705c33d0641074607b81d081e30ccc078816b032d38260b584b09c0f0a7c15285609c0b0a7c1354e03807614aa6dbc1df1b6d302e6058145026e29e2067c0cf025138061b180189bff030c08d4dfd81ee056a4fac9f50672276a6fdc55f0aca07746fa4d0d86320c244424a2f9a1a28bc50d419d80d20fbc0ce4005867e00126fcc30d114934c61888d309bef0cf44f14849862221226fac5650b1a09aa6eac0f10031369e16a8da68bfb012404b85fc8197032c2b04da785ae00626cac2af04553646157823090bb0c4442e485786220c6442b4d7b85a20b3c00c47478e9e1d1c2678742917b1cdc233874287c30f8418888bc9a7f21dc269887898b7130c62d4d2982ea065a661c12705f932de07b82ec8843) (ReplayFast.packedGroup 6 0x30bc3408392989331242ec421999b625943d181bd18f623e419e80d501c2248410c882a9c8b30ec1c08bf08b03391c3d1894f0b0239144be8cdd1c8e1e8c4a785811c8a25f4725846519b6259423989411c9e1c4c1de83991b4d393e07e8383087d392e4bf8e4b1c9b39246884e4b99b62594716897e9c930cf416989209c8f160418d8c6b12f939163068abc8b03253c722896d17a625f44bd897f19b6259472389750e7a16045cb8473188a2502723c39f0a8614fc15785a89c8b15bc4bd4ddf86e210ea462c97b0ae615c45f888c51b5624c22d4c4050b5136ae0fc8d1499b7336c20889309893153c363896c892312446244cdb8836315e2b8897a9893312464c8dab18d92d6e243846094cb0c6c4be4a5d81ce06022c2ccdb05fe0c444eb457f8afe297c2c28a648aff15fc2c08a5c94d3315c6ef457d94c629ac2be8a6880c7018c01e80a116b5390e2cb855e9c83034416e4e3f8aca157c15585aa9b5736ac2894e3d82ce0c8271dc0f702bd38e618688529c6f13b46294e2f88ce387e2e48df989aa38b263dc46718f535262338d489b6f253c4908d99867a30126bac2d705aa353a6b6c5150b9a16f25edcbdb158f1b54539c66b064100065668acb157229cc5618001158d35a6006801302151b3604981c8855b1b343014165855a0d1a034c06902c910060e78093068d0e8e1cc83831b4d044e08984b286f30de42974055844a330c09382d308ba117c5f48401074602746d382a300aa00b41274d67844a0b4c66185410b220d2a31bc48b0c6d350e2c48e349a1f343c6a14d398492276a646c4d3191a12a267cc01704d609b41558c8698df2cbc2938b3a898318442604a358c2231ba50cc5890c011e1e30482bd0f0d284e2c38c1c8b1716342c5438987122e3a016c037005a056a41ec015001e04223f9c0e101c6209a3ebc7d7107a037c49d47d781c2038c41247318e621f5c23b847914251f8e02482af1acd1f6e3f987da8faf1cc451a873108ea28623e9c7d30fee1f7c23387e88fa71f4c3f187d68fa711cc3e9473d92ea152c4bd47198e321cf21c6c48108790de61bc838d1af5339e25d8e2288870dec2214ce58aa62282665c3c50ac9302e00c83750e6d29b6263807907120fa24facc0b027e053453647ab8f560cfc4fa4c21854a3082660c5a30b560ffc2b24cbf89360b2c04b455d8aba0a4a650c11502b1327e0f2826e993715742a04c8b97a621d262cc0bb0d4902de02280b68df70f7437d4c1f866a01cc0cc43f787ee02723b3c2c5017209623b2c7650ece11cc3b647f992d60c3c3fc4bc397860c3c18d8934981b339c4b94bc988ee11e450e4b9985822bca4f7c48b193527464f7833913a1262e4e5833913d9236e19f833d1311235e19f833d1315232e46588d70672236a4facb990f55148e291822e8f571eac3e0473d8e7a2a1409e8aea8e7b053439e47e1829a2a0a2d2c24913e9148e2d282588a431484291476f8ede1f825e1c7d106221e525dec63f0c6205021fbc3f7184d2ee6188886280070284001486580620442418c0390221205618888648edf1dbc6ba8830841736dc105475d902a1d72253c4271792129a40ac1bd036620523aec77b03721d724f2c0d302dd1bde4d5833913c914de703858d0b7114ce29986f70a6d2eb60dc8bdc9717163c5a0853e970f109423484308e472e2c3914b5d89862ffa5acc38102312d061d3852a8c2f089412b416587d632820b1c16302ca185a23dc47b08bd06fe0bd81be965708942a14af983ea32da14bc01502de0a5a058c28b01620202579c33103ea0a12578c48b18b12a7654e87fe95770c6c188879e95631524401411d862237e2061c0c302392a762b7880a952f15bc4c046b78ade1e921f2c0b307ca1ada50fc231049d25e62778c268fb7287c23c87da8fe711cc23b87f2907f20fc071882e91cb11cc23b87f4917b15d44cf4891855e095a3c4c57512691e1e2ca85b88ec30af411082568eb715d444a474f883e307a3a6c30d12e11d262cb85608e8f0afc1464643866a190a3a1c0cd00311a562cb853e870f13141c3843a8c77101470f40a98b2e1502047c03d01520a4404743bd824e117a1b6c5c90d2a17d20ddc4250b92301426a84670d2902b61ae83bd0c760db2014c0290159068e18e83ef0ab6068c0dd87c68e73326425f847b007210ea18fc341063d1cde26384408e67161c2af472f8eda0c243b04443898a110a395c0bd0a251c8e54e8abf02f62b0a38cc13b0292052c53c411b818e046a386c1e504d51c2e0f28bb68e0f123c66546fb87e635b237bc143035a14cc39946f5802e005416e420f805a083a379c79d0f3213543d441e183c20a9c11446eb80562eb2372c3c5052d160e25b84e30961135e2c184d70be11aee064812c8d1b0c2418889028ccb049c0ae461b81fe0bb22abc4cf09f514ee0fe852c8a7303fc24a843e8a4314843c484730f0d148e47488f108ea1e3a290c47908ee2392226c3cb095d112e5c9825087bf00ec700430389da0712180cbbd095108f62b888908397273c17f8978830b0a9c04e410f81660fcc1ef8081001e0f3204cc5890b71025e04b801d0e9a06140878098831316242b04185803a025c04c81170c360c4418687350dfa0614023804501aa05540d6863514ea0da429587530ade15d43ac84130e590616024804518fa)))) (q (q (ReplayFast.packedGroup 6 0x60671b8c630dca28ac525884713e6260c0b081b901ce0fc461c81808bef17dc26686a88bef17dc36a866b0ff6201c1e28bf105fe21ae4e3856913a5201e4ce82ff12651fee25981611c16248c17f898c8bef31cc4ce89c7131a15a419e89d30bee0f142bd855e8f9f1f3c3fe8569100d1f3660887cc8f9f15bc2b387fa8f9b081419885e90bce11fc08c837117861bec16a876a8eff1f342b787ce8ed71a346ae46fb89020e343a580fc8cf317f46d342058bd219e45ac820488b71fd40dc876a886b2e4c11882af0ac108162f3865b0cf215c42b582050df6119419a8331065a116c2328981128611cc4b38e1309be10d237dc2050cf215c42b583110df6344c69946fb88ca116e22d84eb0bd213b426f8a6f0d7e0cd419685e7083e16e42c5877f186212cc37d852a8eff116c27584ed09be29bc35f85e70b72107c04e82af0b160cd40e785e9066a0cb4689852b07661bec089815913ea08e43bf445b866a0cb42f484b1086b30c422d852a845f0c344444205845e0c44102422f8cf2344c19a8679040a08bc44f88190a5a14ac07381e706d210d4231cc9705c508be18682058cf215c42b583310bce048c23189810e2e344c435852d0a5609f410283730a6e32746d3822f076608e2231c6790ad60cc409185710bce17a4196833510ce0cc4689846309be13ac671852b0a6e107c1d88a6f0139118e2f4832d066a12c4618846308ba0ea4295486793ca334233dc31b0f4919e633d83310f46122c33c482b99d225ba3d1c5e70cb51d5e6dd896e8e9f1d3c431830f0ef91d3e18b830d0f3d114e2298c3109611cf646d898a8cf7179c19885750ae219ec356c96f06220c3c52b8abd0ff919ee35684eb0662137c2768a6f0d7e15d42b58db90e76179c33d85b88e771d5c091471399ae1bae61c8e0a8dc7382c073873b0cdd1ab62f48335065a1aa625886819862117233dc41f0b1519e62ba863395761ffc187897089df33d448f440389de100a2d9c1e5180e0a4c2a0458182de12ca0b9c0d302e512462d985d113b503f607780fd003106fe0cd81be852f12fc248408f87820a5a033c067011d086e10d8be489f712547274459817e3082228c4c51bd505460a886ea877b12041de41858092061210dcb9b04350fde42a886c8727305c6a04037806e2f320dfc0a3037d068615086328237068408d435b985604ba10cc89b0aa62892091c67912f6048c10c897906b60fdc4be87131c4e25d42a688670f0e2f6210cc3f712fa08642668393180616043d1812306b619e44bd83f712fa1c4c71389750a9212544b68c5f01de389210cc67912f6048c30487130d0217fa091c3f712fa336c4b2897f0432048c26a8451129d048e1fb897d06b6175c4bf812319b6259427d83f712fa16fc3548a33061217d4724891086b70fdc4be8cdb12ca11644a7846d0cf625fc26a835a8cf719e44bd860907ee25f422c894f0b86336c4b2846d02462ecc266860307ee25f466e812319b625941fb897d08b2253c23685c31766133433c897b0e260d14613867a88b30fdc4be86ad0cf225ec22c897f12f21c4c1848911068a19ee33d809c8d5b11644bf867912f61c4c71a8681883e164a33dc679083e25ea22cc3f712fa17b410c84518612244418d8c510f450d6e1fb897d0246336c4b28cab0d921a9c27d41238cf225ec091896d0aea104c498412399b625940dc882b037a1e8c0918941098e03e424a8c5c8247048c4a7867912f6336c4b281b910560fdc4be842b07261354267897f12b612f45c4833506b5048e33c897b08a219ec22c897502461b243538cdb12ca06f43d18bd7091625e430485ff08ba16543a744518cf611644ba81230d8228cc66d8965037a1e8c0dc882b0d0219ac1fb897d12fe08642458d71122234445e3895b097a311c22884b088b3336c4b281bd0f4619e44bd83f712fa1c4c7138219073e122c22c46818cf6336c4b281bd0f4619e44bd83f712fa1c4c36186d50612048c48889751c4e25fc60183511ace33ba33dccdb12ca06e441581bd0f460fdc4be846d08e637a44a741238cf60fdc4be83091222336c4b281b9105606f43d181ad0e26153443380611c4a03b409181548cf719e44bd83f712fa1c4c6558cad12fe389c4ba467987ee16bc4628c028b0329941fbc5dd0c1a0fda28ecc771c39135e28a851d0cf51146371892087ef0fdc4bd444f899a2eca1fbcbf10ae21b1c49843939282253c21285c319b6259423985d30e260c6c60183090f4624441c984fb0d561ab434486c50cf22e1c2ec8451089e035408a839100c2055405e83f70ec2303a1fbcb2b0e790e4e2e98c03118a336c4b28351129e250438983930136025471783f712fd0e4e38985d30636300c18487a3122201843b08bd886b7104c6a24219899a25fc2df8cdb12ca160422284f104320d6c232846d17a225f21adc58119b61114278821906b62444184830712fa37443d1435b8b02336c4b2897f088a13c41ad85f50db21a9c16989211c3a20ac25e86d50cd6382c0b08da486b739344bf4219888a25fc66d896512f60e4c10c897d18ae0c24498891118921b0451982d31b6d08664bf835b093e124c10c894086b70e4c4bd8cdb12ca25fc722835b12810e4e66d896508ca119c722894086b7109427c8e2d0d561ab435486890cf228cc63e8a7508a2113c6df84d706b6) (ReplayFast.packedGroup 6 0x1a403681d700c6046c5828a9f14f2028401040638c7e191c31886730282018c5bf40a3890e11841fa8c83013901c600085e7090e001c1968d710d9d01965b88b6f00ca2bda021c0010bce121c2f480070e560cb4021845d024e1964359834880d32dac57a8065834a01a2021c001090e17a42f380070a2604cc27b8157088a0cd4021810f04f60d3c032406d969e2bbc034c4a507da2d8408d406796d22d3458181d7177a046a032cb7f16fa2d8c0d284a507da137435086a30c82019c08d8a8f15ae2bea021c0010bce121c2f480070a26058409984f702ae1114138834f16fe06940218afb08c2046c011864716fa19cc031c4a507da1372021caad0266049c0a78153154e2a3c122806c807f12941c9403d83d607dc00c403789b2018a011c4110a21008603284a507da374c55a803d14f1001e0118001090e139c2838021000e00dc01f8355155500fe1968bf306a22ab201bc001090e008c2838335066200dc2088c34800f01940998157088a0cd419882711552043c13d828305020f9459f8b33165e2cd459d81d70482009c1ae8037008621940a880c115d600fc003811a808701940ac8ac308ae03141708b3d0ca6010c30a403782ba057c09288648043141c27284e7099a008c000848709ee0cd4198802102b2057401580cd0221008619885e70bb601ac0ab832d02c204cc19a85e904e2049c09283491a3e05b41c98021006e05f439184a710620eec1ed83e90ed500de119804704e201b454280b9013a0ae4611402182f6066c05181bf04c21944010862d094e0f6c03840238002121c19a8331065a179c64c829718da03bc1f28023008e049c37a847f01fa00dc0f282870c56013615c816c8047121c63685e7052e141c1d9815c803705ec0364001866a0cc4241800118da0e9c64c87390212032423d400180361d8c2418157066a0cc41968271021a17dc27281710002011c22b8023157e2b5403280430a0e1c8c561810f04f60a0c14083e503362b645648ac515962b4c1f5835f0522075c01380ab02c618e2011c32d066a05c4198810d0bda01040638167164e008c3668ae3009a0d2c553402380860cb419883350082031c0b38171021a1c8c087827b05060a04059809d051e2c445948b1b16322c54055802303ae03640d780d700d1036602180d90f2e06c406d806881b3010c06c81b100d1031e3eb87d501ce1e6a000c32d02ae0cd40b88331021a006c2f6876309061114000834917d20d2c32b82a305de072414782b10e46043c2b180c70082037c0b381790fae1fac5998b450ab62cfa063cac3157e2ae45658add15b201940cd80c701560fbc09040018bee139400d85ed0ec6120c000404d867a010602680e30f2500061968157066a05c4198810d088a2e8c391810f04f60a0c14083e50166000404e828f00820abc2b1813515862afc5668ab915ba2b1456c8ac9007e075c0d1413581be05e459b8b3f16662d1418e855b009a1f1a06fcb1115ca2ca458d8b2d026a0672020c0df00822c445728b2116322c5458d8b17026a08d40d3404180ca05e40628aeb166e2cfc5978b3516762cc401f835d00460bdc11a804081bf2b0c566835315950006086804500921b74000404d81be038448c401b89060cd42f485e70a3a1dbc3b1848302ae111419a8331065a139c0b888390f9620fc0d987ef02ce006c636810d07ba2afa00dc1b707660f945408723154a006c01c810901820324572823b15b6189c186804c907f1f2c2418839065a055c19a817109ce1dbc3b1883f16211f2e19684e70f961dba41cc157065a139c19a876f0ec6120c0e480bb10721f2e18787ca9073139c366834b02e220e4590883f82ce371a41ccdc702ce0d3c58d476f8ec6120c0ab833506620cb42fb84e702e225843d489270366059c2838b108bef120c2fb476389060cd419885e70d53176c4034679835a386232dc31b12bd17de19a85e90bce147639581c90a2513ae275883f01c2037c4a244eb8fbe1db407387a687bb037c3b74205924a0c3c3e441578bce196c0ab41818ade24ca0abc3dd065a0cd40c0851d040a0cc40ab8bc30916049c22f8399024e19e4016852c82af1d8c35483dd0bee13ac26f832d066a14742f485e71072122c537845f0d7e16e457e841f075a055c2c58d47022520e61ee820506622f0a3b1c3dd03020814198812717851aa61ee820506621d8a1eec5e7065a0cc419a84130bd2279425986e507ba14ac35446ad862233fa354c6a917e21ab42b48cae900f32f4403831b105d201e1878cbc8e9b1d3445947fb8ff615bc3a747fb8ff61e0418788688ff70c3418b87a48f9b0c4442c47c392c606e441447638ec615bc499831114191d8e503873b862224ba354c56f0ace1cea2fbc335065a17a44f284b08a3b17a443344898a3a31ca0c0c3310bee06042448d968bef122c0c040e38bee20e407187628bef039c06f87c28303179c1988205030217dc2ed8dab02d9060635483350bd20cb419882050f9a104c0c046e385fe0c2449246a98bce0cc410285f78bb61daa0c0c1810ade159c2fb86a9132e0bfc49746a98d520f146b18bf08d5312bc2598c29099a0584354890d134a20d44c486e313791aa663986d50cd6300417f891e8bef219c6e58972830317dc3548181138e27642b48e3713a51aa64338a0e830306044338d2714cd)) (q (ReplayFast.packedGroup 6 0x2464239806e808300dc00081570662174c00385e906120104485890903722f74326868b00ca347c6088b59120615d4486406588e62f02020c319091600dc000815706620cd42e98007016a031c020864b17ba217c030866515fa3142020c331066a17a402180ab008201941c28da680cb055c1988d0b10b6030c42f40418bd20cc419a8043006e00040ab8041018624fc0598575082624a2020c6ab12ae01940208e1c818f122c0d681b90cca018443040c3884e00dc0b3800717ba192434b8041095102d6093848b016a0562059c93f00e315bc4a14043871a046427d8070806f000419883350ba617a441386ed006e11e4239875f10460464184802307460ef201bc331066a33f419a833119be0cc419a85d3100e00dc0ab8335066220940008827000e17a4021882300df18d45e04043877a0e9c08c403786620cd40008827035a06f43af8021824e27ba003c5d300020cd419880d5062200dc0108043000e201c18c8e1b1021010e06a85d3028e01bc23980430f2d001e010800106620c442e980d5000e050c0dc806f81661e72003c021006e055c19883350622001c06a831900de031c0b380c280df0c6418d802102ae0cc418880d500de1e6c061ce1b10bd01be18c831b004200dc18880d5066201bc3cb8e1b10b502ce70d886080df008405980e5084e03bc18c831b004200dc198800106220c240ab8335065a179c0e6806f021a323426684d118d2180c0b88b110186188402983b714f9030e222867f0c7a030c56f845505f62c3c1ca8b0881df00040ab8335065a03bc0e68171162504366d88cfb1c3903be01080b38002055c19a80d5065a049c0b880b3016b073c05a8dc28167122c58840a58caa07a2037c93d0fe61e72032c95708e624ea010c0370002055c19883350622174c003830901aa242c4828909103a1c1423981b901c2109c0b38791191a245c245800102ae0cd4198832d0bce05b457884010c02180c0e7863b01260082021ce1b1a6101062668c50806f17a406a8de6800f17a406a8007071a0cb41988ccc800f0cc41968311066a207c0208309006e035470d88568003055c19a8331065a09c40008043045a001c03280b30612035464c83390bce17a423280ef069205c417f898512be20bc38a89450b9603940b38067085a300426684db09b22c74338866b0a262e841f286db0cea06b458f8aa3048e0d5c1ed80a5052a01ba059c00700ca179c2f4832d0002119402180ef045a055c19a833101660bfc4c2895f105e059c600866f0ce2193c36d80db0cf231ca059c309000d0196003832d045a0cc437140078662010c196833502ae000411680070bce03bc534833d021a13340328311106e26e40b380b31c150196484881d00ca2452086c33d0bce17a423280ef0692144c0d6810d01aa3264087802301ce347a087c909103a24540b38171161904361c980d9004503be27382ac81c71a7c3388e0a816719bc338869d0db634d425440a38672019a021c41b00021194051804318da0e9c1de406381aa386a021c0a30002119419a83310086013616b80b28087028c000846501c6139c27281c70086049c22f815b00c60132071c0a3024e0004232845c81b7257c5ee882e81af159c09140a38002119419a83310bd2179c11680a30a3a139c21040a386620cd40ab8001014608b406b833d01b613ac2fb84cd100e2f6c063c167018d036e0518331066a055c000822d01ae11942f485e701b6133428e40db867a03bc08680e308ee036c411410d92be20bc3d381b301b103be188830f0fbe1db43f68167084e037e1808e0a81af11942f387391932035408480c908ba133406b80df06220c3c4058571153a0e1c3e840df867a037c3d380e38ebe01943cd40df88ca1aa406dc1b30cb603660b386eb17b9035e3418420818b098c2b140ab802a003c08840a38002119419a8331065a179c2ed80a1024e028c05580c180120044022834c81570004232832d0662179c2ed80a101560cd4051812705ae117422f84e709ca02cc021804d02b502ce09381590cca00ac08840ab838e02e433240a38e723264636874b00e10286666820480e30b5c0848da706c20ef2036c59b0abd01a66bf8d4e80cf059c2138301064101960b38bda80c7049c025845e809b0e6402b8da680870cb42fe83350662010c5f9865705ae2194667828680870cd41988cc305ae06144328ccf007f06841434037920220cc0738986804735cc40e400792020c444c74001865a055c19a800102e20cc42f485e7000e008c24385db007e2bf401b86cf184a2c845348249067a0cfc1888900807f121c12f8b1117e60d44590403795fa35c2011c007065a055c19a800102e2121c58d8023024e0d545888afd08b9008e0008487000e0cb40ab833502e22c6c2f3834f06aa2c845888afd0d9d0086196833502e20d1c58d834f1641001e00084870266055c19a83310bd2179c003872b0a26320c0218071184a008409381530bb600fc0118b7116da2dbc54581ab021e2fdc0b6839314d22aac1478233006d00fe2f38001090e001c01085db024e010c0ab8331004600fc5b840238bce000424380070042176c0938cb306620132010c071008600042f384870bd2001c395813309ee055c222827108c2008c0328277050209f4051828f00c60eb4010406380ce2df2010c1610352) (q (ReplayFast.packedGroup 6 0x12e0d281bf197e06940df801d06220b2c04b80c117c6187438483810aea1c4200ec1a5003a06c43ac804b037e025c24d80c117c615c4396404b803a06940258047035e06ac3a0848b011a06a40d98da2835f00740db41ab803a06c43ac81a50356119424a849b0e6a045c21281af036a031c2b98702835f012402282b3056a093c0fa8702835700740d88759034a012402380451b46057406a80ff035a1cd421281ab035e30fc1ab8703056607d412741b1803a07240d88740839306940dfc04b008e122c22f41b381ee2bf20d8c445036200740d981b78dfa0c141658724836701240228e2b036609520dac01d034a06ac06a80f708622d7c347867706ad06c620d8096834b00740d281b106360c3c165871683671c0c0fe85770ea506c600e81a50dd20c4416586de835f012c02286750d1210cc1b483b883570124023833705fa1c9419c82cd0e5106a6023804509160572060c047008a03040ae41a78c22388a082c1050e6d03060e180c0834b0694184831b0dc1069639283070dd1007654a8bb109322f4c08b84ff088e007418386e6803b2f4c00e8091008e011424f8dfd06b5007624c8bd30039068e28d84d68343066c501419d8a86078c29f419b8abe1594155870c83070aa464f417d8702124c2ed85e5087505ee0ed852c82f3063c16c817482e315bc2ba8a0c82c70e6c29f41598612212a0abc7310fa5054e0a98309060a22920a9c875063226c2044c1db04960ecc10782cb04520abc04483ad0a7d02261d9824b03b60224165820e82a305444e4831910f50546184814f860a22ca0a2c9d7067227c20a0c46908e6228209ac9d7024b0c1445c4121847e0be2053c243014d01b60368e3e823f0c4433d411b90160c3c4c04119942e292451e8467145104465c9824e821f09942b040ef97261582072c13d026e29c206dcab7028a29da063c33103ea0bb2061c3ff0e4d02be022802b0e8500be017838e815b23dc2b788fc8143028405687bf08d21ec2056c46b08ee26c2050c7af134211c44d4409f94c629ac2a38a5a8133063c14e8bec80df21e4441847310e501ae2bf857c80c7182404c404d809a281c2bc88f6809b15dc2ba88e2808323ec6b5403f866a010441d8413066a211419a803f06620cd44178041107636ac69e4041866a0cc441785751086344c69e403f8ade210a01bc4950885001e24a8be280031e8c19a8007000200fc422856f0ae2210c41d804106fa00da020c7a30002001c19a803f108a15bc4218063009900fe19a87a3000e0004026803f10860104031c1f91a7901063d18007066a000401f852d108500fe3d18335000e00042ba8413107500de2b7852f108500060008007066a055c3d1804d06620cb42f485e7007e27a451f8167061e36343fb8037144636a407380410cda19bc345864f0d3a10cc0c18ae706d20f6403583bb07d22802020c1670642382c19b8351149a180c5ee84cd1b82192201fc00702ae1e8c026803f1af2055c3d18007007e01046898a408083001c0ab87a3007e15d44fe84130ade290a01fc03f02ce01043d1800706620cb403189e10aea344c27740638f46001c19684131b5627c42b789ea808300fc0b3804d000e1e8c196822e807f013403180e70372001c0ab87a306620cb42f38a5d0c9a1924331868b0d2e19a417f806f066e0c3c01f8d791b62189426680410c0633aa020c2e300820c9201fc32d0662055c003804d0f4606e403180e714ba193434586490d2e19a417f806f007e34e404f8bc11b62189423284cd1ae2203a04fc9e70e26291201fc5e7065a0cc419a8157000e01343d181b900c6039c52e864d0d16192434b86690cc60bfc03783370856180430184cd080a36c43a289e70fda26e417183251986079c12d822100220274057803e80df0c8405089e7131e2f046d88465099a35c2031c1b9000e055c3d1804d06620cb403780ad1436278c0b3830f0fbe347c04f83210cde193c0318bac816b171c26985f4813f0cb419a8157000e1e8c3ef8171024e0bbc4f18735046611142f38337069e0cec6fb8cc3145a08843008603080a027404f82bf00b62c2c5708a7f015e047c5508adb192902b600387a3009a17a40568b5918220bfc059c8bd139102b62f48331066a00dc6f3811907062eba037c3350f460cc42f4806f0d7a00dc0b6406f800e1e8c198866680cb06d4032404d8f460132032c475177d0136000815706620cd4003832d0bd220bc4b4895f124a06e40b3806500de001c1988001066a20bc4b481b900ca0132037c64b0d32036c6d880d51bce2512032c331000213342f3800702ae257c4b484d3130a17fc0328589024615ac209893480cb0cc400084cd0bce001c0ab895f12d2134c4c28603066e0cd441781b900ca19d41ab8981056e15bc689897080cb0cc41968925066a20bc0b38a72809b1aac27e40438ade1612020c4271b622b9c21984d10ab20f5c29480270159001e1888006806f11f43a580428023122c0264009871a12041de80fd06c210ea003c31b006e00040ab8331066a174c003832d0bd200243c98d970f361e7436f816719ae193434580650f2e01040088039023101062f48de6802320f46d3400980020cc419a8041001200440228047175205540ae84810221010601b800102ae0cc419a8007065a17a4020891d12360c240dc89010086) (ReplayFast.packedGroup 6 0x103e04e8591044615021aac08d0885097e1608b9903ea112a129c2c10662094c5cc415387b6054c689815304be0d5426e4253972607d4129435587b60d54207842086ab0b34210425f82a601841ed81b11c5637bc6ec4219801a07ac718415387b6054c046840082a7054c10d844282a706c4275841b09fa1004166844d02a606c42e981510aa60c2443c415388c60d540d885d302a2054c60286d50a4a15a43448a750431079e30481e704bd13f620082070362110c1cf819c89ef235c4e844ef8a46095a275c2071b59097e12f85b886bb28c41ae44478b82111a221c1b108850e163ed8549070911fe03080f708fe320226ec1b106120c6c3dc44438ba6110a26dc3090622243a221c151036215242a9844287b7104c26d832504960b441ed44db83620c2418c84da870b2f241c244db90fe15b442544d9820a0e0e1c183710481135e18a8cb489a30c243e044bb820207ec12044a99c123622253c36b0d6912960d88854891b018471d447f81ee2bc223dc2d11be5040619982ed0202090223cc30908ef11dc467856911a111de2b68577138911d639e8577119511c607f870e88c706c439e84710aa6118c19c888488e306c400285530e7911360d883090899118e445855313d9118617682cf033a0e6c0794211805a084222bc311117d113644285531395111e2e185c5135d110e184887c87af0f5c142443382263192218c309196110b60fe8cb68857120426281170df510860d88cb4883b05d427182ac88330b34207c5b31731102e18d87b6880306c46d642539aaa094a1bbc3770a550fee15f805b04b10f362ce83cc8457323c1154199849206621a2c34505f50fb63ed854b07d90fd60938b5a868b0d142ca8e3487df15e449943ed91ca288423c87dc87d717a4220422b84560a8414243578126026c211414182820d5a1f2cd0b058207e41d9825887bf09f42b043dd991e36542b042078a5a081c295837304810be626a82f914e90f6e1888d4487b303340ad41b1850606c21ebc03305110eee26a8e1c87471064204809c86f302540e743258826280a180c3791a85089e24a8c65064a30ea0d8c22703620c021b6c4d5084a0db463a8c7901aa045453d43858fe211cc3ec422783621524113831105961e820d8c1b1071a0e121cac31112990e3603083878ec20bea1c2c22705960e1415b854d17710e162a4855310290e0621e83b10881044e25c811280bb017404e422783620e040d882fb044e15021c0c59105f50de61a282fa86bf15a460142fb881a0bea1aac35506ae154c1aeca1514390d5e44b846d11310d56518846908e633921a9c345013903ce08380f2867717942dc42fb883e0272081c0f9020506c60d882fb06220b2c6f842fb8362153c17d8311059619ea17dc2fb044a378c03082d704aa08ec01e81b10a9e0c44196c577118d0bde241806103861992170c1270c6d06c60d882e081e703cc00c41b185ee06c417d432586e203f20d8c1b10602378c112806105ae185c12a803d064a10741634325854a150217bc54b05ed0b6607a823e83630b6416581b106390be63448c4a83630b2c2e9833b05a6152c17c82b7157608946f1806104aa0c940d882d7007a23ca192cabb00c2185c112832d1bda0c945f982fd022a0c54188833d129606ec49f434f8622252a1a6c31110510be616982f886770c442a843258916015217cc2cb05f20c92196c311123d0c961888bf0863b0c444b742f985f20bee2e983110596154217cc2d905c20be417d430185962aea17dc2cb0a9617542eb82b705f60c443e1891f12e6252c19e84d518f10bee1128db285f3152c0d882f786220b2c4b542ef884a039c231843085c30c44165896e821b059c08642d985963772164c0a904261d2215bc31112d50ad61a08bc702ce2b1a159c3cb0abd0ac670984df0d01065e2648196853f16642cd809c853b166465d83fb0abd0a661998b22852b0a546a14297899e10a45dd42958e160622148c2b9057e0272147c3310c360804228824084c3024c0e74103820609820d9c33500fa34a200ec3350365002600e8008807b007401e40fd803a03f2034c01d00d10a0e00e8d74850300741bc4055803a015213ec01d0b1509ee00e8bf684ef00741ef4261803a302a12fc01d0b25092e00e8e24849300742464247803a30ca122c01d1c01090e00e8e14848300746bd423f803a369a11dc01d1bc908d600e8d02845f007432e420f803a21ba102c01d0531079e00e86be83cb0074571409d803a02720f1c01d0815006600e8018839300741a1840e837f1624576410d899e04320dbc2cf1a862edc0c441b587761cca0cbc33500fa0ca40cb83bb1b1506ce03e828a8363089405441af803a113400c41ab8622048a0d4c5971839069625d85ea82ef11b45d9411786ea2f82060c01d0202375205dc01d008e0aec16184090139025e05d829f05910246068812a811b080c296404b897e2ffa024c4b90881011e19a807d0519011619f8c7a803b069400e830906320c4402587050df201143778cb715f207f437f85770e410116025801d061206941888705011a1c6c023804502ee0124232849b0916045c5d4871d0372055421280d50c6a10c2024c01d0612012c0d283110e0a05dc18c86f90122011c0228048811b125407f8da28093368c0ae81cf0092011412a82eb0a15))))) (q (q (q (ReplayFast.packedGroup 6 0xedc23e86bb086e02dc249826f03ea16dc12b82130afa17ac2d885608afb0d240e6800d0c3a1694308448f85d210ee1c1843e84df0e0c05b81f505d207f45c78590817f0d243d5862a816f0b3c05f8be3087635642308383017e10ec1668c4505da041c28d86bb091e2f8c61a805f059e355c14580f3057202dc13783970afa0d9a247c1cd17c61c64316443b817e3114247838317c610ec2f28a030c2b14dc17d448f97c6164205fc2ed091e124c21b80bf0c2a0b042098d568c2b184c71144918fee1fa440784911bf102fe1768437076e185412c80bf04aa096415082c68c631ef42b787b68c5b1dfc2b885750ff90d062b78575133a283c1a089de8c5719f454d872e829b053457d813d151d053609f814d14ed189e16682cf03ea135c137828a8c3b00343c7856d101118562db82588c2318440a4813b14ed1846574813d1505180e16685fd848233e42a54217842e1cba2fbc7ff06121eda2ebc4dd009917566fa855e8b8b0c6c18388368b670d240e687ab1672116c2b784fe8b5b0b1c50f45a795fe04ec59c41138796044a033c067144d01962b9856f0f16236447388ed11de019440d454b8b2a090223fc39b08fe058a200c4010a96153c52842f586ae0bd2135c26b05e9166e241851a8b2b0f0c2b245939b4a12c21d6c05f053e0eb22c8c5910ae615c42b788dc8b23164447a8579140916462ba857711c1162e4228a29148627c44058065149115fe2b9857714ad15f61e384228acf0fe4644455b8ae615dc3fe45358202080412044f188ee0d8c12044c589e22e321f4c4c507d113f61e1824085eb33042b042f3855609aa178c2f305ea0bc457d42f385e62d4a085c015001e042a23ccc1505d911de01c803b05d9019e42189eb00ce2902234c0bd0845110e1cf847a8833294c2a28a0a84bf3314101825389fa0bb2006c535001a0c2412f855a801b097c1848535001a13ac129831910fe11dc23c8442801b0c2412f8469001a14d418c851110fd003618484770612097c4df825309d611a429a8037134e11cc006831910fe031c20c82cd01f6273412085c1195a321404786c10c32109c4da44698612097c23485350ab70c6429d887e88d3097c184846889d70c2412f825309d6357c18c842d10fd13ae184825f09d638844e944eb84be0c242758413133513ae184825f04a615d44e28535085a13aa29ac25f1abd11a64e285751335097e29a84690612156c29a808d08d1020612f8081150d14d629a84111ab511a629a830908d2105c2214559863221e229ac5670a6a15642a283090ab70c642b6853b109515661848477061215642b489bc8ab3094c18485670a6a15642e9856902a2156c0638af9059a1b0c06a80fb106a26243258bad0482023c4d945598a6a15642b345358612174c2be856d0a6a115a2bec5691bb1159e2348d5b06120c642b5853b10e111a618484688ab70c2400685d302a2156c20c8cad1385156e6bb89a488d315a4234455984a600de07f8036851f03fc1474555896e2ffa2a9c4730a0115462128c40881f2f0432f80d5081d15161018daf19da090229cc1c1183d14d6689816c8393184427381c90559144e1018cb68983059c1f84219843224e4236893c88f30cc406382cd03ea0b0426080fb051a097c04042c380c238aa140c2030501069e25b81a684a7094c42a4097808e025c00e425f81260b0c64f828484a70c243dd830904a632d4289851108f2094e65a808d04a632d420c825e8a4b182437845238c12388a28ec47d0a3711ec1cc82408a2715b42b588cc8a2307f468a44db854208c2248c5c30921029e00f80a6864f02f43584183864e060a0e5c4db0395090e1218100843f087c12a444390d615bc22144ff9a761da40de884089fb00e460a448d8ade10c220cc48d05961064689825384a615bc2b38d2489af088c15c824e80eb01d43a3449b83ea0cc406382cf094a305403d828d09360a2a252c01d008e126e15c826e891b14ec165847888c3118430e437f86de0dfc120448589760dd4082423b81e608ec1764389859e03cc1c4824088ff0fe46ce40a1861202821dfc3bf1b3911861b880f30e0d103e1b4819683cf16a46c4400d801a103c2aa81e708c111a62b5899688c30c2420781b10a9e110e2b389c48843092423f41f98936070c24641e78d8e14b40f381f911bd103e00681b1061221ac00681b10ba616140d8800d0a762e42200ca590a9229821edc50501390d561b784ba84ff09fc63f428785a208ba114cab10ff905ee157817b0451094e184886a847b08f421089a2847b11cc23689a0843311cc234894883cf159c11e4153984a169c359405196f22a3c5c18b47155a2df400f853500a104260af80c902b900360a9800d09b206c41ed840f001a0d542098252801b10040a981b109ae104c1ed82c1081e054c0d88219001a07dc0f581e70bd204220f3c3db081e0b042098219083e10341eb81e70b590036221825117260abc1438231001a121210cc3db0826103c20f82c102a606c419d8e0d088608640fb8109821203341c0440f87b6054c20784fd0662118410084a504820dc429c44618362118227ec40f0801042627b810900320dc422044f7892a10f424a8ddf01f9103e206841f081d118e2a484f6889b0b040fa8b99180e0942221c25117260a12210c46913590eb61d680890a89) (ReplayFast.packedGroup 6 0x11dc1c780170bc20ed4158825504b20abc08a82bf053e324208ac19b07160b1a085c5a31c7e026c1354095812602542d5401b804e006c57c8073085a068200dc10b03ea0b3c00d82c11732385c225401b8036042c0fa80310766159c12c410b804e01cc0cd80b0820b0d9c25d405f854a0b1a018c3f900bd006e1a480730af6009c11984bb002e0054082827103ea031c14c8367094208bc1da82b104aa135c12c8e2b042a0afc3098247029a388c13c81870316057400d810b031a00c408a86110c59063620a89d6806300c4183880e821710c4085830b0815006e00d81499522052459c415d8e7a12342d24105804e01cc1cf80170baa02c62758d6480e7009c0398af90976003c1ff80610162041422c841f0fc6095a082c3ff020902c657c85430446319c2104073816207d401384bb002e15741ff828b050a01cc15c809c829b0a2c0c68e22820b0d5c2d540b7816e1eaa058c02709760d8c1ff80b100be16c420f85eb097a09f41e8405f8846017c1dc40b1804e12ec00780b1095a0edc633832708b20964174818e8163009c25d8363020a02c42508c6b073d04864fd8575147102c601384bb002a3622018c5cb024200c202dc05b038e0572018c5f30be236142698d211381009e166814d011a00c45048027082205340fa8d59029a07d41388349006204cc16f823300c202c400685a503d207ec23f8240816300c4030814d03ea0b3c05882b083af0d941cb8e3e816300c40a681f503f609040b183fb053d006e5928b391522006c557408181620a12013c14d00620b0c01881fb029a020412082cf03ea09c41a4813305be08cc3098e2300c20dbc11b800d03fa16940b1806b16962ddc549802703ad08de1b784fd06ce0e5c1cd8e3e83fb168c149828505160ae41f18c1307420d9a0f4c06b0b462d2c549801f03af014c311865503d208dc0eb8b5717262d9a040c031029a07d40fe82cf03f6020464841fd829a07d46ac81fc822330d408841fd806207ec0a6824103ea186c3098e2309960f2c2af81fd1c7e101461684b483fb157c2cc8c89194505360fe841b029907f601881fb073e094c0fe8daf0481094e018839f11e608ee0fd84fd047607b4129439f8a7616421adc00d1ad50d0616782b085e71bdc19e833f130d053601880bd029907ee0fd8b50825f0f4c1df40bd80c2127c5e9812f017a0d6a158c25909b6095211dc2ed01f617f20a6c23b03fa01040a6823b03f607b427e8252829b08ec0fe8a0304760534018806103f607f40f682410b2217541e584cb0b6e17ac12b85b104261582129c56505e6157a11dc03104760b3c030825504b20af411882ed01f616d40b182408477094c52980310a760bb407d823a84a700c429d82ed01f6094a020c00d0081094e006823b8bfa16420a6c03101fe186c0f681fd05a20534129823b08a20132129c497087a17942ed414d806203fc0068495087e13c40cd4031859a00c2024c55b0f1a15bc3c540318062094c046841b08220124316410b886217da024c0310092126412981f5018e11e402c83490216169415886bb029a143430842b189061b2c0a6410b8062012412981f5018e11e420880590216106c00682b10d760d042858718868300c412980c7083601240fa810b08f20164208800d05621aec1a4839f068218421cfc50f0a12388a1a0c03104a6106c208808d06810ac6241847b073e0e7471f82b1173d094e018841b04a50e1654e83090c61094e12981fd07090eb600685a300d62e0c09f8b00813f100404f425d90121f24405878f04ba203a129c04904a62e941c2c03103cf10442c84089974e0962018c089006207ec0fe81f518d6079c137c6030b2108a60e68c2283cf07d40fe88f281130b3404440bf89ba2f9a044c03103ea07ec0448c2d017d06460c887bf101e1db424487f6832313741374129857a0bea044c129006207d41a4808903fa01240e680b703ce09340c885a70452308c1c28413009908a61a481cd016e0edc0f3c1910c2104a6044803103ea04a430e8e11042609d41d68256825300c41a481fb039a0124094843708861c640ab824d184504a602484a1076e0e7c01881f5069202240e682e90a6614fc06785870826003433e85a505410226166803103fa02242fb812902df16cc0b788050a8e202a0b7c54f045102fe30e81cd05d2180c05f4129809200c40fe80890bee1eac1a481cd0252110c0ab8b371702116c2a7849082530124018808909420e7c0fd81f5039a0b4417485430a7e088c0f3860302de02fa044c03103ea0d240fe804903f60734094824d01120edc21b80b70b4e308c29083ed0afd0ebe18389d6811300c41268349039a0124044844302ae308a044c03101120ebc2a1443781a2146c096412980620734174853305a204a2056c57f01590a8654d85c48063012417682cf04a611e401880590542096412a82b9057e08c4313829d041e0a2a1a0c3410e7910c62a78430882b15c42b78a06854301645d282cd0692073412c8255054208c41c186bb082a1c642f087ab02ae2d1c5b98b371702149c27f441580b2096412a82a1174a128463582c7082a16421c1c39f08b214fa137c6d109a102de18d85a4809302dc0f68461016e012424741738e7a118c2d24049859a02dc0fa826f076e11f4168812d092607342998383171e01240b980be84df)) (q (ReplayFast.packedGroup 6 0xf32032cd1300b314ec165805880bf0acc00c405980b2003400d841f1c661e1c13d4059859600ba029c11301e501462028e3e80630a7c2a0402f80620144017401f803e2e52028c56f006100d618487b7106a269471489b28063376c2b98d2c805f15dc4694027860e1e3a012caed1481007e12d8cca803714ec00d801f06660cc405e8041004e006c2f3801f00c200bc01a82c5081a0092017c01b06660cc4013801f00c202f402083310656020c0f6821e804b0af410785b504f6158a00fc0270a76104c0138c6b003e0094043802700360cc41958031005e005c1b185d5140500c600d80250062009c1958331068207b413b85d50081007e00d85e9003e0e02012c027082631ac01240358b7222442774025804e2e9400f803100360cc4199832b00a2009420d834908ea07342eb8b81159e2abc59c814700b1009600d833306560cc4018801f004e2e9401a823308360b7c1db84a1088a11d423285d70049014633e8767010900960e6834916ea2b3c59c8a9102920094075805303222c94310819f186218f46ff8afe806b007c1f5801a803f006c199803505d600c400f8d6900c9007e01a83b300360cac1998331006200d402f837b004e106c05b81cd06e210e401c82eb0ece01fc1a482df0466095415882591726074c00f840d074e16d42b083cf0c3a01ac028401f95222ce45a48b65014e007c13980a50c4501ae0a587e0806b006c19980351ad20bac013853100620cc4158806b00820edc5e8406b8bce185201ac01b05d6009c2988331006a361c02040358036009c01a81291c1900d62c682fa8063009c20d801b06660cac1a4802700d6025400685e70bba169404f81cd0662187401880cf06fe00d4150406b8036179c2ee806b004e0cc4199832b1ad214ec044409f8036179c2ee802706622e94020809586620cac167808281130104041c5871c223814706406b8036179c1958331004e01ac62285dd008101ae2c38e1104261502032c3b30561009e00d80270a760cc41bf8590804f009c00d805f8bce1772018c031028604ec55b4031958204dc574402780360cc45d281e700362e9419888f3004e006c5d2832b06620ccc2f48089088201940188bf900c202dc02f81cd069209340358c310452020c0a5813f15d101ae0e68a9b00d6171410b408382de17da035c5c50ec900c600d80270061019600d85e9004e0224220806509420184018c2e50061019600d8ba50bd2022422083b700360cac1998331091602dc1a485e9070a027c229831b00ca162a018c01b06620cac035402780362e9419888f300360cc401382e5006101660bf872e8063020c02c82410c060e6c0188162804f006c172801b01122e9419883330bd21104168802700b209ba013c02704b20e0c0988cd881130b9c00d408384b20ee4703862880d70b3c1358e07012a03bc127405f80360cc419582cf04d6024c703805f01de0942014c9c9060e1ffa013c2610111006e013801b18b60b3401384bb0036009c0fc80170052020c063826d004e13ac00d84990b4a0d240c785a300d62b4400a818b04ba04b409b8b008107009c01484eb0036126400b818f01ee062c0c384eb093216941a4806b0b461aec136825d075a0edc041409f81ca036a041cb01027a2a4a014c18f0036009c25d800f01062be407b8cb7038608ec0148c368107009c25d801b0986003c04f8175059e0b440d7818f004e12ec00781f50c060ba400d80290a0e30da014c27f010600a40bc409f8036126429d8027031e12ec00782d1059e006c261809f035e0f2c2708e3e813f009c00d818f0976104414c82ed01aa02e40eb814d06b20d2411980a1013e15ec2b08b93017e13740ae40bf9b4205cc085409f814204840b980bf013d017e02f8d9104a104866d08c3d021602fc36181210d122e1c6e489aa812b025402f85ad055e093a05cc0270976003c00d84c3017205d465b818c82eb0ba40fa82d10c0605d40c9410b8bb2042c361418f804e12ec1cd818e830f061c505418f8a86006c29f82af03c5063601384bb0317006c007859a817330a426f84bb06ca345c254401b859a009c25d801b004e02e408a844d0172062c013801b022a0c920c5c3731749045620f800f002a005c643855f0ac20f2c08a81f50582098c0b1823104a104560418e050676045205cc01b0172321c0138017030e0ddc479418783ea129205cc0b906c22e94013801b025e157c6484179812613ba0aecb8516f62d240ea8b54817314ec648801b0172157a08ac1751a5207440ca40b986c60f1c08a83b90172108a08ac01b02c6005c08a81f5076e0ac20a6c41502e2295a08ac363174a1642085c6890e7a0bcc2ba8bc113ba0cf44ff401b804e006c097814d09760d84085811502b9053601384bb004e006c09780170a7a05340bc8c6b002e0a4c5cc80b082f317540fa8d1a829b006c0a6815d8736168a0a6c01b0736075a097c365097504562d886f082170ca4082c4bb00e733e42ca401b80e60414013835500350416082802680e7006c01380731b9a009c00d84bb078613ac00b855d00e62e6428888fb06b501ce01384bb07860f0409785a28037006c635801b141214ec039802709b2041423b838f010e005c08a81f5021607d42a182af0426066c1748c13071616a42828bfb038a05e208ac01b0a76009c26c8073020a) (q (ReplayFast.packedGroup 6 0x14c29140598006019c02c813480eb0c144e7405980b201d403380030a8a15bc072407580ce01d420a406780062e4418c806680eb023402c40678006016404683090ade21ea02cc00300b204d402c800300e901660018b910632000c2b9815880830104017833100f62f94291834700a7024c15d82a907ae0f9c144404b8ac2157c0f08c9a8083014c025802f001a01ec304804100b226a44d8898f138220dc054806719ce02e2033c00d040e02ca02cc02f0096014c03d86090082020c006805919ce0214047856900cd023e017804b00a601ec020854500b30034001820700b1020e0068003116e020c673856b1129010600680410006069c517808f010a081c2b480e4811f003445b88b51106222440c88ab0a32059c2de867107e1014e01780c10a4612e41988a350c12306c029804b0502000c04780db1ac2021206dc88901de22ca060c04b00a600bc140806480a70034025c02f0662000c02580530aaa01ec0df808d018202cc02cc04100b20542043c0871401016618288b5114a227c053805911290306017807b00a6012c0df808d066215540018309047a036c06080eb088e31c42ba86c11332264c28a84250c3103ae2ba899081b708f44de887b106a270c4d2854d195a1b2435381b90aa501ee03d802f011a02be05789c90ade275a057c003029e15bc092407b800600bc04680da80a7012c017805300f6023407580ae815302a44d840eb805e01ec046800301b7054405ec56f172101ee029804b005e148c20984ca80a702f4029804b0006106c03d80e4817b014c01783310d72106c18480bd0aea15bc4ce40bd938e15c44cb406b813e098c0c44053805e0cc435c820300d6099410182870a5d012e16882cf005e0cc402584b900a616042788440809700bc14083310096000c06d8041011e02f407280f3136226e44e780eb106d03ce18280ef808222ac45a88a5103203ae28a8296811f023c45840e591660c144e440db805e036c198804b00060c242ac8319088e21dc409887510fa06e423684cf0a922eca06dc02f0502033e0018150808301044d885cd139d01062e785d1147500be0178207008100be10381b7005d032618c8151018f0c24060c57510e100d601a88510af2224a042c00d010902fe13b852a805f00bc05640bd91120c144c740b9821a26e205bc00d1ac902a623389c080eb15cc03a4037806e22e2053c14111622294233889e81471d6c459408f860a2702043c46713f1020e45588b1114a133c0414085860a2752041c8ab113e206444180a3111101d67078852806f15cc429402b8056238c2b888fc806b15cc2b8884c8053000c013c00d10d9006e001886d10aa000e16680030bba181c00d400380360b2c01b8003004e07d419882cf05a201d401481fb00320184651816307f609542d086a48053344c014856f0069009e01b802701062f940b2834705462f7a041c0030105009e01b821b0006009a041ca53059200da040c5d1084a145c35a407597ca163c0b28540806f006c5d8803680cb33846544037859a006c040803700ca01d40418af90935009e01a8573004d020e0018065006e14945298075806e0ccc03286b9020a0ccc0fa8af900e901e6264833305a2180c0cd8079078a34a2040c065090a00de00d80370826019201bc065000602041658331018e035435c8037010602142a281fb0482023c053856f14be28a44eb8a43010e14542e78bee814f27ac4218a41148e029c61c8bac810b020419880650d7200dc04182cf018e07d41658084806f019419882cb000602a42a2803703f6090404780af80ce01ee2b7807a80cf290451b8067099e291a054c1f5059601940018035015215bc01440a98662315412f407b94be28f45148a57010e109403d4087908a27c40a28e3d1485019e0438066814f27ac4e484c114810206001853b01590196166801b176202a403280a7010102a65d880031aca029e053801a809b1644635804c814f029c03281b6814f000c29d8bb1029902965c4859080370b2c00d40a199ee296a041c0c7066207d4165861b0105027e1a38d42811328dc5138c7d148d021e4f58339139102060018a0a80f719c46b6406585822e640318787193d00e62718e090071016628a8425094d009e01388d48073182c20e8582806b0ebc405402b8af215cc50640038ba6016413882cb03ea0cc400d800d005606a429685970436043c063806507aa1ae46438aed071214d412080af00f600e407d81cd1b6a12840ab86bb0e32000c01a854f08b631ba032c059066207d4165800d003600ac72180a90d2a0a740978d57057e1a92015c059059607d4167808700b207d416780c700ca0b2c006808901020ac401580af0a9630541e1837504f20fa2044c0590596003400d83310d7207d403ac07500fa011c00e82b904ca022406083c3012b0dbc194408987b62faa001cb4315322c1c5598139000501fe00c80c908b900d601a87c480cb0164165800d00360cc40fa82cd00fe04045ae80650b120452040c059059607d41288b9315e5019602c807f03ea32dc032407f80b20204160807e8107041c28e407f80b20b2c00680c70102006c03280fb048201fc148406580ca020a043c0610561021623c802b0561020e18d862c81030164165833103ea0a340888af280ff0f1c2ce855e80d702042b28561001e) (ReplayFast.packedGroup 6 0x88404e84e5073a0fd2013c1271c36122c07680f501d6006200acc1109022f1409380a3005a0052008c2cb004e104c00883110191009e008803d0006147c18c802680832f540af403d80220c44042401185960042011c21d17f9004600880230826174c2ba8bc28047036c008c02305c20042011c03d0046174c020801104360f8442e81b110c211b426a8b970af6017c0238d3080bf06c42e185d90d821a4438083910a7d011e05b849509890106020803d882200f2020c023007a001c020403d81fe008e008801785ae378c01e80a48023004420d8016803b088415c8256802f0044208808e802301e407f84130022008c03c80ff0a3e00742458016803b011c00e818300bd01e6011801100cf049c2458e1b01ea03ba02fc00119860b54115401180be008c07f8c110a3e00042458011002e09841bc86af03ca0a3202fc0670046017c03c8097880e004405e8c59194501e601181f701e1019e0118127014607dc24580ee80bf304405181eb03ee0ef41cc80ce8047008c03c841301fd008e2e980790362147c07f8067066a01f401180f91756025c045856918060b4c02f809a80cf06c403380790ba6218442e846d0bb21b2435380b300f2001c07f40cf85ae006203cc38d00f20cd408080af00ce06c42ec808f00fa15bc067407980f215a40d54079820a0b0408081b100c6104c05780f30d921a9c2ba8311125601e449b4105820202bc03381b10bb21b2435380b2820301841c38007011d005e0938017013300b411f40238046174c42e88611a62170c03bc5510bb1015e03b80f500ae02640aa40418082174c0d8885d10c234c42e184250bb21b2435380b3066a01f462040ff8ba603ee2ba809480ab121c093845d09ce015207bc4c701f214e2079c31112a903c6245812701df08fc075c39908bd036e2b7811e819f0c444b389510aa2250a058c06101620b4c6618bf3049d02f6001801100c202c46618205049d02ce057856f0622259c06d882c8163000c70d82d7199d02be1888218811f0c44047406f84c63292028c0510abd011e00e804704c6341a02fc3c50c8629b422486130dca332c2fc816b04ca017a021c4bd1c1206ba011c1410626086200bc0171a5d001605780050a9e008c00184131721008e002854f015e174c2098584800b174c0028023001e010c20980ae8047174c686800314d1006e1e28432800b0c240598023059a000c42a80af016200142bb828f003500162e9806f063234fc00286d08163008c001841b0179008e18480af0166174c0678d0f0046305c2698bb508da304405840e597660d4436840238ba6033c68780231a3d033e2e9856f08361612063c1670c4902ce06380b3000602f2059c0b3018f02bc00680cf018e36b40628ce6818f0c242e980af0006105c68780231a3e003420b85ed018d008e2e9847319561b24353802301b706e428040cf8612033c0018577003501be18c806e819f0c242bb8456818b0f142d880c50745030606088a8819315bc19640c7878a30440ec844881830ad444340a986121cfa051c52d018e028c0548003199102a629680c70e76028e06480db019e06c406080c70a5a02a4188894b014635344b989630f86170c2c4860908da113c2ff40a98b7e0c444a589630f8602a206dc52d0622106c05140cf8a5a031c2e980cf1bb1030606080c9818e000c29685d305960542060c0c70a5a0c4406480c10af2230a060c3110a5a031c18c80c110c503262b8896e805300a435e40c7818e0b2c05740c78aea174c5e187cd0a5a031c65182c1062215dc46040c78622028a060c0011ab102e603585ff0c0213a41a940b785aa089a057c319015e031a059c5d3008502c61888309120d02be2e980030aea1daa054c4d502ed029e15483de814b08946cf40a3811e028a042c5770109028e4b78571125d027e2e4836c813713240d94015802a1b4a036c09b00d902563e68d52811f15d40c040858aea2302014c3bd09f60e6411f40278052009a041c335198d02061888d9a80f70c440174079925a0eec41040738c16054c273840307e9019e2e185c10729010618c81408073120409384f2805f00bc1f788c6805f15c42b988c0805315d42bb884c804f213c2bc888e80370c64425400f8596003a00ac0030419003e1668027001e14940208003005e01f4078801501ee2eac04b81f1040200641e08094802b0054017400f80520104013801b0606003c6a3848b19a500a6001807300f6003c01c800d00f200a201cc02700720102007c00f00cd01ee013801b0a26019a039c027062a006a014c0a70051019e05b8067004e010425e83330149019e0138067008101ae2cf859d013900a644188951166229444f88b706d6020200ac029001f009c02084bd0666331c29a8017002a003c0d785f900bd019e12183cb03350106013800300821494039806709d601ea033c06700d60102039c08d00cf01040138525052a02c2020c067015e009c039806700821062039c00300e6019c03dc0a300f3054418288bc80e702340158067804e006c006806701ee132416881b300f1019e00182070191016618c80c680a735846a540418a8a01cc121402780820164304802709da0ab2013c0590826016402081c900a6003401384cb0a463592013c041004e120407f843a804f000c013805380b20a5404f8d430662)))) (q (q (ReplayFast.packedGroup 6 0x6e406a856b07ae036452a826713d5001e0088d13000200544158015000e00040a685710e7500966eb8a26802f0d742338a26802b282400a40078822004400a801714120004003833500fa363c00e80290036173401281b1015e01dc6eb4025802a28240328015000e363c0008a09144e00441ea8017005200b4606801b003a0cd416a82d300561aac0128057175603b400c836f00f1009623381ad0382155c0358024805b000400e85cd003620ac6df86d50dae1b1401581b1015e1762015c6890b9a25c43aa8751144e022423384250091001e0088015002e28240008007003a00a400d85cd005606c41a680af1bae176421286c90c3e1a9c07387c30a0100ae4b8884319e6289a014c2b7149d00761a78a368037377452340158022344c00a8499000218ca00ac0111a26000431985dd0c0e00042e9801d005200543ab880109aa387c01c833700e21fe200ac46508de17843ff400985aa0024093848700b60154016860b00790046008841b002a01ec2088010802b00ac20d8010801312fc00440118036005401780850022005401780850ae6022a017c0150036013c01580118826004200ac02f002a01341c68080802b00541a2802f805e0134000831d0ae62f3a00ac2830029023e21280878d123184217402f810e1b1c01740878622013200ac04d00022aec04382d5024e005424580270422025c0514087800237b42df81b10622252c02fc46d09aa0392026c01b0002013452388f10a560df42bc8a00809b0134015801b010e017c6c0841f011e008401381ce811f02440474087809a006c00089711a6e018401082d5024e122c013821106f2328c62c8254809b00ac1a2801b009a3114295836906fa025404385791421021e295836906fa02542bc89f713f2021c17c409591fe23ac474846705f102462b6809c809b00ac209804c8057024400d852b06fa00aa048c01b0159017e169805e81170c44671408586322122039cd8103fe0ddc00c405f9b0214b416b80bf1bf5013e71c88c88037282400d404981ba03a453a81a3009d00e627c8c771a11006e141800118d6006a014c94b061e1f9200ec963061e1fc200dc049061e230c2b9896e80030b2c048801d000202c420b80fa802315e404a400181620d14169801d01220d7c00e8091002200e400d80a5005202cc05880010f1100a60088091007200741f0801b0166218405880a50a3e017c36c86a70aea24d4014808b06bd00a64a984d5010a13e200dc2d3003a02441af801101220074430803907c2006c492882f016602c4014894500e602e44af4073818e059c07140298022024400e886100720f84014801b924a0cf441781b912a6017c2e484d518f61b5463c89450d3215a42ba84650e3e048c49a801b12bd00e6058834500720074048835e80730b4c01c801d012202cc05880a500e603ec000c00101362fa4053834a8137330c16a82d700f20f7404d873301ea0912039c01d01220f8443080b1002204742e4830d111202dc19e86d50cd60c8460c816104b6384445a8515009e1094214889f00e622aa045c0f70176022c13e810f020500e6169801d01220d7c008801d012234f41f080b310c202c401c8575012a02f408e8001061a222444f88ab0372039c06c40bd861a222444f833d053500e600e8091014a02c405983e110c215d404a80bd000200e205ec011003a024469e811d061a13542e48889016e06e419e86d518f21a64232871f003622aa05cc00101f502ce0488011016635ba05bcd99111102ce00e8091002215dc71c40b18022024454b8091003a00442b78d32814b024400e86bc813331d41a888f881232824165801d0a3e31ac3fd4071844a178417e82d716561154095403182ce257a00ec09918d600c4001801d0a3e0c3c5f8401d813231ac018801d0a3e1f3a018c099176202645e98099093201c404c8c6b003a000c01885e108ca02cc05284650ade145404885c701620c3c05b8950814b15bc05240b3816614542b7880d0fea1f9c2e380b7884a013c62640b38ade200a058c30f12cd0296187897680e30264635801d0006178424980a5061e01c2052c56f0fb90246187898280630b4c112809105fa2fa401840998006007404c857508262f0a04ecd230245026600e8003002215bc08d408f8f1e0c3c464401d803a1274008841b082205c2016c2f7005900761c6801c8003000406281a480f30b4c16b832900fa19141e182d901350076504808f003a01e416a8021004e0de405e8c5901320b5401380031c3602ac2458021194601fe0fb8afd00fd026600182d5004e122c093851f0422025a03cc01d011e026404e80030ade0da4008851f130228a452f8a3d0232145421285cd00f20194294861905de1a4c33088450d360b8c03e80d50c8a065c5214079802201e204eca0901390266504856f011e00740018011013a297c052812705aa386c24580270156026404b40a58a2a00445148119147a10942e68a750c321a1a04ec0110a3e005c056408f802228240b8408592d2324c4a240798a3e02b2039c4b90b250076039806100f2007417d4079800e004424a85e102e101ce03c849500c20dec608811700e60e9203cc0110a3e0132039c061044a185c22c854080bf26144b489531b322492023c6f309f21e72018c225006100f605c8072805b049c243805b0162) (q (ReplayFast.packedGroup 6 0x37444db4081800221da03fc001121101ee00087b280f301e40038bb100c101e603d807912c101ee0008003115a0c144dd4079800236f200bc00700be003c2ef849f002d01de0038607004101d62e58cd480e70cbc26485b7194900ee01d8c4a80d716c457640678836008a02cc4b70c1d015e02f802a8083015c2e9857500d615bc209804080af000c02c856f00ad016600080030826016202fc3070266002a016c02d00ce25c2018c0311249016e06b8042809b0bfc00540498056000c023c071000b01cc02480470c1a1bc4002404780b6017c3be400580b61df40028073008e1ddc6dc877905961dcc026841b067e1dec3ae8c7a800b00143c1407380aa016c2b7877c808f011c0398782808f011c02d877d17a215bc02a407380b600143be404980921e0a02dc015093201cc00a80550ef601d402d8db90ef101d600a807317a20152039c5710d8e1dd202fc5750ee9016e000805b093e2ec444283070f09016e00084930b9213542328c4d0d12017c2328873067e31e40de849f0eed0156022805b10d10116000888100e60004440805711720154457849f0bbe22ec5e988a3004e227426c82cd08e2030440b4027867e011463a8027037501ce183878080e30004342406d800202a2035c0010d19019e0008cf080cb00046c9404380862602030c0010725016e0008d0480ab016c3c0830700a9016e24e88b900af00045c8405580022202011c02300a900ee3448699007500f670882630e66284c5c5803c8047282401140558002343a017c04105be000c01788b880a7018400a40478926125400a402b805601245d887a68057016c015804700a61e92015c05b0f5200ac5e9805a808f011c3d4805b00aa00ae24c802a808f016c249805680571e5c3ce87990056109402380650f3e019c627842e80cf0dac209879480cb1e640478c4c80bf318453a405b80921e9a023c0470d6e1b1c3cf40478f2e1e6401585ed0f3a1e5402386ab0d12352453a8c610f3d015e0248bd10f4d01560248db90f4d014e0be856f0f3d0146701852c809f00043b5402f860a00460008915005e2724000808d11aa15e4008899e805f000400880011179008e0118001179600bc00580231b9d00be0058023000600bc182877a805f0c1c005c0230002013c0058bcb12160c5c00188788017013c005805300a2000c18b802e80a70054027800100b6014c02785750826017a029c05309aa1724027846f000206f41878c79067a15bc48982cd1319014e00a804f17620192005c00100a6013c00a8bb100ca01541bb82431b0606f41878317120a1a14039800b00ce31ec02b4067867a08d4480406580020c3c18b89170006221202ac04f00aa017e000830f062e240c001887080ab013c0de8015009e000402a805b861e0c5c5e98907000621d202ac053009e11bc2e484d518f200041878317067a15e42b58055000602344254055920222fc0b4812280a700545d8804f0002014c1878055120a207448b80e10132015e5e9890680ab013c18b8bb10002000c4398813110a038404c8c8a80a705f400a405180020c3c486404f802a013c2498001009e2f443de856f02fa1eda027c00100461ed43d780490f7e2ec45e987c10f62013c3db85750ade1eb420987bc809f1354212846709f2021c355404d97621e12024c5d30029008e24c8014802f00040114015802e0052021c5d3008300042c2403d8696006201dc427081d008e6e28022807300040e58039000622d201cc00100e900ce0008150805f1df4000830710f5005e0018016805b00046ec402b88d6119c3ce402980a212ba013c0d5035a3282011c791060a1dc2010c00102d9006620d80010a5a14ac1b1803b04820064295852d007608d400dc1df1c8100666a8852b07622f44296801b07e632e420f8025188a0ecc1d3803b06c6006413b82db0042090400e8543096217942f48537004615842da828909de082a011c0c304ea16e200cc52b0a5a006422e81ef03b607742b085b502b6055c178823913ea1dca00cc03b06c603340118018804b00ec5fd803303e6010a011c1dd07bd00860ed8435030a384200ec1df01a609da00dc52b0a5a006c1d383b10836107c17d81d907be09a413b80d108bd006e3048a191a32006a007c001001e05b200dc3cf07fa0ffc302401780020fda002c001000900560008d968023004420989d680231b1c2b789c8801315940368a8880030b2c00040079762003a000c283000e00043568009000e00043a64009800e0004504874e800f00446898015001231ac003800100ce18ca00ac0111a26004400482c118d6001c000863305aa122c70d80211946006c055807e8013002416b824a8013001c00a822d0002002431940158022344c0038001002e005431982d50042009c1bc846880370ef41cc80fc802f001c00080150c660b540138001002a001c31982d50856004470d80ab012e07dc11f401597a6001e003841b0022344c00a81b1000e31ac000801d0036005c39d80230002001c6358c0d002a15ac1808d7c8047170c02f4015800e106c00a8d13002100560038c6b002e014c000800718d600541808c0c802f104c00340158bda001c63580010022291c51b863300c200540128017013e0b4c05040158582008c030800118d6291c2098315092a089c27b8a071086010420f8a410bd2) (ReplayFast.packedGroup 5 0x2452019c00d128900b600689d4805700344c24029801a2252013c00d11910096006885280430034417401d801a22da009c06b1739003602085d3002e1b1c0098579001a0074010400d800e0074000800d0082174c00b852d059a0094363808a804b174c02080170d8e00740018026803b01042e9801d002d00860008d1c803715d402740098946002404140198002340200bc033000600b2009c5d3009e000c0364009800a006c00c8009049601da004c0090a5600641b985e500a214b40098283046a034c21a84b10bf2158400b801504ea2f7a00cc52b06e60024028852d003215840ee823504ea008465382a7004a00ac10440218ac214b4544801d9a2602340104019803200042fd40198a5600742f2852d005200642b281dd045e034c25940298a560dcc004805100523604689823504d6381c157802b80a6095a014c0090a560dcc010802580a2090200ec3c515da332c1558c53080a17e41d18e3e8037001400e852d0a56014400483730002092c01286950006179411a80d3003612c40148637002900a62f3850303b100961d483ab004a005200ecb41003900960ef8241046a0b7400d83d8803b00040ce40098a56002400e85e100020ea4025817b0a8500765d8808f0bca00a41e480090bce0164012801d0a5a14ac1b986c71762023c028824100550076363808f00d2007424f8469021100ae31782f4804b0024363808f004a35fc013c011006900961e4852b06e62f4c36380091762179c02c80510a5a08d4013809309ea090401280970411009e1e48bb1011e09ac02e801d811a01c2005c04d0055002602885e700b22ec45e9852b06e608d40478d130a5a00242f2801d0b250016002800b17a6011402b8045128e0004484807900922564005817d1276127c02a80270045015624e800a809301240408049008a01fa024c049008a0154001856f12b901562b78055009301140308011060e0122030cdd10015011617f800100160114030856f0109011617f800b000226cc02286c70ae22652030c05f00f501164d9808f136d002e03080058132002c6e88004801701142b7800a8133000c04e80988017027c001809a800b000c008800b060e001204fc6c7013e0114001857100222232022c0030089027e04e8003011e0262040c0030022020204ec001000600446f040458022011204dc011114d026600888aa80ab004402a409784c6381c144403b89a600ea039c26700e501be15d806e812b03e40cc4091811a0222031c2c100c501c60088070811f14ac30683b10bc5022e1a480191bf502261f28020810f0b6c0344011860a0c3404383190021021e504800a810b))) (q (ReplayFast.packedGroup 4 0x2a002c08f012100060048001004e15dc2bc804c80030004022857500a5000620b80070056004c00280230052000401a8c730daa19ac00d8041003e0072009c01900aa016a002c0090026001400c401380aa00260288042800b0084003802b0012005c2bb8575004e0114621806f00e600fc03e84c90026008c0208409000a00a40188033012a0052018c4c900fa00ec2138bf501be09246954009800e00ac010841b0d8e008c0228579004e032c0b4803d00d2096c0208039067a00c40048004806302d436a866b063e0b5c01a401d800a00c4020804b0d3e19c4600801c80970144021804b003201562b68569004e014e044801680970104029825b00961582029c041067a014402183230ce21b6c02980550bea134c03340558b7617bc06f4053867a302454685bb007206d425540518ae215bc026c0450d8e005a025c57b00ea0072014c4cd09a6314c002401d800200d2007c0030051001e003834305f5001e5d8800f000e0a5400c400f800e0064031800e800f0074003856d00930034013401d801e344c00e401b859a104c043801b002d00b60088028803b15a400b4019800200b400882ff003a000c091400d801a0062018c00d006100be006802e8073003401c4037801a00da01fc00d007d01160068934808300344924035801a) (q (ReplayFast.packedGroup 2 0xe00080030022017c5048046800b1784000c001001a0044004802f000a005c2ba800a80130044004857900150026008800900490036209802f000315cc009800d0b5e003c00040138ade005c2b880130002000c2a2802c802715bc00b8d1300c9003e0018011006d002e007804e8013000c024400780be) (ReplayFast.packedGroup 0 0xa000c003849f0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19691 : (runProg 6 (evenMask 217) (s19691,get4 s19691 0) p19691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h79 h89 h96 h100 h104 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s19691 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4893,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,Z5736,Z907,Z907⟩,(R u71 Z2021 71),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z295 u69 69),Z5099,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1116,Z6775,Z1116,Z1116⟩,Z2272,Z3647⟩,⟨⟨Z483,Z5313,Z483,Z483⟩,⟨(R u28 Z1397 28),Z7264,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z4226⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5415,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1752 100),(R Z7792 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2830,Z4765⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4941,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z948,Z5771,Z948,Z948⟩,(R u104 Z2076 104),Z3351⟩,⟨⟨(R u7 Z335 7),Z5158,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z6921,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2291,Z3753⟩,⟨⟨Z519,Z5336,Z519,Z519⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z7366,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,(R u54 Z2561 54),Z4346⟩,⟨⟨(R u7 Z716 7),Z5464,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1803,Z2868,Z4794⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5036,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z981 28),Z5826,(R u28 Z981 28),(R u28 Z981 28)⟩,(R (R Z2187 u105 105) u122 122),Z3425⟩,⟨⟨Z387,Z5197,Z387,Z387⟩,⟨Z1221,Z7073,Z1221,Z1221⟩,(R u126 Z2388 126),Z3858⟩,⟨⟨Z557,Z5378,Z557,Z557⟩,⟨Z1566,Z7483,Z1566,Z1566⟩,(R (R (R Z2661 u113 113) u116 116) u123 123),Z4614⟩,⟨⟨Z795,Z5492,Z795,Z795⟩,Z1902,(R u57 Z3020 57),Z4812⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5081,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1049,Z5867,Z1049,Z1049⟩,(R Z2240 u123 123),Z3563⟩,⟨⟨Z453,Z5265,Z453,Z453⟩,⟨(R u28 Z1302 28),Z7177,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2429,Z3990⟩,⟨⟨Z599,Z5396,Z599,Z599⟩,⟨(R u65 Z1689 65),Z7631,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2767 u113 113) u118 118) u125 125),Z4736⟩,⟨⟨(R u65 Z849 65),Z5540,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1957,(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123),Z4867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4899,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z911,Z5747,Z911,Z911⟩,(R u104 Z2059 104),(R u126 Z3292 126)⟩,⟨⟨(R u7 Z304 7),Z5113,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u118 118),(R Z6816 u116 116),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u100 Z2276 100),Z3708⟩,⟨⟨Z487,Z5319,Z487,Z487⟩,⟨(R u32 (R u28 Z1401 28) 32),Z7294,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2493,Z4270⟩,⟨⟨Z689,Z5425,Z689,Z689⟩,⟨Z1756,(R Z7830 u116 116),Z1756,Z1756⟩,Z2853,Z4777⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4946,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z964,Z5786,Z964,Z964⟩,(R u57 Z2095 57),Z3357⟩,⟨⟨(R u7 Z340 7),Z5169,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z6942,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2318 u46 46) u61 61),Z3758⟩,⟨⟨(R Z540 u79 79),Z5363,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1497 u125 125),Z7384,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u54 Z2579 54),Z4414⟩,⟨⟨(R u7 Z723 7),Z5471,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1846 100),Z2875,Z4798⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5057,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z990 28),Z5850,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2196,Z3451⟩,⟨⟨(R u65 Z415 65),Z5206,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1233 u96 96),Z7114,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u126 Z2394 126),Z3863⟩,⟨⟨(R u28 Z563 28),Z5383,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z7537 u116 116),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,Z2668,Z4650⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5497,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,Z1911,(R u57 Z3030 57),Z4824⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5085,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1062,Z5871,Z1062,Z1062⟩,Z2245,Z3589⟩,⟨⟨Z460,Z5275,Z460,Z460⟩,⟨(R u89 Z1322 89),Z7193,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z2435,Z4042⟩,⟨⟨Z631,Z5401,Z631,Z631⟩,⟨Z1712,Z7674,Z1712,Z1712⟩,(R u62 (R u54 Z2777 54) 62),Z4745⟩,⟨⟨Z885,Z5570,Z885,Z885⟩,(R Z1975 u118 118),(R u126 Z3209 126),Z4874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4905,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,Z5752,Z915,Z915⟩,(R u104 (R u100 Z2067 100) 104),(R u126 Z3304 126)⟩,⟨⟨(R u71 Z319 71),Z5144,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R Z6854 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2281,Z3716⟩,⟨⟨Z491,Z5323,Z491,Z491⟩,⟨(R u32 (R u28 Z1407 28) 32),Z7303,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R u104 Z2500 104),Z4290⟩,⟨⟨Z700,Z5454,Z700,Z700⟩,Z1765,Z2858,Z4784⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4951,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,Z5796,Z969,Z969⟩,(R (R Z2159 u46 46) u58 58),Z3382⟩,⟨⟨(R u71 Z363 71),Z5176,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z7031,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2344 u105 105) u125 125),Z3763⟩,⟨⟨(R Z545 u79 79),Z5369,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u126 Z1544 126),Z7419,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4562⟩,⟨⟨(R u32 Z761 32),Z5479,(R u32 Z761 32),(R u32 Z761 32)⟩,(R u104 (R u100 Z1855 100) 104),(R u104 Z2912 104),Z4804⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5070,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5856,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,Z2212,Z3470⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z5218,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R u121 (R u89 Z1271 89) 121),Z7144,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,Z2403,Z3880⟩,⟨⟨Z574,Z5387,Z574,Z574⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z7586 u116 116),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2679,Z4685⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5502,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,(R Z1921 u69 69),(R u57 Z3034 57),Z4857⟩⟩,⟨⟨⟨Z271,Z5091,Z271,Z271⟩,⟨Z1076,Z6739,Z1076,Z1076⟩,Z2252,Z3596⟩,⟨⟨Z472,Z5296,Z472,Z472⟩,⟨(R u28 Z1346 28),Z7220,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2450 u79 79),Z4082⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5406,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u100 Z1740 100),Z7727,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u62 (R u54 Z2786 54) 62),Z4752⟩,⟨⟨Z895,Z5584,Z895,Z895⟩,(R u7 Z1996 7),(R (R Z3232 u61 61) u64 64),Z4883⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4919,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z940,Z5759,Z940,Z940⟩,(R u104 Z2072 104),Z3323⟩,⟨⟨(R u71 Z329 71),Z5150,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R Z6879 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u100 Z2285 100),Z3735⟩,⟨⟨Z514,Z5330,Z514,Z514⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7339,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R u57 Z2518 57),Z4310⟩,⟨⟨Z704,Z5459,Z704,Z704⟩,(R u100 Z1793 100),Z2863,Z4790⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4969,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z975 28),Z5806,(R u28 Z975 28),(R u28 Z975 28)⟩,Z2177,Z3388⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5190,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1209,Z7049,Z1209,Z1209⟩,(R u126 Z2380 126),Z3837⟩,⟨⟨Z551,Z5373,Z551,Z551⟩,⟨(R u32 Z1554 32),(R Z7459 u116 116),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2623,Z4590⟩,⟨⟨(R u32 Z774 32),Z5486,(R u32 Z774 32),(R u32 Z774 32)⟩,(R (R u100 Z1868 100) u116 116),(R (R Z2926 u116 116) u118 118),Z4808⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5077,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5861,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R (R Z2236 u105 105) u123 123),Z3503⟩,⟨⟨Z446,Z5229,Z446,Z446⟩,⟨(R u121 (R u89 Z1279 89) 121),Z7159,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,Z2415,Z3885⟩,⟨⟨(R Z595 u92 92),Z5391,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1659,Z7614,Z1659,Z1659⟩,(R u54 Z2729 54),Z4722⟩,⟨⟨(R u1 Z823 1),Z5507,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1931,(R (R Z3092 u58 58) u64 64),Z4862⟩⟩,⟨⟨⟨Z291,Z5095,Z291,Z291⟩,⟨Z1105,Z6760,Z1105,Z1105⟩,Z2261,Z3620⟩,⟨⟨Z479,Z5307,Z479,Z479⟩,⟨(R Z1367 u25 25),Z7258,(R Z1367 u25 25),(R Z1367 u25 25)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z4130⟩,⟨⟨Z653,Z5410,Z653,Z653⟩,⟨Z1746,Z7778,Z1746,Z1746⟩,(R u62 (R u54 Z2792 54) 62),Z4759⟩,⟨⟨Z903,Z5723,Z903,Z903⟩,(R u104 (R u71 Z2013 71) 104),Z3245,Z4889⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4895,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,Z5739,Z908,Z908⟩,(R u71 Z2022 71),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z296 u69 69),Z5100,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1119,Z6784,Z1119,Z1119⟩,(R u100 Z2273 100),Z3649⟩,⟨⟨Z484,Z5316,Z484,Z484⟩,⟨(R u28 Z1398 28),Z7279,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u104 Z2482 104),Z4246⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5416,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1753 100),Z7793,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2833,Z4766⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4942,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z950,Z5772,Z950,Z950⟩,(R u104 Z2080 104),Z3352⟩,⟨⟨(R u7 Z336 7),Z5162,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z6923,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2295,Z3754⟩,⟨⟨Z522,Z5337,Z522,Z522⟩,⟨(R (R Z1471 u30 30) u61 61),Z7367,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u54 Z2566 54),Z4350⟩,⟨⟨(R u7 Z719 7),Z5466,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1805,Z2872,Z4795⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5045,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z984 28),Z5835,(R u28 Z984 28),(R u28 Z984 28)⟩,(R Z2188 u122 122),Z3427⟩,⟨⟨(R u1 Z389 1),Z5202,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,Z7078,Z1224,Z1224⟩,(R u126 Z2390 126),Z3859⟩,⟨⟨(R u28 Z558 28),Z5379,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1594,(R Z7484 u116 116),Z1594,Z1594⟩,(R (R (R Z2663 u113 113) u116 116) u123 123),Z4618⟩,⟨⟨Z797,Z5494,Z797,Z797⟩,Z1903,(R u57 Z3021 57),Z4816⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5082,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,Z5868,Z1053,Z1053⟩,(R (R Z2241 u105 105) u123 123),Z3566⟩,⟨⟨Z456,Z5266,Z456,Z456⟩,⟨(R (R (R Z1313 u25 25) u30 30) u58 58),Z7179,(R (R (R Z1313 u25 25) u30 30) u58 58),(R (R (R Z1313 u25 25) u30 30) u58 58)⟩,Z2430,Z4010⟩,⟨⟨Z602,Z5397,Z602,Z602⟩,⟨(R u65 Z1692 65),Z7656,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2769 u118 118) u125 125),Z4737⟩,⟨⟨(R u89 (R u65 Z851 65) 89),Z5549,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,Z1959,(R (R (R Z3123 u92 92) u116 116) u122 122),Z4869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4901,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z912,Z5748,Z912,Z912⟩,(R u104 (R u100 Z2061 100) 104),(R u126 Z3293 126)⟩,⟨⟨(R u7 Z305 7),Z5114,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u118 118),Z6835,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u100 Z2277 100),Z3710⟩,⟨⟨Z488,Z5320,Z488,Z488⟩,⟨(R u28 Z1404 28),Z7296,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u104 Z2495 104),Z4274⟩,⟨⟨Z691,Z5426,Z691,Z691⟩,⟨Z1757,Z7831,Z1757,Z1757⟩,Z2854,Z4778⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4948,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z966,Z5787,Z966,Z966⟩,Z2136,Z3372⟩,⟨⟨(R u7 Z342 7),Z5170,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z6988,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2320 u46 46) u61 61),Z3759⟩,⟨⟨(R Z541 u79 79),Z5364,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u126 Z1533 126),Z7392,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),Z4418⟩,⟨⟨(R u7 Z725 7),Z5472,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u100 Z1848 100),Z2876,Z4799⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5058,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z999,Z5851,Z999,Z999⟩,Z2198,Z3452⟩,⟨⟨(R u65 Z418 65),Z5208,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u89 Z1265 89) 121),Z7124,(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,Z2396,Z3866⟩,⟨⟨(R u28 Z565 28),Z5384,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1603 u79 79) u96 96),Z7538,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2671,Z4654⟩,⟨⟨(R Z806 u79 79),Z5498,(R Z806 u79 79),(R Z806 u79 79)⟩,Z1914,(R u57 Z3031 57),Z4825⟩⟩,⟨⟨⟨Z247,Z5086,Z247,Z247⟩,⟨(R Z1070 u69 69),Z5872,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2246,Z3591⟩,⟨⟨Z461,Z5283,Z461,Z461⟩,⟨Z1331,Z7198,Z1331,Z1331⟩,Z2438,Z4046⟩,⟨⟨Z632,Z5403,Z632,Z632⟩,⟨Z1729,Z7682,Z1729,Z1729⟩,(R u62 (R u54 Z2780 54) 62),Z4748⟩,⟨⟨Z891,Z5575,Z891,Z891⟩,(R u7 Z1990 7),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z4879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4906,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z5754,Z916,Z916⟩,(R u104 (R u100 Z2068 100) 104),(R Z3315 u96 96)⟩,⟨⟨(R u71 Z321 71),Z5145,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z6855,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u100 Z2282 100),Z3719⟩,⟨⟨Z492,Z5324,Z492,Z492⟩,⟨(R u28 Z1409 28),(R Z7305 u116 116),(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2503,Z4298⟩,⟨⟨Z701,Z5455,Z701,Z701⟩,(R Z1788 u36 36),Z2859,Z4785⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4952,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,Z5799,Z970,Z970⟩,(R (R Z2161 u46 46) u58 58),Z3384⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5181,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1182,(R Z7032 u116 116),Z1182,Z1182⟩,(R (R Z2346 u105 105) u125 125),Z3823⟩,⟨⟨Z546,Z5370,Z546,Z546⟩,⟨(R u126 Z1545 126),Z7430,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2613,Z4570⟩,⟨⟨(R u32 Z770 32),Z5482,(R u32 Z770 32),(R u32 Z770 32)⟩,(R u104 (R u100 Z1857 100) 104),Z2913,Z4805⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5071,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1019 u116 116),Z5857,(R Z1019 u116 116),(R Z1019 u116 116)⟩,Z2222,Z3488⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z5219,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨(R u121 (R u89 Z1274 89) 121),Z7148,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,Z2404,Z3881⟩,⟨⟨Z577,Z5388,Z577,Z577⟩,⟨(R u32 Z1614 32),Z7601,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2681,Z4686⟩,⟨⟨Z811,Z5503,Z811,Z811⟩,(R Z1923 u69 69),Z3071,Z4859⟩⟩,⟨⟨⟨Z287,Z5092,Z287,Z287⟩,⟨Z1082,Z6744,Z1082,Z1082⟩,Z2254,Z3613⟩,⟨⟨Z476,Z5299,Z476,Z476⟩,⟨(R u28 Z1347 28),Z7223,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2451 u79 79),Z4086⟩,⟨⟨(R Z650 u69 69),Z5407,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u100 Z1741 100),Z7772,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u62 (R u54 Z2787 54) 62),Z4753⟩,⟨⟨Z897,Z5585,Z897,Z897⟩,(R u104 (R u71 Z2007 71) 104),(R (R Z3233 u61 61) u64 64),Z4884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4931,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z942,Z5766,Z942,Z942⟩,(R u104 (R u100 Z2073 100) 104),Z3325⟩,⟨⟨(R u71 Z332 71),Z5153,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z6892,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u100 Z2286 100),Z3737⟩,⟨⟨Z515,Z5332,Z515,Z515⟩,⟨(R u32 (R u28 Z1413 28) 32),Z7349,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R u57 Z2521 57),Z4330⟩,⟨⟨(R u7 Z707 7),Z5460,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u100 Z1794 100),Z2864,Z4791⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5010,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,Z5809,Z976,Z976⟩,(R (R Z2183 u105 105) u122 122),Z3413⟩,⟨⟨(R u71 Z368 71),Z5191,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,Z7050,Z1212,Z1212⟩,(R u126 Z2382 126),Z3840⟩,⟨⟨(R u28 Z552 28),Z5374,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u32 Z1556 32),Z7464,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2632,Z4594⟩,⟨⟨(R u32 Z775 32),Z5487,(R u32 Z775 32),(R u32 Z775 32)⟩,Z1871,(R u57 Z2940 57),Z4809⟩⟩,⟨⟨⟨Z184,Z5078,Z184,Z184⟩,⟨Z1023,Z5862,Z1023,Z1023⟩,(R Z2237 u105 105),Z3505⟩,⟨⟨Z447,Z5234,Z447,Z447⟩,⟨(R u121 (R u89 Z1280 89) 121),Z7167,(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,Z2417,Z3886⟩,⟨⟨(R Z596 u92 92),Z5393,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1663 1),Z7615,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2735,Z4730⟩,⟨⟨(R u65 Z840 65),Z5508,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u54 Z1934 54),(R (R (R Z3118 u116 116) u122 122) u123 123),Z4863⟩⟩,⟨⟨⟨Z292,Z5096,Z292,Z292⟩,⟨Z1110,Z6761,Z1110,Z1110⟩,Z2269,Z3632⟩,⟨⟨Z480,Z5308,Z480,Z480⟩,⟨Z1384,Z7261,Z1384,Z1384⟩,(R (R Z2477 u46 46) u64 64),Z4162⟩,⟨⟨Z654,Z5412,Z654,Z654⟩,⟨(R u100 Z1749 100),(R Z7780 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2825,Z4761⟩,⟨⟨Z904,Z5724,Z904,Z904⟩,(R u71 Z2016 71),Z3246,Z4890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4896,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,Z5740,Z909,Z909⟩,(R u71 Z2023 71),(R Z3261 u125 125)⟩,⟨⟨(R Z297 u69 69),Z5101,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1124 u118 118),Z6789,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2274,Z3665⟩,⟨⟨Z485,Z5317,Z485,Z485⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7287,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u104 Z2488 104),Z4254⟩,⟨⟨Z679,Z5417,Z679,Z679⟩,⟨(R u100 Z1754 100),(R Z7796 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2836,Z4767⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4944,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z952,Z5775,Z952,Z952⟩,(R u57 Z2086 57),Z3353⟩,⟨⟨(R u7 Z337 7),Z5163,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z6928,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2310,Z3756⟩,⟨⟨Z523,Z5338,Z523,Z523⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z7368 u116 116),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,(R u54 Z2572 54),Z4362⟩,⟨⟨(R u7 Z720 7),Z5467,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1817,Z2873,Z4796⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z987 28),Z5837,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2189,Z3428⟩,⟨⟨(R u1 Z392 1),Z5204,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1227,Z7091,Z1227,Z1227⟩,(R u126 Z2391 126),Z3860⟩,⟨⟨(R u28 Z560 28),Z5380,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1597,Z7485,Z1597,Z1597⟩,(R (R Z2664 u116 116) u123 123),Z4642⟩,⟨⟨Z799,Z5495,Z799,Z799⟩,Z1905,(R u57 Z3022 57),Z4820⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5083,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,Z5869,Z1056,Z1056⟩,Z2242,Z3570⟩,⟨⟨Z458,Z5270,Z458,Z458⟩,⟨(R u89 Z1319 89),Z7184,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z2432,Z4014⟩,⟨⟨Z605,Z5399,Z605,Z605⟩,⟨(R u65 Z1698 65),(R Z7658 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2770 u113 113) u118 118) u125 125),Z4741⟩,⟨⟨(R u89 (R u65 Z854 65) 89),Z5550,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,(R u104 Z1963 104),(R u126 Z3202 126),Z4870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4902,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z5750,Z913,Z913⟩,(R u104 (R u100 Z2062 100) 104),(R u126 Z3301 126)⟩,⟨⟨(R u7 Z314 7),Z5140,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1128 u118 118),(R Z6837 u116 116),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2278,Z3713⟩,⟨⟨Z489,Z5321,Z489,Z489⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7298,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R u104 Z2498 104),Z4278⟩,⟨⟨Z696,Z5428,Z696,Z696⟩,⟨Z1758,(R Z7849 u116 116),Z1758,Z1758⟩,Z2855,Z4781⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4949,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,Z5788,Z967,Z967⟩,Z2151,Z3373⟩,⟨⟨(R u71 Z361 71),Z5171,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z7005,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2336,Z3760⟩,⟨⟨Z543,Z5366,Z543,Z543⟩,⟨(R u126 Z1535 126),Z7394,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),Z4546⟩,⟨⟨Z758,Z5474,Z758,Z758⟩,(R u104 (R u100 Z1851 100) 104),Z2877,Z4802⟩⟩,⟨⟨⟨Z162,Z5062,Z162,Z162⟩,⟨Z1008,Z5852,Z1008,Z1008⟩,Z2207,Z3454⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z5211,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨(R u121 (R u89 Z1268 89) 121),Z7141,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,Z2401,Z3868⟩,⟨⟨(R u28 Z566 28),Z5385,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1604 u79 79) u96 96),Z7553,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,Z2675,Z4666⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5499,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,(R Z1919 u69 69),(R u57 Z3032 57),Z4853⟩⟩,⟨⟨⟨Z268,Z5087,Z268,Z268⟩,⟨(R Z1074 u69 69),Z6731,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2248,Z3593⟩,⟨⟨Z467,Z5286,Z467,Z467⟩,⟨(R (R Z1340 u92 92) u122 122),Z7199,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,Z2439,Z4058⟩,⟨⟨Z635,Z5404,Z635,Z635⟩,⟨(R Z1735 u36 36),Z7701,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u62 (R u54 Z2781 54) 62),Z4749⟩,⟨⟨Z892,Z5576,Z892,Z892⟩,(R u7 Z1992 7),Z3211,Z4881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4914,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z5755,Z917,Z917⟩,(R u104 (R u100 Z2069 100) 104),Z3317⟩,⟨⟨(R u71 Z322 71),Z5146,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z6866,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u100 Z2283 100),Z3722⟩,⟨⟨Z493,Z5325,Z493,Z493⟩,⟨(R u28 Z1410 28),Z7316,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u57 Z2509 57),Z4305⟩,⟨⟨Z702,Z5456,Z702,Z702⟩,(R Z1790 u36 36),Z2860,Z4788⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4960,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,Z5800,Z971,Z971⟩,(R (R Z2162 u46 46) u58 58),Z3385⟩,⟨⟨(R u71 Z365 71),Z5185,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z1197 32),Z7038,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R Z2347 u105 105) u125 125),Z3833⟩,⟨⟨Z547,Z5371,Z547,Z547⟩,⟨(R u126 Z1546 126),Z7440,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2619,Z4582⟩,⟨⟨Z771,Z5484,Z771,Z771⟩,(R u100 Z1859 100),(R u104 Z2914 104),Z4806⟩⟩,⟨⟨⟨Z181,Z5073,Z181,Z181⟩,⟨(R (R Z1020 u92 92) u116 116),Z5858,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2224,Z3489⟩,⟨⟨Z440,Z5220,Z440,Z440⟩,⟨(R u121 (R u89 Z1276 89) 121),Z7154,(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,Z2407,Z3882⟩,⟨⟨(R Z593 u92 92),Z5389,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z7603 u116 116),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2684,Z4687⟩,⟨⟨(R u1 Z814 1),Z5504,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1924,(R u28 Z3080 28),Z4860⟩⟩,⟨⟨⟨Z289,Z5093,Z289,Z289⟩,⟨Z1103,Z6749,Z1103,Z1103⟩,Z2255,Z3615⟩,⟨⟨Z477,Z5300,Z477,Z477⟩,⟨(R u28 Z1349 28),Z7234,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2452 u79 79),Z4114⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5408,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1743,(R Z7774 u116 116),Z1743,Z1743⟩,(R u62 (R u54 Z2789 54) 62),Z4757⟩,⟨⟨Z901,Z5586,Z901,Z901⟩,(R u104 (R u71 Z2010 71) 104),(R (R Z3234 u61 61) u64 64),Z4886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4937,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z945,Z5768,Z945,Z945⟩,(R u104 (R u100 Z2074 100) 104),Z3326⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z5154,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u7 Z1148 7),Z6897,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2287,Z3739⟩,⟨⟨Z517,Z5333,Z517,Z517⟩,⟨Z1461,Z7362,Z1461,Z1461⟩,(R u57 Z2522 57),Z4334⟩,⟨⟨(R u7 Z710 7),Z5461,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u100 Z1796 100),Z2865,Z4792⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5013,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z978 28),Z5814,(R u28 Z978 28),(R u28 Z978 28)⟩,(R (R Z2185 u105 105) u122 122),Z3422⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5192,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1215,Z7059,Z1215,Z1215⟩,(R u126 Z2384 126),Z3841⟩,⟨⟨(R u28 Z554 28),Z5375,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u32 Z1557 32),Z7470,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2658,Z4602⟩,⟨⟨(R u32 Z777 32),Z5488,(R u32 Z777 32),(R u32 Z777 32)⟩,Z1894,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z4810⟩⟩,⟨⟨⟨(R u100 Z185 100),Z5079,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1032,Z5864,Z1032,Z1032⟩,(R (R Z2238 u105 105) u123 123),Z3519⟩,⟨⟨Z450,Z5262,Z450,Z450⟩,⟨(R u89 Z1282 89),Z7169,(R u89 Z1282 89),(R u89 Z1282 89)⟩,Z2423,Z3974⟩,⟨⟨(R Z597 u92 92),Z5394,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u1 Z1666 1),Z7627,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2761,Z4733⟩,⟨⟨(R u65 Z843 65),Z5534,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u104 Z1951 104),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123),Z4865⟩⟩,⟨⟨⟨Z293,Z5097,Z293,Z293⟩,⟨Z1113,Z6764,Z1113,Z1113⟩,(R u100 Z2270 100),Z3635⟩,⟨⟨Z481,Z5310,Z481,Z481⟩,⟨(R (R Z1392 u92 92) u123 123),Z7262,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z4182⟩,⟨⟨Z657,Z5413,Z657,Z657⟩,⟨(R u100 Z1750 100),Z7783,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2826,Z4762⟩,⟨⟨Z905,Z5730,Z905,Z905⟩,(R u71 Z2018 71),Z3257,Z4891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4898,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,Z5741,Z910,Z910⟩,(R u104 (R u100 Z2057 100) 104),(R u126 Z3291 126)⟩,⟨⟨(R Z298 u69 69),Z5112,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1125 u118 118),Z6807,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2275,Z3707⟩,⟨⟨Z486,Z5318,Z486,Z486⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z7288 u116 116),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R u104 Z2489 104),Z4258⟩,⟨⟨Z685,Z5421,Z685,Z685⟩,⟨Z1755,Z7827,Z1755,Z1755⟩,Z2852,Z4774⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4945,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z961,Z5777,Z961,Z961⟩,(R u57 Z2089 57),Z3355⟩,⟨⟨(R u7 Z339 7),Z5166,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),Z6937,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2316 u46 46) u61 61),Z3757⟩,⟨⟨Z529,Z5339,Z529,Z529⟩,⟨(R u89 Z1484 89),Z7379,(R u89 Z1484 89),(R u89 Z1484 89)⟩,Z2576,Z4366⟩,⟨⟨(R u7 Z722 7),Z5469,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u104 (R u100 Z1845 100) 104),Z2874,Z4797⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5055,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z988 28),Z5841,(R u28 Z988 28),(R u28 Z988 28)⟩,Z2194,Z3430⟩,⟨⟨(R u1 Z398 1),Z5205,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),Z7103,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u126 Z2393 126),Z3861⟩,⟨⟨(R u28 Z562 28),Z5382,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1600 u79 79) u96 96),Z7535,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2667,Z4646⟩,⟨⟨Z802,Z5496,Z802,Z802⟩,Z1909,(R u57 Z3029 57),Z4822⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5084,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,Z5870,Z1058,Z1058⟩,Z2243,Z3575⟩,⟨⟨Z459,Z5271,Z459,Z459⟩,⟨(R u89 Z1320 89),Z7185,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z2433,Z4022⟩,⟨⟨Z609,Z5400,Z609,Z609⟩,⟨(R (R Z1706 u105 105) u113 113),Z7659,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u62 (R u54 Z2774 54) 62),Z4744⟩,⟨⟨Z864,Z5564,Z864,Z864⟩,(R u104 Z1965 104),(R u126 Z3203 126),Z4873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4903,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z914,Z5751,Z914,Z914⟩,(R u104 Z2064 104),(R u126 Z3302 126)⟩,⟨⟨(R u7 Z317 7),Z5142,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z6852,Z1129,Z1129⟩,(R u100 Z2279 100),Z3715⟩,⟨⟨Z490,Z5322,Z490,Z490⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7300,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2499,Z4286⟩,⟨⟨Z699,Z5429,Z699,Z699⟩,⟨Z1763,(R Z7852 u116 116),Z1763,Z1763⟩,Z2856,Z4782⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4950,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z968,Z5794,Z968,Z968⟩,(R (R Z2157 u46 46) u58 58),Z3375⟩,⟨⟨(R u71 Z362 71),Z5175,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z7007 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2342 u105 105) u125 125),Z3762⟩,⟨⟨(R Z544 u79 79),Z5367,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u126 Z1536 126),Z7407,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),Z4554⟩,⟨⟨Z759,Z5476,Z759,Z759⟩,(R u100 Z1853 100),Z2878,Z4803⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5067,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1017 u92 92),Z5855,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2210,Z3456⟩,⟨⟨(R u65 Z424 65),Z5216,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u89 Z1270 89) 121),(R Z7143 u116 116),(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,Z2402,Z3875⟩,⟨⟨Z573,Z5386,Z573,Z573⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7561,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2677,Z4670⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5501,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,(R Z1920 u69 69),(R u57 Z3033 57),Z4856⟩⟩,⟨⟨⟨Z270,Z5088,Z270,Z270⟩,⟨(R Z1075 u69 69),Z6733,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2249,Z3595⟩,⟨⟨Z470,Z5292,Z470,Z470⟩,⟨Z1341,Z7211,Z1341,Z1341⟩,Z2444,Z4062⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5405,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u100 Z1739 100),Z7719,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u62 (R u54 Z2783 54) 62),Z4750⟩,⟨⟨Z894,Z5580,Z894,Z894⟩,(R u7 Z1993 7),Z3228,Z4882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4918,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z938,Z5758,Z938,Z938⟩,(R u104 Z2070 104),Z3319⟩,⟨⟨(R u71 Z328 71),Z5148,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),Z6878,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2284,Z3733⟩,⟨⟨Z503,Z5326,Z503,Z503⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7328,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R u57 Z2512 57),Z4306⟩,⟨⟨Z703,Z5458,Z703,Z703⟩,(R u100 Z1792 100),Z2862,Z4789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4964,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,Z5805,Z973,Z973⟩,Z2175,Z3386⟩,⟨⟨(R u71 Z366 71),Z5188,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z1200 32),Z7044,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u126 Z2377 126),Z3835⟩,⟨⟨(R u28 Z549 28),Z5372,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1553,Z7457,Z1553,Z1553⟩,Z2620,Z4586⟩,⟨⟨(R u32 Z772 32),Z5485,(R u32 Z772 32),(R u32 Z772 32)⟩,(R u104 (R u100 Z1862 100) 104),(R u104 Z2924 104),Z4807⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5074,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5860,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2233,Z3498⟩,⟨⟨Z441,Z5221,Z441,Z441⟩,⟨(R u121 (R u89 Z1277 89) 121),Z7155,(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,Z2409,Z3883⟩,⟨⟨Z594,Z5390,Z594,Z594⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7604,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u54 Z2726 54),Z4718⟩,⟨⟨(R u1 Z817 1),Z5506,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u54 Z1930 54),(R u28 Z3091 28),Z4861⟩⟩,⟨⟨⟨Z290,Z5094,Z290,Z290⟩,⟨Z1104,Z6755,Z1104,Z1104⟩,Z2258,Z3619⟩,⟨⟨Z478,Z5301,Z478,Z478⟩,⟨Z1358,Z7244,Z1358,Z1358⟩,Z2454,Z4126⟩,⟨⟨Z652,Z5409,Z652,Z652⟩,⟨Z1744,Z7775,Z1744,Z1744⟩,(R u62 (R u54 Z2790 54) 62),Z4758⟩,⟨⟨Z902,Z5715,Z902,Z902⟩,(R u104 (R u71 Z2012 71) 104),(R (R Z3235 u61 61) u64 64),Z4887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4938,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z947,Z5769,Z947,Z947⟩,(R u104 (R u100 Z2075 100) 104),Z3337⟩,⟨⟨Z334,Z5155,Z334,Z334⟩,⟨(R u71 Z1158 71),Z6913,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u100 Z2288 100),Z3741⟩,⟨⟨Z518,Z5334,Z518,Z518⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z7364,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,Z2560,Z4342⟩,⟨⟨(R u7 Z714 7),Z5462,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1799 100),Z2866,Z4793⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5019,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z979 28),Z5821,(R u28 Z979 28),(R u28 Z979 28)⟩,(R (R Z2186 u105 105) u122 122),Z3424⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5193,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1220,Z7064,Z1220,Z1220⟩,(R u126 Z2386 126),Z3854⟩,⟨⟨(R u28 Z556 28),Z5376,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 Z1560 32),Z7475,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R (R (R Z2660 u113 113) u116 116) u123 123),Z4606⟩,⟨⟨Z780,Z5490,Z780,Z780⟩,Z1898,(R u57 Z3019 57),Z4811⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5080,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1044,Z5866,Z1044,Z1044⟩,(R (R Z2239 u105 105) u123 123),Z3524⟩,⟨⟨Z452,Z5264,Z452,Z452⟩,⟨Z1288,Z7173,Z1288,Z1288⟩,Z2428,Z3986⟩,⟨⟨(R Z598 u92 92),Z5395,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u1 Z1672 1),(R Z7630 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2766 u113 113) u118 118) u125 125),Z4735⟩,⟨⟨(R u89 (R u65 Z845 65) 89),Z5539,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,(R u104 Z1954 104),(R (R (R Z3120 u92 92) u122 122) u123 123),Z4866⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5098,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1114,Z6768,Z1114,Z1114⟩,Z2271,Z3642⟩,⟨⟨Z482,Z5312,Z482,Z482⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z7263 u116 116),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R (R Z2479 u40 40) u64 64),Z4194⟩,⟨⟨Z663,Z5414,Z663,Z663⟩,⟨(R u100 Z1751 100),Z7791,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2827,Z4764⟩,⟨⟨Z906,Z5731,Z906,Z906⟩,(R u71 Z2019 71),(R (R Z3258 u123 123) u125 125),Z4892⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19691 ok19691)
