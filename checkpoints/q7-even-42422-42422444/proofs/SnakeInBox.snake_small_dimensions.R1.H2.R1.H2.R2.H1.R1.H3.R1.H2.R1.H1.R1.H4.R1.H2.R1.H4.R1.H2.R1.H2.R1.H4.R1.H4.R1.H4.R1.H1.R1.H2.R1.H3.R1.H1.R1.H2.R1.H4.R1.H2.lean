import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s25826 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139649520484396) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 9372063014101892137072) (lf 26941055082509) (lf 26941055082509)) (lf 135804250415303) (lf 3326217)) (node (node (lf 81605370723245044590002182) (lf 9150620987438333214772) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4094074917) (lf 7969786163542802956324) (lf 4094074917) (lf 4094074917)) (lf 15772442819) (lf 3162439)) (node (node (lf 118209782210711) (lf 9150548933142830039098) (lf 118209782210711) (lf 118209782210711)) (lf 140200551866543) (lf 69826438324327) (lf 3506547)) (node (node (lf 1351717) (lf 1117018059967332428) (lf 1351717) (lf 1351717)) (lf 44535388921925) (lf 958549) (lf 12080021532))) (node (node (node (lf 1335431) (lf 9371972904725949218860) (lf 1335431) (lf 1335431)) (node (lf 7449485359) (lf 891817184522125320) (lf 7449485359) (lf 7449485359)) (lf 53332287348821) (lf 3244315)) (node (node (lf 5435957261) (lf 963870381587398710) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 1071975465952804952) (lf 34638307581975) (lf 34638307581975)) (lf 1892455) (lf 3178833)) (node (node (lf 18143888236565) (lf 15435874380) (lf 18143888236565) (lf 18143888236565)) (lf 14161584323) (lf 140203773485287) (lf 3539325)) (node (node (lf 15369281669) (lf 139646433230932) (lf 15369281669) (lf 15369281669)) (lf 6375989319) (lf 16712130743) (lf 622620))) (node (node (node (lf 188423) (lf 9371783757939645825076) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 7969660049559096819724) (lf 16040583343) (lf 16040583343)) (lf 53332690001951) (lf 3260711)) (node (node (lf 1812127763) (lf 9371909859828724056118) (lf 1812127763) (lf 1812127763)) (lf 20938948662) (lf 1108016365720846502) (lf 3440993)) (node (node (lf 4228112407) (lf 128657222615126) (lf 4228112407) (lf 4228112407)) (lf 12027664488512300269574) (lf 62129454063665) (lf 1105996)) (node (node (lf 15503646887) (lf 1080981565830070358) (lf 15503646887) (lf 15503646887)) (lf 62128917192781) (lf 2040024) (lf 1117010363385823260))) (node (node (node (lf 42333143932933) (lf 1026919677798547508) (lf 42333143932933) (lf 42333143932933)) (node (lf 3959873587) (lf 7010483406417541988374) (lf 3959873587) (lf 3959873587)) (lf 1585320401457315920) (lf 3391797)) (node (node (lf 12147925125) (lf 125356808634426) (lf 12147925125) (lf 12147925125)) (lf 4094124077) (lf 13355992207350703931434) (lf 3457387)) (node (node (lf 1297054836638056464) (lf 131956831289446) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 14564335813) (lf 1007715) (lf 16644104312)) (node (node (lf 129204361732267) (lf 1144040757645852768) (lf 129204361732267) (lf 129204361732267)) (lf 12544308436063486623812) (lf 140204243271870) (lf 819749695282135084)))) (node (node (node (node (lf 155659) (lf 1116987273641558060) (lf 155659) (lf 155659)) (node (lf 11068316686594672459788) (lf 936839990213214246) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 118211661586583) (lf 3244303)) (node (node (lf 1695889) (lf 102266795671606) (lf 1695889) (lf 1695889)) (node (lf 93091568025196665124454420) (lf 7453340380972290916390) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 57731139264581) (lf 3293511)) (node (node (lf 14563942549) (lf 8634112156672061128762) (lf 14563942549) (lf 14563942549)) (lf 860289795624386718) (lf 110621361578709332567638062) (lf 3424633)) (node (node (lf 10773132750418740527108) (lf 1117021358502264908) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1495239061920104516) (lf 8121147495) (lf 1144013269854748700))) (node (node (node (lf 1597603) (lf 9150666019036560490540) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 5534689831825006821388) (lf 4228243495) (lf 4228243495)) (lf 16711885015) (lf 3375389)) (node (node (lf 3288604689) (lf 1144014369366573110) (lf 3288604689) (lf 3288604689)) (lf 105015642742935) (lf 61029942616103) (lf 3391829)) (node (node (lf 33537050976269) (lf 17046683724) (lf 33537050976269) (lf 33537050976269)) (lf 15235342531) (lf 140203773452495) (lf 3441023)) (node (node (lf 8412526040113556504708) (lf 1080990361923141716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14027448519) (lf 16577781975) (lf 15301640220))) (node (node (node (lf 1368199) (lf 12080382004) (lf 1368199) (lf 1368199)) (node (lf 1369155862660497424) (lf 5903633720499123699724) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 12913288357382309134366) (lf 3195179)) (node (node (lf 14161191059) (lf 8634103147273783115830) (lf 14161191059) (lf 14161191059)) (lf 94905178124558541550665770) (lf 62129454243941) (lf 3391845)) (node (node (lf 10805829783) (lf 15301640288) (lf 10805829783) (lf 10805829783)) (lf 98531217821735768159698950) (lf 1657386792259289136) (lf 14362402902)) (node (node (lf 11812520100) (lf 9150611998930776129622) (lf 11812520100) (lf 11812520100)) (lf 16174948497) (lf 1007677) (lf 1144042956669141020))) (node (node (node (lf 9664831620) (lf 1116991671688134708) (lf 9664831620) (lf 9664831620)) (node (lf 12550840499) (lf 747680008495218710) (lf 12550840499) (lf 12550840499)) (lf 6913040483) (lf 3277113)) (node (node (lf 10256777031044682629126) (lf 136351925076026) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4094009373) (lf 129207851638955) (lf 3260783)) (node (node (lf 2617548835) (lf 136355146301546) (lf 2617548835) (lf 2617548835)) (lf 14497218758) (lf 811059) (lf 136348502523988)) (node (node (lf 837765199746654370) (lf 9150621013826612281444) (lf 837765199746654370) (lf 837765199746654370)) (lf 1761367) (lf 3187075) (lf 8412553061706957799468)))) (node (node (node (node (lf 548883) (lf 1116987273641623596) (lf 548883) (lf 548883)) (node (lf 792728653582860428) (lf 936856482887630916) (lf 792728653582860428) (lf 792728653582860428)) (lf 135804116066455) (lf 3162391)) (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (node (lf 99517749035156) (lf 972868785957175334) (lf 99517749035156) (lf 99517749035156)) (lf 13134604253569890156580) (lf 3244363)) (node (node (lf 14496825492) (lf 9371999934020294885434) (lf 14496825492) (lf 14496825492)) (lf 1144019320927797406) (lf 140203907735787) (lf 3187075)) (node (node (lf 15369281699) (lf 1026938369496236116) (lf 15369281699) (lf 15369281699)) (lf 1695823) (lf 8523800663) (lf 963870381587218460))) (node (node (node (lf 4630585349) (lf 7896026217641687826484) (lf 4630585349) (lf 4630585349)) (node (lf 11879702695) (lf 6124985642184786214924) (lf 11879702695) (lf 11879702695)) (lf 1728715) (lf 3178785)) (node (node (lf 11879456909) (lf 1035927976699134006) (lf 11879456909) (lf 11879456909)) (lf 855784546461073558) (lf 131407143526599) (lf 3539285)) (node (node (lf 1302559) (lf 15435874388) (lf 1302559) (lf 1302559)) (lf 1613893) (lf 8855513644349823500462) (lf 11543830572)) (node (node (lf 10847144907794593103878) (lf 1117021358502264916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14966972619) (lf 2039929) (lf 16643981340))) (node (node (node (lf 1188959098322862084) (lf 131953475846196) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879686289) (lf 7010528436916257636364) (lf 11879686289) (lf 11879686289)) (lf 17114587295) (lf 3440941)) (node (node (lf 12013756563) (lf 9371981917422762115126) (lf 12013756563) (lf 12013756563)) (lf 105015911276699) (lf 1621357445551800420) (lf 3359079)) (node (node (lf 12819095707) (lf 16643981408) (lf 12819095707) (lf 12819095707)) (lf 14430101703) (lf 132507124760752) (lf 15301640203)) (node (node (lf 1441958) (lf 9150639020528540401750) (lf 1441958) (lf 1441958)) (lf 5839151123) (lf 14093884496544902529118) (lf 98967589650476))) (node (node (node (lf 385041) (lf 9150548929844295155764) (lf 385041) (lf 385041)) (node (lf 12282388643) (lf 855766399552307222) (lf 12282388643) (lf 12282388643)) (lf 7181459491) (lf 3473723)) (node (node (lf 10671546515) (lf 1144016568389828666) (lf 10671546515) (lf 10671546515)) (lf 11732412989545260630046) (lf 129207784521898) (lf 3408241)) (node (node (lf 11476967587) (lf 139654620758136) (lf 11476967587) (lf 11476967587)) (lf 12175202411205714526218) (lf 2023635) (lf 1080989262411497479)) (node (node (lf 1053944579064422562) (lf 9372063007504822370404) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 65427317907527) (lf 3318163) (lf 11543412780)))) (node (node (node (node (lf 1204357) (lf 1116987273641721900) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 891795194289242120) (lf 1433647) (lf 1433647)) (lf 9076770979996205891734) (lf 3293463)) (node (node (lf 1187857) (lf 128655075131446) (lf 1187857) (lf 1187857)) (node (lf 4228309043) (lf 7674755370644922777670) (lf 4228309043) (lf 4228309043)) (lf 15369781412) (lf 3391821)) (node (node (lf 10671579283) (lf 688204) (lf 10671579283) (lf 10671579283)) (lf 5033730115) (lf 132507192058063) (lf 3416479)) (node (node (lf 11611185285) (lf 125351037239380) (lf 11611185285) (lf 11611185285)) (lf 7449747535) (lf 7986667575) (lf 12482723868))) (node (node (node (lf 11074183301) (lf 102266661453876) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 7231790286609372577804) (lf 12819226795) (lf 12819226795)) (lf 14966939803) (lf 3227941)) (node (node (lf 14027202705) (lf 8412679167994082541622) (lf 14027202705) (lf 14027202705)) (lf 1107989974220062870) (lf 135805726941351) (lf 3162463)) (node (node (lf 6375612447) (lf 17046683732) (lf 6375612447) (lf 6375612447)) (lf 15369543875) (lf 1974385) (lf 12214255623)) (node (node (lf 12282290339) (lf 1144050653250650196) (lf 12282290339) (lf 12282290339)) (lf 16040845519) (lf 16712122584) (lf 125351037141020))) (node (node (node (lf 221195) (lf 1053941275965358132) (lf 221195) (lf 221195)) (node (lf 1080961229026328720) (lf 7674755343157132083220) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 53332690018385) (lf 3211569)) (node (node (lf 46731190509587) (lf 12482871354) (lf 46731190509587) (lf 46731190509587)) (lf 104466155389082) (lf 61030076604459) (lf 3309929)) (node (node (lf 14966841503) (lf 131956697071716) (lf 14966841503) (lf 14966841503)) (lf 8486466157489704943750) (lf 1007735) (lf 15704580202)) (node (node (lf 90067113590792198824411146) (lf 9372062999808240975958) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1728707) (lf 140204310388927) (lf 8855247897879028072492))) (node (node (node (lf 385031) (lf 8486529193584326639668) (lf 385031) (lf 385031)) (node (lf 6863008549520194945170) (lf 7010510433512864399392) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15369789603) (lf 3277119)) (node (node (lf 14429708439) (lf 1080966172667183162) (lf 14429708439) (lf 14429708439)) (lf 96114251522628260181950494) (lf 69826572574823) (lf 3359091)) (node (node (lf 12013854883) (lf 1117010363385823308) (lf 12013854883) (lf 12013854883)) (lf 129206509461699) (lf 1728691) (lf 1026915279751708700)) (node (node (lf 26941055131661) (lf 9372063008604333998182) (lf 26941055131661) (lf 26941055131661)) (lf 103367511405016791359471638) (lf 3211529) (lf 126455380754476))))) (node (node (node (node (node (lf 155653) (lf 1026915279751970860) (lf 155653) (lf 155653)) (node (lf 11068316686594672508964) (lf 666609718516678668) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 119311441649815) (lf 3178765)) (node (node (lf 1187975) (lf 9150639001836842729524) (lf 1187975) (lf 1187975)) (node (lf 4094074901) (lf 8781505953182282924068) (lf 4094074901) (lf 4094074901)) (lf 15772442787) (lf 3211591)) (node (node (lf 7896026205551422750854) (lf 1116994970223116346) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 140200551866527) (lf 69826438324303) (lf 3252619)) (node (node (lf 55528894275619) (lf 1144039658134208588) (lf 55528894275619) (lf 55528894275619)) (lf 44535388921869) (lf 958517) (lf 98961684070428))) (node (node (node (lf 1597575) (lf 9150620983040286703660) (lf 1597575) (lf 1597575)) (node (lf 3154468903) (lf 104460584468488) (lf 3154468903) (lf 3154468903)) (lf 66526426882133) (lf 3277083)) (node (node (lf 2214731785) (lf 1026920777310109750) (lf 2214731785) (lf 2214731785)) (lf 105015642841255) (lf 61029942616163) (lf 3244369)) (node (node (lf 18143888236557) (lf 15704342604) (lf 18143888236557) (lf 18143888236557)) (lf 15235326147) (lf 131407411994831) (lf 3359103)) (node (node (lf 125906229502117) (lf 1117018059967332436) (lf 125906229502117) (lf 125906229502117)) (lf 7449731143) (lf 17114783975) (lf 688156))) (node (node (node (lf 319495) (lf 12080218164) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 8191020978444014092300) (lf 1450033) (lf 1450033)) (lf 69825498701855) (lf 3309863)) (node (node (lf 10134659219) (lf 1026920777310273590) (lf 10134659219) (lf 10134659219)) (lf 1531963) (lf 1071983720075411622) (lf 3490145)) (node (node (lf 6375596055) (lf 131955757547606) (lf 6375596055) (lf 6375596055)) (lf 12027736546106338197510) (lf 1657386792662138960) (lf 688135)) (node (node (lf 127005875364007) (lf 1117010363385905238) (lf 127005875364007) (lf 127005875364007)) (lf 12396716465226540220432) (lf 1040507) (lf 1117018059967332380))) (node (node (node (lf 42334217805837) (lf 1035926877187506228) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840803) (lf 7010510428015306260502) (lf 3959840803) (lf 3959840803)) (lf 1585320401457315872) (lf 3424565)) (node (node (lf 98966046916740) (lf 126456320278586) (lf 98966046916740) (lf 98966046916740)) (lf 4094124061) (lf 131407411962059) (lf 3506539)) (node (node (lf 1297089471455674384) (lf 136354877866086) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 118761216065732) (lf 1007699) (lf 17046757502)) (node (node (lf 129205167038635) (lf 1117021358502264928) (lf 129205167038635) (lf 129205167038635)) (lf 12544308436063486623764) (lf 140204243140798) (lf 8412535047308448284716)))) (node (node (node (node (lf 286731) (lf 1144008871808434220) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 936842189236469802) (lf 97318390292645) (lf 97318390292645)) (lf 135804653068487) (lf 3260687)) (node (node (lf 1302663) (lf 8633913996089433210934) (lf 1302663) (lf 1302663)) (node (lf 99517816152213) (lf 8191210143922015158310) (lf 99517816152213) (lf 99517816152213)) (lf 57731139018789) (lf 3342663)) (node (node (lf 10738647188) (lf 9371981919621785370682) (lf 10738647188) (lf 10738647188)) (lf 1144019321196298414) (lf 110621361578709332299202606) (lf 3449251)) (node (node (lf 10773348923200854310916) (lf 1144042956669141068) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1495239061920104460) (lf 8121147479) (lf 12214255644))) (node (node (node (lf 873787397950718084) (lf 9372062976718496792620) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7449468967) (lf 5682263784414951669772) (lf 7449468967) (lf 7449468967)) (lf 1777879) (lf 3440925)) (node (node (lf 5436088337) (lf 963870381587464246) (lf 5436088337) (lf 5436088337)) (lf 135802505322663) (lf 57731273252903) (lf 3424597)) (node (node (lf 10478020867438799962132) (lf 14362001492) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 14161633475) (lf 140203773452463) (lf 3473791)) (node (node (lf 1368103) (lf 1117019159478976596) (lf 1368103) (lf 1368103)) (lf 14966989007) (lf 16577781943) (lf 15435874332))) (node (node (node (lf 1630343) (lf 125356405981236) (lf 1630343) (lf 1630343)) (node (lf 11879702701) (lf 6493929530858903093260) (lf 11879702701) (lf 11879702701)) (lf 17114587351) (lf 3244331)) (node (node (lf 10403111059) (lf 9150611981338590085174) (lf 10403111059) (lf 10403111059)) (lf 94905178124558541550665754) (lf 66527500755045) (lf 3424613)) (node (node (lf 12819112095) (lf 15435874400) (lf 12819112095) (lf 12819112095)) (lf 13893165251) (lf 132507191877809) (lf 1106016)) (node (node (lf 11812520100) (lf 8634112172065223917654) (lf 11812520100) (lf 11812520100)) (lf 131955422773392) (lf 208915397509180) (lf 1117024657037197340))) (node (node (node (lf 11543904397) (lf 1144013269855010868) (lf 11543904397) (lf 11543904397)) (node (lf 12148170915) (lf 7305766419586253045782) (lf 12148170915) (lf 12148170915)) (lf 7181475939) (lf 3309881)) (node (node (lf 10256777044238822162438) (lf 139650460008506) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1564735) (lf 130857656139978) (lf 3285391)) (node (node (lf 2885984291) (lf 139653681234026) (lf 2885984291) (lf 2885984291)) (lf 14497218756) (lf 679987) (lf 117656804655190)) (node (node (lf 1053937981860438178) (lf 9150639028225121796196) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 52232775721031) (lf 3227907) (lf 8633913990591875072044)))) (node (node (node (node (lf 548899) (lf 1144008871808499756) (lf 548899) (lf 548899)) (node (lf 96768634470540) (lf 666609712007053320) (lf 96768634470540) (lf 96768634470540)) (lf 9076798002144061571270) (lf 3211543)) (node (node (lf 1695903) (lf 12214599734) (lf 1695903) (lf 1695903)) (node (lf 99517749035156) (lf 7969786166841337839658) (lf 99517749035156) (lf 99517749035156)) (lf 13134604255219358924836) (lf 3260747)) (node (node (lf 1269787) (lf 9150666026733141884986) (lf 1269787) (lf 1269787)) (lf 9371806279240076607646) (lf 132507192090831) (lf 3219847)) (node (node (lf 125905692565667) (lf 1035945568885194836) (lf 125905692565667) (lf 125905692565667)) (lf 5436465227) (lf 8523800631) (lf 1026920777309929500))) (node (node (node (lf 10000375941) (lf 8412535051706494795828) (lf 10000375941) (lf 10000375941)) (node (lf 12819243183) (lf 6272559594774731063308) (lf 12819243183) (lf 12819243183)) (lf 1663131) (lf 3244321)) (node (node (lf 14026940557) (lf 1080963973643927606) (lf 14026940557) (lf 14026940557)) (lf 1107989974220161190) (lf 131407143526567) (lf 3359063)) (node (node (lf 2214846491) (lf 15704342612) (lf 2214846491) (lf 2214846491)) (lf 55531042021443) (lf 9372026984762365821102) (lf 819754091852234759)) (node (node (lf 10847144912192639614982) (lf 1144042956669141076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 16040714443) (lf 8121147497) (lf 17046683676))) (node (node (node (lf 145136138895364) (lf 136351522422836) (lf 145136138895364) (lf 145136138895364)) (node (lf 16174686381) (lf 7969759128750899150860) (lf 16174686381) (lf 16174686381)) (lf 140202699579599) (lf 3457325)) (node (node (lf 14161240211) (lf 9371999931821271629878) (lf 14161240211) (lf 14161240211)) (lf 105015911211163) (lf 1621361844068098150) (lf 3457383)) (node (node (lf 14966579355) (lf 17046683744) (lf 14966579355) (lf 14966579355)) (lf 15503843527) (lf 132507124760752) (lf 15435874311)) (node (node (lf 1441956) (lf 9371999949413457674326) (lf 1441956) (lf 1441956)) (lf 1761491) (lf 14093884496544902529086) (lf 810742496564248620))) (node (node (node (lf 647185) (lf 9371909858729212428340) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 8781505945485701529622) (lf 12282388627) (lf 12282388627)) (lf 15504023779) (lf 3522875)) (node (node (lf 12282159251) (lf 1026922976333430842) (lf 12282159251) (lf 12282159251)) (lf 11732696719070832541742) (lf 1957999) (lf 3441009)) (node (node (lf 12013838499) (lf 126450682986572) (lf 12013838499) (lf 12013838499)) (lf 99740291179273090748661770) (lf 2023603) (lf 1080989262411497483)) (node (node (lf 1417261) (lf 9150639029324633423974) (lf 1417261) (lf 1417261)) (lf 52232641372183) (lf 3482023) (lf 117659287601196)))) (node (node (node (node (lf 1335429) (lf 8486529189186280128556) (lf 1335429) (lf 1335429)) (node (lf 3288719403) (lf 855771894291628040) (lf 3288719403) (lf 3288719403)) (lf 9076798002144061472918) (lf 3326231)) (node (node (lf 1140957193) (lf 131953610063926) (lf 1140957193) (lf 1140957193)) (node (lf 4228309031) (lf 8191264204709729747014) (lf 4228309031) (lf 4228309031)) (lf 125909249589412) (lf 3440973)) (node (node (lf 12550660251) (lf 14362001484) (lf 12550660251) (lf 12550660251)) (lf 5033746499) (lf 132507192058031) (lf 3441021)) (node (node (lf 15369347237) (lf 126450683084884) (lf 15369347237) (lf 15369347237)) (lf 5302214727) (lf 17114800375) (lf 1026922976333217820))) (node (node (node (lf 13221666949) (lf 7896044232040197341236) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 7305577262904345001996) (lf 16040452267) (lf 16040452267)) (lf 122059885199514) (lf 3162407)) (node (node (lf 936845490254913676) (lf 8486466144289054965814) (lf 936845490254913676) (lf 936845490254913676)) (lf 9076653868811560468630) (lf 131407143297191) (lf 3277151)) (node (node (lf 2080595991) (lf 14362083414) (lf 2080595991) (lf 2080595991)) (lf 15369543813) (lf 62129856913489) (lf 12214919222)) (node (node (lf 15503515811) (lf 1026938369496318038) (lf 15503515811) (lf 15503515811)) (lf 8781650092566125297862) (lf 2040054) (lf 1035945568885194780))) (node (node (node (lf 352267) (lf 1116991671688069172) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 5903651740395191353366) (lf 1466419) (lf 1466419)) (lf 53332690018337) (lf 3244337)) (node (node (lf 46731190509573) (lf 12482936890) (lf 46731190509573) (lf 46731190509573)) (lf 102816283967642) (lf 58830516477995) (lf 3359083)) (node (node (lf 8191210140627843104918) (lf 136354743648356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14027382981) (lf 974947) (lf 16107044871)) (node (node (lf 90068884478223274941366282) (lf 1117018059967332448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1728659) (lf 140204310257855) (lf 9150395803058917769260))) (node (node (node (lf 385055) (lf 8634103146174271488052) (lf 385055) (lf 385055)) (node (lf 1482805) (lf 7305766425083811184672) (lf 1482805) (lf 1482805)) (lf 15772475619) (lf 3309887)) (node (node (lf 14429905047) (lf 1116994970223018042) (lf 14429905047) (lf 14429905047)) (lf 105015911309487) (lf 62129856897103) (lf 3391859)) (node (node (lf 15235080355) (lf 136347495694412) (lf 15235080355) (lf 15235080355)) (lf 15772278987) (lf 135255098540210) (lf 1053936877918584860)) (node (node (lf 33538124898341) (lf 9150666053121420951658) (lf 33538124898341) (lf 33538124898341)) (lf 119311441748167) (lf 3227913) (lf 128654404042796))))) (node (node (node (node (node (lf 286725) (lf 1035922479140929580) (lf 286725) (lf 286725)) (node (lf 11068316686594672508940) (lf 666609718919331852) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 122609976631495) (lf 3162383)) (node (node (lf 1302673) (lf 9371999930721760002100) (lf 1302673) (lf 1302673)) (node (lf 3557072917) (lf 972867686445547556) (lf 3557072917) (lf 3557072917)) (lf 8634112179769926238370) (lf 3227975)) (node (node (lf 14563860629) (lf 8634103149472806371386) (lf 14563860629) (lf 14563860629)) (lf 140200551833775) (lf 110621361578709332567834702) (lf 3375481)) (node (node (lf 55528894341157) (lf 1117019159478976588) (lf 55528894341157) (lf 55528894341157)) (lf 42336231399437) (lf 2023543) (lf 963869282075574300))) (node (node (node (lf 1335443) (lf 9150638997438796218412) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 1071961172301299720) (lf 4228243499) (lf 4228243499)) (lf 66526963769431) (lf 3293467)) (node (node (lf 3288473609) (lf 1053942375476985910) (lf 3288473609) (lf 3288473609)) (lf 105015642841239) (lf 57731273482311) (lf 3342673)) (node (node (lf 15944730714125) (lf 16107044940) (lf 15944730714125) (lf 15944730714125)) (lf 13624729795) (lf 131407411994799) (lf 3383707)) (node (node (lf 125905692565637) (lf 1144039658134208596) (lf 125905692565637) (lf 125905692565637)) (lf 7449862223) (lf 17114783959) (lf 14362001436))) (node (node (node (lf 581639) (lf 12080283700) (lf 581639) (lf 581639)) (node (lf 1369121227842879504) (lf 666609717644263436) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 12913288357932668928030) (lf 3326247)) (node (node (lf 10403094675) (lf 1035927976699232310) (lf 10403094675) (lf 10403094675)) (lf 34638576115755) (lf 1108012517094375590) (lf 3514795)) (node (node (lf 6375858207) (lf 136353804124246) (lf 6375858207) (lf 6375858207)) (lf 12027736550504384708614) (lf 1657386792662138928) (lf 1106004)) (node (node (lf 8486322024707295297670) (lf 8486529212276024311894) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12396716473473078771728) (lf 1007723) (lf 1144040757645852700))) (node (node (node (lf 81000834017446539126980612) (lf 1053941275965423668) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959840787) (lf 7453232285785140805654) (lf 3959840787) (lf 3959840787)) (lf 1585320401054597152) (lf 3506485)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 4094074925) (lf 131407411962027) (lf 3162479)) (node (node (lf 10805821584) (lf 139653412798566) (lf 10805821584) (lf 10805821584)) (lf 13960265924) (lf 1007667) (lf 117656804573268)) (node (node (lf 129204361715875) (lf 1117024657037197408) (lf 129204361715875) (lf 129204361715875)) (lf 12544308434414017740820) (lf 140203706269886) (lf 8633895976193365557292)))) (node (node (node (node (lf 548875) (lf 1026915279752036396) (lf 548875) (lf 548875)) (node (lf 97318390292621) (lf 936845487771353136) (lf 97318390292621) (lf 97318390292621)) (lf 122609976533143) (lf 3293455)) (node (node (lf 1433735) (lf 12214435894) (lf 1433735) (lf 1433735)) (node (lf 12148162724) (lf 855775195645329446) (lf 12148162724) (lf 12148162724)) (lf 13134604255219359170628) (lf 3162443)) (node (node (lf 14496743572) (lf 8855491099955487916090) (lf 14496743572) (lf 14496743572)) (lf 1144019321196298398) (lf 110621361574202983892762670) (lf 3473785)) (node (node (lf 11611185315) (lf 1117024657037197388) (lf 11611185315) (lf 11611185315)) (lf 1495237412451287052) (lf 8121147447) (lf 100060658843676))) (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 5903624713299868942348) (lf 7449600047) (lf 7449600047)) (lf 2040025) (lf 3490077)) (node (node (lf 5436219409) (lf 100062001266742) (lf 5436219409) (lf 5436219409)) (lf 135802505322647) (lf 61029808136231) (lf 3473749)) (node (node (lf 10478020865789331144716) (lf 786516) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 15235375299) (lf 9372026984762366017742) (lf 3506559)) (node (node (lf 56628540203047) (lf 1144040757645852756) (lf 56628540203047) (lf 56628540203047)) (lf 16040730831) (lf 16577650871) (lf 15704342556))) (node (node (node (lf 1188959098322862084) (lf 126455917625396) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 132503030849709) (lf 7010483400919983849484) (lf 132503030849709) (lf 132503030849709)) (lf 14967038111) (lf 3260715)) (node (node (lf 12013723795) (lf 9371972910223507357750) (lf 12013723795) (lf 12013723795)) (lf 94905178115550791936065562) (lf 66528037642343) (lf 3457381)) (node (node (lf 14966595743) (lf 15704342624) (lf 14966595743) (lf 14966595743)) (lf 14430036163) (lf 16175186128) (lf 15301640199)) (node (node (lf 11812520100) (lf 9150621006130030886998) (lf 11812520100) (lf 11812520100)) (lf 1728595) (lf 2089087) (lf 1144050653250650140))) (node (node (node (lf 11543879812) (lf 963869282746941492) (lf 11543879812) (lf 11543879812)) (node (lf 12148170899) (lf 7453340372176197894166) (lf 12148170899) (lf 12148170899)) (lf 7181492323) (lf 3359035)) (node (node (lf 10256777044239291965446) (lf 1053944574500241466) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 69823216705591) (lf 130857656139946) (lf 3309935)) (node (node (lf 2886000675) (lf 136355548954736) (lf 2886000675) (lf 2886000675)) (lf 1663051) (lf 111830139851395718072385586) (lf 1144031961552699403)) (node (node (lf 1053944579064430763) (lf 9371999957110039068772) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 52232775720983) (lf 3252619) (lf 9371783753541599313964)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8634040091381441675308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119165653132) (lf 720652908340805640) (lf 95119165653132) (lf 95119165653132)) (lf 8191327264458147414166) (lf 3227927)) (node (node (lf 1695919) (lf 125356540198966) (lf 1695919) (lf 1695919)) (node (lf 12148048020) (lf 8781505956480817807402) (lf 12148048020) (lf 12148048020)) (lf 125909316706469) (lf 3342667)) (node (node (lf 10404098780955983101962) (lf 9372026955618059157562) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 1597507) (lf 132507192090799) (lf 3375485)) (node (node (lf 125906229436579) (lf 1080981565829988436) (lf 125906229436579) (lf 125906229436579)) (lf 5436465223) (lf 7986798679) (lf 1035927976698888220))) (node (node (node (lf 11074117765) (lf 9150404814656219037748) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 6493920523659648335884) (lf 16040468655) (lf 16040468655)) (lf 14967005387) (lf 3277089)) (node (node (lf 11879587985) (lf 1116992771199762486) (lf 11879587985) (lf 11879587985)) (lf 1107989974220161174) (lf 127008828350631) (lf 3424599)) (node (node (lf 2214846487) (lf 16107044948) (lf 2214846487) (lf 2214846487)) (lf 55531042086981) (lf 9372026984762097385646) (lf 819754091852234763)) (node (node (lf 10847144912193109417990) (lf 1117024657037197396) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 14966972615) (lf 8121032793) (lf 128649974611996))) (node (node (node (lf 145136608681990) (lf 139650057355316) (lf 145136608681990) (lf 145136608681990)) (node (lf 132503030833297) (lf 7969786150348663422988) (lf 132503030833297) (lf 132503030833297)) (lf 140202699579551) (lf 3522861)) (node (node (lf 7748434236364146507923) (lf 9150666024534118629430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 104466155454634) (lf 1621361844068098148) (lf 3178857)) (node (node (lf 12819095703) (lf 126459138850916) (lf 12819095703) (lf 12819095703)) (lf 15503909063) (lf 16174940336) (lf 15436144742)) (node (node (lf 1400875) (lf 9150666042126304673878) (lf 1400875) (lf 1400875)) (lf 14430134467) (lf 14093884496544902398014) (lf 8412526040109193527340))) (node (node (node (lf 253963) (lf 1116991671688233012) (lf 253963) (lf 253963)) (node (lf 12550824099) (lf 891795196571336726) (lf 12550824099) (lf 12550824099)) (lf 15772459235) (lf 3162431)) (node (node (lf 14429642899) (lf 1035930175722389562) (lf 14429642899) (lf 14429642899)) (lf 11732696719070832541726) (lf 62129856929895) (lf 3457393)) (node (node (lf 15235063971) (lf 136347495596108) (lf 15235063971) (lf 15235063971)) (lf 12175328513094792527882) (lf 1859795) (lf 819749693805658140)) (node (node (lf 26941055131685) (lf 9150666050922397696102) (lf 26941055131685) (lf 26941055131685)) (lf 103367511432038939215151174) (lf 3514795) (lf 11543511084)))) (node (node (node (node (lf 1597573) (lf 8634103141776224976940) (lf 1597573) (lf 1597573)) (node (lf 3288719399) (lf 891803990382395400) (lf 3288719399) (lf 3288719399)) (lf 9076798001593970114710) (lf 3162395)) (node (node (lf 2214731789) (lf 136351656640566) (lf 2214731789) (lf 2214731789)) (node (lf 4228309015) (lf 972886378143219782) (lf 4228309015) (lf 4228309015)) (lf 125909249589412) (lf 3457357)) (node (node (lf 12550627475) (lf 786508) (lf 12550627475) (lf 12550627475)) (lf 13356277955) (lf 140203907735759) (lf 3473789)) (node (node (lf 12148056197) (lf 131948912312404) (lf 12148056197) (lf 12148056197)) (lf 6375989323) (lf 16712130791) (lf 1053944574500093980))) (node (node (node (lf 13221798021) (lf 8633913994989921583156) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 7453151215494289850380) (lf 12819226791) (lf 12819226791)) (lf 1826911) (lf 3211559)) (node (node (lf 1204243) (lf 8855401025763917086774) (lf 1204243) (lf 1204243)) (lf 8120623157) (lf 135805189808295) (lf 3318163)) (node (node (lf 4228112411) (lf 125358687682646) (lf 4228112411) (lf 4228112411)) (lf 125357547602052) (lf 62129856913457) (lf 12214255627)) (node (node (lf 12282355879) (lf 1035945568885276758) (lf 12282355879) (lf 12282355879)) (lf 1712209) (lf 16712122584) (lf 1053959967663112220))) (node (node (node (lf 614411) (lf 1144013269854945332) (lf 614411) (lf 614411)) (node (lf 3691421747) (lf 7010456384819777716246) (lf 3691421747) (lf 3691421747)) (lf 53332689952801) (lf 3309873)) (node (node (lf 46732801187861) (lf 117660227125306) (lf 46732801187861) (lf 46732801187861)) (lf 855786745484361882) (lf 13355992209000575549514) (lf 3391851)) (node (node (lf 1318945) (lf 139653278580836) (lf 1318945) (lf 1318945)) (lf 14564253893) (lf 974931) (lf 16107233392)) (node (node (lf 90068884532267569981440010) (lf 1053968763756265568) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 48933972369477) (lf 140203773386943) (lf 9371756731943835041836))) (node (node (node (lf 647199) (lf 9150611980239078457396) (lf 647199) (lf 647199)) (node (lf 3557187605) (lf 8781505950983259668512) (lf 3557187605) (lf 3557187605)) (lf 15504007363) (lf 3350935)) (node (node (lf 100615985488019) (lf 1144016568389894202) (lf 100615985488019) (lf 100615985488019)) (lf 105015911309471) (lf 62129856897071) (lf 3424627)) (node (node (lf 12013887651) (lf 1035953265466703948) (lf 12013887651) (lf 12013887651)) (lf 15772246211) (lf 991349) (lf 1080958476085461020)) (node (node (lf 24741897609229) (lf 9372026982006338224234) (lf 24741897609229) (lf 24741897609229)) (lf 122610110881991) (lf 3260681) (lf 131952938975276))))) (node (node (node (node (node (lf 548869) (lf 1053936877918847020) (lf 548869) (lf 548869)) (node (lf 11068316684945203691532) (lf 76974069186572) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 122609976631447) (lf 3211535)) (node (node (lf 1433745) (lf 9150666023434607001652) (lf 1433745) (lf 1433745)) (node (lf 33538661720085) (lf 7305766428382346068006) (lf 33538661720085) (lf 33538661720085)) (lf 1876069) (lf 3260743)) (node (node (lf 14563942551) (lf 9150611983537613340730) (lf 14563942551) (lf 14563942551)) (lf 140200551833759) (lf 110620845065368920025317422) (lf 3408249)) (node (node (lf 55528894275589) (lf 1144040757645852748) (lf 55528894275589) (lf 55528894275589)) (lf 44535388872717) (lf 8523817079) (lf 1026919677798285340))) (node (node (node (lf 1597587) (lf 9371999926323713490988) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 1071965570347876360) (lf 7449468971) (lf 7449468971)) (lf 66526963769429) (lf 3326235)) (node (node (lf 5435957257) (lf 1116992771199696950) (lf 5435957257) (lf 5435957257)) (lf 100617327796375) (lf 61029942616135) (lf 3375445)) (node (node (lf 18143888187405) (lf 16643981388) (lf 18143888187405) (lf 18143888187405)) (lf 14161600707) (lf 140203773485263) (lf 3408255)) (node (node (lf 125906229436549) (lf 1053968763756265556) (lf 125906229436549) (lf 125906229436549)) (lf 14027448523) (lf 17114783927) (lf 786460))) (node (node (node (lf 1237127) (lf 117659824472116) (lf 1237127) (lf 1237127)) (node (lf 11216124826914795126800) (lf 8781316788803793485836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 105785658228184424395685918) (lf 3162411)) (node (node (lf 12013707411) (lf 8486529194683838267446) (lf 12013707411) (lf 12013707411)) (lf 34638576050203) (lf 1108016365720617126) (lf 3375461)) (node (node (lf 10805829787) (lf 139652339056726) (lf 10805829787) (lf 10805829787)) (lf 12027736550504854511622) (lf 1657386792661942320) (lf 688139)) (node (node (lf 11879637157) (lf 8634103164865969160278) (lf 11879637157) (lf 11879637157)) (lf 16174948559) (lf 1007675) (lf 1117021358502264860))) (node (node (node (lf 94567664820356) (lf 1080962874132299828) (lf 94567664820356) (lf 94567664820356)) (node (lf 12282405043) (lf 8191102048734865047574) (lf 12282405043) (lf 12282405043)) (lf 1859683) (lf 3522869)) (node (node (lf 10256632915856606773254) (lf 131953878499386) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4094074909) (lf 131407411765419) (lf 3244399)) (node (node (lf 1335331) (lf 131957099724906) (lf 1335331) (lf 1335331)) (lf 14497136836) (lf 811091) (lf 9060483156)) (node (node (lf 129205167055019) (lf 1144050653250650208) (lf 129205167055019) (lf 129205167055019)) (lf 12544308436063486509076) (lf 1148553160883421374) (lf 102266124582956)))) (node (node (node (node (lf 286739) (lf 1035922479140995116) (lf 286739) (lf 286739)) (node (lf 96768634470564) (lf 104461859881022) (lf 96768634470564) (lf 96768634470564)) (lf 135804653068439) (lf 3326223)) (node (node (lf 1695879) (lf 12214501430) (lf 1695879) (lf 1695879)) (node (lf 12148162708) (lf 8781505954281794551846) (lf 12148162708) (lf 12148162708)) (lf 13134604255219359170596) (lf 3195211)) (node (node (lf 14496825494) (lf 9150639005135377612858) (lf 14496825494) (lf 14496825494)) (lf 1144019321196232862) (lf 132507192090855) (lf 3506553)) (node (node (lf 12148056227) (lf 1144050653250650188) (lf 12148056227) (lf 12148056227)) (lf 1495239061920055308) (lf 8523800679) (lf 100061195714588))) (node (node (node (lf 2483101701) (lf 819754093328646196) (lf 2483101701) (lf 2483101701)) (node (lf 11879702699) (lf 6051198665889813790732) (lf 11879702699) (lf 11879702699)) (lf 1827019) (lf 3522845)) (node (node (lf 10805715085) (lf 1026920777310175286) (lf 10805715085) (lf 10805715085)) (lf 135801968320663) (lf 108203214782563847118798886) (lf 3490133)) (node (node (lf 10478020867438799912972) (lf 15301640276) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 8338874188302428700867) (lf 9372026984762366017710) (lf 1105948)) (node (node (lf 10846928735012479320070) (lf 1080992560946430036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 13893198023) (lf 9372063017957162926262) (lf 16107044892))) (node (node (node (lf 1188959098322862084) (lf 128654940913716) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16174686383) (lf 7969732107153134878732) (lf 16174686383) (lf 16174686383)) (lf 17114587343) (lf 3309867)) (node (node (lf 14161207443) (lf 8634112154473037873206) (lf 14161207443) (lf 14161207443)) (lf 105015911276715) (lf 66528037642341) (lf 3506533)) (node (node (lf 10671579287) (lf 16107044960) (lf 10671579287) (lf 10671579287)) (lf 15503777987) (lf 16175186096) (lf 15301927012)) (node (node (lf 1360036) (lf 9371981935014948159574) (lf 1360036) (lf 1360036)) (lf 5839167571) (lf 69826438225983) (lf 6715425585324827770924))) (node (node (node (lf 253969) (lf 8634040095779488186420) (lf 253969) (lf 253969)) (node (lf 12550856883) (lf 8191210135125922136086) (lf 12550856883) (lf 12550856883)) (lf 7181459523) (lf 3391803)) (node (node (lf 84023517546408279781031942) (lf 1116994970222952506) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 69823216705567) (lf 130857655943338) (lf 3342703)) (node (node (lf 11208532131) (lf 139654083887216) (lf 11208532131) (lf 11208532131)) (lf 58829040083011) (lf 2023651) (lf 136348502524000)) (node (node (lf 1053944578930204834) (lf 9150666049822886068324) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 52232641470535) (lf 3293443) (lf 11543347244)))) (node (node (node (node (lf 1106053) (lf 9150548925446248644652) (lf 1106053) (lf 1106053)) (node (lf 96768634421388) (lf 855766396733407240) (lf 96768634421388) (lf 96768634421388)) (lf 9076798002144061571222) (lf 3277079)) (node (node (lf 927837191354318982) (lf 126456051843126) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1499191) (lf 8781505959779352690736) (lf 1499191) (lf 1499191)) (lf 15369781444) (lf 3375437)) (node (node (lf 10404224882845061103626) (lf 9372062984415078187066) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 4765294659) (lf 140203907735783) (lf 3391869)) (node (node (lf 12148121765) (lf 1117010363385823316) (lf 12148121765) (lf 12148121765)) (lf 6376005711) (lf 7986798647) (lf 1053942375476805660))) (node (node (node (lf 13221601413) (lf 9371765743541136310324) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 7010429357724455305228) (lf 11745452199) (lf 11745452199)) (lf 14967005339) (lf 3195173)) (node (node (lf 14027071633) (lf 963870382258569270) (lf 14027071633) (lf 14027071633)) (lf 1107986125593821334) (lf 135805726941383) (lf 3490135)) (node (node (lf 4228128799) (lf 16643981396) (lf 4228128799) (lf 4228128799)) (lf 55531042021381) (lf 9372022478413690945710) (lf 12080701492)) (node (node (lf 88859811120685952352403462) (lf 1144046255204073556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16040714439) (lf 13872496543863466164312) (lf 136347495530524))) (node (node (node (lf 106507) (lf 98961684267060) (lf 106507) (lf 106507)) (node (lf 16174686353) (lf 8781505939988143390732) (lf 16174686353) (lf 16174686353)) (lf 1144036915261587614) (lf 3178801)) (node (node (lf 1220629) (lf 9372062982216054931510) (lf 1220629) (lf 1220629)) (lf 104466155454618) (lf 1925227) (lf 3211625)) (node (node (lf 14966579351) (lf 128658162139236) (lf 14966579351) (lf 14966579351)) (lf 127008023044291) (lf 974965) (lf 15435874315)) (node (node (lf 58827831877675) (lf 9372026971011221946454) (lf 58827831877675) (lf 58827831877675)) (lf 14430134419) (lf 140204310388959) (lf 8633886968994110799916))) (node (node (node (lf 385035) (lf 1144013269855109172) (lf 385035) (lf 385035)) (node (lf 12550824083) (lf 7010483408616565243930) (lf 12550824083) (lf 12550824083)) (lf 15369789635) (lf 3244351)) (node (node (lf 12282224791) (lf 1053944574500307002) (lf 12282224791) (lf 12282224791)) (lf 11732696719070564040734) (lf 69826572574827) (lf 3482023)) (node (node (lf 11476983971) (lf 139646433132620) (lf 11476983971) (lf 11476983971)) (lf 13893198019) (lf 1859763) (lf 11543085084)) (node (node (lf 33538393350187) (lf 9372026979807314968678) (lf 33538393350187) (lf 33538393350187)) (lf 103367511432038939215151126) (lf 3178761) (lf 125355869110316)))) (node (node (node (node (lf 1204359) (lf 9150611975841031946284) (lf 1204359) (lf 1204359)) (node (lf 4228259887) (lf 1071947978161569800) (lf 4228259887) (lf 4228259887)) (lf 1777753) (lf 3195163)) (node (node (lf 3288473613) (lf 139650191573046) (lf 3288473613) (lf 3288473613)) (node (lf 3691307031) (lf 8191291228506517274698) (lf 3691307031) (lf 3691307031)) (lf 15369535652) (lf 3490125)) (node (node (lf 102265185853586) (lf 15301640268) (lf 102265185853586) (lf 102265185853586)) (lf 13624713411) (lf 140203907735727) (lf 3506557)) (node (node (lf 15369412773) (lf 136347495694420) (lf 15369412773) (lf 15369412773)) (lf 7449731147) (lf 16712130775) (lf 1144016568389681180))) (node (node (node (lf 73735) (lf 9150422829054728552500) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 7674512144379207122956) (lf 16040452263) (lf 16040452263)) (lf 69825498701911) (lf 3227943)) (node (node (lf 1543675923) (lf 9150548930943806783542) (lf 1543675923) (lf 1543675923)) (lf 20938407988) (lf 1108016365720846534) (lf 3408225)) (node (node (lf 6375596059) (lf 126458199326806) (lf 6375596059) (lf 6375596059)) (lf 1630279) (lf 62129856716849) (lf 12483354682)) (node (node (lf 15503581351) (lf 1053959967663194198) (lf 15503581351) (lf 15503581351)) (lf 53331750412365) (lf 16712122584) (lf 1080981565829988380))) (node (node (node (lf 1155085) (lf 98962489638964) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 6493974572352735019030) (lf 3959857203) (lf 3959857203)) (lf 53332287299617) (lf 3326257)) (node (node (lf 12147925139) (lf 12483035194) (lf 12147925139) (lf 12147925139)) (lf 4094124085) (lf 13355992209000575549482) (lf 3441003)) (node (node (lf 53328528777233) (lf 128658296356966) (lf 53328528777233) (lf 53328528777233)) (lf 14564335815) (lf 974899) (lf 16643981319)) (node (node (lf 102816082665643) (lf 1117019159478976608) (lf 102816082665643) (lf 102816082665643)) (lf 46734814781461) (lf 140204243271902) (lf 100067101294636))) (node (node (node (lf 647215) (lf 8634112153373526245428) (lf 647215) (lf 647215)) (node (lf 33538661834789) (lf 7969759141945038684196) (lf 33538661834789) (lf 33538661834789)) (lf 15504007331) (lf 3547567)) (node (node (lf 118209782145171) (lf 8412679170193105797178) (lf 118209782145171) (lf 118209782145171)) (lf 140200551866551) (lf 69826572574799) (lf 3473779)) (node (node (lf 15235113123) (lf 1053967664244621388) (lf 15235113123) (lf 15235113123)) (lf 128656686538946) (lf 958565) (lf 819754091852234780)) (node (node (lf 33538393350181) (lf 9372063010803357253738) (lf 33538393350181) (lf 33538393350181)) (lf 122610110881943) (lf 3293449) (lf 136350985551916))))))
set_option maxRecDepth 524288 in
private def p25826 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c0ee437580ba0dd22e8c5c30ba10b262e382c8859b171c16642cb8b8e0b2a1f0c58107c1174e2e185d28ddb2a943d744938afe124a246c57f0919123e2bf848e8dd71c2c37e46b58e161ad2365c70b0d951b9638c87168d331c6434c45eb8e0617aa31cc7030c711b163888b5e8d1b1c44372467f8e221a32339c67f0ce5199e33f86668cab19fc32a462f8cfe18ba361c6c50d851ade36286b68d5f1b14357469f8d8a1a7a316c6c50c591b8637b86e08da71bdc369469d8dee1a72366c6f70d9917be39285ee8db71c9436d46d18e4a1b4233ec67d0ddd1a9633e86a48d7b1af437646d98d7a1b62335c6bd0cd51aee37586ba8cd31bac33446358dd618d231bc7130c6d172e39085ca8e371c7c2e547178e2e172a38ac7150b951c0638e85ca8dff1c6c2e5456d8e0215b237cc6ff0ad917be37c856c802b17bc00a45eb8bd60052026c0a3007e01325d6c2c7027a08941784b0180862c0258cc0c100822c622eac5c30ba92aa60248aa8838b01240e24103808e040a551c0491545191e1208b4682c3191c0ed404d82c201325a0c45f16812eae240802a8ca71bdc3294ba9885219662cf85b88c9319643244b51827a010c1508b5080ab029402a435980960d625d3c5110bc919ee35e867a974b02943214ba3853e190a532c29b053a299234ac67d0d291876388861c9743009c19e4b9f8292025a5cec02906792e6e07c841897330d5420c4b13962607725cbc23b0a6d181602186048c1702b457e40818c1602025cac0b917270ea404b4b91879e2aca5c7c0b90be30eac04b40658be201925c6c3b7012d2e2e01f8b1e97131a042fb406b816601aa5c3c31b16c12e1601f804d000a06ba31dc63b01012c061118b00970702e45bf4b818d061a3e389868e96ff08bc04b4605853606da028c03f0102181438885f700a200145814b7d84aa025a5bdc03700d12de62e7844896ef02e45b94b2981022ca40744b7585520c4a5b9c0490462025a5a0c0551682058a5b6c13d00b22db25b8c03500d92dbe150864296db03045b5c2a1167d2da6052839b0bd92cde1c9803f166d2d9e01f834296cb08ec0f8404f807e001c027460f8c1e02025b1c03f01d12d8626c83748bdb00fc2f64b5f8c0a02025aec03f00a92c0e58181b08df71c6437d856c96b717ec32d4af995f201525acc0a3043a190a5abc03f009d2d5601f8031009d2c3e22e83c48c8700fc59886bd0c8606bc0078005161d2cc601f85ff0c322cc231dc63b036919e637586788c9f1af43274b53846a14da345c67d0d1517c62f880808c0f181c0404161968205825a8c0c101cd076602d81d88cdf1c643374b4f81ba24ca5a6c177046e07c25a5c5cb0e0e1c6438b45f58bea1aba384c70b0e111836306808095ff1adc362872c8d531c64354464795fe191a5a4c1bd056517562c8843f0ba92bde0578af68e471c943918aec968f0eb404b4b1381022c4c3244b458e22191a5a1c16d095a06da31fc7030c7d2d0631985fb8e0617ea59fc04101022ca4077466d8e4a19b259ec6490cb2091a59ccafb048d2ace2b685cb15661be2593cb090ba92c8e2be8aed1613172c55987228d0b15b458486c68c772c9c31f460380862ce22f8c6050e22180a2f4c63b0c8617a42f885f70d122c8a304c609010117b604086050c1217a42f685f70d0a2c8e591805096771c0c3424b3982da06c259bc31b06852cd618d83f306912cce11c81f08c2b010405280810c0a18242f485ed0bee1854598c04d0006039a32cc7130cb12cbe0a5830e965b0e9c04b4b25964a0202595c7030c292ca630a8b278e061822592c60b1592039a32ec5f10cb92c8e00383428c231c443084b21808200bc0518b1f809a2be60408af90bed188e3758622963b05441874b1b84720c3a585cb0b0c752c6609d80e6962f1c4431d461f8e26187a57ac08515e91a063888680962b020430f8b138e26181a588c233061d18c6054816101022be431846178c2e1bac3204b0f81ce0134586c61116171c442fb4b098e4a1be2583c5f10c852c1611e82b68dbb1c6436e4b038c8602042f8860c960305b40d74aff8bd2195c1224afd848a2bee040865715f31c443024af78066019a37ac5450be717cc37a4af5810e0c3a4e0c5870ba60c364e085b686170c34048830a95e7145c2f04af182f205ec2bd45f58bea1c3a577c0fb056d2bb62c38abe8cc31c643304aeb84ce0a3a574c5930ba92b9e35487190d7d2afe2e185d48cc7172c55f866295cb0ef42a646fd8dfa15b2315c62b0d571c2c3554ae38b3a16ea359c7250d652b86385866295bf0094013848495bb05fc11d81ea95b708e40f44ad9846e07aa56bc46115ab1c2438586c095a70b5c16d817115a308e40f54acf881a101406a4acd848e18ec38886568ceb1c4433a4acb8d0e2b263758616958f09a41464ac5811e00aa561c57f09262b062e586cb157f1c2c38d4abd82e605d42bd4abb8772025a55cc56f0aea105a55bc59d0b7d1ae638886b88b7b166c2de4ab58122059220dc0b504b1105611a8534834f106c2b88414832b069c0ca802a95671c9438a4ab182ee07a2557c7070d931c643644aad84062aae2e586530dee1c72554c4bb15452706382899d8e4a1c8a4cac995133a108c4e04995884a109c4ca4aa78f5e0b8c4734aa585d21ff2551c177046e07122dbc57d0b6d) (q (ReplayFast.packedGroup 6 0x337e025804919bb11cc2624cdb8bfa1a1c027834099b312cc2bd45e98bd206c266bc1f104de0b5a5a0cb410d453356291847b097d2dd611e8b7499a7022404385dd0a6d33462d385e0999f0cb42bd4ccd844606da665c0cf0812040a664c67d0a0d331e2bd8cc58766138c196837e99871c0437084dc8c57018c174862a9983145c65fc5a30bbd32f62c485b6997716b42bd4b7986ce2de41b54cb988d6123265bc14b189532d62c385b687bf159c1ef8490995f0ba46574cb388e6125a658c47503c213b2657c063195b1c0434e838e995716b42094ca986720cec015462b825e18ac1f24ba180322e82653c03700d92f565ea8b568b2f165c2368ab295e7168c5794ca585d61782651c58104c20bb40bf4a8b88d215fc5594a6f94de0a7c5454ca18486082264fc3190cd719ac00a4c9d989a118a64dcc21185d32660c28288992f15b464ac6af07c1324e27985d2992310ac647c35506cd3236287854e991710f421d4c89873e142c35e860c990f172c317812c990b11ac2474c838cce1ac2338c6e10ce11bd637a870099031c04366848c98ff0ef41b44c7d83ae11b46004bef87362fba600cc0109bd31ee58485d282ff171c170817e98f3171c0bf45f58bea0f8a602cc050dfd31de61083e098eb15f42db87070d921b942b0848e98e7156c2b383f482ff075c38a866d059105f60be817f0af531c602d821b0c1931be22b8c6d810a0f2a5c0c39b06360d245c0837498d702e41e54c69873e0c6c256834898cf03045944c65845205143044a15813e02a450a4c6382d20622630c0e10529317e0a882d3023d31762c785d298b702d40a5809698b302d40a68096954308bc1058a9d82e207a2391c7230e092a465508a91095a2a7262bc34d0055314e0238c5298ab11ac2484be397c60d02629c04b034d02be05b80af147d31461ca8be3068d2a6e26c8a9a989f12ec0e24c4d8d861c6a625c239012d312605f80c114552ca60208b28988f00f40154c4582d607f40ec4c438112021c2ee85328c93086c122864903b1076e10d816b03ea076a620c3a3094e0d0a61fc53f049130f60a780cb020530ee0a882d3187308e41844c3785a62b6a61ac4df18670bac0ea82d4986311a42474c2f879e10841f14c2d879e30b2396c4630d861cb2616c4210baa0f8c3558728985716842dd4c29818a047a613c4f70ba5309636586de984715dc24e4c218d5e1c6a60fc6a90d9212342b383e0983b09a41474c1b833e0a4260cc5ad0839305e1338c10982b16b415a44e18e021b842704c1384ce0a42608c5ad01f60ad2607c1a3158d303623a84ea981710ac1b54c098b5a03ec603c42b082d301635583e2980711e423b802a98031b6c38a4b7d849a2df25ffc51f012d2ff606e812c97f7078c2764bf988ea12625a5cb4b0b6d2fde0f182d497eb097c1664a6d82e207aa02bc05d00ae29b2544c7090dbd29b61e0838a94cb29b4532829f15112fce23584e08bcf16942f346f980861a2459d8b070c12002c0d846d3895e1b4c37c42f9858e0be25f8c0b702c92fbe18d8be48be3053405b85f08e3301041f98719159603ba5f6c03117d702945ab4be988f613aa5f3c03117cb0d0c5f1cb8916ad29b65328a6c97c314ec253850697bf0a740734bab81a209a408f404d826e013259ec1410542039a54fc10307fe0442269c5b509a52a6e0fa816b16790ae6111816d058e0a8415c448389062eaa54cca9b072e0e8454c4a9b953e0e5454d4bdd896212dc2bd4bdb86b20d925ecc2a117592f5e19483270af52c4e02d8225058e2c4a5eacb0b03612d461508b510c2e06ba5e9c02f00a50ae615c81dc97a314742ef4bcf84ce0a325e6c3b506b12f2e331828897932c5c5e14bc78c021a941e24bc588ea125a277c51109dd2f0e14d8b00973f011c5cf4bc182b20c225dfc23302b22e3a55dc15915752ef628980969777030c081464782aa011c3234bb980260d0a5dbc2ad054a15ea55dc24115752ed623a84f097670a7c58c4acd843a12a429e8acd03612ec61f980ee975f0a5c1844b87970e0c225cac31d06b1192e58385ff16b90ae615c864a970f09042ef4b7987520d6259ec21b167a076a5b6c5dd04820c425b4cac109212d9e01280cd051e06a20b0c16d00b6058235bc6b70ad92d8e2fd8b5c96c32c345ab432386460c842bd4b5f96ae2c3458c4639831218e43254b598e361b0c23042b98c7e2c02158c2b10ae60ae25a1c5b505812d062fd8b5680ab00fc02a4b35807e2d020b0c21b02c1019602b80649607010c581463b808618ea593c5c3164d2c8e0518b84964301745b445e9808a17a2587c13516412ba61cb8b0e954b087c12449c180ba2d82392c05d170d1c861d28b788e3f08a45b6471d808a2d0a38cc39d16691c5e2e18b228e27012c5ca4711826a2d8a385c13516b11c0e1ca8b668dfb170c4e046f78b862ba2029c03f00a513862e284e089bf171426f44dd8b8a1372248c57f092106be02181ae83b7016c0ed411580b2045208bc059022d0d160228344868701141a1437380ba0dca1a0c04506810d260228348868f01141a341b3808606ca0dbc043036d06c602181b0836b010c0da40ef808203ba074c04101d103ae02080ea81db010407640e78082039a1b8c05d06e11bbe1e083888513160c14443e78b020f9a1f2c58107c90f8e2c083e283bb) (ReplayFast.packedGroup 6 0xdfc3e4c3a71b491ef612981d2825304a436fc2530dbd1ed60cd82168ed736a41bf472b83361262371cca9092d1b7e0cd81d283bf0e9c1bf412983aa0db40948cc108521b8c0ef8d691982077c36f8d4b0e5625a2332c6650cce1abc2e5856307c91cae6a58d388dbf33040ef872b12ad077e432885303be355c425884d17e6132c36f86cb19720cd442141df8b02077c6a5884e8dc7166c6a085df059e10c4663442985fe09fe2d385e283bf21ec6c38878825307541b681290b0634f409481d506da077c6ab82e70f521e845f983350dbe1b8c365869f1a1a0e340c0805f04a6085a0efc27f07a604a40ef81d51b9a0db4214876b1a96248c19a8da10b060f9c357871b0b8625aa214c27f07a604a40ef81d51b9a0db4214876b883e104c0d38cab0ae61dac21982d68e57160c6c389548853255c2c185c509c21c6c2b386af07c603746c7427f8252160c0ea836d1a7a04a42c181d506da10a42e48d5705ce35ec3d487a50f4216442358bf3079e1b7c37586cb04fe3432214c12906da10a4395841f0b811cae2c181d50e56352c3da80dd128225ac4a685c319351ed63de87c90f6a0f3c2e18dd4937f094c2aa472b9ade255a214c1290b0607541b684291a961cac4df89ff0f8e26244e885c301ba0cd41e78d888e57352c2c189410f5a25ac1e780dd0b8630122dccc2107cd10a6094836d12ae160c0ea85c51b1e037449e8c9b129104a60ea8dcd06da21940948431086610a46a88d5710aa212c5f986df0dc21aac3958dd9083e2adc42685010b1e174c17582d70ae616e26ecc843108e375e19a8ce89bab0cd463b412986da0754429812910c9374e215841282531604421884b10921e04427833517e6109c69f86df0dc61aac34f83e702520e326e8c5a9097d373e21f8c9c9b9b0c941d7837e937f109c21189bf1a7e26ea6e5c5c508d63726560848e998717142358cc29b8f16942bd4dc588ce125a6e1c6cb18a9370604983109b7f118c56acad50b6d355e6ab884e9b7b15f42bf887c9b771d846dcc2bd0e7536de16f88e89b6b0af44474db387aa00aa6d8c3e707c20a141ef4daf81f634726a9c1c1098534ee69d8d528b3f167c2094dad87ca36ae35786ce9b530cb418f84969a8b08bc6a24da78b560aca6d2c3b30a99368e6ca88529b4303743d64d9f899a32f26cec5750ade104a6cdc331092d366627c84cd0df9365e2b583e29b2b0b9c3d84d93899e15126c8c6ab05060f8a6c7c5831a7e1ea26c6c469099232026c5c19b093d362661083e49b0f11b42704d858b1e13e42e849a7934e26ba6c1c1c5039d10a62cf84290825360617e82b49aff167425f4d7d85ce1eba4d3c4f9134d35ee17387b2935313dc28089a89af300ac13b8d7787ae15ea6bac3d701fe306269ecd4d1a7921966a688649ae7109c1f34bbb9776043a5fac2df17e935c627a89ac9adf17142c0893d0f52252406e8c9a9adb1acc07283f69ad713dc37e4d6985ce1ec46b3c2bd0f1535962c180dd1809358e2be858110d1358627c8c5c9abf051c04b4d5d85ce1e9a270c5c509c1356e2e186e50e0e32d26accc25091d355e17387ac9aab1c1c2db4d5390720b8c3c04d518b02213c69f884a9a9f08ec2a84d4d908a0b9c3d1486590c221946a5c57f1a7d35264ad8d47857a22526a2c23b0a9d350e1af84c29a83166c2f14d3d9266171469e892e9a7f171469ec46b09c134ee16f82e70f31321e2c082e701ba321a69cc2bd113134de0258364907b171c2e2883c9a6b109c2108870910b170c2e28884953f055c54f4b13827a2c4a59ac0a716692d9e0618b669a0b029c6824d018766340266dc0a719b534ce1e98c08987f02b461f4c6580863192637c3ab18dd31460538c508e33050c38c42f9844a0be25f0c3a317c12d461148b50974b08745d243f98b160fe2698c13f022d318e0178c6298b708cc62d4d2f829a115a5efc14117bd2ba60558ae893830e7c4e0472587361c92390c1450e411c76113871c86e30e4c1b84b7582aa2dd250ac0a5142934b62648c30989f08fc6274b6d82b22db25f8c14d17e134ae13482d495bb139456e4ab1846e2ac2694c4ad0bd1349e11d80969a4b0f042304d23830a081a690c26f0565347e36e86f10a89347621581a697cb2f940d94d1b8aee131268cc0a50bd1345e2bc82b69a2b09a416b4bbb977604422f4cbe50bd133360b68ccc9a2700e40714d1191b60b8c3d14d0f85c61e92686c33518a90fe621183cf07f1342e2ca858b0b2227e2684c2db04162b4a683c9ab066a2612682c45f0789340e23f802a861b161c18685d086e30c641c083709a03139c1bf4ad982ee2b6267fc229053618ea3b5c155062114be0b781c48a5b14b404a852e8ecf078c10747658ed61d9c21287648ed7109c211876a989b31342324c718a1e130a0ecc1d90c9e31c267ec297187533ee0a18cf987e603a267bc2a10e1533d60b68b028c07088c30142bb8b4e0aea679c473093133c62ba856f083133be347863c898f08a45b744c3898e15bc2614ced8b0e1742672c5a319c9319e09d8c6695cf2b9c1f34be5802600145f24ce9879e0f825f3c31717cd023e047808b0096011c674845699d710b42e04ce987a61062673c1b70c2e03ba672c04b0092145c26342bb8092011c17f826f0575338e2cd85ba9847068c611828c99c301240238267056d))) (q (ReplayFast.packedGroup 6 0x2b9e57384609bf30f042a34df78b8617144ff4df587620dfa6f9c5c50dc937c628e83c70a9937be239849a9bdb0d546e84deb8b560d542624de98aba1a6a6f3c1a1093d260e4c188529bcb164c2e94de3879e1a6a468c5870b1a16244684de188da13d426f4ddf898a12fc0df85329bb70d3c2614dd985ae09d613a82770055370613782ff0b4e0e226d2c58d0b1622426cbc22f03d535fe0d0849a9a8b162c2c688b695bb0b5456e857a9a7f0c7c1bf4ccf84ea11e42bd4ca185ca200261ac46d0a0230d462e4c9b8b56070423984c0992b13e4266854298ef254415e8892861b10fc212830c984b09bc17f82d687170f04031838a96a706145614b4b8aca0a223b5c3a70ed52b9617287f895af0b943fa4ad18ad20a221c4c38905a9260e17287fe80cf00cc058806692ff0b6c56882d692fb02546e0497385ce0b943bc48c38afa2d2a454c57705a9229e23c8191093122962c38589130d21fe2d4857a90f70614408486f95ae32d2430cc950d9d18e631c878090b30b9c6ec4827866a1fba244c4891565208619a869a903b1c6c55986af04fa0f8a40dc5010b1e174240ac335183d204e0e08dda901f09f4559480b8dfe1b2c13e83df1565201e1f98a42900b1b2c61848038ad60a223f2cc9b0d9d1f8621f85d08faf0af43ef47c996a6155237bc5ab056d1a6e2c08c768b7b1bfc57086ab1b2e0a222ddc3d30b4316b407d84168b3f095c12780968b3b0d54209438995b23482094c3d3082501862ce880300c204a4214888f057a338c49b412990062114030c12900c21e043d6836d0f521ddc3d082e5071101862ce812900c2167c06e82e706da248c3fd895700c61f222cfc1290b3a0184214836d0b3e0b9c2c085a10712330c27985df0b36249a2d0cce312b5167e2e280dd05ce16042e5871b0cce1abc15e87e11bbe351a030ccc106da018442c87d710f621fc19a806308d20e3434d86cb0d56123426588830b7a2ea420f8ce910dd0186161836d0fa20ba44218061109516762cf87a30b3e24cc401859f02520db46e685a10b76160c3f2858305ce0db42e287010dc237742ce871b0d3e172c32a892f030a330c279880500c60e2c37b8208900b37344b98d7f12e916766e6836d101a20444078cc30b3a13cc2a68de1097d16ee2e287d310ae218417480630afe330c38d84f30d3e2b941c545a18b421fc42e2857d05ce1c6c34f85cb0caa2464031838b077a24bc0c28cc3041213cc2dd47e58b8a0b9c38d869f0b9619544bb8813134a018c0c28cc30716082427986f7877a16ee12185508b4315f42e287d310ae0ba4031871b0d3e0e341c58331077a0d922cfc59f0f5a04a42cf87811b9a16846d4837f074e0ecc37b85c50b020db43bb82e50e021b843d98ddd0f551686094859f0f020db43bb85c505ca1e843d483350b021c6c37f8d3f0d3e1b2c1c681fd1a19167e40181290b7620146e6836d0fca037417385811b9a0db42cf85a100c61f244f689eb0b861c6c34f86af071a0e2c19883bd17520d8c4e3841f079e0f8a3e4c581030a0cd4332838d05121a742b287008b4325fc4c488a504de16843e4837f06570cac667459f8b02201c40e8827104a0cd42e1871b0d5e0f9c1f2841f079a0f3c2cf88148fcb0b9c2c087e51246018c4b585c30e361a7c1c6833512ad1f9606e82e70b02201c40e8827066a170c38d82bd0d5e1f941f383e5083e108c1e68cab102920162c0836d110a1f5c1748ca11b4916ee2dd88039b52219237bccf30986071c2a845bb984a351409480dd05ce17142c0836d0b961c6c372862f0d3e1c9c46188030866201416c82db00c60e24175857304de0e2c097880b0b76232c4ed845d0ded202e2dd89f0900b16042e287010dc21c6c35785cb0cce37341b688051bba202c0c28cc3051213cc2b5825d0a9a0f8c1d3841f06fe17041968985114e16ac25f480b93022b8c4be48058b8a172c333898f130630ac454480385ce16042e287010dc20db440183891042207c6ee8ae310350e262c083889007171438086e11b9a0db4401880b1012330c6ee84f3100a35fe6bf854d1bc30cb40ef48c38b021714173871b0d5e1a7c2e586670c5e03741b682bd08660b6416d82eb04de1f846ef88cd1146230c38b80630716117409747e18b021f824ddc423084e26ea6efc581030a372c144856b0b6a0f8a3f0c7e30fc20e2619a8388984b04a461285c50b021f441748ca18b961c6c32a869f05d20db44218063071a0e2c19883bd092e127c6628181194215426eec46d0a0213721c4c5c50e36330c34f84f315ca0e226eac3351927018c1c64c4599261532030c58100c234fa612c12906da3094161884b1086018431cc2e90fa1018619a85c50b021c6c37f8cc30d3e1b2c113838d1a1a018c030816b0c723112612c5811ba92f2e3658d0c9317309468648a5900e262c45281850b8609745e548a9901622a40c2825d0511376e2d58d209bb30b943bb4d4582521f241bf80291a8a07aa103c0631556081a6eac7d1109e212c1748d3e9b4b16043eb887b10b20cd46d0c0630e361a7c1c64d8f806a01a26c4c9371adf36d44224d69877a0e2a69ecd3d05113546129820e9a97359c3c04d3d8ad60f92094c1291a793506129854e9a7b094c10782130aaa06641e4806899371abc1f34ab78b16251a43cc2bd113d017e02f821490cb) (q (ReplayFast.packedGroup 6 0x12fa77dccdf056539fe73f802a9d070ee47414ef98b4a11542f14ef787720ec45f4420182a6080277ac5a30a421302779c7f912be075c4714ef1814a15047694eef8b5a03ec20c4e158b22385455f4eed879e16442ea843f08423852775c2ed04c20b22774c4f709bd293e23d8a4e9dcf143c5f44e8984763a22772c22903693af62d4847f1d7a00aa771c96511c60bb444b4ee1874634a276fc1370156183a76ec02f16ad3b6e12085329db311d47348b8e9daf05f40f44b5b96b6091252ec13714b93b561d38d3e859709841654ec3892a3b0a57dc22115f62e9215cca37145228ac51882b914653b4e10d8248950f0a7c5434ed1875e0c941ac4ecf8df20d0c766c00d00262c0a230c3a507321182765c3a50a193b2644682bd10853b1e07d810e973b00f45ce81a89d8b0e4c1e14ec3807a06a2760ce4f0056037c1474ebf833e0a3275ec47d06ae131275dc4cf1d7315fc63a855b0ab2372275bc5a50896177a75ac47b0981182e1cb81450c153ace0cf8bce9d630f5c20c4eaf9546072a756c2e30dc93aae01e8d629a33087468c4ea9853e2c02753c39b06360d02752c13b01d12ec60a18bb09d4711d43954e3788ea13b269bc5110a9d1d963b28748984314442764765802e1cdc71b83d10e961d9402480470ec21d1415e873b05760adc39f825b05be30840ae810b01ae3a8c6174c2185761cfc16f85c70b06308467483311a6e0ef46264c2185be171c2c18c209d3b17f45ab4e379d3e0f4439b808d0092011c15e873b1d3a38da751c0490d62199c1448181039d3a8623d8bfa9d3f005c3b04e9d84de0ada00bc42d008e043400f801701c50f461e8874b1b76109c3a243d187a236ee675876087a31cdc1e8874b0b623a743a4843f0ec6169c6dd4e9d8b5a36ea6ccc57305ad0f462be8049008e1cdc15e873b0b56169c15887550ec60bac2e18aed1b321c9c3ae81d104a61cc417286e4817f02fc1e883f6950f0a745434a67853a0a6c5334e9b8092011c2bb856f056d17be2e3825f0bdd3a6612d85ee9d2f0f3c2fac5f50b6d3a561f98be29d2714446064dbd80d2085a3b7c6a919d11da62d58ce08ecb0fa43b2876908421dba6bdc23b02fa335a61fcd7b10a92e961108c3e85f304f417c4a99853e2e9242cc43d153118e642c86389223170c4884cdb8b0636f22cbc5c50b2d322602e8c88964b01045924aa5843e183432e8aa497c7336c56487110022000c5f14c6780b2319a748c35508560da2747c253032e074a746c19705193a2e24b88a719513a2605b8b4697ff14745ff4e87832e2b1a742c4cd11853a0e11a8c588f931f242a64dc581f610ac0864d7f8dfe1aac1f1869b04fa0cc46e28ab299bf09cc13885ab19be11cc7078ca91afe392a391c72319693a0607f8cf09cff392c6bb4e7d81e60ada2d0c0fb0b4215e460a4e7b8ae215cc06a4c7798ee212273cc2b1038e126473bc5770ade0ad22c7c5870b1d39d625c857a9ce705641874e718b561312737c0f9021d11e623c8193093138d623c84989bfb09bc6424a938b5a37f2540cd0b1c6929fe10a8217049a07c252ac17f13a1294e0eb82029223171c2e28910949f143c276420182b20b5a0fcc1f9152629540fe8a8083f307e40fa820114a507e652781f914fd39b67258cba9cd70eac22b4cbb87a632ea734c22f046a13b2733c22f03d139960b881ee9ac70c7c0154a99873a2a62441c8830fb5314e2c18d628b1f342c2c7408f811e314a731c2410a6d395672a882a9cc30fcc6334e5f88ea303427881711ca139761338cba9cb716ac725857a9cb30adc72bc0cf0af5220e41f81d7110539564ff81d7122d35de2d68d769ca712642bb828c9ca313c428a81e89c9f09ac136802a9c9709c47254e4d810e022429b4e4b84e600aa724c8e905da2272723c8990a02225a722c5ad07ae09cc2bd4e4381f60ac2720c5af0af538fe46d82ed111d04060808c189c7b031c064857a9c7703342bd48bf8b0e22fa71cc88d05da2362589c16d162538de023808b061e0ac271ac589139d008e00b802300960cf41b34b5385ca2d4a719c34d06d12ade65a8ab70b6d38c617287fc9c5f161c2c589d68b1f163c4e64e2d810e02141884e2b904606144404c458b0e1c9c6224e2984660c4269ccd39109d389e2e185c513653896708828c9c4722fc4b84e21905206144434e1f8b2238542e848bf8b22164c45f46858d0a34b270ec3010a3e17820fdc4c909ea07ea70dc9bb1c3310944c84d479a8e212a70bc5a90af6340e23e8d0288ff11fc0dd84c49c2b2bfc1fb4e13884a211a305c21f0c1538460c7819d0055383e2d581c108fa0d3c262487990f221526e5c311048208f42614c858b5a2bba2a2c3350fca34320ffc5171982153c5df854c83f715fc0fd86e50e2a372c37886db0a8a07d470441fb83fe1bc436486dd190a07ec70441d9843607625e5c57f0b8a2f2a706c25707921542557c5b7155e3212705c6c90d52321470583e28adb166412e856c871309bc1c44ad795ae2122396c72d157d382e06b8181052535661e08c4c83ff11ac2a281f703fe356470445bf885a16fa650cca110a9382623584de958317145608cb89c0f114c1a881a6971b012c5c64bcb97961bfa702cbd706b1380e2bf8dca9c03022422b4dff833e2b1a1eac3d51b8d37f61ea857a9bf71aac1f180d7051d) (ReplayFast.packedGroup 6 0x11641f5893a9a8702645ae4cd7816a042c15c811101320dc41ae8a3b06362eb21b8c0b9147e026451c8b550bee19fc1b84cc7826e087c3624bad86862e265c48b5c8cef0aa451b823f054e0abc15c80f301ee011c14b83b3012e026433b8a41020e28b45d68cc714652eb609b805b044a020433c8bad023f0bc451582c3023d331e11f817709ce10cc66b4b2380b60894304467781323ea42fe86691686291215cc0f7008e0a5c1c88a130cee3ebc15c8a3b07463eb45238f0314610ae602380fb0cee3ebc5098073072203dc14b82b91da22e5451e8a39073e2d5404b8a470bee08fc11d8b1714622c0451942b9808e03ec33b8111057228fc509807301ee0a5c6638a47073e0e9451e8a43164617c40e18a30998f128474484bb146628c43258ccc857301cc03e839507260e5c1cc8a3b147a290c5238ed11d060ae451a4677942601cc03f80fb052e19dc51f839507260e6451d8a3d148e0d747688a39094212ec5aa8fb7146119de509839101f603dc1af8a3b07420e6c1d18a43147a291c33b84571462169c21a82a7198d2c8e0d5829701f63ee4521867714763b441ad8fbb0b56350c51c84c11f563cc233bc07d00fe0e441de80fb01ee0a5c7d98a371f7a28b422b85cd05ee19dc2fd863f16453ef602380af1f593eee14b80fb1f72290c1c880f7008e3b441af8faf012e14ac22b4fb980e601fc1d283a1148e28ec76884a109760d6c5098a3114722d547dbcb0b03692e0e10e8223146a2e0c5194fb5875a3e127d9c0fb01ee0e441d083a314863ec67c28a469f5f03ec088807300fa02bc05a839507260e5c1cc8a35147628f45218a4705723b427d6c07300fe0e441d18a47012e08ec519816d0c9606ba7d5c0fb052e0aa415282ad14620444023807300fe0e44509803116ae17dc58b8b01036a28cc2508cb71c0a02bc1ca8a3a988f0c8c6234fa980923b745ab8a2f005a05bc018802b064628e27d3c3431f4b12ac5224fa3946a02b40178b570bee1a047be8a4707720ecc5218a3d1d4e0fcc1f58a291f43041c5204f9f805e2fba7cec1031451201e55d88069f37029c5ab4f99843e28da7cbc0ad0a820f127cac31b0e4a1a4459d8c409f2703dc15a4b038086183c581869500260dd267ac05b19e93e460568f8f84563b827c6c43914793e2e29e821d02ce00140b68a33047207ac0f982470cb617ec7c3cb5714252b3614b831083db14f4254821d1f0e016c02c800b146628ac56681b105a608e40f9864503da19f426b85069f0f08740218b030c1a2ce40b3816d0d7a07cc5198507186e2b6c26b82cf12fd3d362548bd51e993dfe516813302723dfc5214f81848606ac0e84bd58002002c5ea42b98942012c25d8a31043a3e042f88a3f1426332c15c8a3c999701741c980508573284c25d8a31094205347c38a37199628a415c82a114723b945858bec99970d542508ccb052e192c7724f898bee2d727c3c355029a0ed47c2c5dd08ad3e0e54c8a289f0314ac0a683b506aa115a25bc06f09632d7450942b9863a12ec25884b71bea10e426b84e70572053412085dd06220c3c13784350af53dfe21c8a2a9997040c66580cd17b92dbe5b78a2897c3173422b4ba5948a197e5d284a7044214fc05683950cb6195c32f8b3b0d1a1a94620834717c2142c1e28315063610fc26b8a3d1bea290a7beca35044214fc0568a451efa013e34485ff009e31027bec65d04913dee29d853d147e28d411987129ef30e64053853f178e2d722a9c09717fe2f441d585529eef095c0e94f758b4e0bfc2f08511071131e6170826118f13c961298f249ee710ac0874f719292109c4974401912a0bb447043fb88020fec2bd4f6f8fbe1f9c1768800880b10142058af09c9339244b84f6d9c9238fc2138f6b91260bb446f4f699272254c21389709ecf14bc0e94f65926e1ec406e88529ec710442bd4f619c9630527afc0f902193d762d6841694b311442f1438785ca0b7c3f34385870e29641c28a3e870f0e1c1c08a3c9eb70b1c0ee4b41814e2d047624f59862e31027abcd0713d13d5621089369ea700f419e4f518066038a7a7c03b01c53b161c08ec49e9b08ac0284eb5959234562fe80528237046c68a4a6f8a1e3ad2533ca6714dd3d2e16d815105a93d260c087669e8f034408f4e699cd23d1628a854e9e7711cc28b85a31e7612fa79ccf3903a13d0e12f8ab29e8303741f24d699ad2154279fc3c108c904be172806301ba04ba6bfc3cf1afd3cf61e7842307c53cee659835b0a993ce60cb8258998715fc6614f378ae615dc25f4f35838207421c7c063071d289e2558a269a3715cc68d4f33945e122c51c44c583821314798c57705653bf62d1847b1df93cbe1e9843a841b083411982db02a2025a796c02b023a3762795c1e304ee047416d4f2983c61d9c793c215016201a2792c197041d3c8e17486e49e430cd465c4f1f8d92311278ec45d0272058a42dc85b10d13c6e0c081d29e330af44634f17961a03aa78ac2bd1121216e19a885a9e270d4420c41b382d206ca402c283050a201437f4f119712014a640c46919013c3e2298bd09e1b08fc0e84f0b8a3e153a784c24f037a0742783ce830a993c161e485549e0708fc04b4afb815a2bea2c9c5930b860bb41718c7a9e0311ec2764eff85fe204a529c2e114a532962798ca4983f307c6aa4efd8a42)))) (q (q (ReplayFast.packedGroup 6 0x313c5228f81148d3f5e50980550bf600fc7ea86111f9204c40488cf9146e087c7eb852f09423f1c52183a10c1200345d64fd78486074a67cc13102aa05440ac8a29189233e45214fd58bee3f4e02a8a129f0308847c0405580aa2cc451a4fc994263f4c0e38a35014a3f247c44fd3942628bc01780530bee3f2614b86111f6228b478e8fc89f6305240a38fb09fa305540a88fb19f6228a27e7cac90bfa2d727e6c39717153f2e0178a2e9f9303dc5144fc782ae05347e2ca291f6b3c745164e618d761a1a20ac3a30732105451d4c6787e60d1a060c0c10296319c5164bdf8bee18445ef40c1942628dc1168f1d145a051c0a68a2b14860e94730802f145e071c06080a5146939860a38c491d6a2f7a633c15914860e940a88a2b00b204c450980a3196e39846338a3a996f32dc5224fb1963228aa7c0c53d04913cce1ad8a389e3b0574788c0e502150306060805902620a745924cb781260214048808b142601c4113822d044228cc51b8a3502ee32dc0aa815102b228b45148a2b1892290c0e38a2f005e2d5c5af85f70bfe0a5c30886d9038a1c4467d84a107da28ec520835d1e6613441af853b147d319e02c8c6717160fb40188a411dbb0d7451c4e578096025c11e82331462357e7c08a34888708ac1c883b507520ebc2858a43147e28f40538ccb08860f1269fc4a71e220d1a403c177146605bc51780211a7e12ec0088807147534fe0bb8a3302de28bc1f4802900422f9451d83f314860ee455d85dd02b205e46978fb501752fce25d8be5876e0d6254cc07f00e2086405c8b730e260eb41d38a3b148e28f4253831b175a284a34bc4ab17c914165228a29052e284c053810b016a2d742fb8611163228ac2828607838e28ba282ca1304620124085838d1abd0f0e05a8b9e871b0e540178f9b0c021a942ff86d90bee1a3434080a70c0e291c29d84a718820f141e184d118a22cdc18b8a3d071a0ec434b8a430db610fc282850b044e2fca303c02f1f3617dc34083b3077228f45218ea707d60fcc5208607145118a60838a2c8c0f00bc7cd85fd0c6a041c51682f5814e3c72178c53b148904b60968629133a19b45fa82f105ea08b467644ff853a28a2076c4031452181c5218143009603b45188a99146a316c51b84c7014e10561af8a3e81db100c51486071486050c1f480ed159217f427f8a47082a2f4e02a8a3489ff050c0768ac90bfa186402583a51a7e28d462d8a3709fe2f4a69fc0a5044218540008b5697a7050c0258bd318b628da5e9c67b045a0bda598c1c717a628ba27fc4ff146a173420a8a470b9e290c303c3fd1a5d105605a84bb038e1054517854b005e28fc0538b7316be051c51544ff8282087c50980a5174628c4598867b0cba0bdc17882450492173416181f30a722ac4519805b0c2a0e4427f8a47047e12ec29a4507846e28cc02d8231146a08fc5238041043202b41cc853f0c1e181c33e861f0a0e142c26c85cf147a290c21c8a2b18923416163811699cf050402082a10016182459f863f001e06da005c0090016339a22fc135026e0fee514818b855228da008ca1302d6060425d8a3b148a128404c8089005e2d5c5f785f70bf228f45a280110c6e28d40fa81db0316135c69f8f32802302e451f8011072a0e6451d84bb148d004605a8a2d017228fc04c80850c221a0401784a100b60fec51d8c510e060fa4008845f00f608941138a37148e12cc25c8c3d14520fcc0738a43052e2db261ec2a90206033472b445f807e2c3c3628a29026604dc5158a37055230f21fdc0b5145a02e451f802f1f3612840c085f70bfe180458b86d90d4a0fec51884bb148e291429d84d11a0a3ccc202c35d14810fee0b58223036105e6509802f016a28b405c8a3f0132021c09a8fc5146205e41c983951f8e28f451d81c51da20a5c1f48b57161a03b20bcc099142602d45168fc5146204d4017805b0112021c1fd8a3b02f2071414b8b57161e17dc1128611146e03b415182ab07d238121fdc0b5145a284c09a805b007e02e451f8099011202145f183f31dba0fa452185f70bf61b1459182271f6228da0bcc099142602e451f80b5145a3f14518817902f600a409a803f01120d641fd83e9080a290476e8a4308be17dc2fd86110d722c8c0768447146e0a5c2e68e2c9f8f0e4c1ca8397147a28ec52184051da13f1609a822317453f0e2538a449f3b0fa41f98f9c9f4704e45168fa31425334e11e802501a2334c2bd8d770b520712669c0bd004a0fa411e80490966071414b80eb0c362b2434585fd1f8228ec6ba8abb19a6138c7538a3c9f8305441db8fbf9f6e025a7dec6810c223ef414b82a901da28a27decaa9154628ec7ddc4a1068d3ee62068a429f6f02642584fb382b23e1261cc2d302b230e27d7cba314613eb626b81f09f57004400980e90c2e06c2798c6870d122b2458380e9001e06c2781cfa517c93a262e6829705860bfc17a8a36998f290c74483eb1482041c5168139162e0ae414b803f0132331c51b82a914622d742fe86351e061b1400581ae9e0704e404c8089010a020c5c18f03147d331e09c8675057203cc14b803f0132021408f8cc7146a02e451f845d02c62d8c319411f80b201dc08f4e89948603ec15c86811d1228b408880990682001c18b8b57147217f431a8f1d06c228fa781c45d02c53a2605781071482) (q (ReplayFast.packedGroup 6 0xa5c05e80e7159217f460e82ff055609cc1b68219004e007c00783bd0966291c1db84bb012e2f945988fc1159e0f5c20b80ed017512ce0088019004a13cc1138c0d1466078c5a381a91f95082e1b6801100ee086401281c5189e2fa2008c077043202f400f800f0022291c1168227044228dc5198a35169a2b6416982c3041628ac5178251148a025c5098a99005e28fc1c68f9b147617dc1da861d1a62290a22ec3db01a9051e25980ee802301dc10c80bd004a00441db83b9076628ec5218a3d028e071414b845d14520fcc5d884b395963a9a22ec02500ee08640a381c50196033c15782a9146e35ec22e414780220edc51d83b3147a0c6c1dc8a4300ee01fc05e80270032007c25083430d06187c0a382c304ea34c403c80d31455051e008852909420ecc51e83b914860edc51d8077043202f4012800f03e228cc1128a3706262dd414b87191451004603b8219003e00940078097028e07c4519821b146a088c00886068447095c29841478432007c007809700ee009c00c802504ea0f6c03c81c50a6214dc12b82ff1f3228d203cc4b31ce901de10c80270032007c012800f146208ac114821d0446291c51b8a35146601dc509807904ea0b4c0a381eb1a122df451785330a6200bc2ec83db094201c42bd8bdd14762fbc6628a3c828f28c41118a33045228dc03c82d3004e007c00c827500ee08ac523802509ca051c5218fb307ae35e420780d4828f28c41118a330456291c2738a3d09ae08a451b807905a628ac161821d146a01dc509801f18b628b403f80bd1a62188431385fb0d2a0dd4003814680f328c410e8a35001e086403b8a13045228dc00f8c5b145a1ae451f8223146608ac523807f00e2009c01281f109ca0c2458d82731aee177431a85211486033c5f28a291d2a28ea03bca31045228dc10c800f00ee0c3c1158a47076628f41db8a3b06360ee45218223146608a451b807f017a0b0c1698a2b1a62188459d8fa680ef08ac52383b3147a0edc51d831b0772290c1118a33043a28d41148a3700f201dc10c80bd004a149c0f581f104160b0c1698a2f145605a469886210bd600bc50946b98456291c00783ad170518d62ec84e50af5111e2ef856f09d5110e1d983ff89c60dfa17bc4a9045606c432286a50cfa110a17ac399074628fc3898a3a82f73f3c073412d805e029c0078a45025a2d5c5b985f70bfa02d412886750d7218d47e28a2d001e05ec51b813705ea2cd45218a4107fe115c2e685d7088e0a5c74482f7156211761128a32888f08fc54f8025019a033c66c81c482f708fc00782a916da38b452185cd0bb20e5c09c845d088e0fa461e817b09660712096c3b7071a28ea026c5fd0cd218d42fb86750282013417a82c1057e0a040964b47814e2d5a59cc399045a18220d6cf971489053e11a8b46828f028c5ab41318c8a2c5c34585f70686001c02940c1948a0e34517405580b607d459c400f801e28fc0538055072e290c65b8a1281572d5451c40559426003c51f80a700aa28c4055805900020024515814f02a228a451b8b61167902ae0078a3f014e02ac02a8a31026201441148a3702aa05445148a2b16ba17dc3088bb2814f029c50940ab942602ac02a8a31045206b451b8fcf1fa102ae25080ab14823a9400080c0815702ac51d8055146204c4049809106ba291451c8d010062291c5c5805b00ba01645198a3d14563b4427381511df214da055c00f147e01545188395028e28a40aa8149146e28b411480ab14261c7e7d285e8828f003c51f839500aa28c40988147145a02ac38f83f3148605640a98a371456312411482a100b22c9238fc00f147e051c516839501562f8c5094147801e28fc1ca80551462051c0a6814b142628ac5218a37014e0fcc38f400f9426291402a8a31001e028c5168149028e052c5148a2b146e0a847d88b511592001468a400f801e015451881311dba28ec2558ecf045228dc7e78cf89dbb3d3451e805d196e290c0078ea514823d6c5aa8edc9eb7017402a8a310bee17ec3088c65146e05540a88a29176628aa752c055146232dc5218b5d0bee17ec3088c65146e05540a88a2914560fb46248ea49e9b0154518800f02620d6c51c80311a02291c06082231466139c6e640c180aa28c40218131163e0164515814f02a20302680c22b1e991c460be81f0801f1c445238073196e290c1d08a3b001e3e2265bc055146204c40ab81591452131c51b471180e601fc02a8a3102620e94521815702b203065b78a36801f2c5c30e861100fe015451880c10942180c0d881b51466059c0078cb714520a8451b814b02b228b4521871107da0d7c5204cb7826202440a781571456290c1ce8a3d09ce31b60f888078586045a060c611168a01cc02a8a310262201c51b80c11486055c2638a28900f052c0aa815102b228b45148c4914861c441ce83e91da228f2060c07300fe0154518813101260e7451e832516de053c515837f1a02135c519816d1eb501560988fd50c22201c51a8a1301823f1c01f8055146e290c2fe85fb0c6a3f2451680a31e3a0bd45148a3f029e28ac02c8c6d0a96291c65b83a50c1131b60498c6c9f93052427f8fb0900f3f4c052c0a5142503067ea86111f9204c40aa815119f228a46248a3b018203a45238807189d3f4e7eb865b0bf63f4a7ebc2431f923f5c51d81d302de) (ReplayFast.packedGroup 6 0x12d2156c00f022a0ab451b4627801e03340678115146e175c3028a3d09422f742988a3a8c0b138c156857a8baf0ffc1138115146e033c06680271cc612845ee8a3b0a620dfc51e4531803e003c1138097013201dc5188011073617a450944bd8086016409f863b01020a5c3118313058634c21ffc01f001e089c04b8099022a28dc03b8a310086032c5158059019e033400880bd004e00942e685d90bba15ec521813f07fe28f41ce80810c1a183c31186bb160e1a54698844905860fa425a81f114662ebc58044b589ae11ec1ba8be5063628ea156c5d9055a0c42222c5f70961089e22280cb019e029c1134445872201dc51880cb14560044222813f14860ee41da8a47147634a45094445819628ac03b8a3107220164008804302bf18242fd84b0822b01dc5188043019628ac02c80cd002202f401282eb027a045417c84bd0c4611141c883b707720ecc3078a3b148628f434a8d3106360b1c0af8374888b12f4311811505f2032c515813d05d601dc5188059019e03340088025001e11142508bdd1476175c51984b50a62135c2738a43147a0e8458145d7827a02f46824531896a1394290857b0b52115a222c4bd0c46045417c80cb145604f417580771462033c06680bd004e00942218531147a11143134531804e04542eb853114760be40658a2b00b2004409e80771462010c06680cf0886183c34a84bd0c460bac05e802506361814313c4b51a0a28ca302c4d706e9175e08a82f9019628ac02c8011027a01dc5188043004e033406784430c1e1a5425e862305d602f40128a430bae28f469882c7146612d427284d70af60dd418d8a3b08222f922ebca2b06fe111602184d709ce2c4c5194443888a290c1d0839d147628f45f284431ec511160078531147611141cd8a3c888b11146fa8cc50a2215ec20784568a6310345f244bd822a17f40658a2b027a016400880771462010c17c8081003e003c1c88fbe888b14c429a84e30bae15ea17cc01f001e02640538097075a28fa08ac0cb145604f417580771462033400880bd003e00940078a4705f202640538097147e0ea41d583a71476290c51e84ad0b9e12f41f58a41022a1ba43498ecb0e4a057e26b84b5146504560538a3f0756290c03986230d760454222815f0c5112f66348e610e410be652380cb145604f403b8a310086016400884bd0a0618340408609160e1aec59d82f907d2189c51d84ad0692004c302462787d210343908a4285f3032c5158059002204f403b8a310086140c30686bd160e189c52182f90c6b12a452242f98b9e0bac03b8a31019a032c00880251d96135c25a8a33199a0a5c17c462780ee28c402180cb14560164008813d0a06182459d860d160e009c5e68a3b095a0a6c0dbcbb9036d140e06680cb074a0e8c1cf8a43147628f45678ed0897b291c03b8a310086032c00784a1097a16a42d185ab05f2140c1c883a50bdb115c521450389ae12845238a2b027a0164008860d0d7a14342e78a431dee003c22b42f9819628ac1758077146203340088025096a28cc14d82f8897b291c0658a2b027a0bac03b8a310086016406780cd002202f4012857b08f612d4519816d058e140c0ee84d9147a17ac25e80808bd7009c1c8837e8a0702f432684bd8c46045a25ac2d703e10be609e82eb008601640ea82c7199a0b7444586410c7e19e4304850305f101de0798076844f28fc1d383ab0875082e1d18a131f8617b203bc0cf019a00940e28077147605ee25a84bd0af501de06780cd004a071403c8a470942032c5158011067e01dc509820b02f604fc52183b1075628f451f82271ef9082e1d180bd004a029c51f83a7075628f45218a4506360d0c7ca86831466187c3478d3106ea0b0c7d6417b80f2284c52383a3094201642f640ed8cba3e0203bca13003e003c04b8099019e033401281c500f2291c1d184a1019628ac02c80110bda007c0078097027e04cc5218a2d015e31647be4011804a086403b820b148e05ec0e2801114520334067807880230864008820b148e009403b817b038a148c29080ed147601ec05e85eb0c3b003c67d80e914860fa422b45eb8432009403b817b038a12840768a3b00fe01c430d8ac90d1617f41a180071f0d05ee14b820b148e01dc03d8071017a17ac51a821f146e0aa4514817b142517ae00781c7145e284c522812d153228fa105c0ed147601fc038820b147a0c6c5098a45094e2eb2113ca3b038a071c2508a2f1f3e284a105c22d146e03b4008807704320094007820b038a3bf4188420b8022089c51984e9044228d41168a3700ee01c414b827305520aac2bd8a2901a628ac0e38a2f142600bc5af40ed802201dc0768a3d0966291c116820b146d12ce0138025189e12ec27182730965082e10c801f001e03b451e83af012e004403b8027003200941138221146628d42748c5b0416071425e825103d235e461e810a841703b451e8011044e28cc274807704e60aac1ed857a81db01dc03d8071017a082c14b82730bd628dc15480ed145218745238227044228cc51a8aa1145e284c017862196c2039a30eca29004e12ec5f283d719a603522f5c273002201dc013822d044a291c51984bb09ca12ce6bb8be481db284c1058077055228a414b807b043202f400f800f01ce2b242fe80ed147e0ea47df40ed80f6082c03b82a91452))) (q (q (ReplayFast.packedGroup 6 0x3ac1058a3f022607dc11e84d3008628a409d8059015628ec0208011017a0eb425885f70c221b141d0861d0bba290a105c1c1022607dc11e84d30942010c514813b00b202ac51d804100220e54105860f148e1a2c6338b6d1485134e055804305f203aa25ec0431452016409d84b5817a004459241f7946e044c0558a3b008628a400f800f01d608fc0fb8391072a025c224c0af1f6907de02180ab022603ac11f82f91452020609d80590082004405e80811592032c07340eb9cf63cdc25f857501a902ae07580ab019628da055c0ab03ee28c40df80eb052e009c00c801f001e0c2413a83db02f5110e1d48a3e8787010c14f8a28844708cc11c8a351466029467a41f7808628a414f80ea822b010c514801f001e0f0a055c043145202f4013811506b20fa40fb8a3f1426088c03e807301d22c340554223804e04540fb8a3f14260d6c51c803100860d641f48a29017a088c52181431d6a03a2111c1f7147e045407580431452007c0078223146a0f0e5df80b9146e2dcc1508a30844704540fb8a13008628a400780a5044604d40a08a2d089228da0fbc027022a0d641eb80eb052e010c5148011003e0f0c52183fd0816110c09a8141027628b451b8a2b18b6034451a857b1872119c0fb8a32896700c45a08f8c83ef284c52080a7077a280c5028a4506d62d742a083310bfe197436c824703ee07d437f86cb0b6a124426a4443804e04541ac80431426029c1f48a29017a10567e780e88787029c0218a2902860e5c5098223804e04541ac83e9008628a400880bd01d2088c59442f585a628ca08ac0eb052e010c5148025012a071414f8a3081d7010c5148041002202f40758391076a0ebc1d483b7148628f451f8a4702860174053860f167e1a941f68a4106ba28e4522853b1d8903ae0758ac90bfa284c1e18a31022a2f4a156c0a516b902ae1ad80aa822b003c156823116e61c4c17a8115147d0f0e50980eb159217f430c8b07002207b41e18a3500e60ab21e1c011170907b65f58005035d03ae0218a29001e0f0c51b841500fa050c09a813b148628b451580d101a607b451880eb088611260578e5681d7010c51480bd07d203aa221c2ad146a0044013800f06b212845ee81b5148e191429f867d17c2142a0f6c06f03d910560218a29017a039a1e1c043145202f40a080e6873f2f5431d42ad808628a405e82ad046a08c4119822f148e28c451b8a33148a12a46668b070c322cf2189c61719990ab60218a29002202f400f800f012e026405a8a13145a04d40738b2504472b240008e9c83db010c51480bd004e050c09d8a43145610dc0688a1302f60d641f48f1716b904561c98a47147a12ec25982228197010c27f40518c4a19ec5ec404380860144523823f1462090451b823b14662f0c0218051148e032c5158241146e08ec51982c7022a02f407ac0f50c7901460218051146a08cc1178231146e28cc51881ed0c7a0ab4250829b19990ab60f6863d0086014451a8231146208cc51b822f14660ab451d829b0e390ab60218051146a08c451880cb145608cc51b822f14660b1c06682dd09e602540138359159e179c5218a450b9e12a448541ed819628ac0218051146a08cc51b822f14660b1c08a80bd01eb187c08b405183da28ec0288a310086025401381bf01ea0d620f6ca13007e032c51580a5022a016400883a30c1a19740528f811489014608a8043019628ac02c801100a2290c1d28635014a33d4519823919fe28da028c051073210541d18503147e290451d84a106b628e45098a450a7a2fb42ff86d909a50146052811503da28dc0288a12844f14f45224051822a032c51580590022010c04a802700a228ec2568cfe80a310341ac84a100a107b605281ed148904560218095010e032c5158011003e01bc09f813d148628dc55d823d148e284c51880771dc228ea03bc00f1cad010e03b8a31044e010c51683c31abd010e2218a3b073e28f41568a47003e003c113809700ee010c1d283990a0617ac5218a3f08f6103477a83c918dd010e0658a2b02660c4c1568a47003e003c1138097013201dc518804300b2004405e80250102183431186bd022a33d42868a3309ae31b2189c2ad148e01dc31a8a30822b032c515813300ee28c41568a470b9a18d403b8a310086032c51580590022007c0078227012e02640408623022a28dc05e863b052e201c1894443855a291c00f800f044e025c03b8a310022110a1cfc2ad148e007c0078227012e01dc5188011073e28ec221c09907ff3b84509439f87fe17341568a47073e007c0078227012e026408a8a3700ee28c402180cb1456033c0668011004e110c1ac84a10b4615ec23d8a451ef6322428581330dce28b431f83c303623e2c51a444387fe17341568a47073e007c0078227012e026403b8a310086032c5158059019a00441f48acf148604fc04086bb08910ffe1568a47073e007c0078227012e026408a8a3700ee28c402180cb145601640668011017a0ffc51d844301fe2b3c1898a43058604fc58a8d3088870ffc51d82ad148e0e7c00f800f044e025c04c8115146e01dc51880cb1456004405e802706b2128425e85ec87ff0ab45238077146212b429842ad801e089c08a8a3700ee28c406780cd004e0ffc2eb8605147a189c15684430af613941888a33052e03fc580863d0d1e) (ReplayFast.packedGroup 6 0x291a026c099017228fc0e38a2f16ba17dc30880b5145a0a5c0178179163228cc515804d02ee28dc1288c368023350c2fe8669010e00447b340ab81322d5a039c0a516c501c6514814116dd01be23a849c80a33e0c509401f808e028c51680a5146a029c51f807300e202640078041029e1c4c5c7801f148e28ec5218689094e2c1c0288d3f000a00bc0d88a2f038e28c2028c3eb1f41010e0528a35014e28fc00780410e2628ec03980711452010c1f98a43171e012451884ab053e04c40da40439452029451a80a7147e003c0208713147601cc03780710086290c5c78049146212ac7d58f310685010e51480a5146a029c51f800f00821c4c51d80730086007c6338049095628c2021c6870d162b243008cfb0006014a020ca13014a28d40398235046208bc5238a31146612a43018041026228ea020ca13014a28d41188a31046a291c254822f1466180c58b85f7014e28fc02980311e65007e0078099014e28fc0528a35029e291c389809714760e9c620831b1479004614b8b42801b02e40a7400b815628ec0288a2b00160e841cd8f8d1485002e065800b148603445238117001a03040218a29002202f400f80d31459007e0558a3b008228c400f80d1148e002c5218e83146a284c7d28d1881a704d459440d18196002c52180ab14760104518800d00220ffa065c0c1008228c40058a4300a228ac0218a29002202f421c8a3d00ba032c0688a47048228dc0a08b6a81a3032c0288a2b0016290c21c8a3d0182010451880ab1476010c5148011095a339c5c08a3709b208e451940cb812a03040058a43008628a405e806f014e029451f8a35022a08d411780ef148e28cc309868f019503060208a310016290c0558a3b0182029c052800d147e28d404a8115046a08bc5238a33095a333467780ca818302ac51d804314520fa40208a310016290c00880c1026a05045168a37036e284c7708a468183010c514804114620a7c0058a4300a228ac07a8043096a28a2020c00b1486030411b8a33047e291c02d8011046228d405280431452010411e8a370282183c34a80cb80a228ac0558a3b08721c9451e40c18016290c0288a2b01a603440218a29002202f4012800f001a03ac0608a4700f2045c0e28297167e050451b85dd0415030607580cb0016290c00680ab1476010c5148a1317c628b450980ab1476007c7be81c701823162075ca13015628ec0218a2907d2032c0058a43001a01445158011017a00940af80eb026a05045168a37087228f40db81f68417047418741f7948e032c0558a3b008600940fb81c50a0a3df20fbc0ab14760c6c0058a43001a12845d641b787721774697415f8016290c0288a2b01eb01747c640eb80822c943078b8b052e1a2c00381c509421c0a065c00b148600340288a2b008628a40208011003e28fc2f88a2d026a10e451e805d02bd003600f800f0132029c04b83ab147d002e0288a2b01a603440558a3b008628a401283f3001628c4065823d001a0a5c0e28079148e03ac0528a35038e28bc5228a13005e34fa075c0511456032c0068297187628cc02d80431452050c0558a3b07e6004405e8b28801b002c51880cb047a010c5148143015628ec1f980511456034c0688011017a00945d8861b0d1603ac59f805b00ba00345198a3d06920b4c2508b4d038a13a4155857a81d702ac51d82f901d5032e0058a31015628ec00f800f146e032c07a8099014e029451f8a35029e08c4075ca471f8603aa07aca37015628ec05e80431452032c5d8861b0d162cac0058a3102860fcc0288a2b01a201040088025167e2c8c0068a33069208dc2508117038a291c15a8c150b4e173c3b6400b878603d451a80ab147606dc52384ad03ee010c514814307e6004405e80eb00162cfa0fbc0ab1476010c51480bd045e08cc5198a3705420c4c5d841b781ea28d40218a29028602ac51d83f3002202f411a82f91652045e0288a2b004a016c02e8a33022e28f207aca13014a03d208bc4e7023a07c207ac043145200440a18ba281031be4766834880a3014407a8a47010228c40218a290276004411a82f91746284a028c04314520204518829f146a01440408a31015628ec0218a29003e003c08b8391072a025c0578a130e1628b208bca35022e28dc05280f5148e010c514813b00b202ac51d8011017a003c59f83e907e6290c1dc8f84822f01440528081146212f40558a3b008628a400f800f07220e5404b80af142633dc516405181ea291c0408a31008628a409d80bd048208ec51b8a33058e014408b40f5810228c40218a29027602ac51d8011095a0e8c0fb80f5146a02940db82a1044628da07ac1f7015628ec0408a31008628a409d80bd045e08cc5198a37058e0a8407a871c83ef02ac51d8081146212b40218a2903ee0a7c07541f7808628a40408a31053e06de0558a3b0746010c514813b00220164020860f0d1618345838081146212b40db40eb815628ec0218a29017a007c0078099014e025c51f83ab074e290c38c8a3c810302ac51d8043145202f400f8025001e03ac0408099014e029451f8a3504622dcc0a78b8f038a0e9c5238a43052e28f452284a70e31020608980eb0416010c51481f7047a020451b41f78086044c075802503ed082e0558a3b008600941d18a47047e07de0e2827308b903ae08980430156)) (q (ReplayFast.packedGroup 6 0x24aa003c0b502210016509801f000e28ec0278a3f00ba00141da83b71486291c09c8143145a28a40838a4108b23de2002c00714760114518805d000a28a40a08a37001e012c6258a3300ee17dc58b8ea8800b01c40278a3f00a2001c51d804b003e0114518821d1426002c0078103052e01dc2fb8b17160206bc0da8a33000a12847688b95012e28f451c823b014e291a03bca13055a007a038c071146e001c03b8a3a80e301740038a3b02820514096405d810228cc02880071476012c00f80451462087450980a5007e003c038860900ba28f41d780970476291c07584a117a903ae0228a310c6a1d5a040c051003e0114518821d1426029401f805b0c1201c65098073003d013e02880071476012c00f80451462087450980a5007e003c1d48071012e08ec519805b009e18242fd8080809f01c40038a3b00960ea40078097048228dc11d8a33008a28c40278b01161612da068c135145901c6523801f142602940398a450cb63e02028c0071476012c00f80451462087450980a5001e0e440288071146e312c51980d1147e03ac523835b147200c45ab85f7148a2c5c254860281a30344521801f008a28c410e80a5142601440388a37000e28ec02583991576291a075c0d11486007c0228a31043a0294509805100e228dc0038a3b00962aea068c01f008a28c410e80a5142601440388a37000e28ec025800f072e0e941ce8a3f148e28f41208b2c81032fb47994051800e28ec0258a13003e011451880a50016003c15c8103081a290c1cb83a5073a28fc5238a3d165a2d74323823b0bee28dc5e48a32800f002c007808100fa014400383e90572040a040c04514623e9400f821d142602942f4400780a2011c040839b000e28f2040c01f008a28c410e80a51f4a0202003c0d1147e003c596801f008a28c410e8a13014a3b845238a45047612ac51986030c8a2c5c34585f7068a001c5f54051803e01140288a3081a3007c0228a31043a284c05283950e3d013e022829b14610116022823f148e007c0278a3f0a7e0e6411b8a3300b608f451b821900920294509800b001e0344517816f174a28ec0758a43002212841aa81c3020628a40a0850681d7284c01f800b028a3f34362802d0d420452027c045003e08fc5238227043208fc5238237146608f451b80eb014a013c07686571da503b602d80a5142600fc5a2867f0d1a1b142848145027a0bbc5218a2b03ba10e400989c11479013e11f8a47046e28cc50980a5074628ec1ad804e81d7284c05284d709b228f476a8a3900622d5c2ff865d044e3b4a068c02f03ea2d6c5ab404f94722fb42ff865d1da50116022804f147501160228a3f0092003c5c9404f808a28fc0248a45003e0294509800f012e0eb452380ed009d0116024801f014a090c509803f001e29142a08097072203440778a3b0cbe291c02283b9076607145218a3d052e03ac02e811714520aa45528a36822f0fcc0a38ea7000604fa068ca4501a20d4c51d40d18942284c00f80a50cbe291c1d98a3d17122cda065c21b022d007e51a801f1489029e1de838516820c647cd84f50bee19fc1b9404388b22f1c7cd401f9426003c00f84a1008628c402480cb038e28bc0538a3b094e291c006814e814f284c06884428087007c00784a90956291c51d82351719007e00f8047001e01060b2810a803f04c45238a13001e007c518804316fe025c51980410c96180a00fc01f0262291c509800f16e60d4c51d80a7147e0e9c51e831b18821a2c3008b30814f029c0af8606827f1a2c3008f9a803f284c007813f1462032c11881c7145e007c0af8a3b0e26034451f415f942600bc5f78a3d074e053e1c68a3e827f04c4523800f00862dfc04b8a330082180c58b8444808708ac509800f012a0e4400f85e914761c4c1da83af147e290c51e853b19960bdc09f814502da28ac51b8a3305a62a840b48a2e803f284c00f80428263284c007800d046a28fc04b80a707220edc1d983b9147628f45218b3700ba1a2459d8b0717de00bc51781c7146231943018131146e28cc2938aa105a60b3c68441319426003c6328697159a28da096cfb914510456015831d064a045451c411783ea091a08acec5147903d611d84c280ab02940b140458486291c1d98a3d0772290c18d805d02ce011405383910016003c5018a05035605bc0bb8a2f1466086c0fa8fa300aa183430481d90a82193c59d81db06820d0c26d8f9d07e20fbc1f986d314520b140c540ef946a15041de80a5076e0ebc5238551147a03bc0b78177145e2a6c51940ef875e28f402e83b514860edc523854107220714075875b15f503ae0a1814507f503460088a43072e029c0e38a2f005e032c1db83af148e28f4522853b16ae2d043008a390d4a0f1422c840480230ed406580d114820ed4024803f001e28d40758359081a28a415685fb01de025c0088a4481df029c11e8237047e28dc5198a470282016c59c40eb863a28e40188325147a2d04069c541148903461da835d07fa28e47688031147a29140658a350a822d02065c00f009a2dca060c4cd148901360e38a2f005e02d451680b9147e0264005804d154604b45198b57148e05e430082f114521a945748a9f1485013605c8a3f016a28b422f8297038e28bc01f80990016003c5ae85f70bf619d40268a29055228dc08f8b39025a) (ReplayFast.packedGroup 6 0x106457a83b502b20d5c04b8e5b046600e40e440cb88562e62060c5a50bc102be25383f48157109c46140a79806126a052c1e30429023e1e08542810310ac1b3407f8a22178203ec24f1e1501ee74588a7180632a46f3407781ee09bc6c040758a1e3a82039c515177901c619a848c80bb0d546a9405b8aba1564602405988fa0d5c25f40398072043202ac267190901461338e8c809f1154080404d8ae215e415a404585d23682021c2e9040d00fe0eb826105da0b8416440318846375a016c15908ad004e0f184f0802315dc2b782b2801f066c679400b8eca0f440474009872e05143624007846a152c12c40058a5a14d41d984f08003001c5148f110002001405a8a35043e28dc10d8a330442291c10e8a3100fe01ec0038a29001228ec02185f71f7a0fa41f981b714850026000821f146e086c5198221148e0874518807f00f6001404c80891426002c25d8aa905460aac70283e91f523ef42fb4001800e28a400280991426000403e800f001202ba007c0071f8900267d780091476284c1cb83991486291c25d80108013001c5148005072a1122001c269052500060038a290006034400180430bfe19742fb8681168a001c5148143148604ec5158013008a28c40008051146a001400580af00120a8c155800f147600b4517803118be28ca018c0050132076c06584d70a7214fc6218a46805b001405780831426002c0268a39062e0d041f48f7d036e291a007c005015e001c5148143148604ec5158a13002210dc0bd4009800a02bc00180430bfe19740038a29027628ac009800100a228d45098c3b14663bc4522400380260114518800100a228d40038a29000a0264509803f163e00b40018031005e2c9451c8a2f052e0172000c0071452001404c80871426003c02d805900ea00040048a3314562d5c16985f70c222ebc0734045800e28a40228a2f02d2013c2fb8b17053e06ba027c045145e284c017804e808b015451a8013000e28a400280871426003c03880450276050c09a8a2b148628b405780430bee2c5c0398a3b1f22291c5b685dd052e0c3c58082f480e700140038a29026a28b40578143148604ec51580890106284c005843700e628e406984b280e700f418e802b02ce2af40d8840b09422e52022c045000901c60038a29000a0264509805b00b201d45198a2b19fa190a02ac0071452001404c8a13016a28b409a8ba280a3001c5148005016a28b409a80458132284c01f8af88027001c51480050132284c51b81410026131c5184013800e28a45098005002628d405a8a2d146e02640e38a2f005e2c3c5ab800917bd004e0028099142600fc0038a29146e050402886090c7e1b142fb801314620a840f640138026001c5148a370282284c01f80050132014436285f7008a28e402a802d005e28bc02ec16f000a021c0418a1300160714250802b1ac60c7451e8b21147501560038a29146e0504509803f000a02640288b1e808b284c018804480a328dc0038a29000200245ef8045800a02647c34013946e004c0228a30809f02ac0024045808a00240008297000e28a40a08005013218845094045800e28a40a08a13052e011430a8a34809b05bc6234045800a284c0e0804c8027001c0d582b0800f001c0288a30800f001400980b5000e013c0228681000a004c05c8a3f000e0fa41ca8fa5068d01460098a13038e28bc01780051426004c02684a1017228fc05a800707d23144027c111080628ea022c5f700873edc0024013800e004c51d840d1486100c5208a13146a01cc31986a3008628fc1cb84590359010e0038013147610345218403148228d400280b7145a04e422d8054802728d40218a31043a001c1f480450bee1a0458b8fa50362004c1a2404597a6284a021ca35000e001404c80870106284c00580fb009e28ec2018409082210345208af1148607146278357148e00ac52283a5005a14f40218044809f001404c8a131f121a0400380fb07d2013c5218005010e01442508f6680a30e843408346809f001c1f48005010e002c203840f153e2bc405781c5072a3eea003c0050132020c509800b001e040c14b82b9000e28ec0278a3500a228c415482af054e28dc10f8fa90bee17f42ff8675198e19a432e82c1048a092402e8a2f02de311c51c80c117cd01760f9821f052e00140448087001e07d4519817703d20b0c5f082f280a3001c51d8fa5009e28d410e8a13000e28ec005800f02060ae400280990bd1013e0038a3b0016003c08182b9052e001404c8a13009e28dc1548a3116ba17dc58b8f02809f001c51d800b001e040c15c8297009e28c47d280050132284c11480b5145a04dc1cf404f800a02d45168137142602e451f800b001e040c14b8099007e01342508cd7147a350c33b85f70bf6291c33a811f1671001e005800f02060a5c0028099142600fc003810706ba28e40278a3f01762d541b885f70bf628f433a8b171da23dfc2508051146e3b9408f8a31167219dc52340518016003c0038a1302060ae4002835d020e013c05d8371147a291476884a11efe28e404c8b550bee2c5c14b82a9054a28c458081b31a0228cc5178a471542139c1698d08809f0d7c003c005000e01160578110800f00140228007146901165098a410016003c08182b9052e001404c8b5d0bfa180433486a5035a0b0400fc425084e))))) (q (q (q (ReplayFast.packedGroup 6 0x37c10e422b8a423a8210ec00b1c49085e005818f1c2212042004209887213aa083c0d70105029e22584168137002c053408d88f61484276408b8456026a041c5590ac617d2025c3cf044d01260d18e52808f068c10b402383022fe2010c19f17f1005e244869a8017005c005808d0106012479c8022802f3a7c005875d002e1d54266808d0106012c024802303a20604121825903361d3c69686cd0d921c343788d9f0a92107c63f401780160234041804b0092011c68d802303a209640cb8737002e1d8415e86f70e75002e011818100161d5401180490096130c287875919ca1d8c68d8dbb011a022c010810703a23a343b4819f0a9607ac39d8dcb0e9e0d94695846b06621cfc24882ed1e3d041e39b800b0eaa008c6dd80490096130c0e8854b04a60d940ba8e711b71008e02481ce801736ec02480230e763a6c00584cb039e07443a781810486094c0cf84970e621cdc3a2833105ca0874083865115c21aac69e8ce901ae37143a441078e6208243a0400b8016008c39d8dbb020e1d1410e829b08561d9214dc04b00922a4210ec4270e95041e02481cf0302011c15882eb1d360aac0258ce11cba067c2d387490e9e1d8c61886c70d9a26743868aed196a0fb41f58a74804736ec046808b00920a5c0e7821d020e0a7c1848741057a1cdc0cf8c1d0e9e035c3a2802308d2107c1da421d843a36ea104c20900c61cba005cdbb0092011c00582eb05621cec0e78107043b132c22e41078092011c14e829b14d1002e279804b0092011c10e873b05620aac08382bb0e6e002c2ee8c190ec90aee74d804700920aac15884f31b76338472e85d90e921d8c37e84250e95002e13d8dbb0ec61bf420f800a820f36ec2be80490996073c0e8874f0a96094c0cf87310e6e0b9408387630b861b9462241079b7601240e882530e62073c265874f033e1cdc172821d0e7613cc15d85110e7e1d6412f81d708da041a22ec74f033e0af439b421d809601240e8854b06d20d941988049039e36ec15e8737033e10ac3a78749043a1d1214fc049008e0a7c546445b88d2132424644598afe363222bc9730faa0ba43c344498efa0b9c3ec444589d613c411d8ed688870b9c103438189ea0e042a14419999e35e2208c2731821030628f80c0881b0c1c77c43a385fe01fa000c0630001081e10380dd06b10d1e1d18346881716b420c8cf10af21012204c57f0b02268a1a0c58b0681101e19a8cac880b2a4c73f409f880a297c04f8a48880b02a404e8a4a880724ec211892c880315ec1ffc3db07b200aa1fec14b02c90fee0648d1287e7344c7a7849c8283090c7a4413d90860b9c3d0413b8b86171c48b4135932a27944ea8421136904ce099813b026a050453b413387e604cc09e8a6087e7297452d43f183c6084a1f7c19705290f4608e845c85a305441688f468137026c7704381870213721e6cd9f1512378214fc29f14e10f161e984168787178474185e283bb07d40ee423d847a11e465443b5866a1f9403843a98ae615dc26043a58afe04b21d0c57f15810e7e1e08548873b03ec7b940a182963be2032c0a100c90e6e3d384270f4508f611e849681c7009c00e80e2809b16b402643998a4a2fa211ecc03034a127a026c419009a08f415543939c960e4a1cbc8410f3e037447e438387061e621cac18d033200aa1c1c3830f650e4e2d68b051ec10e0e176878a80cb0e0c1c98064872328041e0898e871b23e426688f4824f049c65643858aee09cc37143739d92249a1b8caa3038a08fc71b435d87ce320c0d7435999060a221abc40112b90d262888eb6868b15cc2bc871082fb15dc2b9857902fa2d345b284c0868316342c388c0863722fc2cc88d682570b9c09540cb8b52032a18cc5910fc10c5e1728d2283ff07fc57940598b520162003c0b9000d0c4e23d8ef482eb05d4761431184662cba17cc5cd0b1d0ae62d882b885ef169478742f581662dea179c5891d090bc62c08c9685df09cc72c42cf8b021992163c57d1ab507ee2e281fa83ff33940ff42c585ce2ff2160c01916cd0ae62c38a80855f13ac27883b71a4d0ab61188c58855715c468b42a982ca2eea10ec4690996108c10e42a7998204c457942a5866a109c60f42a39bd202aa150c3cd0aea366c1f0429388d2058c2648dab00e109e62d483d308561672124c43f05da2c9a123c44f17a1087610e8ce8848b0f2411cc36b172a0da2114ccc91dbd089e2c08c0484470ee4299421f85d21bfa10ecdab0919029e0c880a68433377c1d68dd0841706b455182d4840f03741f3412b81ba04aa0fbc85111360af44b641f583ea27d428089fa83eb13dc27c89f283db21e44b841dd93f2280427a89fe83b73b040ecc0e115d5070e49c80dd0f6506de174806315560822066c0cd04f106d627884eb047614d20d9cf070aa906c619a83e6835f097c16f8288835b08f40e2418b82a20c420bdc46900e105e622585ba82ef112c699416d88b236120b4c0110981059e0eb8bf482c710846eb415f890613c20a7c57704e609c437141479eba32ac07f8c56828b1ddc170879882870ba43fa413f8b0216e2098c23d178104b62e38eac823f2e1c2f1411783ae378208ac0c91b65041e26f8671059103be5cb8e6305a903b6019806881d70f6c1ec819481a7393c2bd40d18b5207045778e4301f637f42bc8577082e) (q (ReplayFast.packedGroup 6 0x9bc497893d015e212c2f687a8894b0f3c21f84a4815f0f3c21f8589183a035c2598c2f0e521a9c18c86b3015d17b621f85ec894b3854616872d01ae3c72251c5cf0bd2162428c829712ba238400f892f127a118c4258051028a02fa231c3cf087e170c2c4857d0946097c0ae84630d7e1b0437d86b5094a31ca2e7c6010b9e013a300c04f1e1210422f4c5190bbb01744aa452b9b56124228cc4cb00ba25942da852b0a31173e78485ad0856371403b82c10b7b0da41b5834d007700ec19e452b8996017413785870a5624fc4a587ab1262161c265805d052e16f442680510ff20ba405f45bd85ce1312295c94b0b5a03ec2158c11021e0bac0ae84b70e591466265805d12ca16d40278f090822132c02e88e3129624fc3d582e31262161c14b80be898b161c05f4411885637147638b2f182e10442d084bf1e9e0daa25ec4c70aa905160a282e305d21f9a226c5c70c010fde0428e0087eb143c2a642fb860e0c14160402d878e0f2401642c1878e0f2404b40e78ede1c9a05fc5c3087e15f438a871b164e32744ce86b30d5e04dc18c8f3d079e33a405f83f507ee039c5658f58839b38644cc402d805a0564182809682030bec17e809681cb12f42a6405d809e03940e084c500ba1134160405d80ba146c2f38575038213141aa8d750202142c04b85530792073401e836481cb013c29f80e4898b14641a984c28753383404b40e59c1e07042d585ef0b9e013c1d482eb01ca3cd41298939125a18e438b843f12550ea60e085ab0566131415883a9076e03dc16040e5809e0394295453f8bfe2bcc18382c18aa63cd2072ce0f038216ac2f78f091e6a073c12b818109ce0b0429f8d1301ca107c1fe811081cb094c31c81c10b7a211c42480e510a916f62be85b30bba170c2de83cf002e09f411345bd8f4a03742de45dd928e1ecc0e183cf06b21594602453f838216ac26282b106a61772295c04f03823c2479a82570582252449e80e512b90b062ff8cc115e6056404b404f809e0b04267823589962582111c0fb085607642f485d7069a002a065c0fb07a6032a027c2350856179c2ba81c106aa346c02e82231d0217fc295804f0a7e025c1b483670172182211ac2c10996133c11a89608c23171c30842358b56070470785ef039e139c16084cf129e0b0426789430582133c0e0823512de039449a4235846a0b02308c2df04be005a072c3cf087e10942d586110aee004415b82eb01ca3bb2308c5870b5639c4260833f09e60fd457f8cec8c1f0f3c00b460d8382073a11ac4471dfe133c2d989350afa259c473894310a2171423582df079e3d0a111c3550b5a070470785e700ba11fc23d8e811b3a00ac111823506ce182601e81cc8c0b0c8c30445e98bae07642f48605005518265eb83668c0f1204275460581be04320b4c5ab046608d40b445ef84e639f2251c25f0b1215f41e7860501ca042c06b8c2f0d4e26742f784a319d918162e18e1f07ee128c35b42c1858225621c4c5a705fe0e222f6c5b30b6a03741e78c2f0d4e267435980af19d90b0616085ec8be3150420045eb85ce212a160c5f10bd62b1c0ce805104de16ac0e082b7058208742a08bd71ce117c626689550b6609bc2be85ab0382204c70782b705d60bfc07981cf072a115c2f8847b098213cc4ae86038b8631ea2f8c5f10dca170c2e289ec8be31c9c4ab8c2712b917b63d485ed0bee17c2300c5c5120917fe1a985291aa517de70785ab0382099c15b85e983b217a22f8c5ed0382073c470884b05c6171c0c0857d0dfe2b840d780dd125d17b64ac85eb899a25522f4c5d701e600aa2f3c1c11bd50d661e780dd06b20f8a2eec0f7012d175e0dc818f039d173e27381ce8b77045443f45b9878232ba2cfc37d09d514962918525012d0ebe2918cd5075e2fa2104c51100fe2e9c2b9856f04120b5a2cec5110a99166612187668713085c1c4458f88ce1002229c0871569102e22980968017002c2054401801610021ffc00b07fd101600584048833002c20c43c380160f0a156c00b05590e560058394847b002c11e439380160e4a157c00b055d0e16005838483b7002c0ed41b3801606ca2a9c00b0b3d057e005815e829f002c0a740eb801603aa08ac00b022915060058d028a7f002c70b41478016051a068c00b01a1034e00580d280e7002c039453d80162cb229dc00b188d14d60058eaa801b002c006453380163d82298c00b0aa50836005820c8a4f002c79645158016300a286c00b1db1142e0058ebc8a13002c760450780162ffa03dc00b00f514160058d628a07002c73644ff8016393a274c00b1c95139e0058e1084eb002c13a44e58016376226ec00b1951136e0058b7e89ab002c62c44d38016316a263c00b16f912fe00585f0897b002c5df41958016065204bc00b012d00ae005802a85b714445fd81e30aee15bc27782db0872177a25dc56f0bbd0f5624083d4896f10f41e244b584de0bfc60844b3879e108c6fd44b188d2165434244ad8b160f3c13080170b16230a24ec4cf066a127424444ab866a0a9424ec55b0aba21842464489902a3552241c18108bf035c609445d8ae615dc135807f15b63082223c1c106250fb600585110a9a34dc22384eb177e15bc03f43eb8016169c6688bbf0bbd0aee0aa811e8557078c4548012806b01b4653803500dd0a7e00584828537) (ReplayFast.packedGroup 6 0x73c0dc8411093615ec19d83fe8a77074c20d810e88c709440e94397872e147405f85a709323ddc2bb809707d70c1c7c942ef838211cc1778e0f01910e5e2a683eb0a9d0afe0278eb308c60e5c15f835c8a33171c2e288e488c7013c016839704f6118a274c09506c5118e07d8dc50856043c703846306760ce429984d303a63d3c24a8e4488c710ac07d8e07021e0dac224c0b707950e5e0168333881a0bdc05f8321812e0c7612b8f04857f013c103c4730bcd02fe182851f19a101de5848318805b02fc190802d099a013c05f8bf9033e01dc42640bf809e3acc03b8397066600b6027802d00ee3acc4284077857e1334016804f00ee24c418e846280ef0afc2668077009e02fc172820708ea1cac18e87f8840f1334016804f08c60ae449f8423079e36443948ae5033601ec0e980f31cf2257c1758c2712c902fe15f84cd00ee013c05f8bf9178a06041988321057211242e18565139e108c10387c48893013c5e28331099a16d4224813f01ba1eea05fc2bf099a0e5c4b282bf072e133403b80bf066e0a5e21189bc817f01dc15f8397057213342748297017e252a274c4cd127d118e64d85ab038233741db8edb1df50afe02782bf08ea1cac0168e31126a00b44b7804f057e2f140168077132a0cc471785c3089204fc06e87be8643013c18ecbc517f2068445384750b56070466e831d09d2100215fc02d126a0c8401680771c5e013c4ca896f04f60afc395807b01e639dc4a7894305d61292224c3cf0846118c34d84671b350c860168935005a01dc4ca839708920c8471789d713ee27f41e7846d08c715f440e4449805a01dc4ca8e2f052e250c05f894e882315dc13984dd09350e5e016804f0b56070464d8cdd076e3b6c02785ab03823bea1c2c26f18690d764288333899a2132190c5c30b8a27f215fc2e508910abe2d6847517f22f14036872b114e098e06485350a760c84137844480ef03ec2d6804f00ee06840c88dc50856043c05ac1150016301c1a684e9072632ec25f849506d501de07d85ad0856074c0e7810f037a02d4208807702c903260d08191005502560438095079502ee1c2840080db11d4722402d809e1b7c30a804f00f60064453814f005a11d420280c900da107c11c8093055d01b6064804f029e01ec00c88a7005a11d420280f3004e01b415f855103a22fcc1b4810907a201b4027807b029e0064453802d08ea10140ae8615178a0cc41998eb3052e397c1b686390afa098c49c80bb072e171c0e187dd08c6217205dc9390176171c2b187ed11e218ac3cf42638c7215f42e18263125a373c49542638b860ae431c80bb04c60d72231c0450d360f3c3c2435d908e02fc424426381ba1eac3d2879908c61e9a05dc639027d01b6131804f00f603cc08580d7005a2f14198814f06660604759863900da24e430486b10cce215414487b30aca15ac2ee406d84c6032430a804f029e01ec00c88a7005a11d420282b91d6618e42be85c31612013c03d80f30216031400c847500da02ec706855109d639e41bd810084c700b4199804f1cbe0db403d80f30216031406b80c90c2a053c00c88a708ea101415c8bc5066206040368eb304c624e41f386ad0d621a7433386190fba2174649878884c7013c23a8f09114e07a42768bc5066215f42e180bb04c61c9a05dc4f30ba61744175843d1cf2056c05d80728193013c03d802d08ea2f141998eb31e1203cc1de83c7058213841b080d7018a38f4087815d029616d45e283311b32060472f836d01920d7423286bf0cc21aa430c83e710d50d764d0835d10ed03262be85c30192098e33086a907ce14640d788da81931afc232884906ba24b2016c333009e01ec0798615029e00b413180c90215098e15f8600819303145698f090c2e39e42aa402d809e053c03d86150666098c079802703be00b4086810f018a03245f8843a805b013c03d802703be3c2416080f306c2125c2ba8e77005a054421d4619835e23aa131c0f30b5a32141ce83d7180e071c1318bf10aa10cce0278f0900f603cc30a88a7029e127c24c8bf903a639dc15f833302160d84062897f0c2f0c3c04987c88c2b013c309c07b0032229c0a785ab08e61002157c23906d202241bd82ae845f07ac1178d4e8a2b137428a84968c2310ac789460987ce035c1e8460184c615422f6c0f705fa0ac228cc78310ae01143e944e187920d84088810d08a62e7a0b3c941108e23740b387f28807007c201426388a6393413185368427363c109435d86ba237a15fc2bf1cf10cce0e9810f057f095c1fe42658112098e0498164815f329c1b5405d879e2082027c05d129201743d4804f015e0ccc2e7858900ba24bc4ab842708da146449e83cf0b8a177442580510fee1d343a882970afa3dd40a288e10d362acc11381d704ca0afc13180db193e13822eec2e71ac914660278519015d0cce2ee805d80ba132c199894a8bd32b7c72245cf8b4e144403f82fb0a990cde212842713250cce02780af0a3201742658757052e15f43a989310f56109c49f858b079e173c42680511eea051447185c70d36183c15f8333066e0994131866a8b9f0f3c2d3861101ba238c617826f05fe10a435382b5087a35b228ccf09081a0bdc21582c10aa60dac25e81d304462e72251c2530ecd02be28c8949015e14644ae40af894614642e78e1b0bd2))) (q (q (ReplayFast.packedGroup 6 0x141c160844f06ef0ddc1a583ba894b0024091802d0182051425684cb1242129419a8930895b0514016857d127a2254497895512ae23841e782610b2d03062d282f70142154c08f81d1026203047b344a58afa182449f86ff0d5633a449840a18856028473741cd93760732245c5890c0110462158e3286bb00241ae43d18a2a1ea21b7ce4d1c190d76016835c824716c4091802d00120f441b781ec87a3048c016800907a20dbc31c43d18b86048c004802d0afa0dbc18486e50e2a132c39386db1a8e01ec13b8c351a710dbe134818b158e093c0c7820b03a10d766a384cb0613225c15e884c85a31eac17487f88597231421388b0854f09dc1e841238b620024016812303da2594265895d05430b4403d4123828a244401680090afa0a8403d82a705960af42e58673024a0b4409142cb828a0024016857d05950b461368ebe8597391c44c87df18fa2222153c145054d0a860a28911005a0024468857d0dca1c9c15082a7922215f42e586730dca1c9c4688ee30ba6391c7798eeb11c50a8626583570ba614044ab415185a20544147cc29051d09e6081810a82b306fc160412386ba213a01fc5a906aa2e6a004c009007e02b60cf8cf2807f00b401f8cc115e6056428b8e0d0b4601ac70e8247012d01ae6608af302b20a9c184823303a100fe004802d024601ac004802d0afa1eb43bb878b0f66171438a866d007e02b43cc4125894a1fc2091c0ad028901ae004802d015a051403540ad84d22b1c60e818b15a6031428d81bf1bb6139a035c9110afa1c6c34f87150db619b43728727005a0c2c0048125015a16cc2da8279054210442e9856b09e615441de806b06de1f9c3fa87fb0fde0b2c7758c4d024613621b7c4f30aa20ef41b7806304c6294426c8932854315f401689110e021b341ab81d30542060449c896b1a1a24a213cc889111e225444c87df08d6075c26f84f30aa20ef4131888c824b0024016824f03160514004802d049e062c48882430afa049413c841191d6227c4008c7912d50496016824f03162444092418b84d22b1c10d818b15a509e62be87150cda00b413c856b112909e62d9857d164e1c5433685b504f21044748848b0fce1fc425687f28917122c252c8db007e24ca245c57d091612b401f89408917237c25288dc88231c5433683bd08221f9c3fa87f10fde0b2c6268123080d10461b781b7091632ba1b7c8d9007e248a13cc43d005a223c13c836e824b15f438086530e2a19b412782430b6a00b4175821b06ae3dbc15088eb1272227c4b5826114a6075c2458205059a049409f421b84d2086c56342a18b6616d4016857d1c7e0d5c7b782a11d220dbc14c82ed0c1e23721b7c02d1126131444842a1877a38e4131c335195d086e53682d4815b39941314009805a186479d8cb3066233cc0c084a10a72121c26886d50dae1a3c30b884f110a002431c857d0e361abc659833906760cc479d8473005a16c42da8d8903da33a4150835d0822211a004c57d105e1dfc39a87330f9e20dc03182e90b0e32b43728045036e010c056872706de270410d8ced0012174a30bc02d1ace18646798f3b057a06040168617005a16c42be85b50c2a362230fc5c51131187601c81a889b313cc26c8d688c3318640168d6e8c3318643c08619109e00b430e82150c3e00b430c884f0c722f2c764461f8c32213c2e285b51096122c016857d0c723b243e8869b195e0f3c1de8e91108d18762e2857d105e20cc3e7833505d232bc38d83bd0d5e00c474888308c33186401682bd0f1a1e4c3cb8775030a0b945e54619857a00b430c85b501ba226444a8545111918663ef81851129185e2e185c511a5185606e82e70dfe17745708802815f01ac05746098b8e171448446018b16163445d42138426083a2f3c02d1e3117462d881f68b7702cc6c7456b8fee255c01f88e08a771fdc4ab81d711c1145617487f6892b1f8c46487931146171465744198b8e171448644118b5210621cbc56307c10e366958ad302a2372a1c3c69b027e0f3c06e883086bb1f44651883886b30b9c1ac42bf8fee255c63c88e084fb065c7438f2504c705f41464215857a212a027c269158e30740c7819d01be15042dd40418a821302016c02d009e01040efc47517f22f1439588a7034211d42d381df04e610020efc47504c501060208eb3009d059e2e385c50fd503f607e82b4808300b42d3804f008206840c8841104e6059c24a840082cf00b420882730b4e03cc15a82ff05d6009c0278615008206840c882150336060415f8b79083e125c2ba846703be0354089835d0afa0e1c1c685190b6609f42e58ab30ba219cc1e7816683bf013c0168615008206840c882150336169c15f841104e603cc15a8497004e2de420f82ff030215f406b80c5028a0e3441e86ff0d560e5c2ba8b79083e077c1b2849b97ca2f342ef41df877a077c6458b58872f21b479e885e871b0e5c28c856b04be089c1c6441180f6013a1cbc57d070e0a2428c8662842b169c0a7851501e617bc15a81c705f61552020c04f005a169c15f8397082215d430a81d3039e06f423b807b01e639dc18382ff0e22126c29d8463008203b607682148a770cc4175853b0836107c08580d7028a179c41e813f10c6133443345e78a3204fc1c6825f0ba315f41c687f102fe24ca24dcd8b04b2022405c8bda8823) (ReplayFast.packedGroup 6 0x3620b4c23102d10b8621384aa8547162c18d427d8afa10220acc583100903d62e28c0080b7109c15140598aae016a01fc30912c5007600e82e905c21e7200ec7eb05c61dea006c059003a00340a28059003a003413480d91c1e03d2006c41f032e3a1c7468d110af2108c0e9835306aa3a4401f800d1e6d007602c827d028a09f402c800904d203645638ebf0052007423e818102b20f445578585080109f602c800f1d0e09f46888017154e11c624e80ec859b0b34165446f8f160ba43ef414382861e9a20cc7f305d21e92166c46b05990fe644482e30f150e1e3d382e311bd0d4e68788dc867f25344998c2f12810b361e78e991c150b2e3f882e90f45092e3d082e90fdd07c63d982e9100105663fd82e90f59049607684891a2103b646c82e30f41016602c8e8d07de3a1c0cb846302fa03b2056c24b03e10206191803a80b302b404085ab038201640ec85ef0596145c020408181ea020205bc57d0e2a19b4092408180b201ac28c8009016e01641aa808117423a441e38355010213842d4835508fe3a4421580e1022a142c01f8158820f38fc49c40598bee016416684c50012265446185c5083226bc0838c1c859b016402784190afa1c04366800906aa02044ac8967066232e2165c2670b56070415982b702aa0b2c5638b1103910b2e0c782670b5607042f781d90be101662fb8058843316a410c8e90846b0eb46ef405981ea0162108c3030602025a07ac26901b22b1c014801d08fa0d3c07a8269053106ee27f8234816f0d0420188c280b314640048059083e10ac461858b0b1a351445588a1095622e202cc0090afa02bc0b386e50de201640dd833106d60d9c1a983cb010a02dc5dd41bb8afa1bfc36586e50e0e100c2db855b0aba162c246869b132101667488c8f077a15242a1824309e6074c02c819d067903d60c5838d037e03d20b3c5c70b8a059c503879d00c623b200ac18f002900260048210824f2b9442640158376073a004c2a100120b2c09380148597133c1658210824f049c10842cb802a005c74383d0857f0afc3cd82e90fd10afe17082e30ef10a7640682e90f71005e00b88e0824f1bb47438aa6802f0b8c3d44015802e0054093829b899a133c4aa42998b461002093c211015a0a8400a84cd005a0c2200ac127002a049c00480da846b1424012821c824f0a84108412186d6104419e40db846a256206cc29b1839005e10880ad002a133c3d48211002a133c00b83551d22013c04083bd089a0cc42da857d0dfe1aac4978949123e35cc0938c4c802f005400484d9099e255c49784cf042200b42be85c50dfe1aac35a8017077a225449e894919d230bc19880d706ca0fbc60e833f057e0a741fc40178afa1bfc35585cb0ce6225449e8949185e313406b812107de307429d82bf11c20a64166401580121ebc00480171d22265449a82111d2200241c3800912ce00b400484c5094200544a14017801224d410883bd002e0d5402780810662002420c821101b2109c4a740d98afa04fc4ac80d7124a0fbc13187fc802f00244ca82ca802b15f437f86ab00120f3c2598f3d04b6036406d8ab3002e11c423787730ee2134436c80148597084400482cb070f17144b342cb805a13142be86ff12b2250c30783cf04b637ea092c125127108462e884cd005a0c242e8821109be1e04424800f0fa2210c1e0861684230b2c2e884cd05ea0b2c17282e70ba2133c108802d057a17740078774859717442668211005a125430082bd11621e5416588cf01ba17141c385e7027d180615e8211005a180474883bb8c2a0eec4564615884e10944554601842200b430a83310c021e3c3cb8e910b8a378c3c8460184223a442e88495099a00b4447861f0c01185624a802d1bde060430f878b0afa185444744958ba2125401685d1099e084415e85dd9192171474885dc8bcf0cc46054495899e13342f34211892a1e0424a85d1099a213424a8211077a137c3e8802d1d92185e42785c50afa188224ac495005a36d224ac5b5005a359c016857d05ce037415e84950c3e185409f81810662127a24ac5d1099e133410883bd005a125430b462381ba3cf2310ccaf066232ca300c57d0e361abc06e83871e7a109c45b43878afa1c6c357838701ba18541988f3d030237bc45d45d1805a00242e845dd915e1e4c30085dd117112562be8495118e18661988c908c2f0af445788c90f2622e42e285dd879e1772300c8af084622e2262c58b0b1a22f217ac84d05ce1eaa108c4c5005a137c23c819b1b160bd4108824b1b05084675782108b670444061810e8ad717ac3d444c58012003c2624515805a22cc26788ae89bf002426244d9932a133c0e644c5805a16c40fb84cf1a8d12b6689810a894b055c1edc1550bc5072e129800f0336072c551820e8777108c45b433786c2043a004c009066e021404483c909790d761b4836b069e0cf219bc0090dbe0024129821303aa3a3c016833703020d7427985b11a8e36247648d39131638221aecd4100110cde3de8008852f006c0c68dbc8437251c2118938824703e41008d1c81833d9c0e84009824600246f8807b00fa009c1bf832107b6114408c843a8013048c004802d06ba0eec10d80c1039a132c19b829713350eee1ae8009024600b4252821b84d2307456380df031e087410581d1049e095c10d83030aa6)) (q (ReplayFast.packedGroup 6 0x230a1c0ce49020e0f9c35685f31b262a9c1aac4ab027d017637f8dc300b908d6146823184d6019a10cc1d30462073a002cceb000907be0ce8c6080cf074c1aa81ce800b019c0cf819d031e001411a850904fa00c472481ef1bee051438a899d0dfe1aac365818104320e0419284df117e13cc55f8399094e11a42808491082626c21ccc34f044d0e061a6841106ce0ef41988c55104a1f1c6578988843300c46fb86ff0d561b2c72483811a5a0e6410c8325117e11521ccc03112c508d6033819f04fa00140188e4903de37dc0a286ff0d561b2c0ce8181083e10ac19284df00ba13dc62a85010702341c11a81ba80bb26c44c4805d13a10c964f389d9131e058c4dc4235869e067c13e84df09e6089e26181fd838e153a0f7c907119627ac13084e0800b019c0ce818f0a12089c033819d031e009c24081fd00ce063c113848106fa07bc00284eb0476102a113c067033a063c215850909020df41ff81ef0b5e11120fec47f0a0a0c941b341ef88f60df41cc4067844e019c146826b039e074c12781c50aee126414a80e106ba152c1d6850880cf0a541138067028a0c2c1fc848d1c9207bc1c0406780ce074a0f7c13b054209f43728727051a09ac0f7829501c207f411a850883fb07742968a83152a295c72a81fd1ac2208a246c28d0aee15cc2bc829501c213a21fcc28d0aee15cc2bc829501c2142a113c28d04d615dc12d829501c2035c0a2841f0856089c24c81d3039e09f41278e67038a293c0188df71c921234025890114aa205a113c5770ae6096c2bc82a10a763924262813b04fa0514372872709d21234113855d079e0fe44ec453b8aee15cc2bc850b806213a622284e386fa06ea270c90702fe207a246c48d102112ce2e18c750965137e45f8c7a89b3219421d42e985d21ec2268c335126d13164da89e513aa30b450044b381062692255c5c30b8e2452254c2c10a99129e4fc89df087e2732118c23104b112364d8817f11f511c655384711a210e66278839903d112262bf8dc888ff394427544658122021412c446188963adc1ff8f2f06fa138c27f8dc687bb27644f389b908420f7222ac6e50e4e0fe661383f913c610fc4e84413866a262210cc34d08fa086211ac5770ae60d3c1d6823506d10eb61a78f36853b16dc14e87070d921aa41d6429d8b6e0b1c38386c90d52124c1f3829c875b124c1d64005890213c40028325063e13a2205c1e900090fe645f8b2687bb27fc4c789b90a8a27c203cc07903a10f2e19a89b4876b0f2c1ae43ad87ce26921d2c34f065239021c3c3c113cd0e0641489fb122623544da8ca314010c6e1d68c6a803b007446142bf883a0414209401d803a2abc15f42a5854a28742538a1e800b001427642cd853e13b2152c4a9144d01a61348400808f0a540708ac7008e083c03480870e210a665438a18840b018c102428f83ae2042140c4c908d20ed212ac5890b1624fa02dc059118500c6018805b113104be0ae812e847f09540348a7e839708fc2f0412d8b161094461405b80620a04004812d00b6171446185890062003444b405b8b8a16c463b8d890156016c2c48331061232446d2412d825a00c40e5846f181e0fe20e5c12d0062002431c889305023b2400781cb06121bcc3848cbc8503224c213888e839716c40e5800f03ee102c184412d80620024449888d112a0b844474031825a0a8401840a787a616940534221891a159c1f240318062248c4ab858d0012253415289328273109c232412d806234e2092c3c1011e3cfc692854908c2088409c8630816f2eac14740a19afa2142018c009024a0a0414c8031123a24b42e2857d025a1bfc3658f2105423dc2018c1250b620a0400480310532107c2e2857d084e04b43728701123211fc37886e11ee2003423583a11c0624c4198818107022b1c49a80b705ee0dac05081cf16ee074a14cc143084e0b2a140c299050204942e2858d001215f40248f711be611ac1d08e030de21c0437f81810dc20a3412d86eb07ba24640068e8f08aa24c214cc281024a0a642138e87070d0a667438d1085030494096c5b118ee109c6c441258b8a16340048125025a0a044618dff02890a0609685c50b1a002410ac639118504b609282150b1a00242be85b7025a1c1a10ac5c50b1a002410a88c2843f357442442158b1a00242db8031024a003c17a842b027a1c342f9800903361b7c54282811092102c42841258b8a16340048125042a0f4446142158b1a002410f824b02860b8416541258b1a002410f8215001204947438016824b16345578181158e049210ac009042909166a68489027908562c685b118ee08546c482a51d91087e2e288c2834711cc14c412d8d52068c6118ac7052a0cc406b83e71a2237ca018c0310b1a0a842e280090afa100c2db87070e0a087c096831a843f002420185b70e0e087c49e87a51d0e0e9446e421f801216dc38386a90b8a15f437283ef1d0e035c79e8d10825b1b9416683d08113022412240318b8a1634004857d057a1e0424a85b70e0e1c2410f812d0fa220e4018872b0336003c23c81cf0aee082a018c2bd0b1a16dc38386a900611256709884888ff0a846c443458662362a018c031109509560438255068a083a018c847108600c44224455870224d2205c4f5011d102622a840a86ab08c40e2431b8fe63c8c3d240d984d2) (ReplayFast.packedGroup 6 0x3dd415c800704ce2b1c0c78091183a2b4c062819d0056035c0c0802d06de3c2404b82c106960da41b2841f06620a7200ec01f0242001c00e829b031e305c02a80fb037a2cbc08585e90125048600f802d000e0a6c0c0801d1222051415c857d11861c040e686cd1c0630c44e5812d13b9035619482be803b007c14d801d002e103405f819d08560b04090401d800e007c016829b16e2059c2d3818104ce007420f8605051d00760a2801d0ab6162c2c484891389024e2d6826703b2305c07d8e73080a04540158329083901f603984ec800f007c03e800700b3099c60b805501f601640de802701be0f5c06a80d91639001e14d801f033a005c15180df02be001c06c85ed0126144c2a981d081270a7c2f682cd09d6079c1bc83a8800f057c14d819d031e01f400b8093000e007c15180df0536067400b82cd1e122a720afc29b003e005c0de81c702be1554160811b85fa046a0afc29b0546037c0ce818f1562057a151caeb003d001e00381d081272e8419e853501250a6e5e7801e80b307641338055037201620afc02b06fa057a14cc29f0b3e00aa03ec0170b9e007e018801f002e00c414c80050a2201f461084ef0ade10bc2ef407d80fa2a7214cc017000a00c4563845d0519093e00280db8a2215347068d3707da01f429e8aa108a212ec61040839cce34da00bc017083e036c13381d901062b1c06c818f07fe093c2d68bd71ddd0a3e0ec81ba8107020c06d823b049f100c00b41f18b4e0c145a4408381b6005c20f81790805016614f84048093162c2c489c4802f036c13381d901062b1c60e818f01be005c2d585f0802f036c0ec8083158e063c1ff8c1d01be093c06b818101b200b4133828f0b5a305c07d8bd705d6306421e872303e2005c02c8048851f0ae42db87070d92005c1e886ed1a5a0b42127cac704ce0e22041c0db04ce020c12785ab0382369c37b800d15ea055423d85250981093e04180db0476093a041c0db01060704189800c81070a3c0a280db005a15f40418707197a16dc304855b0dfe1b2c5e78181091e2552041c02d0afa1b2437285610b8e1714226848f11ee060422f8082851f036c0a1824f828a00b42be824f197a16dc2ad85590b161bfc4e289930d96123c2418058849f05142be87070dca171c01688df11b2238417088da8477305c02a83d3037a39cc604414383b2099c1ea81ba81b700c400f800501b602362d1852108f61304558808c81b700c400f800501b6029e215844b0b4a029c1ed811e81b70514245857d0286171c3728707080616dc14d80da8287238c47388db11ba2364470829311bd007e0028143003d0826002814384120c0c18085110951007e002823b08de307406b858d07a21bb42678269028603641ea82cb003e3a5c20c423b983a035c563818104d2001406c83d51b4a100c1278ebb18ea08ec06d424f9b4a256449e892f079e17d4266895504770d3c77e42319ed6254a113c50f041f11ec6f641eb85d21ffa048c09103d63d2a0fdcde1136107764b481fb0ffd062e19a8dad00e1001e003818b06c9046608c80d4836b08c4148418b9da22f941db8029065211fc3e44189866a1eda0bec36518d6074a0b5c90703ae207a09fcbd7158a3812091c9b1051e23ea027c04f1352269a05bc5710ade0cba056c701027e1a6c36683de812b0da418d81d28127120423f4079865e0d9424083c7000e3c3429b4053928e224417688dc809f26dc6b889b2809326dc75d89a4802f12cc461400599d6001406c8269002e0d3419383a4802f005c00280d900523a1c134805306d20d9c1e3831f0646013c10585af03a201242a9404f958e09a40278ee709862b641c64053802e001406c80291d0e09a42158053041616bc0e8832b0646093c1b2818b0a96181a029c005002e2b1c7438227009f143c28d818a802f33ac00280d9005209a400b820b1d0e013c04a81d101720962027c00501b209a400b84110b5e2f5c191836480930d34091401799d6001406c847d1d0e09a41ec8017012a062c1be84eb000e01e200bc00501b200a40f7847d00d20d3c6ff804f1d0e307406b8ac703020c54134835d06ca107c0828331063e005c029804903a206fc25c84eb031501262508465038e372c26182d50476365c12c84d701320fdc024405380a611bc1f3813f0d5a170c2b086cd09222332029c515116901265338a6510b20dd43488b3b0bf60d0c5ae8298802f001406c834f06ca0cc460e8dff03de0d7420f802908fa01a42c28e8701ae2b1c0c0829d126e0f9c35686cd0926256a002c0050092005a023c1ef032e00bc746826b0ae615e40568046802f001474685730b7e005a017cf27041d005e00281971d1a09ac0f9830b03de09ec00b8031047e392404981dd0a5a2a0c512802f00a617e431b818918c605ac5478aa31529024e0028197002e3a340f781d302fa3c9a00bc005032e1ef40f7800503760fbc06b81971d1a15dc12d857906fa13ac00b81b501260ee405b843a802f13c40ea84eb09e609f4291834f03a6118c197824318d60ed41988411083e0a8c1ab801705921c9c1a0813b07310d061ab83410ba62572164c66f0d520b241f388f2854709f41c08355027613141cc8d1106a603b41f382a30d5a1a9c2f9899d0a8e174c1c34399827e137c4dc435586160d042388399099e0d5449a4399941e)))) (q (q (ReplayFast.packedGroup 6 0x36408080119b160cec008802e8203037c00280d9022e2fe436f8145083e01ec24c81d301fe3a041288e7906a204020a2c26f028a0b1c49c8149868a050a0a2cd5705ea028461f83cd186635aa0a1c57d01c21c1c2db85591bd1038635480e0827f355c61f8d3b070a0bd2098c1c310a9045e5fc80050c72037c08b82550806046e46185b70b8a1c1c42786a90f5a2d3c19f4117822e05dc06c411797f2036400280df0932127c71a847706620cec08b82b90236107c01581d301e616cc73b826509a5046e31c85b70e0e1aa4461856307c2389a08bc56f0aea10ac07d8ab9073a18441c984d503a5044627b8090820b38f41f94011969a126423c8b330021023e38685f30e0e1a6404740379e5200dc0524103822204340a4810281c30e5c372408f8dde023c1b684f31819037e5fc800881b32fe401840d595ee3b1a00fc5211c6d000e00f8002816f240c47d84211201029e0eb809582fe329407a409383aa0db45da40918afa1bd2006c00d12f5021619a8c8080f327444f18421136101ae29a8bc480d30cc45e2404197e206ca00bc5c7151500362108978800f2f140044005802e001c134800503821bdc57580c31c1e0872002c00d000900564cf833512f5003600b85a3000e03640f7802908fa01a2003c00d0446001a006c005014e001e00b8ae3002e001c00282670b56070437b82b302aa0c3c12081d90bde0102003c00704ce005c0e085a30bde07645e7818f0be1001e00b85a3000e065c74685790aee09ac136807903de00ac0e983ad069e118c0e7852916e605f4282800c800f005c035800700fe005c2d18091018a021406b80df01c2150400a828b09fe33cc13e895b126e1bfc1d6834f0d560254493841f0361005600b8015080102160038091018a01fc00b85a302ce09f44ad89370dfe1b2c3558927000e005c19a809304da02140c08bcb13a2058c4f14085839e08640e981bf010a106c13c4093852206040c7819d0b1e1242048c08d002d01fe3d882e311d101e62d18cc115e6145c09884c080b3169c1f540479202045c4e84017802e09a4563818f033e06741ff8047000a01e42d6840500b212145eb809280b3011c002805900f3011c0028017183a035c563819f030209a4746800700f230ac0f5827d1bee0f744b486e50e361c5439386af0db630d40da815e80f3005c023800502362b1c0ce818f183a01e406f82990a2601cc2a98f0480f3011c0028c2b03b901464c789b913f2280414989e6808f005c563819d031e0ffc0cf8c1d04d2011c6e385a50896014406a848480a316940ce818f04d2085c08e8460808f338c00b8ac7031e09a47468047012237041058ad3023a139c003819f039607442a9844f0a3a0f1c1bb4047802e09a474681dd1eea082200bc01700a201fc023405198560012023c017000a01440a28267000e04ec0a180d71d662f3c13e8181031e067438d80470d5e057c044833107fe054409f836d03b605ac05b836700f204140fe82b682d73c241b7834b0a6e1f2404b81fd0a9e0d7c07b82b10622043a0a8c017000a050c5e7819d04ce054406f821682a3001c00b800500a23acc0a180d7028a04ec5e78181008e06740c7856f09c611fa09fc27d0276051438d8715027e1a7c35786db064a06d46ee89b10f8e26246ea88248287005c5758004827f27ac4f4816b1b0d01fe11d800480ab206c4b4404784fa1c04366895b01123d5c69680da804315fc5b44017802e008402880a68043005c2d2802105ee0d2422583d30bc605447978dcd06fe0cb420e8e5d057500866718021000e0a8402a4021802e050c053801799c6005c01080e1000e01fc0cb8e8d008e09ac11f81ca80ff008406f80e103ba01fc13385a70bae04fc150808106ce0d9408282fb056901fe00b800700fe256c0dd8181028a25a44938bcb126d06ee01080e100ce00a40dd407f833e38d40334017804203840f88051032e3a342b9802f03c2005c67181dc802f144400b807e83e3338c01081f10b4e099c06f80e1042e2f3a0f8c1dd08ba093c14641dd800e0a840e541b5939a26ac4c2816313bd057e4e489a3185e276a06dc3cb1319022638d87010d5e1b34248856708d20f944d54021800e0fbc010808904ce07c46098c1b19c606042d38145018a09f40af82471c0a06d40ee805d0662036c1b241dd883e036c11c41b5818a26043e1881f02d6010a0afc27d018a1c5438086db0d9a06d40af8f571a5a27ec4c68d0d136906d64f589ef13d205ac6f040db8b4e0bec7c982c08113338c010816707de051400380c504fa036c0da80890302107c4ad805d035b1344493416b82d627aa06dc16703b902260448111021a05241544021835a304c06d8ce30042077600381ca835b338c0038021035a072e4b6895b12c6249c4a28951052624da0e2c9cd135610844ef41ad87de1174127829082cf067c14a415f8922315423489f2824307140d681ca818b171c2e2890e80ab25b44ad81dd12c5001e003819700a200c400280550b46148418983af03a609445b98451197d01560038051032e08d2019c02b022a030c20b401f9e5200cc05240179782177a006c4510bc6054421d40078542005c003800d03fe001400ec5ab038229ba003c007003e007402a85ad183a2b1c1338ad3018a06740c7802b17ae0454049c42b1ddd015600f8017003a) (q (ReplayFast.packedGroup 6 0x132422d845907421b3c2e185c70ac61abc1f080b9001a01e405b8145024a1f32040c00312c501760018c2b000a121c02e8089083e04d46e2839d0102028622485bc80bb170c2e385c51402244c09289fa80a301440bb8003000a30ac02e80db130600540508d07128a24dc1498926814330ac2bf8eff1e6a18341218181088e031438086530142209c40840a18406048c19a898914a623ba02ec1771856000c002898300ba02840e2813508d2132422d84590d8e171c2ac86d1016e0bfc09781ab095e13cc66840b990ea34d443440a1930602242b08563014202e424886cf0d5e0f8449b40b99c56116c36786af07c221ec43440a193ca27544c689b51c4214ac0b140898afe1c0437f86cd0d56022422d80ca8113221c6d889b480bb30ac2bf84870bfe3bfc79a860d1c1e31ac0c08f53088e0dac062841f00b901460018c2b035a014203acc2f102d014605c8003000a30ac4c1857f00ea01446e2839d01ae099408b811b009a3c6c044405180a2071409a84590b8627644f38421137101d620f842b00a301d42e1805113b101d62bf80a10e021bfc03a86cd0d56388426480cb935636c444040b9890e000c0028ae31e6a1834707898302d209640c08f53019602e41b5841f035a01d42e18a110722279a03ac57f0e3602b436189b9133e25d44da8075132d04be2d3812e8117286c5268a7914f6022c53e412584de0bfc5fb41178b8625c2050c57f0142320441140a18afe2d4c64088808077070437b4003800a00ec24380a101f600b40428639000606040d48eb9083e00e2042c271010902860028003030200ec201802d0c723ae201dc0050075020621580fb0b5a0d443088daf0af20eac0408362807700ec038c5ab038217bc70783950c19013615684d30b4100ee2438117005a000c0c0818d033200ec02680a100e216dc38386c90249028612985ad081a02fc7828530809b000c0c08eb9014204f201dc0fb0b5a107c1ce8dc5009a038c01d8033097e0daa08bc02d022d01c62c3858900e102866a6849d014101361c9834d0099046e1ce811b1c86134c0e4412f85fe3482092cc3105ea3ae208dc5ad000a37142f78d12822f000c0c082550806091475c40fd812e0c1c07e40ed8e1e1b0c38685f30e0e1a6402b812480e301c44c340d98b6200140f6409192a624e40988c2f128d0026002800880eb10fc692407193c20b844d640099d9216c46a580710012133c26584d70b6a01d417382bd03ee0c2439c873d03fe089c0f68c7702ce15f42e1843f1b9e01dc38b8b59045a0efc114407580e2132c26780091a96000c0c085b10afa20b4428884d044e293c0b68c77108e07542e180430fa201d469d813f107101c62d8818e80070044001891f000a01c40018011012200b43d4893d109625242c584250b6e1c1c3548623125d03461b681d509e1024600880031a8d02160dc8c8480e30014008800310961ea42f580850012255c2e2892f01ba01c2042c01100061ea42f580851a8e37f413781c11822255417f895d0b8602443fb84a31ee20bcc4ac409190961ea42f5892f0afa172c317812f0739021600880031a8e00b4008800311c2171c3d4892f109603742f580719ee2016a001c00300e202145e7813c810b000c5e78071000600b410f82e11a9901c60028085000601c4306802d0f422474421891b1242109465e87070d52188c48c4085800610ac0bc807100061834452839d02ba10ac07d85ad005a246448e8427096e36fa038c005000600b403884030122050c75c892d125606142c5812d0b6e046c2e3870d02d617cc06c4071800601c421585b1010a05e47b4409190920b84422408580060e740ae802d02863ae44968845030a05243f887bd126901c60388003005a100c1634071800600b4163839b0afa170c37f86ab0d961b9439386f1083e1734068811701da021403887bd012105f619a83e481231d0c3a38931012224d2042c5c30afa03b43f880850ff103b62e1857d0dfe2b8408b818501da2b442444117908a021442640ed8b86037408b893080070014018817d000616c431c8d3b094607dc6a684cf05c231da001c13d0496000c076417d806216c42be800506e6065c26784cb03ee0c2452781ff03aa07b42e185cb0caa067415e878b03a605f412987de833b00c452781d5000a1e040e9824304a608143e841978b6200141b9818f98ee0b846c4417f8a42083a06cc93511b603643f8417d80c60c5a0b6c00510aa07fc426416b91b6128c3f841679e2a211a0afc7270de205b464a41598b861bfa0a8c2bd077502462e184f9192a35846c2860b012105262be8d591e7e156456a414588d2021406e814480e3109c19a80710f4e159c7a04143866a050a0a2c5630315026e00d809a827f1644124411789960562088c58104c504062bf84b081bf160420340b18162083206cc599073d01861bd80608023004430680d8809f0c140de8e42805f230c16385c512d5004606c811717f200bc6c58339067611e400882ff0a4d00be08b80050202037c06c8bf904aa051409f849908ce362c19d857d005e074c0ea82430222108c6a6804f1c4e03d404889ae822305240888d5705ea250c61f84f51a3e3ba20a4c5c30b8a274a088c21b128604444a0413f8b6e1c1c38286dd133a04fc46181491c4d051636f8116820303640bb811717f2) (ReplayFast.packedGroup 6 0x642d68085085637141ce81d301c6066402080328007002c013802f004e00b400c8003073a25644a4856b123e057449784270291009e0058019004e03ec0cd807b0856118c0e9803b1cf1009e001895b17520066013800b003200be0cd80108033009c016800b0032094c001893d129200bc3d4800300322574013893d0b1600b421285b70e0e15f42f58df30b9e255a017c425061a10fc279886f077a1542013c07700321b7c005401980160064007819b1856362c751807b00220cc439581d308c603cc1218e770076107c4b6894505d6009c017403b87fa16ca017cc5312e20bfc062801d0dca1bfc37886ab19d226ac4d8899f12ea13d46fc401d803a36dc41f402798a6170c17c81f5004e31ec39386a90111009e2c885d51ac2309c4ee401980062564615800b000601c400c893d0006002c0f9802712aa16544978075005a16dc48f87070e1a1c3c1e086990be61b0c02b8543073e349409c84fd09f602a4220874d15f9009e0e684211345002e001800b005e009c2d6894901f60e74215814f182a0adc1328055009a3c12017c03b0096009e013803b0016100c56b8059010200b401781df1b82011a017c40315ae020401780810b6e1c1c2be8bc506620b1c07089a08077002c00cc0031291002e00c800b017e014401d400b803200ec024808501f6013c1ce842b1b8a106c0e981a1022a002c604834d097e03241b581751c89012601d8019004e000c3fb8079010a03ec027839d0856371425a842703d2106c30e80d503f100ee013803b00b200ec013802d0032095420181df1b8218e4023c519118500ee00c8027005a15f400184570fee00ec3068eff088e3cd40c08519048604b455688ff03ae271a01dc0030092212c001802d127a10942db87070d52000c49786230f51006601d80470032009c016805b128e109455b87070d52024202dc027005a100c31c82c6808f017401d8027005a30ac0238ca1055e37144b580d70b8a24e47b4805a808f009c2c385c3007600b402c8639015624d4023893080bb009c01d8059057200b40358947194225bc21285b700ba00ba035c5c3004e00ec02c82b9005a100c10a40478afa011a02ec7070d522f141988ce9011e25da02cc5ab1c1e337c0e08473015a0042023c2c70dca057a01dc027005a000c22b895d0b86161c055892e804f009c6158950804f011c01d8333004d014617b840d0641009e01d804700ee0066103805100f60dbc00c802701fe14cc02ac3fd073900ee6158853008e00ec2d380bf00ee053c18e807b1be203f201dc583185601dc0a7807b130603cc01d80591bee01544ec89b91a1610846bf40559bee1b943938963128a10fc02a405997f2060402c806d13b101662e18bc506622fe40c08983004e00642c186e50b961c6c39386670d5e016402e89971a7a03743e0405d914e1754175852680b3160c2e189830b96199c4748f65035d011e0238c2b00ea012e2d6839d010a03ec2158dc508a6106c0e981a10169011e615885300ee01742d3806b1856258c02e807703be30ac6e089830b4e01644b689830b06031438086e1016e011c06285830b2a108402580bb88da25a205bc12303f501662c18811102e10842ca80b7104a171402c40b7978a2fe423a833b032202ea02ecc2b00ba214a056c03b056603240678bb680bb01dc3098c2b128a160c6158983016e37dc05681c5084201744dc40b780ee30ac4c18bf9030201b402e896280db260c4dc842101b5017602e896c80d70bbc3064051914e11d402888a717f201b40358e5e815b032c49b40818b1616244de4079800624ba03bcc2b00eb000c4ad405988da012a028c26f092e126401e840480731f1c06e89b0802b0cd400a401d85be214a00ac57f15861bfc14286cb0d560882006c18506b1000e00280031856368c0288005001a03ec0428dc5073a10ac132811b009a074c01c83fb0082051a006c0511e12001400a800d04a615540e982c105f603dc02c827f04e60534256400d80a2005429f801d18560014001857f00ea0cd4683885b101200344bc8469030a1654025856506b21eda03ac003010211a4429800300ee008403a811680ef169c001857f0b8e1714056807700f20e8c05b40ad8b8a000c0c285cf104900760018c2b126d00560288c2b00060074129807103a6060449b812f13ce005405689de825f04d412981d3030204ba073c0e7063104be2bf8077084207144ec80ad88d2170c010401d80a230ac00280030afe02b409e8875138620644f383cf030a170c2c886ff0d5604c400e89df08d204bc025817d001904c62bf87010d9a0054098413d8006001461580ad027a050c09f8852828730ac19a8003124d04fe002808108d215fc03a85c313b220ac210818500ed01d62bf87010dfe1b343558075092104f60018051185602b42bf860d003a06046fb87010d9a04c409ac335124d04c62bf8c5500f201da097c57f1015045e0c2881880eb0614142807480970f3c407804a81b7214c06585c30aca0d643e640cb9eca012a056c003126d02861e7859505e102264a88937011202e4674887081130a0c6178944810315fc71581c500ef02b42b0856310c21242028c003185606b4028405d8b8613e403b4051800630ac0028da3185601440388005090e01740408dc5073a10ac13280a08103000c49b857f0102))) (q (q (ReplayFast.packedGroup 6 0x243d8403180121f6a00bc5830b720cc400b4011801225a2005c5110121002600180090b6215f4017803108ea00440c08005178a0144005833100ba170c01c80451a9500e60028039000600c400485b11d4600ba01cc7d100061f5a019c261012900be002806a805b33ac0514027800a015a012c5110bbd007e27984f90109005e06e8289030237bc0128066801b132403b400b805e002c2d88033000a003402c803f00aa00b421384cd1b3e01a401980050b6201540478056801b002c017801f19e632cc0b8833b09ba066c045400b801200e2003c59b009600140068009007a00142cd85a30016003401380170e0e169c018856f000e2124027806900b50146002806c809f00c4028804f10850146266872b024d013e034808e800f0034002859b0b46002c01380170e0e1aa42d2804f07c20f8c19880dd000e00142cd85a3002e169c15e806d0e7203b4449404f879e01c2013c00d0012169c018859b000a009c01cc0050079009e0198054802f367c016400d801a166c2d3889c801b166c4a88097002e003405440178b363652006c00d014e166c2d189630ade005c24b8033066202ec01c4017814e005c013859b0b46258c23483cf012e09740028c5300720cd42cb898880730f3c04b825d0016166c2c282f10b8a25a2013c00d0b46169c2b78511184213ac551837b1c1a34dc12984db08a22e9c1088027039d005e2cd895a801b029c04b825d0b36168c4b1800b000a314c2c2807b0152003400b804f013e014401c89ef0156260201ccb910b8a00e44c4828113f501462e482e7014206243e14017879e005c2e482df00a2026c4834017879e097400b80ab13de244c23483350b8e028200bc981002e23ba006c25d0b36168c4b18005015a02ac4c08809001a1eda056c9ef0f9638841ac40ab8526256a054c59b0095013e2b78573009d01ee044856f01521cac03d40a9814e02a404b800b0b362fe40c0825d06b21ec2054c00b014e02a467486ad0d3a0f3c04b825d0b36168c4b1800518a615bc3958597131227ec41287c707820e3a054c56f1b35029e2d2859b0147001401d409f88d211b44f5409b88d209742b6810115161abc1438c2e812f00142cd885280fb094c69b404f97ee17645fd400b8b36002c2d2859b000a013c2d3815080171694005859b12a1014e0a58e2880831cac020857705ae047411e404180a6010423980530aee03bc6a040538e5615dc2b7824700a6178c1818211098e155405987b480a701f410080528123153c2f080e50bbd0236109829716c9022e046827703450226675804a80c3091c04b85070a9e08cc2f0404982a60b72019c511000a3a4c6d4808901162fe406480491a6e030c0308553021e052c019408b9d2636a42888e9317f215340248d3701920e9c153855302aa00ca044c475092e0d842ce40859e02258a040c25f014d01f628f824d0a9d01ee2cd81ea8013000c004406b807a01ac43e401585ce005203cc4d3078501de267896280eb0b9437f407385da3792038c00302cd01861d8806080df000c0f6406d80063b22035c0031a910136063804c80bb000c06c4025804a026a02dc58101c101260248bf8808b010c068804480b3000c63b403785fe09bc56e84371849004e009803680af000c1b94049809238da015c0031139004e23a801303260694795837d0055015600181f680a70b0425e4051910e0b7c489404f892a02e2026c28b1a25012e00180051b11011e001800518ed0106001897c807f000c6c4403d8006351a01dc00302ce251201bc03700dd00ce6d4803b006615441d98cc506fe1264287803d02de000c1b8403d83a200ce219803d093200cc01ecda90aea11d46fa84d8806700ec01f8da907660dfc1fa8431085e13cc24b803d09ca0cc40c082430066001439580c90aa603c40ad8e7902ba01047b78231020e011c11c8053083e10b407381ec808f041c2c0838308563d7c06b8047125206dc2b1862a808f170c0db8e388083056c69d8041175210ac1e28f5f0b0a035c0f68c771b12174c39386610d5234f46b98852808308e420f842d0212046412d804118a607b463b8d8901ce110c02340418f4a1e8c3d980e70f4d00fe2a6803b80061dac5e2836106b600ec01f81290ed611d45fc8bc5063e00f401f804d00820d8402580c30191012e5e28bf9007a11d4025404d81d6034a025c04d04ea012a026c57b019e040a025c173019901063b58bc506c200fc02040499542153a023c8311076164c4394041978a2fe4086831f08ea38f40ca8f4e807f1dac23a8bc517f200ec019803f03220d6c63883610a6a39a416080f1034e17042d7403f838e05bc6468370807700ec2868bc508722fe401e8181063e0cc423a8435087a0ef4019835b06c20f241608e6b00e601f411b81e51962079c32c850303aa14d40578165007e103c71d403f817a0fa475881331cf6035c01f8f6f020e08c41c18ae7020e16041188f6d084e263c09d8042807f00fc54b8a2514e6285420a403f811600fc074861b15921a2c2fe80411442288c15283468083028c5ae403f942e29ac531809f1f1d00ee5e2814d02ae0cda019c033174e14442a6854f08a21432019cda906fe37d41d985e4805f000c018402d800600fa013c17103d22a847a28e6480332f5c24d4003800a000a005cf551289000e005800304a6) (ReplayFast.packedGroup 5 0x15fc62e86030122157404a861907c9003e0078c0f00b9003e13d800f0aee1caa007c01300f60044038805d0b061b9438a87270db601bc61a800e802b097413d80850b06170c37f804f01162b8464c400180060144018827b011600c412e80010016000c13d8085009e01bc2e1802115c20a240c08185005e38d46798066800301a4001804f006209ec0008059007209ec042805104ba160c13d803f00de03742e1815915c20a240c2802f002e015a000c03100a20974027808904f6011c01c8539010a160c0138001006600442e286ff02222b8400b802e801b15a412d855f04ba006401e4001808e01a40138039000a000401783c1001a013c0c2806300e2022c044833501be0b3c5a5400d80d2009c000802f000a00542b085c70ac601ac0458089045600340c5401580d2009c01c80050002336c01780710dfe1aac0458089185e0054016817f0019000600280710072009c02e804700d2160c0008bf9006a066c02740018b8e000201ac70117f21a740c0838b0126010a019c3c100ad00060028475000e041401c808b004e01ac00980350002013a004c1d50012164a014c25300d1009600680548043160c03a401b81ba09ec01f40199dd230cc613400b8032000c0054019803200944df4019800e0094123855500f200942aa825703fe00cc00c8579004209dc0e7801b02161294030401b800a344a00cc0250b3a006411782470aaa095c2a980370606012200cc8a71c3a00cc0ff80c11c3a00940ff8257006e102400c802900360cf41b240378bbe178c18185068067169c17f8429006e3342012c0250606001c52c40258582001c70e402195e20482005cce30042004401980250ade002a012cc2101061444275837b184207940128ba708a20c82012cc2103ca144427580250bb610d476b4025800e0092019c02100fa0042018c00500b90086035802103fe024423684d7000a00740038c530082016c018808f0065010602781ff01220014629800708da0202010c2530a9e15541e484d70119007e00f8d51000a060401082db00810086002801f012e004c01085c300dd00865278091005e11a40c0802701120cd40388020812f0604002804180220104017805700e22f2c01f401f84a600140f18011008200bc2358cdb03aa01c400880f509e6153a007c00f01210026004801e812b0024711402b801200aa048c00912c50076004801c811f0024441407f801201fa045c0091ec90216004898280f700246fb407780123652038c0091b4501b6004875e80d700244744069801225b202ec00910a5016e004883480a3002444e404f80121ffa022c00912e100f600488d68073)) (q (ReplayFast.packedGroup 4 0x1cc0154005800a0174629800b0a72004c027800f003a01ac00b8667011606bc0c0802903a5005e00580450b86172a009c1f30001001e04480130b8e001462982c3003a011c37f86ab000e022c617803b000610ac1e9844b082e03e408f40138002004c0358003000a017403b80110b8a001c02380171b9a006404485830e361abc617802d07a6112c6e94019800a022a00bc5c5008e001402e80770b06172c333871b0d5e18b400b801b0071005e003800500ba01dc0448c2f00720144016825d07a6112c144843b0302178c08982d300be0b12009cea300d600bc005800504560094017822b012211a4002805d00ee049466d800b00aa015c02c83c100261c0400b8243073e1bc4364817b007d005e0f184d703e6084c1f88767010e02642dd852f141a28240b08a0a80271b342f9848f02821522007c01f001b000c0078e2d001a078c1098013001e25f400280b100a638a413b81551ea2042a009c00f001a078c05283f100a638a47a58155009a042a007c00d03c60aac21982d8801b00340028070801b000c034800f005e0044235807b0afe07cc16187010e2a1bfc2e586e10be6267457086ab0c5e011427b8ee919860754002805d0072022400680dd0512061c0c1801305d60b6408982250256321c09b809d00da192403285468027) (ReplayFast.packedGroup 2 0xc216800080071704000c00500d2000c000803100ee09ec0458009000e01142c1815915c2014412e80150512008c01740098012170c0038044801300c40018051007201dc2c180010b9619cc0038045001e01ac0048eea8003001c025800b000a01ac00680008017004402284f70b020b0c03f8df30e4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25826 : (runProg 6 (evenMask 217) (s25826,get4 s25826 0) p25826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h76 h84 h96 h100 h109 h110 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u112 := (R u126 (R u110 (R u109 Z2377 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2380 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2382 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2384 109) 110) 126)
  have good : Claims4 f s25826 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5246 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1088,Z5872,Z1088,Z1088⟩,Z2223,Z3359⟩,⟨⟨(R u7 Z317 7),Z5410,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1299 28),Z7518,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R u121 Z2550 121),Z3642⟩,⟨⟨Z538,Z5557,Z538,Z538⟩,Z1594,Z2836,Z3840⟩,⟨⟨Z864,(R Z5741 u102 102),Z864,Z864⟩,Z1925,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4939 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5302,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1139 7),(R Z6849 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2243,Z3445⟩,⟨⟨(R u7 Z338 7),(R Z5455 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z7851 u116 116),Z1358,Z1358⟩,Z2613,Z3689⟩,⟨⟨Z653,(R (R (R Z5603 u32 32) u96 96) u102 102),Z653,Z653⟩,(R u65 Z1694 65),Z2862,Z3879⟩,⟨⟨(R u84 Z906 84),(R (R Z5773 u106 106) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u7 Z1995 7),(R u121 Z3048 121),(R (R (R (R Z4980 u32 32) u78 78) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5339,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),Z6897,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2408,Z3503⟩,⟨⟨(R u1 Z398 1),Z5480,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R Z2661 u116 116),Z3760⟩,⟨⟨(R u7 Z722 7),(R (R Z5621 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1787 u36 36),Z2897,(R (R (R Z4426 u32 32) u96 96) u102 102)⟩,⟨⟨(R u84 Z952 84),(R Z5799 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2044,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R Z5027 u78 78)⟩⟩,⟨⟨⟨Z265,(R Z5376 u106 106),Z265,Z265⟩,⟨(R u57 Z1248 57),Z7193,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2475 u46 46) u64 64),Z3564⟩,⟨⟨(R u76 Z480 76),(R (R Z5515 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,(R u62 Z1509 62),(R Z2744 u54 54),Z3806⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5644 u32 32) u96 96),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,(R u100 Z1855 100),(R u57 Z2942 57),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨Z1053,(R Z5846 u112 112),Z1053,Z1053⟩,(R Z2157 u46 46),(R (R Z3259 u125 125) u128 128),(R Z5211 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5266 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1102 u54 54),Z6431,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2230,Z3385⟩,⟨⟨(R u71 Z322 71),(R (R Z5418 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1313,Z7599,Z1313,Z1313⟩,Z2563,Z3649⟩,⟨⟨(R u76 Z585 76),Z5577,(R u76 Z585 76),(R u76 Z585 76)⟩,(R Z1600 u96 96),Z2849,Z3860⟩,⟨⟨(R Z885 u20 20),(R Z5748 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R Z1945 u46 46) u54 54),(R u57 Z3020 57),(R Z4951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5310,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),Z6884,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u100 Z2276 100),Z3451⟩,⟨⟨(R u7 Z342 7),(R Z5463 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1384,Z2620,Z3708⟩,⟨⟨Z669,(R (R (R Z5607 u32 32) u96 96) u102 102),Z669,Z669⟩,(R u65 Z1701 65),Z2868,Z3883⟩,⟨⟨Z915,(R Z5780 u106 106),Z915,Z915⟩,(R u71 Z2010 71),(R u121 Z3058 121),(R (R (R Z4985 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6902,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,(R Z2427 u45 45),Z3519⟩,⟨⟨(R u65 Z422 65),Z5495,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1469,Z2667,Z3776⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1791,(R (R Z2904 u54 54) u64 64),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),Z5805,(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,(R u100 Z2075 100),(R u62 Z3183 62),(R Z5053 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),(R Z5380 u106 106),(R (R (R Z295 u69 69) u78 78) u102 102),(R (R (R Z295 u69 69) u78 78) u102 102)⟩,⟨(R u121 Z1268 121),(R Z7225 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2509 57),Z3585⟩,⟨⟨(R Z515 u12 12),(R (R Z5519 u32 32) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u62 Z1520 62),Z2764,Z3822⟩,⟨⟨(R u1 Z814 1),(R (R Z5648 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R u100 (R Z1869 u68 68) 100) u116 116),(R u57 Z2946 57),(R Z4582 u106 106)⟩,⟨⟨(R Z1070 u69 69),Z5855,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2189,Z3318,Z5229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5275 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1125 u118 118),Z6611,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2235,Z3422⟩,⟨⟨(R u71 Z330 71),(R (R Z5434 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z7628 u116 116),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R Z2585 u54 54),Z3665⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z5583,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,(R Z1604 u96 96),Z2853,Z3866⟩,⟨⟨(R u84 Z894 84),(R Z5755 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1977,(R u57 Z3030 57),(R Z4957 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1161 71),Z6888,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u110 (R u109 Z2326 109) 110),Z3469⟩,⟨⟨(R u71 Z363 71),(R Z5468 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1388 u92 92),Z2651,Z3715⟩,⟨⟨Z705,(R (R (R Z5612 u32 32) u96 96) u106 106),Z705,Z705⟩,Z1712,Z2874,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R Z940 u20 20),(R Z5784 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u71 Z2018 71),Z3071,(R (R (R Z4989 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5349 u32 32) u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1220 84),Z6973,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u109 Z2443 109),Z3530⟩,⟨⟨(R u65 Z430 65),Z5502,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1485,(R (R Z2689 u20 20) u36 36),Z3784⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z1796 100),(R (R Z2927 u116 116) u118 118),(R (R Z4447 u32 32) u96 96)⟩,⟨⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),Z5812,(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,(R u57 Z2099 57),(R Z3232 u64 64),(R (R Z5195 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5388,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),(R Z7263 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2525 57),Z3594⟩,⟨⟨(R u76 Z520 76),(R Z5541 u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,(R Z1574 u32 32),(R (R Z2770 u118 118) u125 125),Z3827⟩,⟨⟨(R u65 Z843 65),(R (R Z5652 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1893 u45 45),(R u121 Z2956 121),Z4681⟩,⟨⟨(R Z1075 u69 69),Z5862,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2206,Z3326,(R (R (R Z5237 u32 32) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5296 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z6757 u68 68),Z1129,Z1129⟩,Z2239,Z3428⟩,⟨⟨Z334,(R (R Z5439 u32 32) u96 96),Z334,Z334⟩,⟨(R u28 Z1342 28),Z7818,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3672⟩,⟨⟨(R u109 Z638 109),(R (R (R (R Z5598 u32 32) u96 96) u102 102) u106 106),(R u109 Z638 109),(R u109 Z638 109)⟩,(R u1 Z1666 1),Z2857,Z3875⟩,⟨⟨(R u84 Z902 84),(R (R Z5768 u106 106) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u7 Z1987 7),(R u57 Z3034 57),(R (R (R Z4966 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5327 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),Z6893,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u109 Z2336 109),Z3491⟩,⟨⟨(R u71 Z370 71),Z5475,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1392 u92 92),Z2657,Z3750⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1741 100),Z2878,(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R u84 Z945 84),(R Z5788 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u71 Z2023 71),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z5015 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5369 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1232 u96 96),Z7158,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2459,Z3546⟩,⟨⟨Z447,(R (R (R Z5510 u32 32) u96 96) u102 102),Z447,Z447⟩,(R (R Z1497 u94 94) u125 125),Z2735,Z3799⟩,⟨⟨(R u71 Z751 71),(R (R Z5640 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1817,(R u57 Z2938 57),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨Z1044,Z5816,Z1044,Z1044⟩,(R u121 (R u109 Z2126 109) 121),Z3255,Z5205⟩⟩,⟨⟨⟨(R u7 Z312 7),Z5403,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1282,Z7414,Z1282,Z1282⟩,(R u121 Z2542 121),Z3610⟩,⟨⟨(R u76 Z526 76),(R Z5548 u106 106),(R u76 Z526 76),(R u76 Z526 76)⟩,Z1579,Z2830,Z3833⟩,⟨⟨(R u65 Z851 65),(R Z5723 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1909,(R u121 Z2963 121),(R Z4931 u78 78)⟩,⟨⟨Z1079,Z5868,Z1079,Z1079⟩,Z2213,Z3352,(R (R Z5242 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5262 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1098 u54 54),Z6029,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2224,Z3372⟩,⟨⟨(R u71 Z319 71),Z5413,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1300 28),Z7538,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u121 Z2551 121),Z3644⟩,⟨⟨Z545,(R Z5570 u112 112),Z545,Z545⟩,Z1595,Z2839,Z3854⟩,⟨⟨Z873,(R Z5742 u102 102),Z873,Z873⟩,Z1928,(R u62 (R u57 Z2972 57) 62),(R (R Z4942 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5305,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1141 7),(R (R Z6854 u68 68) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2245,Z3446⟩,⟨⟨(R u7 Z339 7),(R Z5458 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1378,Z2614,Z3691⟩,⟨⟨Z654,(R (R (R Z5604 u32 32) u96 96) u102 102),Z654,Z654⟩,(R u65 Z1695 65),Z2863,Z3880⟩,⟨⟨Z908,(R Z5777 u106 106),Z908,Z908⟩,(R u7 Z1996 7),(R u121 Z3055 121),(R (R (R (R Z4981 u32 32) u78 78) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5341 u32 32) u96 96) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,Z6898,Z1182,Z1182⟩,Z2411,Z3505⟩,⟨⟨(R u65 Z415 65),(R Z5488 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1447,(R Z2662 u116 116),Z3762⟩,⟨⟨(R u7 Z723 7),(R (R Z5622 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1788 u36 36),(R (R Z2899 u54 54) u64 64),(R (R (R Z4429 u32 32) u96 96) u106 106)⟩,⟨⟨Z961,(R Z5800 u112 112),Z961,Z961⟩,(R Z2053 u36 36),(R u62 (R u57 Z3125 57) 62),(R Z5045 u78 78)⟩⟩,⟨⟨⟨Z267,(R Z5377 u106 106),Z267,Z267⟩,⟨(R u57 Z1253 57),Z7218,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R Z2477 u46 46) u64 64),Z3566⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5516 u32 32) u96 96),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u62 Z1510 62),Z2757,Z3808⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5645 u32 32) u96 96),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,(R (R u100 Z1865 100) u116 116),(R u57 Z2943 57),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨Z1058,(R Z5848 u112 112),Z1058,Z1058⟩,(R Z2159 u46 46),(R (R Z3260 u125 125) u128 128),Z5216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5267 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,Z6475,Z1103,Z1103⟩,Z2232,Z3386⟩,⟨⟨(R u71 Z327 71),Z5427,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1322,Z7602,Z1322,Z1322⟩,Z2576,Z3651⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z5580,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,(R Z1601 u96 96),Z2850,Z3861⟩,⟨⟨(R Z887 u20 20),(R Z5749 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z1948 u46 46) u54 54),(R u57 Z3021 57),(R (R (R Z4953 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5312,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1148 7),Z6885,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u100 (R u76 Z2277 76) 100),Z3454⟩,⟨⟨(R u7 Z343 7),(R Z5464 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1385,Z2623,Z3710⟩,⟨⟨(R Z675 u46 46),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z675 u46 46),(R Z675 u46 46)⟩,(R u65 Z1703 65),Z2869,Z3884⟩,⟨⟨Z917,(R Z5781 u106 106),Z917,Z917⟩,(R u71 Z2012 71),(R u121 Z3059 121),(R (R (R Z4986 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5346 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1209 84),Z6906,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u109 Z2439 109),Z3521⟩,⟨⟨(R u65 Z424 65),Z5497,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1470,Z2668,Z3778⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 Z1792 100),Z2914,(R (R (R Z4442 u32 32) u96 96) u112 112)⟩,⟨⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5807,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,(R (R Z2080 u102 102) u112 112),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z5054 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u102 102),(R Z5381 u106 106),(R (R (R Z297 u69 69) u78 78) u102 102),(R (R (R Z297 u69 69) u78 78) u102 102)⟩,⟨(R u121 Z1270 121),Z7258,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2512 57),Z3586⟩,⟨⟨(R Z517 u12 12),(R (R Z5520 u32 32) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,Z1553,(R (R Z2766 u118 118) u125 125),Z3823⟩,⟨⟨(R u1 Z817 1),(R (R Z5649 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R u100 (R Z1870 u68 68) 100) u116 116),(R u57 Z2947 57),(R Z4594 u112 112)⟩,⟨⟨(R Z1072 u69 69),Z5858,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2194,Z3321,Z5231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5276 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z6713 u68 68),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2236,Z3424⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7639,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R Z2586 u54 54),Z3666⟩,⟨⟨Z599,Z5584,Z599,Z599⟩,Z1605,Z2854,Z3868⟩,⟨⟨Z897,(R Z5756 u106 106),Z897,Z897⟩,(R u7 Z1981 7),(R u57 Z3031 57),(R Z4960 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5321,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),Z6889,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u110 (R u109 Z2330 109) 110),Z3471⟩,⟨⟨(R u71 Z364 71),(R Z5470 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1389 u92 92),Z2652,Z3716⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1720,Z2875,Z4253⟩,⟨⟨(R Z941 u20 20),(R Z5785 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u71 Z2019 71),(R u28 Z3080 28),(R (R (R Z4990 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z5350 u32 32) u96 96),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1221 84),Z6978,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2444,Z3531⟩,⟨⟨(R u65 Z431 65),Z5505,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1487,(R (R Z2691 u20 20) u36 36),Z3789⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u100 Z1797 100),(R (R Z2928 u118 118) u128 128),(R (R Z4449 u32 32) u96 96)⟩,⟨⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),Z5813,(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,(R u121 (R u109 Z2121 109) 121),(R Z3233 u64 64),(R Z5198 u106 106)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5389,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z7264,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2535 121),Z3596⟩,⟨⟨(R u76 Z522 76),(R Z5545 u106 106),(R u76 Z522 76),(R u76 Z522 76)⟩,(R Z1575 u32 32),Z2825,Z3828⟩,⟨⟨(R u65 Z845 65),(R (R Z5712 u102 102) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1894,(R u121 Z2957 121),Z4683⟩,⟨⟨Z1076,Z5864,Z1076,Z1076⟩,Z2207,Z3335,(R (R Z5238 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5298,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1132 7),(R Z6784 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2240,Z3430⟩,⟨⟨(R u7 Z335 7),(R (R Z5440 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1346 28),Z7820,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R Z2610 u116 116) u122 122),Z3674⟩,⟨⟨(R u109 Z641 109),(R (R (R Z5599 u32 32) u96 96) u102 102),(R u109 Z641 109),(R u109 Z641 109)⟩,(R u1 Z1672 1),Z2858,Z3876⟩,⟨⟨(R u84 Z903 84),(R (R Z5769 u106 106) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u7 Z1990 7),(R u121 Z3045 121),(R Z4973 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5331,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),Z6894,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R u109 Z2347 109) u125 125),Z3498⟩,⟨⟨(R Z386 u68 68),Z5476,(R Z386 u68 68),(R Z386 u68 68)⟩,Z1393,Z2658,Z3754⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1754 100),Z2884,(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R u84 Z947 84),(R Z5796 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,Z2024,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R Z5024 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5371 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,Z7173,Z1235,Z1235⟩,Z2461,Z3547⟩,⟨⟨Z458,(R (R (R Z5511 u32 32) u96 96) u106 106),Z458,Z458⟩,(R (R Z1498 u94 94) u125 125),Z2738,Z3801⟩,⟨⟨Z754,(R (R Z5641 u32 32) u96 96),Z754,Z754⟩,(R u100 Z1845 100),(R u57 Z2939 57),(R (R Z4457 u32 32) u96 96)⟩,⟨⟨Z1046,(R Z5841 u112 112),Z1046,Z1046⟩,(R u121 (R u109 Z2128 109) 121),Z3256,Z5206⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5404,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1288,Z7454,Z1288,Z1288⟩,(R u121 Z2544 121),Z3611⟩,⟨⟨(R u76 Z529 76),(R Z5549 u106 106),(R u76 Z529 76),(R u76 Z529 76)⟩,Z1590,Z2831,Z3835⟩,⟨⟨(R u65 Z853 65),(R (R Z5736 u102 102) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u109 Z1911 109),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4933 u78 78)⟩,⟨⟨Z1081,Z5869,Z1081,Z1081⟩,Z2217,Z3353,(R (R Z5243 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5263 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1100 u54 54),Z6031,(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2226,Z3382⟩,⟨⟨(R u71 Z320 71),Z5414,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1302 28),(R Z7562 u116 116),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2556,Z3645⟩,⟨⟨(R u76 Z576 76),Z5573,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1597,Z2846,Z3858⟩,⟨⟨Z882,(R Z5745 u102 102),Z882,Z882⟩,Z1931,Z3018,(R Z4943 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R Z6855 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2248,Z3447⟩,⟨⟨(R u7 Z340 7),(R Z5460 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1379,Z2616,Z3696⟩,⟨⟨Z657,(R (R (R Z5605 u32 32) u96 96) u102 102),Z657,Z657⟩,(R u65 Z1698 65),Z2864,Z3881⟩,⟨⟨Z909,(R Z5778 u106 106),Z909,Z909⟩,(R u7 Z1997 7),(R u121 Z3056 121),(R (R (R Z4982 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z6899 u116 116),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R Z2425 u45 45),Z3506⟩,⟨⟨(R u65 Z418 65),(R Z5489 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1458,(R Z2663 u116 116),Z3763⟩,⟨⟨(R u7 Z725 7),(R (R Z5623 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1789 u36 36),(R (R Z2900 u54 54) u64 64),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩,⟨⟨Z969,Z5802,Z969,Z969⟩,(R Z2055 u36 36),(R u62 (R u57 Z3129 57) 62),(R Z5050 u78 78)⟩⟩,⟨⟨⟨Z270,(R Z5378 u106 106),Z270,Z270⟩,⟨(R u57 Z1254 57),Z7221,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R Z2480 u46 46) u64 64),Z3569⟩,⟨⟨Z493,(R (R Z5517 u32 32) u96 96),Z493,Z493⟩,(R u62 Z1518 62),Z2758,Z3818⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z5646 u32 32) u96 96),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,(R (R u100 (R Z1867 u68 68) 100) u116 116),(R u57 Z2944 57),(R Z4554 u106 106)⟩,⟨⟨Z1062,(R Z5850 u112 112),Z1062,Z1062⟩,(R Z2161 u46 46),(R (R Z3261 u125 125) u128 128),Z5218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5271 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1105,Z6515,Z1105,Z1105⟩,Z2233,Z3388⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5432 u32 32) u96 96) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z7603 u116 116),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R Z2581 u54 54),Z3661⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),Z5581,(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,(R Z1602 u96 96),Z2851,Z3862⟩,⟨⟨(R u84 Z891 84),(R Z5750 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R Z1949 u46 46) u54 54),(R u57 Z3022 57),(R (R Z4955 u78 78) u102 102)⟩⟩,⟨⟨⟨Z35,(R (R Z5314 u32 32) u96 96),Z35,Z35⟩,⟨(R u7 Z1149 7),Z6886,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u100 (R u76 Z2288 76) 100),Z3456⟩,⟨⟨(R u7 Z344 7),(R (R Z5466 u106 106) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1386,Z2632,Z3712⟩,⟨⟨(R Z677 u46 46),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R Z677 u46 46),(R Z677 u46 46)⟩,(R u65 Z1704 65),Z2872,Z3885⟩,⟨⟨Z935,(R Z5782 u106 106),Z935,Z935⟩,(R u71 Z2013 71),(R u121 Z3060 121),(R (R (R Z4987 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5347 u32 32) u96 96),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1212,Z6937,Z1212,Z1212⟩,(R u109 Z2440 109),Z3522⟩,⟨⟨(R u65 Z427 65),Z5498,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1472,Z2671,Z3780⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u100 Z1793 100),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z4445 u32 32) u96 96)⟩,⟨⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5809,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,Z2083,Z3211,(R Z5056 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),(R Z5383 u112 112),(R (R (R Z298 u69 69) u78 78) u102 102),(R (R (R Z298 u69 69) u78 78) u102 102)⟩,⟨(R u121 Z1271 121),Z7259,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2518 57),Z3589⟩,⟨⟨(R Z518 u12 12),(R Z5538 u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,Z1566,(R (R Z2767 u118 118) u125 125),Z3824⟩,⟨⟨(R u1 Z823 1),(R (R Z5650 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1871,(R u57 Z2948 57),Z4619⟩,⟨⟨(R Z1073 u69 69),Z5859,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2196,Z3322,Z5234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5281,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6716 u68 68),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2237,Z3425⟩,⟨⟨(R u71 Z332 71),(R (R Z5437 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7659,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2596,Z3670⟩,⟨⟨(R Z621 u45 45),Z5585,(R Z621 u45 45),(R Z621 u45 45)⟩,Z1659,Z2855,Z3873⟩,⟨⟨Z899,(R Z5758 u106 106),Z899,Z899⟩,(R u7 Z1984 7),(R u57 Z3032 57),(R Z4961 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5325,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),Z6890,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u109 Z2332 109),Z3472⟩,⟨⟨(R u71 Z368 71),(R Z5471 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1390 u92 92),Z2655,Z3719⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1729,Z2876,Z4255⟩,⟨⟨(R Z942 u20 20),(R Z5786 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u71 Z2021 71),(R u28 Z3091 28),(R (R Z5008 u78 78) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z5351 u32 32) u96 96),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1224,Z6988,Z1224,Z1224⟩,Z2446,Z3534⟩,⟨⟨Z436,Z5506,Z436,Z436⟩,(R (R Z1495 u94 94) u125 125),(R (R Z2692 u20 20) u36 36),Z3793⟩,⟨⟨(R u71 Z748 71),(R (R Z5638 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u100 Z1799 100),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨Z1023,Z5814,Z1023,Z1023⟩,(R u121 Z2123 121),(R Z3234 u64 64),Z5202⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5401 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1279 121),(R Z7276 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2538 121),Z3606⟩,⟨⟨(R u76 Z523 76),(R Z5546 u106 106),(R u76 Z523 76),(R u76 Z523 76)⟩,(R Z1576 u32 32),Z2826,Z3829⟩,⟨⟨(R u65 Z847 65),(R (R Z5715 u102 102) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1897 u45 45),(R u121 Z2961 121),(R Z4922 u78 78)⟩,⟨⟨Z1077,Z5866,Z1077,Z1077⟩,Z2210,Z3337,(R (R (R Z5240 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5299,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1135 7),(R Z6811 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2241,Z3441⟩,⟨⟨(R u7 Z336 7),(R (R Z5441 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1347 28),(R Z7828 u116 116),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2611 u118 118) u122 122),Z3675⟩,⟨⟨(R u109 Z644 109),(R (R (R (R Z5601 u32 32) u96 96) u102 102) u112 112),(R u109 Z644 109),(R u109 Z644 109)⟩,(R u65 Z1689 65),Z2859,Z3877⟩,⟨⟨(R u84 Z904 84),(R (R Z5771 u106 106) u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u7 Z1992 7),(R u121 Z3046 121),(R Z4975 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5336,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),Z6895,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2401,Z3500⟩,⟨⟨Z387,Z5478,Z387,Z387⟩,(R u28 Z1398 28),Z2659,Z3756⟩,⟨⟨(R u7 Z719 7),(R (R Z5619 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1763 u102 102) u106 106),Z2885,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R u84 Z948 84),(R Z5797 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,Z2030,(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z5025 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5372 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),Z7179,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2463,Z3550⟩,⟨⟨Z459,(R (R Z5512 u32 32) u96 96),Z459,Z459⟩,(R Z1499 u125 125),(R Z2740 u54 54),Z3803⟩,⟨⟨Z758,(R (R Z5642 u32 32) u96 96),Z758,Z758⟩,(R u100 Z1846 100),(R u57 Z2940 57),(R (R Z4458 u32 32) u96 96)⟩,⟨⟨Z1049,(R Z5843 u112 112),Z1049,Z1049⟩,Z2138,Z3257,Z5207⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5406,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1291 28),Z7460,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u121 Z2547 121),Z3613⟩,⟨⟨Z531,(R Z5550 u106 106),Z531,Z531⟩,Z1591,Z2832,Z3837⟩,⟨⟨(R u65 Z854 65),(R Z5738 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u109 Z1914 109),(R u62 (R u57 Z2966 57) 62),(R Z4934 u78 78)⟩,⟨⟨Z1082,Z5870,Z1082,Z1082⟩,Z2220,Z3355,(R (R Z5244 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5264 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1101 u54 54),(R Z6095 u116 116),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2228,Z3384⟩,⟨⟨(R u71 Z321 71),Z5415,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1305,Z7598,Z1305,Z1305⟩,Z2560,Z3647⟩,⟨⟨(R u76 Z579 76),Z5575,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1598,Z2848,Z3859⟩,⟨⟨Z884,(R Z5746 u102 102),Z884,Z884⟩,Z1937,(R u57 Z3019 57),(R Z4946 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5309,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R Z6868 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2254,Z3449⟩,⟨⟨(R u7 Z341 7),(R Z5462 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1381,Z2619,Z3707⟩,⟨⟨Z663,(R (R (R Z5606 u32 32) u96 96) u102 102),Z663,Z663⟩,(R u65 Z1700 65),Z2865,Z3882⟩,⟨⟨Z910,(R Z5779 u106 106),Z910,Z910⟩,(R u71 Z2007 71),(R u121 Z3057 121),(R (R (R (R Z4984 u32 32) u78 78) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5343 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1205 u20 20),Z6900,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2426,Z3517⟩,⟨⟨(R u65 Z421 65),Z5494,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1461,(R Z2664 u116 116),Z3775⟩,⟨⟨(R u71 Z733 71),(R (R Z5624 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1790 u36 36),(R (R Z2902 u54 54) u64 64),(R (R (R Z4431 u32 32) u96 96) u106 106)⟩,⟨⟨(R u84 Z997 84),Z5803,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u100 Z2062 100),(R u62 (R u57 Z3131 57) 62),(R Z5052 u78 78)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R Z5379 u106 106),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u121 Z1265 121),Z7224,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2507,Z3570⟩,⟨⟨(R Z514 u12 12),(R (R Z5518 u32 32) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u62 Z1519 62),Z2761,Z3821⟩,⟨⟨Z811,(R (R Z5647 u32 32) u96 96),Z811,Z811⟩,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R u57 Z2945 57),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨Z1064,(R Z5852 u112 112),Z1064,Z1064⟩,(R Z2162 u46 46),(R Z3263 u125 125),(R (R Z5222 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5272 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z6595 u116 116),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2234,Z3390⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7604,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R Z2582 u54 54),Z3663⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z5582,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,(R Z1603 u96 96),Z2852,Z3863⟩,⟨⟨(R u84 Z892 84),(R Z5752 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z1950 u46 46) u54 54),(R u57 Z3029 57),(R (R Z4956 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5316 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1158 71),Z6887,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u110 (R u109 Z2323 109) 110),Z3458⟩,⟨⟨(R u71 Z362 71),(R Z5467 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1387,Z2635,Z3713⟩,⟨⟨(R Z678 u46 46),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z678 u46 46),(R Z678 u46 46)⟩,Z1706,Z2873,(R (R (R Z4070 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z938 u20 20),(R Z5783 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u71 Z2016 71),Z3069,(R (R (R Z4988 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5348 u32 32) u96 96),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z1215 84),Z6955,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u109 Z2441 109),Z3524⟩,⟨⟨(R u65 Z428 65),Z5499,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1484,Z2677,Z3782⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z1794 100),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z5810,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,(R u57 Z2086 57),Z3231,Z5193⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5386,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1274 121),Z7262,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u57 Z2524 57),Z3591⟩,⟨⟨Z519,(R Z5540 u102 102),Z519,Z519⟩,Z1569,(R (R Z2769 u118 118) u125 125),Z3825⟩,⟨⟨(R u65 Z840 65),(R (R Z5651 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1877,(R u121 Z2955 121),(R Z4666 u112 112)⟩,⟨⟨(R Z1074 u69 69),Z5860,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2200,Z3325,(R (R (R Z5236 u32 32) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5283,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z6755 u68 68),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2238,Z3427⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5438 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1341,Z7704,Z1341,Z1341⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3671⟩,⟨⟨(R Z625 u45 45),Z5586,(R Z625 u45 45),(R Z625 u45 45)⟩,(R u1 Z1663 1),Z2856,Z3874⟩,⟨⟨(R u84 Z901 84),(R Z5759 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u7 Z1986 7),(R u57 Z3033 57),(R Z4962 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5326,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),Z6892,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u109 Z2334 109),Z3489⟩,⟨⟨(R u71 Z369 71),(R Z5474 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1391 u92 92),Z2656,Z3722⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1732,Z2877,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z943,(R Z5787 u106 106),Z943,Z943⟩,(R u71 Z2022 71),(R Z3092 u64 64),(R (R Z5010 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5363 u102 102) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1227 84),Z7008,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2452 u112 112),Z3545⟩,⟨⟨Z440,Z5508,Z440,Z440⟩,(R (R Z1496 u94 94) u125 125),Z2719,Z3794⟩,⟨⟨(R u71 Z749 71),(R (R Z5639 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1805,(R u57 Z2933 57),(R (R Z4451 u32 32) u96 96)⟩,⟨⟨Z1032,Z5815,Z1032,Z1032⟩,(R u121 Z2125 121),Z3254,Z5204⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5402 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1280 121),Z7298,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2541 121),Z3609⟩,⟨⟨(R u76 Z525 76),(R Z5547 u106 106),(R u76 Z525 76),(R u76 Z525 76)⟩,(R Z1578 u32 32),Z2827,Z3830⟩,⟨⟨(R u65 Z849 65),(R (R Z5716 u102 102) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u109 Z1908 109),(R u121 Z2962 121),(R (R (R Z4924 u32 32) u78 78) u96 96)⟩,⟨⟨Z1078,Z5867,Z1078,Z1078⟩,Z2212,Z3351,(R (R Z5241 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5301,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1137 7),(R Z6817 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2242,Z3443⟩,⟨⟨(R u7 Z337 7),(R (R Z5442 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1349 28),Z7834,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3677⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R (R (R Z5602 u32 32) u96 96) u102 102),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,(R u65 Z1692 65),Z2860,Z3878⟩,⟨⟨(R u84 Z905 84),(R (R Z5772 u106 106) u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u7 Z1993 7),(R u121 Z3047 121),(R Z4978 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5338,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),Z6896,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2407,Z3501⟩,⟨⟨(R u1 Z389 1),Z5479,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R Z2660 u116 116),Z3759⟩,⟨⟨(R u7 Z720 7),(R (R Z5620 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1765,Z2888,(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u84 Z950 84),(R Z5798 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2032,(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z5026 u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z5375 u106 106) u112 112),Z247,Z247⟩,⟨(R u57 Z1242 57),Z7191,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2472,Z3551⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u76 Z469 76),(R u76 Z469 76)⟩,(R u62 Z1507 62),(R Z2741 u54 54),Z3805⟩,⟨⟨Z773,(R (R Z5643 u32 32) u96 96),Z773,Z773⟩,(R u100 Z1849 100),(R u57 Z2941 57),(R (R Z4461 u32 32) u96 96)⟩,⟨⟨Z1051,(R Z5845 u112 112),Z1051,Z1051⟩,Z2145,(R (R Z3258 u125 125) u128 128),(R (R Z5209 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5408,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1293,Z7508,Z1293,Z1293⟩,(R u121 Z2548 121),Z3620⟩,⟨⟨Z535,Z5553,Z535,Z535⟩,Z1592,Z2833,Z3839⟩,⟨⟨(R u65 Z856 65),(R Z5739 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1920 u69 69) u102 102),(R u62 (R u57 Z2970 57) 62),(R Z4937 u78 78)⟩,⟨⟨Z1087,Z5871,Z1087,Z1087⟩,Z2222,Z3357,(R (R Z5245 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25826 ok25826)
