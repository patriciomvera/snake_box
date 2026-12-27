import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s19160 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043600165833586163756) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 1103489669972656136) (lf 11611185285) (lf 11611185285)) (lf 14698569875) (lf 3195179)) (node (node (lf 95118293082253) (lf 9371900851529957670964) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 134701180649508) (lf 16040452267) (lf 16040452267)) (lf 9224362949183415074970) (lf 3449251)) (node (node (lf 117108257235091) (lf 1144014369366868022) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126004372998078618) (lf 1130534363252768862) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 925741) (lf 963882479503720524)) (node (node (lf 102265051635858) (lf 117655798071382) (lf 102265051635858) (lf 102265051635858)) (lf 972891882010476680) (lf 2056413) (lf 954846691403137048))) (node (node (node (lf 1597575) (lf 7896161321232462676012) (lf 1597575) (lf 1597575)) (node (lf 1368229) (lf 1130493675819008012) (lf 1368229) (lf 1368229)) (lf 1761367) (lf 3440955)) (node (node (lf 253963) (lf 9371954894725486215220) (lf 253963) (lf 253963)) (node (lf 3959873587) (lf 1130517866820010022) (lf 3959873587) (lf 3959873587)) (lf 69825364451415) (lf 963853892201398296)) (node (node (lf 7822230220957885309074) (lf 963882477154910284) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2097342) (lf 8191246162823429537812) (lf 2097342) (lf 2097342)) (lf 16040935598) (lf 123154362826848)) (node (node (lf 990879889489084556) (lf 9371999951612480929882) (lf 990879889489084556) (lf 990879889489084556)) (lf 1679437) (lf 17249067233) (lf 83569729634328))) (node (node (node (lf 11074117765) (lf 1008900881242652716) (lf 11074117765) (lf 11074117765)) (node (lf 129205167055019) (lf 1130488178931875862) (lf 129205167055019) (lf 129205167055019)) (lf 9076798002144061472918) (lf 3391829)) (node (node (lf 5435957257) (lf 7896161326730020814902) (lf 5435957257) (lf 5435957257)) (node (lf 134152566751380) (lf 134703462531120) (lf 134152566751380) (lf 134152566751380)) (lf 123710025113761) (lf 1144000076319801372)) (node (node (lf 963870385950048390) (lf 963886875201421396) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953940561512599404548) (lf 972868784883105830) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 2023635) (lf 7822122132363240767512)) (node (node (lf 10625756950164884652048) (lf 139646433280100) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5436465223) (lf 3293449) (lf 774704904525938716))) (node (node (node (lf 9739988966106397196292) (lf 1144008871808794668) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611226276) (lf 1130496975293464602) (lf 11611226276) (lf 11611226276)) (lf 15101272279) (lf 3514795)) (node (node (lf 10403094675) (lf 981884782378696758) (lf 10403094675) (lf 10403094675)) (node (lf 8120623157) (lf 1103512763743715396) (lf 8120623157) (lf 8120623157)) (lf 61030076604459) (lf 837769595309211702)) (node (node (lf 119307817394325) (lf 116556286525524) (lf 119307817394325) (lf 119307817394325)) (lf 1630405) (lf 8523800679) (lf 6715425574329711493144)) (node (node (lf 12013838499) (lf 1103458883646619656) (lf 12013838499) (lf 12013838499)) (lf 15101206733) (lf 3277083) (lf 954848890963263516)))) (node (node (node (node (lf 286727) (lf 819749697698054188) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 1103496267042521096) (lf 1368103) (lf 1368103)) (lf 1531272257522516036) (lf 3260721)) (node (node (lf 112710479093893) (lf 963869283149594676) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071961176664260774) (lf 1130514568150859812) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 14832853149) (lf 3219847)) (node (node (lf 86321931657349) (lf 7896161328929044070458) (lf 86321931657349) (lf 86321931657349)) (node (lf 69823216705591) (lf 8191029983444245594120) (lf 69823216705591) (lf 69823216705591)) (lf 1957999) (lf 1008922873824018516)) (node (node (lf 1286173) (lf 1144031961552912470) (lf 1286173) (lf 1286173)) (lf 99739700883462732043010058) (lf 140754267570396) (lf 963853889852588056))) (node (node (node (lf 873787397950718084) (lf 954857687056285740) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1400875) (lf 134699570036748) (lf 1400875) (lf 1400875)) (lf 52232641372183) (lf 3195205)) (node (node (lf 81605370723245044590002182) (lf 98964100382772) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 1130534359494672422) (lf 12148170899) (lf 12148170899)) (lf 123160269373654) (lf 83571944325144)) (node (node (lf 1237015) (lf 1008918473428697164) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 8191102048734865047574) (lf 1597507) (lf 1597507)) (lf 7584210993) (lf 7517011975)) (node (node (lf 2214846487) (lf 123152148234336) (lf 2214846487) (lf 2214846487)) (lf 42336231399437) (lf 3195139) (lf 1143997876692353048))) (node (node (node (lf 13221798021) (lf 1053936877919043628) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981860438178) (lf 1130496975025029142) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 66526426882133) (lf 3359063)) (node (node (lf 9731940489) (lf 954863183406465078) (lf 9731940489) (lf 9731940489)) (node (lf 4228309015) (lf 134704133701680) (lf 4228309015) (lf 4228309015)) (lf 9445746396616225063072) (lf 94567060602924)) (node (node (lf 1677910037) (lf 1008922871475208276) (lf 1677910037) (lf 1677910037)) (node (lf 14295867589) (lf 7969930279830390702118) (lf 14295867589) (lf 14295867589)) (lf 2056371) (lf 702645112806801432)) (node (node (lf 15100813469) (lf 8053981284) (lf 15100813469) (lf 15100813469)) (lf 6375989323) (lf 3162383) (lf 810733701544968220))) (node (node (node (lf 1122437) (lf 819754095744565300) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 1130514567479771162) (lf 1433647) (lf 1433647)) (lf 15101272217) (lf 3424615)) (node (node (lf 12013723795) (lf 100062404050998) (lf 12013723795) (lf 12013723795)) (node (lf 171531867439156) (lf 1103500669249847366) (lf 171531867439156) (lf 171531867439156)) (lf 129207851638955) (lf 981884783385329718)) (node (node (lf 972865490711134356) (lf 981902374027870294) (lf 972865490711134356) (lf 972865490711134356)) (lf 1777863) (lf 7986798647) (lf 810731503327019032)) (node (node (lf 15235080355) (lf 1103466580228128776) (lf 15235080355) (lf 15235080355)) (lf 1728595) (lf 3490077) (lf 85768752889884)))) (node (node (node (node (lf 548899) (lf 837764095402262572) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 1130525561388253192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 121510599237781) (lf 3391797)) (node (node (lf 918820095555379332) (lf 981883681524891700) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1369155862660497452) (lf 1103512761596231716) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 14832804045) (lf 3408255)) (node (node (lf 117108257235077) (lf 1053944574500454458) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114325179) (lf 8781650052977196253192) (lf 17114325179) (lf 17114325179)) (lf 69826572574799) (lf 1008923973335646294)) (node (node (lf 1279039888305635348) (lf 1008926170815397978) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 120410282221763) (lf 1720444884563509310) (lf 8265123213309972791320))) (node (node (node (lf 4630585349) (lf 8634040091381441675308) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 1130517865075179532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 122610110881943) (lf 3342663)) (node (node (lf 11678122118) (lf 1053941276368257076) (lf 11678122118) (lf 11678122118)) (node (lf 12550824099) (lf 1130514568553513002) (lf 12550824099) (lf 12550824099)) (lf 139652943790294) (lf 774704900767711243)) (node (node (lf 100615582834835) (lf 112158239916108) (lf 100615582834835) (lf 100615582834835)) (node (lf 13356277955) (lf 8191327228716233981974) (lf 13356277955) (lf 13356277955)) (lf 1666396739890462770) (lf 8053882891)) (node (node (lf 4228112411) (lf 1144037459110953056) (lf 4228112411) (lf 4228112411)) (lf 112713566560397) (lf 3318163) (lf 1053925883742339096))) (node (node (node (lf 188423) (lf 1053936877919060012) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 1130514567211335702) (lf 1417261) (lf 1417261)) (lf 66526426882073) (lf 3391835)) (node (node (lf 14027071633) (lf 9371900852629469298742) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322647) (lf 134705073340464) (lf 135802505322647) (lf 135802505322647)) (lf 15772442787) (lf 954862086109429812)) (node (node (lf 5972893719) (lf 116555749556308) (lf 5972893719) (lf 5972893719)) (node (lf 1630279) (lf 972886377069330480) (lf 1630279) (lf 1630279)) (lf 9224480056518695862450) (lf 8043555118842196099096)) (node (node (lf 1008894837687255184) (lf 128650914381926) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 7449862223) (lf 3293455) (lf 7896026204447548293148))) (node (node (node (lf 106507) (lf 837768494254080052) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1130494776672829472) (lf 7449485359) (lf 7449485359)) (lf 1558297154224275530) (lf 3359091)) (node (node (lf 1220629) (lf 1144014369366769718) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629418) (lf 1130525565817438282) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1126029114627145898) (lf 1053942377423388726)) (node (node (lf 1269787) (lf 1008923972329013334) (lf 1269787) (lf 1269787)) (lf 14027366537) (lf 16577650871) (lf 8633895965198249279512)) (node (node (lf 1351717) (lf 1103472077786349576) (lf 1351717) (lf 1351717)) (lf 14430150867) (lf 3178789) (lf 85769423994908)))) (node (node (node (node (lf 1335429) (lf 918828888695078956) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 1130485979237498892) (lf 12282290339) (lf 12282290339)) (lf 9003002018649834406036) (lf 3227961)) (node (node (lf 139271) (lf 9371927873127721943092) (lf 139271) (lf 139271)) (node (lf 1369155862660481040) (lf 137999849750566) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 53332690034775) (lf 810731504870522904)) (node (node (lf 117110136348821) (lf 102262635364410) (lf 117110136348821) (lf 117110136348821)) (node (lf 140200551866551) (lf 8191264172823892541452) (lf 140200551866551) (lf 140200551866551)) (lf 110620845065368920025317422) (lf 1144031962157006934)) (node (node (lf 86322065875085) (lf 1144034160576069722) (lf 86322065875085) (lf 86322065875085)) (lf 119860459299010) (lf 9445881521099734106334) (lf 1008889886126374936))) (node (node (node (lf 9463472261) (lf 8634058105779951190060) (lf 9463472261) (lf 9463472261)) (node (lf 129204361732267) (lf 134700106907668) (lf 129204361732267) (lf 129204361732267)) (lf 9076798002144061571270) (lf 3178833)) (node (node (lf 3288473613) (lf 837769593765707830) (lf 3288473613) (lf 3288473613)) (node (lf 3557072917) (lf 1130534359763107882) (lf 3557072917) (lf 3557072917)) (lf 1585320401457315920) (lf 954848891969896476)) (node (node (lf 819738705199775878) (lf 1053954471044661324) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 15235375299) (lf 8781623044573571514400) (lf 15235375299) (lf 15235375299)) (lf 2007251) (lf 8053981195)) (node (node (lf 6375858207) (lf 1144037459111116896) (lf 6375858207) (lf 6375858207)) (lf 990906280989769868) (lf 3178761) (lf 6862963500321660567580))) (node (node (node (lf 1237127) (lf 1053936878858616876) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 1130534358420930582) (lf 24741897609229) (lf 24741897609229)) (lf 66526963769369) (lf 3375457)) (node (node (lf 1812111379) (lf 963870383869182006) (lf 1812111379) (lf 1812111379)) (node (lf 1107986125593821334) (lf 1103490773510832196) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1603336999258325028) (lf 98962757812235)) (node (node (lf 88520954929301) (lf 116555749572692) (lf 88520954929301) (lf 88520954929301)) (node (lf 12027736550504854511622) (lf 8191327255104513048646) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 8523817079) (lf 8633850929201975492632)) (node (node (lf 2886000675) (lf 128650914431082) (lf 2886000675) (lf 2886000675)) (lf 62128917192721) (lf 3227927) (lf 918820092602056732))) (node (node (node (lf 1155085) (lf 954862083760619572) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1130534359092019232) (lf 7449468967) (lf 7449468967)) (lf 122610245001371) (lf 3252619)) (node (node (lf 46732801155093) (lf 1144014369366786102) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 1130525566220091472) (lf 105015911276699) (lf 105015911276699)) (lf 876621) (lf 954865384644313146)) (node (node (lf 85231410240267290920763402) (lf 117655261184086) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1777873) (lf 2056427) (lf 918817894384107544)) (node (node (lf 11611185315) (lf 1130496974085505032) (lf 11611185315) (lf 11611185315)) (lf 14698602707) (lf 3260711) (lf 8633886968994110799916))))) (node (node (node (node (node (lf 155653) (lf 819749696892747820) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 1103490769484300296) (lf 12148056197) (lf 12148056197)) (lf 48933972369429) (lf 3178801)) (node (node (lf 112710479126669) (lf 8043744285419708792884) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 137999715532836) (lf 12819226791) (lf 12819226791)) (lf 9224371956382669815962) (lf 3473785)) (node (node (lf 99516339626131) (lf 1144014369366933558) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126004372998013082) (lf 5534689829625983565832) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 827469) (lf 112159246712908)) (node (node (lf 119857237680274) (lf 1144031961552830550) (lf 119857237680274) (lf 119857237680274)) (lf 1663051) (lf 2105589) (lf 954846691940007960))) (node (node (node (lf 1335443) (lf 8265096202707324796972) (lf 1335443) (lf 1335443)) (node (lf 1368201) (lf 1130494775330652172) (lf 1368201) (lf 1368201)) (lf 52232775721031) (lf 3506491)) (node (node (lf 253959) (lf 98962892423220) (lf 253959) (lf 253959)) (node (lf 12282405043) (lf 1103500667102363686) (lf 12282405043) (lf 12282405043)) (lf 69825364451359) (lf 981868290710913048)) (node (node (lf 7822230218758660702340) (lf 963882477960216652) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 17181425824) (lf 8191327227616722354196) (lf 17181425824) (lf 17181425824)) (lf 17047609518) (lf 123154362925152)) (node (node (lf 990878240020267148) (lf 119854821408858) (lf 990878240020267148) (lf 990878240020267148)) (lf 44535388921925) (lf 2105599) (lf 1053925882802765848))) (node (node (node (lf 13221601413) (lf 1008900882047959084) (lf 13221601413) (lf 13221601413)) (node (lf 129205167022243) (lf 1103472078725873686) (lf 129205167022243) (lf 129205167022243)) (lf 9076798001593970114710) (lf 3424597)) (node (node (lf 3288604689) (lf 8043735279319965663286) (lf 3288604689) (lf 3288604689)) (node (lf 134152566636692) (lf 138001997414448) (lf 134152566636692) (lf 134152566636692)) (lf 123709890896033) (lf 981879282806915079)) (node (node (lf 1253401) (lf 963886875335639124) (lf 1253401) (lf 1253401)) (node (lf 13758931139) (lf 7969849215037097885734) (lf 13758931139) (lf 13758931139)) (lf 2023603) (lf 702645111464624152)) (node (node (lf 10805813401) (lf 128650377511012) (lf 10805813401) (lf 10805813401)) (lf 6376005711) (lf 3178765) (lf 8633850931400998748188))) (node (node (node (lf 1188959098322862084) (lf 7822239241346715402292) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611226252) (lf 134700509560858) (lf 11611226252) (lf 11611226252)) (lf 14564384921) (lf 3375461)) (node (node (lf 12013707411) (lf 1008906378800791606) (lf 12013707411) (lf 12013707411)) (node (lf 8120623129) (lf 1130534361507938372) (lf 8120623129) (lf 8120623129)) (lf 58830516477995) (lf 918834388602028086)) (node (node (lf 119307817394313) (lf 1144030862041284692) (lf 119307817394313) (lf 119307817394313)) (lf 13356277897) (lf 8523800663) (lf 8264952076524132401176)) (node (node (lf 15235063971) (lf 1130480481410842632) (lf 15235063971) (lf 15235063971)) (lf 14027432081) (lf 3375389) (lf 963856089010061340)))) (node (node (node (node (lf 548871) (lf 819749698234925100) (lf 548871) (lf 548871)) (node (lf 56628540137507) (lf 1130517864806744072) (lf 56628540137507) (lf 56628540137507)) (lf 1531272257522515988) (lf 3309873)) (node (node (lf 112711552835717) (lf 963869283820683316) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695688749) (lf 1103496268921569316) (lf 62125695688749) (lf 62125695688749)) (lf 15101305045) (lf 3416479)) (node (node (lf 99516339658901) (lf 102262098395194) (lf 99516339658901) (lf 99516339658901)) (node (lf 69823216705583) (lf 999873890375565320) (lf 69823216705583) (lf 69823216705583)) (lf 62129856929895) (lf 116557293224020)) (node (node (lf 18143888236565) (lf 1144031961552978006) (lf 18143888236565) (lf 18143888236565)) (lf 99740291179273090748661770) (lf 2089087) (lf 963853890657894424))) (node (node (node (lf 1089541) (lf 8043744281021662281772) (lf 1089541) (lf 1089541)) (node (lf 32438613270563) (lf 137998104920076) (lf 32438613270563) (lf 32438613270563)) (lf 103367511432038939215151174) (lf 3162439)) (node (node (lf 1187975) (lf 1144013269855141940) (lf 1187975) (lf 1187975)) (node (lf 12550856883) (lf 134701583302698) (lf 12550856883) (lf 12550856883)) (lf 1144037465621479638) (lf 83571944390680)) (node (node (lf 47832447000599) (lf 1008918474234003532) (lf 47832447000599) (lf 47832447000599)) (node (lf 4765294659) (lf 7969849206241004863510) (lf 4765294659) (lf 4765294659)) (lf 62129856716849) (lf 9060614244)) (node (node (lf 4228128799) (lf 1053965465221365856) (lf 4228128799) (lf 4228128799)) (lf 5436448837) (lf 3219847) (lf 83570400739352))) (node (node (node (lf 7231862348606289805445) (lf 94565517000748) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053944579064430763) (lf 134700241125398) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 48934106603545) (lf 3424599)) (node (node (lf 10805715085) (lf 8634031089679745056822) (lf 10805715085) (lf 10805715085)) (node (lf 3691307031) (lf 138002668585008) (lf 3691307031) (lf 3691307031)) (lf 1859683) (lf 819754097288069172)) (node (node (lf 18143619768329) (lf 1008922872280514644) (lf 18143619768329) (lf 18143619768329)) (node (lf 14295801989) (lf 8191327237512327004198) (lf 14295801989) (lf 14295801989)) (lf 1859795) (lf 6715389545532692463640)) (node (node (lf 10805780625) (lf 139646433362020) (lf 10805780625) (lf 10805780625)) (lf 7449731147) (lf 3211535) (lf 810733702350274588))) (node (node (node (lf 10268844169) (lf 9371765743541136310324) (lf 10268844169) (lf 10268844169)) (node (lf 3288719403) (lf 1130517866014703642) (lf 3288719403) (lf 3288719403)) (lf 1008925627905638552) (lf 3244399)) (node (node (lf 12013756563) (lf 1053942375477182518) (lf 12013756563) (lf 12013756563)) (node (lf 171531867439128) (lf 1103512763877933126) (lf 171531867439128) (lf 171531867439128)) (lf 1126030764498763978) (lf 100064618643510)) (node (node (lf 972861642219094152) (lf 981902374564741206) (lf 972861642219094152) (lf 972861642219094152)) (lf 14564253833) (lf 7986667575) (lf 810731503863889944)) (node (node (lf 12013887651) (lf 1130488177992351752) (lf 12013887651) (lf 12013887651)) (lf 5839167571) (lf 3178785) (lf 85769423978524)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8633913990591875072044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 1103512759717183496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 119311307415701) (lf 3506485)) (node (node (lf 918828891648401540) (lf 8634058110177997701172) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11216124826914795126800) (lf 1130534359360454692) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14832803997) (lf 3441023)) (node (node (lf 117110136316053) (lf 102262098411578) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819292335) (lf 7969732107153134878732) (lf 12819292335) (lf 12819292335)) (lf 69826438324327) (lf 117656804704342)) (node (node (lf 1279039888305586188) (lf 1008926171352268890) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 129206375243971) (lf 141304358756543) (lf 981868288362102808))) (node (node (node (lf 2483134469) (lf 963864885774172204) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1130525561656688652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 119311441649815) (lf 3162443)) (node (node (lf 1187857) (lf 98964100481076) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1130517867088445482) (lf 12550824083) (lf 12550824083)) (lf 1843297) (lf 810733703893778460)) (node (node (lf 118207768879251) (lf 1144026463994675276) (lf 118207768879251) (lf 118207768879251)) (node (lf 13624713411) (lf 8781623039076013375510) (lf 13624713411) (lf 13624713411)) (lf 2023669) (lf 139647037456486)) (node (node (lf 6375596059) (lf 1053965465624068192) (lf 6375596059) (lf 6375596059)) (lf 114912724033677) (lf 3350935) (lf 9371999915328597213208))) (node (node (node (lf 319495) (lf 94565517017132) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 1130517865746268182) (lf 26941055131685) (lf 26941055131685)) (lf 66526963769429) (lf 3440987)) (node (node (lf 936836693155217544) (lf 963870382527004726) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 855784546461073558) (lf 138003608223792) (lf 855784546461073558) (lf 855784546461073558)) (lf 128658095751330) (lf 963869285364187188)) (node (node (lf 1677893641) (lf 116556286427220) (lf 1677893641) (lf 1677893641)) (node (lf 56630687883331) (lf 999917870841004080) (lf 56630687883331) (lf 56630687883331)) (lf 2007253) (lf 8264916047727113371672)) (node (node (lf 1335331) (lf 1144042956669141094) (lf 1335331) (lf 1335331)) (lf 1712209) (lf 3326223) (lf 819740900799725596))) (node (node (node (lf 221195) (lf 918833286741590068) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1130496975696117792) (lf 3154468903) (lf 3154468903)) (lf 1558297154224275482) (lf 3391859)) (node (node (lf 46731190509587) (lf 1053942375477198902) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414164371814629402) (lf 1130534361910591562) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 9224444022773874507946) (lf 100064618741814)) (node (node (lf 32437673631771) (lf 9371954913417183887446) (lf 32437673631771) (lf 32437673631771)) (lf 1777861) (lf 139654554370230) (lf 819738702581776408)) (node (node (lf 55528894275619) (lf 1103473177297993736) (lf 55528894275619) (lf 55528894275619)) (lf 14698586323) (lf 3162407) (lf 85769960947740)))) (node (node (node (node (lf 1597573) (lf 8633995055385167888428) (lf 1597573) (lf 1597573)) (node (lf 12282355879) (lf 1130488178260787212) (lf 12282355879) (lf 12282355879)) (lf 9002984002601856041108) (lf 3277113)) (node (node (lf 253969) (lf 1008905279289163828) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 1103489671985922086) (lf 1466419) (lf 1466419)) (lf 69825498701915) (lf 819738704125280280)) (node (node (lf 117110136283269) (lf 1144016568390123578) (lf 117110136283269) (lf 117110136283269)) (node (lf 1144019321196298414) (lf 8191327223218675843084) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 110621361574202983892762670) (lf 1053962166686400519)) (node (node (lf 88521223348365) (lf 1053962166686498906) (lf 88521223348365) (lf 88521223348365)) (lf 128656552321218) (lf 9445881521099734106302) (lf 1008889886931681304))) (node (node (node (lf 10000343173) (lf 981879284283686956) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 1130514567077117972) (lf 102815948431523) (lf 102815948431523)) (lf 8191327264458147414166) (lf 3244369)) (node (node (lf 5435957261) (lf 9371783759039157452854) (lf 5435957261) (lf 5435957261)) (node (lf 1387137825643986964) (lf 134702925594672) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1585320401457315872) (lf 963856091224653852)) (node (node (lf 963853893275631750) (lf 112158240014412) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8338874188302428700867) (lf 7969759141945038684196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2007219) (lf 139647037456504)) (node (node (lf 1318945) (lf 128649974825060) (lf 1318945) (lf 1318945)) (lf 990904631520952460) (lf 3211529) (lf 7895981168451274506268))) (node (node (node (lf 1368199) (lf 9371999926323713490988) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 1130491477735243802) (lf 26941055082509) (lf 26941055082509)) (lf 123709622509781) (lf 3408225)) (node (node (lf 1812127763) (lf 981884781036519478) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220062870) (lf 1130517868833275972) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 61029808136231) (lf 98965107114036)) (node (node (lf 88520954929289) (lf 1144030862041202772) (lf 88520954929289) (lf 88520954929289)) (node (lf 14430036163) (lf 8191327257303536304202) (lf 14430036163) (lf 14430036163)) (lf 8121147495) (lf 774702706307989528)) (node (node (lf 3422871587) (lf 1144042956669190250) (lf 3422871587) (lf 3422871587)) (lf 12396644407632502292496) (lf 3277079) (lf 918820093407363100))) (node (node (node (lf 42334217805837) (lf 8634031088580233429044) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 1130494776941264932) (lf 7449600047) (lf 7449600047)) (lf 9224371956933029675210) (lf 3375481)) (node (node (lf 46732801187861) (lf 1053942375879884854) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 1130534362313244752) (lf 105015911211163) (lf 105015911211163)) (lf 876589) (lf 963872583899070522)) (node (node (lf 85232590831888008332066826) (lf 117655798054998) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14564335753) (lf 2056411) (lf 7896161310237346398232)) (node (node (lf 12148056227) (lf 134699301601288) (lf 12148056227) (lf 12148056227)) (lf 14430134467) (lf 3309863) (lf 810742498443296812))))) (node (node (node (node (node (lf 286725) (lf 819749697026965548) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 1103492968507588616) (lf 99517413499013) (lf 99517413499013)) (lf 46734814781461) (lf 3211569)) (node (node (lf 112711552868493) (lf 8265105214304626065460) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 1103490771363348516) (lf 16040452263) (lf 16040452263)) (lf 14832853205) (lf 3506553)) (node (node (lf 117108525670547) (lf 918836585276473402) (lf 117108525670547) (lf 117108525670547)) (node (lf 1126002723126591642) (lf 7969660047360073564168) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 827437) (lf 963886877550231636)) (node (node (lf 119859250954395) (lf 1053959968065929302) (lf 119859250954395) (lf 119859250954395)) (lf 50032947060803) (lf 2105565) (lf 8043744270026546003992))) (node (node (node (lf 1597587) (lf 954857685714108460) (lf 1597587) (lf 1597587)) (node (lf 1351817) (lf 1103475376589717516) (lf 1351817) (lf 1351817)) (lf 48934106488855) (lf 3350935)) (node (node (lf 385055) (lf 1053941275965554740) (lf 385055) (lf 385055)) (node (lf 12550840499) (lf 1130525563401519142) (lf 12550840499) (lf 12550840499)) (lf 140202833862871) (lf 83571944226840)) (node (node (lf 7822230220957683957892) (lf 981896875664425036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 17181425824) (lf 8191048005539336503318) (lf 17181425824) (lf 17181425824)) (lf 139654017663150) (lf 123154362990688)) (node (node (lf 990879889489035404) (lf 1144034160576168026) (lf 990879889489035404) (lf 990879889489035404)) (lf 5436448843) (lf 2105569) (lf 83570400722968))) (node (node (node (lf 11074183301) (lf 1008900882584829996) (lf 11074183301) (lf 11074183301)) (node (lf 837765199746654370) (lf 1130493676490096662) (lf 837765199746654370) (lf 837765199746654370)) (lf 1777753) (lf 3490133)) (node (node (lf 5436088337) (lf 8265096208204882935862) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 134703730999344) (lf 1499191) (lf 1499191)) (lf 141302345375905) (lf 981879285827190828)) (node (node (lf 18143619768341) (lf 963886876006727764) (lf 18143619768341) (lf 18143619768341)) (node (lf 14295802051) (lf 8191210143922015158310) (lf 14295802051) (lf 14295802051)) (lf 2056419) (lf 702645111598841880)) (node (node (lf 123705863938201) (lf 128650914381924) (lf 123705863938201) (lf 123705863938201)) (lf 7449747535) (lf 3195149) (lf 774704905331245084))) (node (node (node (lf 1188963496369373188) (lf 7896026217641687826484) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 95119165653132) (lf 137999044444186) (lf 95119165653132) (lf 95119165653132)) (lf 15101272277) (lf 3391845)) (node (node (lf 14161191059) (lf 1008906379606097974) (lf 14161191059) (lf 14161191059)) (node (lf 8120606745) (lf 1130514570432561222) (lf 8120606745) (lf 8120606745)) (lf 131407411962027) (lf 954863185621057590)) (node (node (lf 720660063086346376) (lf 1144030862041350228) (lf 720660063086346376) (lf 720660063086346376)) (lf 1712327) (lf 8523800631) (lf 810731502521712664)) (node (node (lf 11476983971) (lf 1103463281693196296) (lf 11476983971) (lf 11476983971)) (lf 15101206673) (lf 3391773) (lf 1008892085149630492)))) (node (node (node (node (lf 548875) (lf 8043618180232095678508) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 1103500665089097736) (lf 56628540203047) (lf 56628540203047)) (lf 1531272257522401300) (lf 3326257)) (node (node (lf 112711552966797) (lf 9371909858729212428340) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672337) (lf 1130517866685792292) (lf 62125695672337) (lf 62125695672337)) (lf 15101305037) (lf 3359103)) (node (node (lf 117108525703317) (lf 102262635266106) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819325111) (lf 8191246156226359771144) (lf 12819325111) (lf 12819325111)) (lf 69826572574827) (lf 1144030862645379156)) (node (node (lf 18143888236557) (lf 1008926170010091610) (lf 18143888236557) (lf 18143888236557)) (lf 99740291233317385855918090) (lf 1720444884563640414) (lf 963853891194765336))) (node (node (node (lf 872488965) (lf 8265105209906579554348) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 1130512367516958732) (lf 58827831877675) (lf 58827831877675)) (lf 103367511432038939215151126) (lf 3227975)) (node (node (lf 1433745) (lf 98963563528244) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 138000118186026) (lf 12282388643) (lf 12282388643)) (lf 139653010940122) (lf 1143997877296545816)) (node (node (lf 84022336846697872777953286) (lf 1053954470105088076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033730115) (lf 8191210135125922136086) (lf 5033730115) (lf 5033730115)) (lf 811091) (lf 7517011979)) (node (node (lf 6375612447) (lf 123152819322976) (lf 6375612447) (lf 6375612447)) (lf 44535388872717) (lf 3252619) (lf 1143997876692369432))) (node (node (node (lf 1105927) (lf 94566053871660) (lf 1105927) (lf 1105927)) (node (lf 1053944578930204834) (lf 137998776008726) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 66526963769431) (lf 3490135)) (node (node (lf 14026940557) (lf 954863184077553718) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 134704670638128) (lf 105015642841239) (lf 105015642841239)) (lf 6913040483) (lf 837768495797583924)) (node (node (lf 2214797335) (lf 1008922872817385556) (lf 2214797335) (lf 2214797335)) (node (lf 117111747289221) (lf 972870983906361386) (lf 117111747289221) (lf 117111747289221)) (lf 1859763) (lf 6862963498122637312024)) (node (node (lf 15100813465) (lf 139646433427556) (lf 15100813465) (lf 15100813465)) (lf 6375989319) (lf 3244303) (lf 810733702887145500))) (node (node (node (lf 1187977) (lf 7896044232040197341236) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 1130525562596212762) (lf 3288719399) (lf 3288719399)) (lf 1794139) (lf 3285391)) (node (node (lf 14161240211) (lf 100063075139638) (lf 14161240211) (lf 14161240211)) (node (lf 171531867422744) (lf 1130534361642156102) (lf 171531867422744) (lf 171531867422744)) (lf 1126030764498763946) (lf 100062269456395)) (node (node (lf 972865490711134344) (lf 1008923970986836054) (lf 972865490711134344) (lf 972865490711134344)) (lf 1630345) (lf 17114783959) (lf 9371756720948718764056)) (node (node (lf 15235113123) (lf 1103469878763061256) (lf 15235113123) (lf 15235113123)) (lf 6107603027) (lf 3244321) (lf 85769960849436)))) (node (node (node (node (lf 1106053) (lf 837764096207568940) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 1130534357481406472) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 121510330671253) (lf 3522869)) (node (node (lf 918828892453732493) (lf 981883682330198068) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11216124826914795126800) (lf 1130496976098770982) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14832738461) (lf 3506559)) (node (node (lf 99516339626117) (lf 1144016568390041658) (lf 99516339626117) (lf 99516339626117)) (node (lf 17114325175) (lf 7969759128750899150860) (lf 17114325175) (lf 17114325175)) (lf 61030076833871) (lf 117656804786262)) (node (node (lf 88521223397525) (lf 119854284439642) (lf 88521223397525) (lf 88521223397525)) (lf 129207314784459) (lf 140204310388927) (lf 8634058094784834912280))) (node (node (node (lf 2483200005) (lf 8265123224305089069100) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 1130534357749841932) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 122609976631495) (lf 3195211)) (node (node (lf 1140957193) (lf 1144013269855240244) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 1130525563669954602) (lf 1482805) (lf 1482805)) (lf 53332690018337) (lf 819740903148535836)) (node (node (lf 118209782161559) (lf 112157703061580) (lf 118209782161559) (lf 118209782161559)) (node (lf 13624729795) (lf 8191327230915257237530) (lf 13624729795) (lf 13624729795)) (lf 2056437) (lf 128650377510919)) (node (node (lf 4228112407) (lf 123153356292192) (lf 4228112407) (lf 4228112407)) (lf 990906280989769924) (lf 3449251) (lf 83570937692184))) (node (node (node (lf 581639) (lf 1144008871808647212) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 1103500666028621846) (lf 26941055131661) (lf 26941055131661)) (lf 53332287332377) (lf 3490139)) (node (node (lf 1204243) (lf 963870382661222454) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161190) (lf 134706147213360) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6778806341) (lf 981883683873701940)) (node (node (lf 5972893717) (lf 1144030862041186388) (lf 5972893717) (lf 5972893717)) (node (lf 12027664488512300269574) (lf 1071978764487606320) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2007221) (lf 774702705502683160)) (node (node (lf 2617548835) (lf 8053981286) (lf 2617548835) (lf 2617548835)) (lf 62128917192781) (lf 3162391) (lf 819740901605031964))) (node (node (node (lf 352267) (lf 918833287546896436) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 137999447097376) (lf 7449468971) (lf 7449468971)) (lf 121510733373595) (lf 3424627)) (node (node (lf 29139004497941) (lf 100063075156022) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414162721943142426) (lf 1103500669920936016) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 925803) (lf 100064618807350)) (node (node (lf 50031738724379) (lf 117654590095446) (lf 50031738724379) (lf 50031738724379)) (lf 14564237449) (lf 206716307161176) (lf 8043618169236979400728)) (node (node (lf 55528894275589) (lf 1130494775062216712) (lf 55528894275589) (lf 55528894275589)) (lf 14295916739) (lf 3211559) (lf 810742497637990444)))) (node (node (node (node (lf 1204359) (lf 918828889500385324) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 1130491476795719692) (lf 819750800901554310) (lf 819750800901554310)) (lf 9003002017000365523092) (lf 3359035)) (node (node (lf 385041) (lf 1008905280094470196) (lf 385041) (lf 385041)) (node (lf 3691421747) (lf 1130512369261789222) (lf 3691421747) (lf 3691421747)) (lf 69825498701911) (lf 837753102634795032)) (node (node (lf 6641530511650192507012) (lf 954875277900152908) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 17248542881) (lf 7969669061156398088212) (lf 17248542881) (lf 17248542881)) (lf 140203773485231) (lf 119855828107354)) (node (node (lf 121506572181645) (lf 119854284456026) (lf 121506572181645) (lf 121506572181645)) (lf 128657491853515) (lf 9445881521099733975230) (lf 1008889887468552216))) (node (node (node (lf 11074084997) (lf 981879284820557868) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 1130525562193559572) (lf 129204227498147) (lf 129204227498147)) (lf 9076798002144061571222) (lf 3342673)) (node (node (lf 2214731785) (lf 918834386253217846) (lf 2214731785) (lf 2214731785)) (node (lf 99517816152213) (lf 134703328297008) (lf 99517816152213) (lf 99517816152213)) (lf 1585320401054597152) (lf 85770967498780)) (node (node (lf 7896026202252887867526) (lf 1144026463994773580) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1613893) (lf 972867685371478052) (lf 1613893) (lf 1613893)) (lf 2056439) (lf 6346382606463792283672)) (node (node (lf 53328528777241) (lf 7517028452) (lf 53328528777241) (lf 53328528777241)) (lf 990906280989720716) (lf 3227913) (lf 8043555121041219354652))) (node (node (node (lf 1630343) (lf 94566053969964) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 1130493676758532122) (lf 95119232770189) (lf 95119232770189)) (lf 14564384981) (lf 3440993)) (node (node (lf 5570224147) (lf 8634058111277509328950) (lf 5570224147) (lf 5570224147)) (node (lf 9076653868811560468630) (lf 1130522266879852612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13208400242012120989734) (lf 98965107179572)) (node (node (lf 119307817394327) (lf 1053958868554301524) (lf 119307817394327) (lf 119307817394327)) (node (lf 117661100425350) (lf 8781623070961850581072) (lf 117661100425350) (lf 117661100425350)) (lf 8121147479) (lf 774702706844860440)) (node (node (lf 6644097059) (lf 1144042956669255786) (lf 6644097059) (lf 6644097059)) (lf 12396716465226540220432) (lf 3293463) (lf 954848889621086236))) (node (node (node (lf 80999653353768227677749252) (lf 954862084565925940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 1103475378200330276) (lf 11745452199) (lf 11745452199)) (lf 9224371956933029675162) (lf 3408249)) (node (node (lf 86321931657363) (lf 9371999931821271629878) (lf 86321931657363) (lf 86321931657363)) (node (lf 102816351084699) (lf 1103512765085892696) (lf 102816351084699) (lf 102816351084699)) (lf 925797) (lf 102263642062906)) (node (node (lf 85232590957988797898440714) (lf 1144031961552814166) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1712265) (lf 2056379) (lf 8265096191712208519192)) (node (node (lf 99517413499043) (lf 137997836484616) (lf 99517413499043) (lf 99517413499043)) (lf 14430134419) (lf 3326247) (lf 810742498980167724))))) (node (node (node (node (node (lf 548869) (lf 8633895976193365557292) (lf 548869) (lf 548869)) (node (lf 810742502000967812) (lf 1130514566271811592) (lf 810742502000967812) (lf 810742502000967812)) (lf 48933972254741) (lf 3244337)) (node (node (lf 95118293049477) (lf 963869283015376948) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 1130512369127571492) (lf 16040583343) (lf 16040583343)) (lf 14832853197) (lf 3187075)) (node (node (lf 117110136283283) (lf 918836586081779770) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 7969669054559328321544) (lf 1564735) (lf 1564735)) (lf 630829) (lf 981901276059746388)) (node (node (lf 119859250946194) (lf 117655798153302) (lf 119859250946194) (lf 119859250946194)) (lf 58829979607107) (lf 2007261) (lf 8265105198911463276568))) (node (node (node (lf 1597603) (lf 954857686519414828) (lf 1597603) (lf 1597603)) (node (lf 11141415048) (lf 1130496974353940492) (lf 11141415048) (lf 11141415048)) (lf 47834326425623) (lf 3547567)) (node (node (lf 647199) (lf 98963563511860) (lf 647199) (lf 647199)) (node (lf 12148170915) (lf 1103512761730449446) (lf 12148170915) (lf 12148170915)) (lf 140202699612375) (lf 83571944243224)) (node (node (lf 7822230220957885309060) (lf 981896876469731404) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2097312) (lf 7969741119849947774998) (lf 2097312) (lf 2097312)) (lf 7584211025) (lf 1144037459715145824)) (node (node (lf 2214846491) (lf 1144034160576233562) (lf 2214846491) (lf 2214846491)) (lf 44535388921869) (lf 3187075) (lf 83570937593880))) (node (node (node (lf 13221666949) (lf 94564845912108) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695816810658) (lf 1130494776001740822) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 53332287348821) (lf 3539285)) (node (node (lf 5436219409) (lf 954863183272247350) (lf 5436219409) (lf 5436219409)) (node (lf 4228309031) (lf 138002265882672) (lf 4228309031) (lf 4228309031)) (lf 9445746397716005191888) (lf 94567060504620)) (node (node (lf 13745439023113) (lf 963886876543598676) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111747289283) (lf 8191246172719034187814) (lf 117111747289283) (lf 117111747289283)) (lf 2056403) (lf 702645112269930520)) (node (node (lf 10805813393) (lf 1144042956669141092) (lf 10805813393) (lf 10805813393)) (lf 5302214727) (lf 3244301) (lf 6715425576528734748700))) (node (node (node (lf 1188963496839159814) (lf 819754094939258932) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11611177100) (lf 1130512368456482842) (lf 11611177100) (lf 11611177100)) (lf 14564368537) (lf 3457381)) (node (node (lf 10403111059) (lf 1008906380142968886) (lf 10403111059) (lf 10403111059)) (node (lf 171527438237720) (lf 1130517868967493702) (lf 171527438237720) (lf 171527438237720)) (lf 131407411765419) (lf 963870384875814966)) (node (node (lf 7969714099905612644488) (lf 981902373222563926) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 14027382921) (lf 7986798679) (lf 810731502655930392)) (node (node (lf 12013854883) (lf 1103464381204840456) (lf 12013854883) (lf 12013854883)) (lf 123159329734800) (lf 3440925) (lf 1008892085954936860)))) (node (node (node (node (lf 286739) (lf 8264979109117012951084) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 1103503963624030216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 121510330785989) (lf 3375413)) (node (node (lf 774704907479523460) (lf 8265123228703135580212) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1369121227842879504) (lf 1130525563267301412) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 15101304989) (lf 3383707)) (node (node (lf 99516071190661) (lf 1144016568390025274) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819325103) (lf 8191327221019652587528) (lf 12819325103) (lf 12819325103)) (lf 69826572574823) (lf 981902375571374166)) (node (node (lf 15944730714125) (lf 8634085152666482901082) (lf 15944730714125) (lf 15944730714125)) (lf 99740291233317385788735498) (lf 1720444884563640382) (lf 9371909843336049639448))) (node (node (node (lf 1409359877) (lf 963864884968865836) (lf 1409359877) (lf 1409359877)) (node (lf 58827831894059) (lf 1130514566540247052) (lf 58827831894059) (lf 58827831894059)) (lf 135804653084887) (lf 3293511)) (node (node (lf 1433735) (lf 1144013269855158324) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 1130512369530224682) (lf 12282388627) (lf 12282388627)) (lf 139653010940118) (lf 774704900767711239)) (node (node (lf 84023517546408279781031942) (lf 112157703045196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 8191246163922941165590) (lf 5033746499) (lf 5033746499)) (lf 679987) (lf 9060679780)) (node (node (lf 2080595991) (lf 123153356193888) (lf 2080595991) (lf 2080595991)) (lf 114912724082829) (lf 3285391) (lf 1053925883205468184))) (node (node (node (lf 73735) (lf 1144008871808630828) (lf 73735) (lf 73735)) (node (lf 1053944579064422562) (lf 1130512368188047382) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 53332287348761) (lf 3359067)) (node (node (lf 10805715081) (lf 954863184614424630) (lf 10805715081) (lf 10805715081)) (node (lf 105015642742935) (lf 138003205521456) (lf 105015642742935) (lf 105015642742935)) (lf 15772442819) (lf 918833289090400308)) (node (node (lf 1677910025) (lf 116555078467668) (lf 1677910025) (lf 1677910025)) (node (lf 954875284410613892) (lf 8191327239711350259754) (lf 954875284410613892) (lf 954875284410613892)) (lf 1728691) (lf 7822194189957278826520)) (node (node (lf 15100813457) (lf 128650377511014) (lf 15100813457) (lf 15100813457)) (lf 7449731143) (lf 3260687) (lf 9371756723147742019612))) (node (node (node (lf 1253513) (lf 837768493448773684) (lf 1253513) (lf 1253513)) (node (lf 4228259887) (lf 1130534358689366042) (lf 4228259887) (lf 4228259887)) (lf 52232909840411) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 100063612010550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1130517869235929162) (lf 1531963) (lf 1531963)) (lf 1126030764498567338) (lf 100064618659894)) (node (node (lf 972865490711117960) (lf 1008923971792142422) (lf 972865490711117960) (lf 972865490711117960)) (lf 1712325) (lf 17114783927) (lf 819738701776470040)) (node (node (lf 8338730055520019054755) (lf 1130491476527284232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6107619411) (lf 3277089) (lf 1144000075715608604)))) (node (node (node (node (lf 1204357) (lf 9371783753541599313964) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 1130484879725854732) (lf 11745419427) (lf 11745419427)) (lf 9003002018649834406084) (lf 3178809)) (node (node (lf 139275) (lf 981883682867068980) (lf 139275) (lf 139275)) (node (lf 1369155862660497424) (lf 134701314867238) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 1826911) (lf 702645113813434392)) (node (node (lf 117108525670533) (lf 1053944574903140410) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114325167) (lf 972854491231944716) (lf 17114325167) (lf 17114325167)) (lf 69826438291535) (lf 117656804851798)) (node (node (lf 88521223397517) (lf 119854821310554) (lf 88521223397517) (lf 88521223397517)) (lf 129207314768067) (lf 140203773386943) (lf 9371927857734559154200))) (node (node (node (lf 4630683653) (lf 981879283478380588) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 1130494775867523092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 122609976533143) (lf 3260747)) (node (node (lf 2214731789) (lf 837769593094619190) (lf 2214731789) (lf 2214731789)) (node (lf 3557187605) (lf 1103512761998884906) (lf 3557187605) (lf 3557187605)) (lf 53332689952801) (lf 918820094950866972)) (node (node (lf 118209782145171) (lf 1053954470507790412) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161633475) (lf 8191327234213792120864) (lf 14161633475) (lf 14161633475)) (lf 2007267) (lf 9060679792)) (node (node (lf 6375596055) (lf 1144037459111051360) (lf 6375596055) (lf 6375596055)) (lf 936861435992506508) (lf 3383707) (lf 1143997876692451352))) (node (node (node (lf 1122439) (lf 1053936878321745964) (lf 1122439) (lf 1122439)) (node (lf 3288703019) (lf 1130525562327777302) (lf 3288703019) (lf 3288703019)) (lf 66526426865689) (lf 3318163)) (node (node (lf 1543675923) (lf 963870383332311094) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161174) (lf 138004682096688) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 6778560549) (lf 98965107015732)) (node (node (lf 5972893705) (lf 1053958868151615572) (lf 5972893705) (lf 5972893705)) (node (lf 12027736546106338197510) (lf 7969930297422576746566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023543) (lf 774702705636900888)) (node (node (lf 2885984291) (lf 139646433427558) (lf 2885984291) (lf 2885984291)) (lf 53331750395921) (lf 3211543) (lf 7896044218846057807900))) (node (node (node (lf 614411) (lf 918833288083767348) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 1130514567882424352) (lf 4228243495) (lf 4228243495)) (lf 122610245066907) (lf 3506547)) (node (node (lf 46731190542357) (lf 100063612026934) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 1130522267685158992) (lf 105015911276715) (lf 105015911276715)) (lf 876645) (lf 1144014369970962486)) (node (node (lf 50031738740763) (lf 1053959967663226966) (lf 50031738740763) (lf 50031738740763)) (lf 1613961) (lf 2089211) (lf 918817893578801176)) (node (node (lf 10773132750418740527108) (lf 1103475376321282056) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 14295916691) (lf 3227943) (lf 810742497772208172)))) (node (node (node (node (lf 1335431) (lf 918828890037256236) (lf 1335431) (lf 1335431)) (node (lf 11208532105) (lf 1103472078054785036) (lf 11208532105) (lf 11208532105)) (lf 9003002018649834291348) (lf 3391803)) (node (node (lf 647185) (lf 1008905280631341108) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 1130514568285077542) (lf 3959857203) (lf 3959857203)) (lf 69825498701855) (lf 954846692946640920)) (node (node (lf 7822122132367603810436) (lf 954875278705459276) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1556640) (lf 8191029990041315360788) (lf 1556640) (lf 1556640)) (lf 17047609578) (lf 1144034161180262490)) (node (node (lf 990879889489084564) (lf 1053962167089184858) (lf 990879889489084564) (lf 990879889489084564)) (lf 128657491845314) (lf 9445881521099197104318) (lf 9371954879332323426328))) (node (node (node (lf 10000375941) (lf 9371927868729675431980) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 1130534358286712852) (lf 129205167038635) (lf 129205167038635)) (lf 9076770979996205891734) (lf 3375445)) (node (node (lf 3288473609) (lf 918834387058524214) (lf 3288473609) (lf 3288473609)) (node (lf 134152566751396) (lf 138001863180336) (lf 134152566751396) (lf 134152566751396)) (lf 123710025179297) (lf 85770967646236)) (node (node (lf 963870386017198214) (lf 8265105231896812109908) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 55531042021381) (lf 8191327236412815376420) (lf 55531042021381) (lf 55531042021381)) (lf 2023651) (lf 6641530511643681980440)) (node (node (lf 10625473221738958618640) (lf 8053899364) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 5436465227) (lf 3260681) (lf 8264916049926136627228))) (node (node (node (lf 9739988966106397196292) (lf 1144008871808729132) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119165653132) (lf 1130494776270176282) (lf 95119165653132) (lf 95119165653132)) (lf 119311441764505) (lf 3490145)) (node (node (lf 10134659219) (lf 981884781841825846) (lf 10134659219) (lf 10134659219)) (node (lf 3691421721) (lf 1130525565414785092) (lf 3691421721) (lf 3691421721)) (lf 7181459499) (lf 1144013270459334708)) (node (node (lf 88520954912905) (lf 9371999948313946046548) (lf 88520954912905) (lf 88520954912905)) (node (lf 14027382981) (lf 8781650096957661364312) (lf 14027382981) (lf 14027382981)) (lf 8121147447) (lf 9371720692151699734552)) (node (node (lf 11476967587) (lf 139646433427568) (lf 11476967587) (lf 11476967587)) (lf 12396716473473078771728) (lf 3195163) (lf 954848890426392604))) (node (node (node (lf 81000833945388945089052676) (lf 954862085102796852) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 1130496975964553252) (lf 12819226795) (lf 12819226795)) (lf 9224371956933029609626) (lf 3424633)) (node (node (lf 99516071190675) (lf 100063612108854) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004372998078634) (lf 1130534362850115672) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 925773) (lf 1144016568994218042)) (node (node (lf 120409073885339) (lf 117655261200470) (lf 120409073885339) (lf 120409073885339)) (lf 1777801) (lf 2105595) (lf 954846690597830680)) (node (node (lf 12148121765) (lf 1103486371437723656) (lf 12148121765) (lf 12148121765)) (lf 14698569923) (lf 3162411) (lf 7822239236948668891180))))))
set_option maxRecDepth 524288 in
private def p19160 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6cc1c245f195ae031c05f8afb06fa28522f5c2090b870c4c05843878afa15dc16282cb06360a0c5544385865a05ec1c485e10cda18da174c0a9176e1742134c1bf015217bc2f542478afa15ec0c2422f8afe0c9a104c5490a7a016402d82d9177107d606f81388383176c33685f8831f04b402f818d8baa028634385b88057028c55c857b0afa00ac4068579107208bc36286c3014201d42bb85470a7a063c0fa80ad06262b5c0e0818d15f629e42608b010792182405f8a1502b60dec09f8367087107d60c780a303ea2ae20c7c57f064e29640c780a3157215ec2be802b101a15e441c822f0d8a1b0c050807515ae070457d81f781a202c20c7c57b00560a0c1898aa90596200201ac68f0ce100ae0518ab9005608242bb857909ee216a015c02b014215ec2bb8075006a2c040fa80ad04d20a0c5548ad700a6063a0fac57d0aee0c6c16282cf1552014c0ec8273041e17cc2d3860315ae07d4147403580ea00ac050857d0aee0f2401a831b058a0b3c554805303b209cc10785f70b5a173405481f5816601640584035879215ec2bc8269050608c45548ad714de014c304846f038202e401a8af283e70ebc1ce4035873a2bec1d78a34805700d45808a5900a202842bd8577005602b4134827f15ae2ae403a818f831a070453c817389822bea015c0351602296405082090afa15ec2bc85770a9214f4183831b058a0b6402d8219048e2ae40fb8a6f01b605cc0158329070a0e7c579402b8bae16ac2d485d50b4e170c06d807500a207cc015801303ae2a4c0228041043e28fc51a8a15016a063c03e417380a215ec2bb812f025a10840a68151095605cc53c41f380a217542eb85a70b56185c2d48387040e0ba40fa8a9303e6004a1c3c549056a2e0c173821f029e28520fac20705d207d4549438594de15f42bc8387070a204c40d81750f862e4c05842e985ce0ba40a8866883ef01442be857b0a9214d40c3801701aa038451f82c10292081c0968a930baa0ae42d3861705cd00d652c8051014215f42bd85770a9214d41e484a10f7a01dc2378a6f030e028c00b802301aa038455c8a3f17760c6c162812f0582175410385a7152617c40eb82b9006a07da5ddc57b0afa061405080ad04d22b5c0c6860914f202e40cb8a34976f083c418c5b10bf51ef62508497041215ec2bc85470a7a2bcc5c2844309ee20c225fc5fb015216c42e842318afa15ec5dd40a38afa15e413f824a81432b5c2be857701420c6c052809b051e180c2d385f30c56028a053c1d9041d028e16280a7014a028c2bd8577046229bc0d781b314b22c0416784b11552108421b820f15da00441aa42318af615dc5df8bbd176d02862bd8577050609fc5de8aa915ae2ae458081d9014212b20b9c4bf15fd028605280a1013615ec5df828f14de180c0d385a714f217fc0e4823102ee05cc3de4bbf8afa15ec0c281870392039c53c81a914b12ef62be857b036e06cc52c8a6f1777039c0c34609851e02a430185ef8d0e17220e0c57b0af2031c14786030b4e172405483bf07822eea0c6c57d0af615dc061828f0c0618242d385af0b9217bc05483c9160212b425981c1031206340c28a6e831b06240c5818d147e28d41e6c03f011d0f262bd8579079a0f245ddcaed170a2bca5dcc57d0aee02bc18d4bb38afa15dc5b6c0ad063519a62ac858f0b6f2db42ba45b589ea21721a8c57d0af6061a104cbb306a2082426e4351909a15dc42783070ab2163c34685b70cf62ee457f85810a8e14d41a8875508ae055c4128a1506ee105a26ec5490a7a0b621a8cbb3109a15dc42783070ab2163c34685b70cf62ee457f857d102215ec41b85810a8e14d409a8131105e061c2248a6f104a05d420c810d0f8108265d9884d0aee213c18385590b1e1a342db867b17721a4c2da866904120b3c5dd835109ba211a5ddca5915fe151c29e843f15da10944174bb98aee213c2ac84450ae92ece5dc8bb310992ee62bd88370aee213c420849b176f12b45804bb39766200a5dac57d0aee0c6a5d9c57f064e0b8c0e687549763154c1a48491082d07a60f381e90aa12e4e24a8b92975f072c1934bad837a12ea035c06b039605b25d5c13505b12ea60ba8190974f15642c846118d1618425d2c55505460b025d1c5650b212e86320868b0cb52e7e2a983f108be124c0868418973b0b843fa4b9b87da102a33ac6750a61179e2f386438d02190a5ccc0d1064d193e31f868f0c9d2e5e23985310ca61a0433a4b958c7e1926347864889a7008c01284d2849307b414082489727071c04181a0972309fc1224b8f890e0e541da4b8d897219fc340865c97170c0418281df171309fc1244b8786220c0221ac437086a03ba5c2c335073d2e0e2aa82be9703056406f811c860b15f41824b7f886e12a25bec5770b4616225bdc4a903c610fa5bcc66d0bb52c8615282be83c712a42b684ac83c307840f18550963f14fc2a5843c94232c8c58f8425164111b62368577098228425bbc0df023d2dd624683bc898b0d541ed862b08831a1c31c443b8882150421d44c3898a130c2c44a11940e11bc50844c1898212b25b9c4950b111996345866496e3151c29c848d0b112dbe1f280b096db19ec5b5c68f0d192da6076818296cf2d9c4a5844912dd2d9e226845312892d961fa83f700512d8e0f2827d04392d8624c83ef08e1) (ReplayFast.packedGroup 6 0x4b4097815108422b3c258836b15a610a456141a7816e00ac54c800b0b8617ac55681a7043e13720d3c1d904f2014c2bd85790aee08c453281a70422136c5618b85158e13841d48ad30eaf11bc4d0850f133d0ea62bd85770751069e1188a65101a09e4029857b0aee17dc2fd85ad0b62173431780a9034e06cc53a8ad3098200cc56545eb901a2a6413c80530afa15e42bb827f0496097418d824f058a074c113820f0bf616c41bb836d0c5e2afc561832b09b60d5a2e1c57d0af201cc03a8a65155a0d4413f8023049d1376526880d04f2014c05485cd0b5a17dc165835f80a615f42bc820f014e074c556827584fe093a10fc1a70bd612cc53a40b7801620340158a9904f2014c2bd857702e628ac0518071155a137405b835f0152069c53a827503b209e4029857b0aee08c42e18a65158606cc26d8ad30422130410f8aca834f069c0d48a65046229322e1c57b0aee08c453281b315a60ea621b84b086bf2ee40ec807104f2014c2bd85790b92172c2e685a70b5616b42dc86010bee029c10884db15862e1456384e104660964541822513fa0b2c016805f149a050c0ab813f08662b3a05bc4dd02e6028c5568a2b00562a6400580b7017602d453a8acb13fa089451585490a6a0afc541825906be2b0c26d88050fee0b2c16f8a4d02b61d5a1afca2b0b0215ec2bc8b8506be2b1c55f83bb09c20ea440d44dd8056002c3de8acb153205cc0518aad03b209e402982c5041e17dc2d685cd145601c440685490a7a137405480b714ea170c16c480d8af615e41e583cf158e2e1456145c380b203442e144dd8af615dc26e823114ca06cc0d38ad3098229d23deca9902e6028c55681d904f2014c162820f0bee16b42e68a2b00e202ec1e280a909ba08c453281b315a6087e2fd85b10c5e00ce1e280530af615dc2588421086e2b0c26d83588057002c2bf857d0af615dc141802b02e61ef410f831b059e0c9c0198275949a17ac0db82470f862b4a019c57f064e09d403a805b101a09540fb88130a56294c0d7822114d62a3412381890065204e2bc857710a6282c42b480d8afe0c9c2bd85790aee28640d781b7143628cc12381950982070c50b8a31029214ac3d587b70a261eba10fc00b0f7a09d403a802b02e6028c141805b0afa15ec2bb822f06360b14167880d1026286450a82531442087c4f185d9078a0f4451884c11465285650c805104ea01d42e881f71461204e2bd857700120f141e880b101a2073c2568af8901b09d403a857b0aee28ac526881309822b2c1e2880c9417144c42f4813949a09d403a8ad307a2203600f822313f9007e028802d016a053c00f400980ea095405c80088f7b00ac0b980a300162ab4513880d045e02e40388271050615f42bb87bd06360b141678a490012176412d89f9043e29fa406c02b02e6028c141857d0af615dc18d82cf045e29242ea81b7048e2ad43e1c1c909591ef62bd8577078a0f4455984c11569176602880bf029e02a42e485cd0b4e16b42dc85d90eeb017c001812c8ba3031c1e285d08c0b0a540544033817200cc03e828f0b8a1a2430245cf8b9e02a2362c6790bb1173e2e78b7902591746054852b052b174414a860b8b62182a361c6c314da06dc52046c3835e06cc52b4637800e0d5a004c2710af615e414786090c06002402880550b4e292452785ff170a08cc2708a508be301cc03a8a608bdf031c05f8a0a80570a0c02d802b016117ae53281af1499175653081af14910f360cd83cc870f18d41c543858d0e175200fc05f015217bc2dc400b870e0e14005857d0af2098413f824f003e02c22f0c26d00a61822050c0a10be513160d7812c870f0e1c1c285ea8967065c12343c98c060a3a1c3c38700162b5c1128a15017e013c1e48a7904ba2ae413582510afa15dc5dc831b05062aa40ec828f0c06181c2d385ad0be616f410782cb14b212cc09c80df147e00bc0a9805e8967013c0a1815900be00bc51f43db8d0e17ca1e4c1bb045d0e1e00581738afa15e4131826704fe05ca1c2c00b0afa15e4056802b04c6099c0b9c1df049d00ae2bf80cb064d002e0518ab9005608bc56b8255146a032c0518ab9045e2b5c0158255146a094c5498041011e066c51f819714de05cc0c4800a82e705540a98aff06fe2852005c02b01462ae41178ad704aa28d41298a930082023c0cd8a3f012609ac03a857b0aee03642f8800b14b201440d78387025a175c2ec85ab0b5a177c2e6817b01520e141e48af316020efc0b9400b8be2152429a802b01462ae41178ad704aa28d41298a930082023c0cd82c1012609ac03a85810af615dc005838515e611bc58084c115f60ed41ed8421096610dc57644b3877e0cbc02a83550c56169c2dc806706ee28521edc57b0aee07242554385874215ec2bc8577170a0ec41d78aed15c62bec02a83c1065605f458084ad096212cc21084c4838b1a1c315417d878201540d980a90b9217342d385ad0c7218b41ed849906a9002e56b8255146a094c549804100162bcc2bc857b073e009c103400b95ae095451a819b147e03641d0826b00ea15ec2bc838515f60efc0058bbd1602071431b85af0bc205f411681c30f29071603a857d0af60e341c4822d065e1dd457681c516fd002e0bd85df0bc216ac2d785cb0c6e02a40058388870b0e842bd857709820ecc5808ae30792)) (q (ReplayFast.packedGroup 6 0x75c0bb8a7b0152089405f89f482f7002c04a82310be200cc12b80b282f317242ff80a902ee08da097c46d13dd02ce0ec84e104e208cc2ff85a70c0614a414840358a6200d433140978af615e42bb8756812b08c42f8807b001600cc138802b0af615e42bb8a9514c2014c26d8aaf170a0ea404a8ab1156a0f2c0d9846f015217242d38603052e143c28589a080f708c4005803304e200ac2bd8579012e2e141d480b3025e2a5455a8a6115620f4403b809500a60ea455a81b30c120ea455a846f036601dc029807b0152025606380bf15660d9c4fc407b84a201dc02985cb0b9a16ac2d685df0c6a17dc10a8211058a003c0088bb302f60e240c483a100f60254513412f86da028a059c097075208c4005803304e200ac05980d909c202dc52f812f154902de03a805303b202dc11985f50d121802097c00b005600cc04b80b301b213842bd857908de266a06cc075075215e42bd8b85046229a454f8af103660f442f080c7017e2bbc1b38a06816701d41d485790af62e14118827104a2094c12a80d90a560a340598a69153e2bc40d98053016e0f4425f40b38af615e41e584e102f202cc029812f0e3502ce1e584e102f201d4059821f0b5a17dc05b836515410cb60e48326843f15ec2bc85cd0cd602a428d81b3093e06b42518a5d14d6263c52d8041019a0724047417980ea28cc5478aa515f2010402980cd012602dc1d083b30bea2b7c2d5832d070d03661d4823104e203641e584e10a3219ac2d685f702f22a940e9c053016d05e62bd85790e6a267c05b812f88de297a06cc25504a6094403a83a90af215ec5c2823104e228bc5348a9f15122bc402980b700820f440d985f50bee16ac2d685df0b9a19ac0548519018e08b457785790af62e141188a6904e2033404783a903122bc41e881b3015205e406180d914ee0f3451d409984a6094403a809f04e215fc2bd85790aee14ac04c828d045a274c4cd812f0a2203340f981d3015205dc2518a6d09820c9a0e9c075013e172c2e685ab0b5a18d42fb80b7153a2a7c53d832f0716010410f412f80ea027c5508ae714d602dc1e784b10bed02ce03a8a23143628cc21a80b6814715f42bc827f0496108c0b940998afa15e42bb89150a1a244204bc02b013e002c0198271012e05cc0518099144e2a5455780b9079e02cc4fc837d156614ac1b840b3805a074c03182110b7200442d3862b06ad0266118809702e600ac005803304e215e42bb809901660dac097825510a221542868852825f027c5118a2d13c602dc1e781d2816715ec2bb80c3017e02e450e89e3098204ba04cc099018e02e45184097805608c4019800b012e108c2f8838d016617bc04c40b383e609c42bd857909ba02cc06180bf13de27ac503846d09c2266a26ec3cb079e2b92059c09f0afa15ec2bc80b3153a299c57280b709c217dc488899b096316b40bb8428816712c405b85fb03a616c4503862f016512c62be857b0af2297c54f84e1065e24444cd835702ee18c405485b30ba5074e2f985fb0b4e16c42dc862f03a50e360158423013e08c4005803304e22a5455789f9079e02fc1c681f315620cbc1ab862b0c5e169c2d885b90bf6018c0028210886b17dc0d985ad0853173405444238afa15e413f824b04ba089a1c6c5ef04e215f42bd85f114c22abc55989f9079e14ac4ce891302ee02a42e485cd0b4e16b42dc862d03a718dc0314097805608c400580330192025c1b5837d03a60dc21bdc6790c590dc603787ab0a9214d411282bf13aa0b9445641d38a56074a1b5c37d01310d7e05b8357052b17ec32b862e813301d404f827101320a5405b85f30bee169c2d686030b9a0d7c2958ae714d62be41e781b301510d7e2be8579139e244c1168292852b01d4138857d0af22a8452f8aa5078a14ac0d989cf122602a41168294813f014c02a8a9c813301d4138857d0af615e404c83c50a56273c4ce8913045a0a4c30185a70b9217cc05480b702ee297a04cc57b0aee2a8457380b7079e0daa04bc0c90056002c01982710af615dc04c809f0186031c04b835f06fa2a8457380b706d717ec2d8862f06b21084258435f80b215ec2bb81d3098202c413f8a7283a7016455981a784fe02c204bc0c7013209c42be8579025e069c04b837d15662a8413f821103a6093a097c0c7025e069e1be8af8825f031c04c8271012e02dc1be8aa0816f07641084097818e027c04c85fb0b6218bc04b837d15cd025e1ab83590656108c04b837106f62b7204bcadb06ea2bda019c02b00162a640298279101a02dc0d3812f0bd62ab40ec809706fa2b2c0628a7502b600cc569835f042217ec2d8862f06da2b0c1ab83590656108c55f8375159d0d7e26d836d158500ce118805904f2014c2a480330c5e16c42fd835f04220b1426d8139027e2b0c06f843481670cbc1ab4097953217ac55681d904622994059809704f2014c2bd857713fa02f40608a75159613041138ad300820dac2d585f50422136c1b28ac286d72034300863503e62b1c270846f04660e34128821f8742024a0f9c57b0af207ca097c1a7013602dc005802b153209e40298a4d0bd62ab40ec812f13fa02f453a84b30596299410780db0bf216bc2ed814f025904be0158a99001602dc2f58aad03b229340d3809b04f2014c2bd8577045e0b2c259820f14ca17e406d85af0bb6) (q (ReplayFast.packedGroup 6 0x93a0dfc4b7037d05e60a58178845b1724054422b809e019a007c14f001d087e34586730a61083e0058606831f013c030400f809e087c32b85fb041e003c002818e843f013c2e085dd0ee908263128630837f02a41ef84410b91007e00f81be80fb013c05a807d00c207ce00585c683cb0fbc24c847283af12644d841b78d2205ee345861e82f3013c05e81a9037e04b436285ec82ef079413e824e82e706ec191412f8d220366345865081731a0433f40b78c9a198434a40b38d161902004c009013d028e2b1849d0b21027e2bf8320813300e4193407b85420c24179403981960f32019c68f0d1a2e9a004c009050e15dc2bc8524805719e42fb401f8bda002e33c85bc801300ac005803300f602cc00f8a9f0af215ec5c28a9d079e291c02881d704e208bc04a827f01462a540048075144602a40f985c91542169c295821e803f007c03d800b006609c4015857b0af2152429e805305b2025413f8039170a0e7c1948099149e29241e784db06bd02662bc857b170a15dc1658099155e136c47c850d11e9026602982710afa15dc05385f30b4e180c04f80c7017204bc26d88f9116e14341168290807300ac03d822f012a09fc29e854905b22ecc1048053003e02cc005803304e2151452880990596076410785f30b4e180c04f80bf0172281c517822504c207bc01c409f84e215f42bb828f052e08b428688ba812f1a3c30e401f80f600ac00f809f012e292204fc01f016601ec015800b0132027c04b8a94813f15e42bd8b850a9214f416c8bb504fe02dc5574099812e2ac200fc0b300f6002c0198271005615e42a4853d00ea0b641178bb3003e294454f805103b20b2c05385f50b561804119825104a609545448a2f079a01040478a3b038605e200fc02b00f608bc29e854905b22ecc1148075001600cc138857b0af22e141cf802506a20264523809f153a028c11283cf003e27d204cc5790af62e1404c40b789b60b2c479409984e215e406c8a4f09b6273c05b809904aa286206cc53d0a920b6416580d8825f15ec2bc8b85073a28b41d78ae6819308cc2ff85a7079102ce064800b079601ec019802b0af615e42bb85490a7a0b641178bb3012a09fc0978a4909c205cc0048a1909662904059825104a62914020808f039212b452b846f02ee2372059c077016505de2bd85790a9214d40e1819b0f2a0b0416f889282e7002c03d802b045e025413f812f149213842bb80330af615e40bb8247096607240b98a19095a095452b885b094620e20bbc09b001601ec015822f012a09fc0978a4909c203241e58077006609c42bd857714821b0c260817714a504be015807b045e025413f85770a7a152416c80c90066002c2bd8579025e06bc0db82cb02f6175436184e1098229ac29588fa82f715ec2bc857706a2091c07081c9038612b455a8a3d09c205e60a4877082ef14ac11a412f805601ec117809504fe14f42a482d903760324029800b07960e0c03b803304e215ec2bc82cb0bb205dc4fc84e10012029c46e89e30bee12cc2d689eb0b9a04bc2f780a882ef08bc04a827f0a7a152416c8bb304120e0c2a2822504c207bc01c822500ee09c41be80d909c229fc5138ab304b6174201cc5490a8e15142598039079a024c077802906860db419d40d98af215dc47e88fb0a1e23ca064c00b079601dc03d803304e200ac2a4853d148e025c54a84e105b208bc5d9809f0146007c11289f4803f014405f814f0152182400f85c904a2288c2d383cd0b7228dc017805e814715ec2bb81af036e297c55287c3048d027e54a85790a9214d41308a7b044e0afc12987f9100e0b7c15c875902be28da04bc27f012b15f42bb85490a7a0b6418d407b805615f42bc805900f609fc12580a302e60324058407b80f608c4005803304e200ac2bd85790be2025404b817b01b22a7c5c2809f153a0f3c0eb81790a16144c0bb41b38d1217120bbc57d0af615dc4d2891b045a05dc3024179805600cc0eb800b036605e20ebc0c701722a840f98a2282f3002c01585790af62e1454e83cf013e00cc13881790526180c2d381d7133d05e62bc857b170a027c2be899f122e08ac0bc41b38af215dc295850f154207cc0b98a2304aa216a06cc00b005608c403d809702f602542f8803304e215ec2bc857700a608dc5c283a901b22bc4128825304aa0f440d98a89145e08940208a07017e02a42e485cd0b4e16b430185f7014e0b145d9822f011e0f340e182971476143c28581530f6508de00584db03b200cc1388ae5046e095c11985ff0b4e180c148828f0a5602e457381f31459095e00584db006615f42bd85770a2a142c289828d03e605cc516883f102e02e412b428d806615f42bd857715ce269448d80c704af05dc2f042378016136c01982710afa15dc1298255150e28b411281f315ce17bc1e2852b046a144c116891a846b0764029857b0af2267c0bcc1790b4e087e301829682f715ec2bc8a5f14d2136c5c28a66812f0254118807b006600ac00585810afe15ec2bc857709c2025c52f84db14ce0ea4536817b06ca267c4ed84a1093626144d98433098d05ee295836514d5025e005809509c20f2c11885f100f600cc138802b02f6025c55283a9013e2a7419782570a52087c14986030b4e18cc0eb838e843f15ec2bb80c3018e29c42608aa083af17242ff8233046a) (ReplayFast.packedGroup 6 0xb4c37a409b8596053c06b802f0a4204b4052809b042a02840c74521805e17745bc88310b7e085404e84c48a330a94180413f827e14640b744e78502139c29045a18b42105a428c045024920fe41f885109fe13f44964851907e270c2818936907f13d427c84f7125d20e624583de9037159c2ae856313ad205e0aa8b0280e300b403845b78ab216dc2c64813860a0c6a406c47909592016267839306e11fe611f82608fef070c2d183228e232c140a78b1c8897112c227845112991c263888709089a1c12388c45308921c42108c4db04211f7624a81a48f8712441c5427388f2060a0e9c27303a51a36295866883bb05fc34641db83ba076c21147bd8a9614fc21f47b38ab216323cac39506e11dd604683bc8d7315b435c4771857213623abc0f10e8706ec0b247358062063c1a084350b751c6e183861e8d8b017402c8057161a053c59746c387d6102234bc05d00b212bc34b84ac8d73017402c83f1087d1a7e02e805900ae2c3c584842516191a5e1fc843e8cef017402d8059165e0b2c5a3432586220c9233ac6750ced1a3e02d8059062a0b4a346c2ab0601084613c82108d170ccc1cc4269835609a2344c56f08351a1e0658197011d1a0619c85508cff056409d46798cf219fc3a180f90fb919fe07a80fb0efd19e63b287c901ee21e233bc6970d3e03ec34c46758cea1acc07c86b88ceb03dc07a86d08ce70a840ba8b968ce315f42c4466f8ab615d2325c56f062a192a336c395077519ae2b884388ccf126c238428f811a098a00bc017051d1926324842c8cc32cb41658b448cbf0ddc1c6465d87c2132232bc47d0865195624a83b88ca7119c1ef465180de05b2326c48b08b617ba095c56b0256112c07b842d172a102a325c5a3082d12ce24d847283db12cc34941eb83d607b42a844298aa207b4182435996c2113424c80d90cb612ea13bc4db06b106e613b81b90851043e08782c28c8b15842c7464183be0912019c0330cf518f61ad80288b3b016431e43558b3a0d52097c12f08e518f602e843a80ff00b41d3807e8c7301140914013802616ea31bc08504c518d607381408c670bec5c84631861a0aac17f462f892a02340d2462d839a0c9a315c2c9164d18a61f584470815187e1f5861e8c4f12ec312c4810d29187e22380a30816187632186928c3707fc5c1410b82160b0230cc48b0b551856245838c824f03840c04121824e005c09046098946196a302c3f3176118061f9838c8bff126c25d45fb890a0fcc1ef45f986e20a0429145f787e60e2a2fac2a5058117ce15185ea8be30fc41c745ef87e20f7a2f6c465071917ae2b8813505ad17a62d285550b11179611f83048bc7174420545e1890e0e541d745df891205fc1e645db81c2060a2ecc65d0bab02e42ba45d38ab2174623e86850ae917361f685cb8ca6190c20545c98ab215d22e3c1ff06cd17160ff85468b870fcc1d745bd821a0f7a2d9c0970bc516c611f841e8b5f08fc17f42f5853e0bd22d6c49903ca036432d817382e612ea2d5c5a50b1116a613f82fb0635169e06580b08b3f121c1d9459d846e063a2cdc0e7030111de23b8b6885d30b2409641b181c206540c040ed8302061407683ae80e701cc029827703620ba21afc4d106bd1666259865308e1151e1518b828a8b00b41d6818f03e707cc03f401f816a00b400f4535816a00b40c745318b46106a294c4910b11149608f812701c62e0a28dc45d07e22ec228cc0df0281070616580db0382085226ec4dd014d14562cb84f08a230b2c06d44f3853e0bc2278c2870a4513be08181fb005113b62d1832689d7078410344e181be04e226ec5f908820b9a262c153031d0b6e06881d0831b063c0c680da85a70b4c2a182da8983085414ac29506ad019e027806682fb01cc0be407d84de0a5a038c07100f912fe2be8b8a828b06a40a244b78afa2e1a031c04f00c50196027806486af01541ab435580aa0d521acc05506b1084e02982128423014c108421580a60852096c051025901fe038807e89671a0433a44b18d02192a251c68b0bc9127e33c8618845b1a1c11644838c4e1852240c6610cbd11fe330865488fb1984322447b8cc217a2237c66f0ccd108e347842288db189431e44418cda186a009c689002510d63448628886719dc29844238ce214c2009c5a9002502f605e801f809e007a053c053014d036e06d80510989107e2bc84ec843b016c10e441d8aee167a20dc5770b350c062be8300883315dc2cc44178aee16721efc55308310f362bd847c879715e427843c98af611fa1d9c57b09010ebe2bd847a8273016409c413f80b204fa0a0c059028104f602c813c8277016409d43a98aa6107a1c7c55308350e362a984168717154c20e43898af213ba1c3c57909e50dc62bc84ea8583155416042c38aaa0b0a181c57d06050bfe2be82fe86d715ec24143678aaa2c82064c05b16c501d614380b080bf09ac03a80c8803f007c02f41f580b205640fa435f899e00a2033c0bf00cd0d7602e835c801f02fc00743518b0a0c8215fc49d1055051606b814502590a3e012834e851b008c0c3427d804e0d3a12bc4690991092e0e380b0848f14ac1ee4237838a16e211ac52b052d029e13980a68153010c0484061815217242e686870cf216e43168061000e0d52119c3e3016108c605485c90d0e18e41ee422f8502)))) (q (q (ReplayFast.packedGroup 6 0x1a4406d80a702f60bd236bc0950b111b3e373849d0ded0b2602d805905920b1c594406380c61b3c28d86d18e06140c39746cf80c615c436782e10a361b8c28186ea8d9f146c36785030dad018e390805900ae007400a8a8300c61b7436884530e461a6409187108e47016402b801d002a1c8a031ca8311f22a3403146ef85c21bba031c57100b2015c031816d1435018e2b8805900ae007400a806314352a3e092816a951b0b9447cca830ae21bd454488f914292a2602c8057003a00540928123150f070c0b64a838ae22a0c36e86f505be118c3554a838ae22a0c36582e308c61a62541c57105c20b94231869a8e4705b4031c06302d51c8639184fd0e41108e14f842280c7070c09240138026018a53fc3eb0bc5296605986c28e4b16c411f89ea84e31084384870b088e1c9211ac2710469003e165800e8cff023452c417f891205fa300c4850c01173e06f867e80a301442e7462d8b4a18b214ac4db052a084253dc4b90c4a1642239c3ef02ea11ca53cc2a90581179e1f680f70816179c5d44317862e02c253bc06f026a118c0b540338066172253ac49b174529ce040826694e304dc16c49f982620b624c9c5410a8603ba0f7c21903dd1ef62ac87bc8c73071c19341a5834a0684070863892d727e44b5899287f70fec19d4a6f826603ba4c1c81b13050a36146824494db29b45a68b1704b22cf2536ca6d04a6096c58a4a6d9626095459d4a6b967e2c6c12d8b528e231c440a98149160d29a6199802894cf153c1604a4f82760b623dec81b149d167634b859c821715343de810b0582040c09c4a65820600a2530c2a7055200a252fc2ad055e00a24b5c49d12d51c9e393871f09321c6252ec49316ca00a408283de8cab023432a4883826a0b4a3cbc54f05a91e4644185748f0b1e143c884a10f0d01563cb84990f1d000602a800081c7038c0728550948f15645234a5b855e0b5252cc4950775295e24483ae9307156c4c1448f891e16aa228c4510f01294e09c843e94a315642ae898882ff05fc1d94a4f8ac22602526ca3f17051976230865c9493158c05b858c948f158c2b288d8825f158c25083ef025e163212bc3e104ad20861f6882092db1e64228896c917722ec44d4a3b9476234a3b7c44d148d1d963b2876f10cd1d9617087648d031a0443c48db91b60b844484a4788b21e224a0c44d1281224e16f87a68ca70434329487b912621ea2d6c4a10b5910b6228879e816f02dc216452f8a5e11ca496c74f05c61ffa2d6c67d0cf603645b5892d08e512de25b85a3062205c42d64231818a08c2522c2e30ed11926324867a948311742f74a3f83f6080c0144a3d8ae22eaa51dc2e1110d28de1888a358b460c82424c45708921e1a3eec56307de12840978590811302243ee46278c4e164227dc84909ea13ec27b884a92d3126c24e8968857f126c15f4785893612743c244298afa10a44fa4a33895a10f2124c57d049128c61fd835b067528be152810a945b127448d4a2b8086068a513c3d3092e12e2511c3ed08e528860cf81a30196024a259c3ed0965287615882fe94370b8434d48f980b2015c0b54899861a0c7a441c5590abe156c47c45218a42226424c888c8a43127424d888285670c1c18f42b185620acc01444178a42105a192c5a3064928661cf83ba84930bfc1248550882f168c1888416942f0b8437b4a1585be1aaa096c3f1092604b2505c3f10259281e249810d08ce0ea21aac30d06a9215e24e844d0b6d14c624e8bac883b10742d185309093215c28084fd1091215e4e1850510ad27f60ca818292cf126c4b349f98942126c4b849f5860a2e24180476f85ca1dba4f7c4a112d927ae2a682fe93c712141f98049008a0e2a496c92d174d20861f7882093b72e342e4476585c61d92134c0c504d1274e22988e2939f032c0474531862214c24d9c49d0b19268618780b0926f24dc15d468185c2231a19bc3370d01267e224845312d92676155830d0601266e020809089f313e427b8930931f26bc223897a8a6314c420b49858116098a10ac215087517662ec84ba92cf12744b3495d85c223b24adc1870345255e1fd8028806b00d426c494d8a1e19a249bc52f0815244e5b0864f0c51172e48983ed08a6172a20ec5a306221072496c30702e20c022e6c5cd1225246e2b0850f0b19245e4ae850f12ad2456286851312b1244e1f686669223114c206413f827e05b247ec50b12b5195e266865691e7121c5be48dd8a1a19a245bc4f7116d0f8e1f180d291971fcc07d89608c8b143c32248bb85c2238a429c44d10a522de27a89c8916306ec18f48ad8dae13f436d48a588c601bc0b3441d89ce1072449c2e11195216e07081248ef711343bd458f85c21b920dbc30900f606dc2c7485593b213f44e248538a1e12742db477588a611543b5466d8bda229427a88a68bdb13f427b88b089df080c2774235818e08d20dcc0530371003e136800e898b00bc26242e9890e19b213bc3cf04ed04ae1f5812a836b06d417445458176151203ec0c300f9139624585ec828b122442940af892a1dd204fc05102890256057805900b6025404f40618b460182124c4e50491214e0bf83c88d130f5425c45318a860bfa290c543096d0d5615582d4842b19ac0fa412d88ba0e32030c3150d110036231843a80030184000800d06a902962b685308143) (ReplayFast.packedGroup 6 0x1c8402d8059003e1a7c5a58b31001e0b2c35686f7021a0b641aa81670d82153c55286ff166a05d438f401f8e42007c47c82e50e75007e3938485095e0fcc1e6872100b60074086818106aa1cec17086ce8007007400a80030246049402c8057150d000e010801f0e4e000c36987170e1e03c402d805900ae0b8417286e70d420b4c1aa810d02da0c1c37d86bb03762e9c5d484a30d21000e00f8727095e0084390805b00b2007434f806300061c7400786ab021a1afc0c180a700e610945a58b35059605d437a83550df901ce02b80590d3e003c355816d0aa6016c59281750dfa267439b86f50592198427f831d0e061244338400f889e053c59840038d3e158c390805d00b6016400e8015089a2d645a58b31151a109c5418003031204740c18143166a036c2ee88310382084c04e80050319000e390844d00b62d2c02c8b3100c61a7c00e800303062cd40d7800f16a5000e2b18721089a016c5a58059166201745ac842715061a7c0868073029606a40bc8003017901ce2b18721089a016c5a58059166201745ac842715061a7c59b819503362cd458d80b500e60b943514073889a158c1ac84bb078e19645b581db00e61642031c69f0ac61c8402d80590dba1b5422683ef16962cc454186cb00c61acc0868a9280c71b5400e818903062cd40ba899d0d99007e257807700c60fcc390801f17621b4200fc69f07e612141e6817101e2016402b801d002a113400f8189023a05b40dd81910c1212ea00fc05b169601745ac8a8d07e612141e6801f064a1af200fc0591662007400a811d032a066459b8b1b029606a400f406387e61b4c38b80ab0d760c9403140ab87e61b4c24283cd003a00540c483ad023901de1f984af090a0f34390801d002a12743698077031204741d6871680ef0fcc24e86bb064a23e41728676809b0f3c0ea829480431cbc4568173004211d40108417115a0134397406385ca1a82026c2e500b6016455486a705a60c1c4a686a88043105c0a3806302e60374456872f00421c8c2b980210aae0e1c18380330e3217443864021828612bc2a080ab00ba016c02c8057009a008400e801508ce2ec45a58b31161e2d6419283990122060c5ad8b1b166a01dc19783c7005a02d40d7818f0b7207141c2822d06ae083406d44178e421cbc0318541088a11343848bb10e0213fc38a4325892616f20a3c8ad0e421cbc0318325028e113422c87090d420eb60b386f2828f0c940b988ad0e5e051c1d6841708eb0b94356441782ce285a1d6c06302e615cc0a3832502e20374456872f0aae016c02c816705a60c1c186859105ca1a4434e817b1541059e02c8057003a0e1c1868166828f0c940b8806302e612bc06e88ad0e421cbc2ab805900ae00741d68573028e0e1c183830d0b22060434881c302f6059455080f10df6187c37c414780ba016c02c8057003a0054091846b16962cc45878b591646051c54686a6875b0eb41c38a16875b155c1838a17061a1bfc55085d50c410c960318173064a26742b9432580c61cbc06e8173095e15041e6848509121c24192801d002a0494456872100b2015c1d6830702ca2a940dd84bb0cb619640598b6b174e1c3438c43ad8ae60e1e02d805905a50c9600e8015024a19d42358b2282e70374456872f00c61c841d68173095215bc29988f30dde1a1424084b905c21b8a0b9c72f0e4222b403183ad0b460374299832502e60e1c24486d6870f05cc2b786ef0d0a12042a0805900ae007400a8181079a121425d812503760b8417281650d3507960ba81e482e715bc377867d02e60c1c2ca8a9f05c203640bd85570a7e1b9c37083ef16c20a7c279821f0706138c11483870de105ce2d1856f02e50eb62b78721089a1bca0b9c6ef0d0a12040b943258b4615bc06e88ad0e5e018c29985430e42007420b83ad03060c9433884930e121c1c25b8704864b114c3778685090212ec0dd8324875b105c2b780dd115a1c8439780630a822abc2ef8485090e11d438486ef0cfa1a1405984810972163c37980150156024431486c301f61adc1d683a31631037645687210e5e018c24b87330ade2ab406e844d09321bbc33e80b305c21ba435a86e5090a2abc2a0805900ae007424283cd02cf06040e1810d08ce059a329c4930ca52abe2d185330ce103762b786f281af037406b840a955b15bc554c2e105ca1a6a550c29f05e51bbe33786ee8e67018c55080630e4e125c456872f0a821c8402d8059089a127417082e50dee23e41698733061a2a94233870d08fa1a14337470d8e42016402b846b0e1a18a407880fb02ca070c3604aa580b2015c00e801515492a863938497115a1cbc2a0872100b6016402b801d002a1c6417086e705ca0b4c47c830d15422a960b5816d038606c4092848507992a8602d805905a60c1c03187130e5e11144a687148de70b8437346e38de60f5437146b580b2015c31480f101f605940e186b4953f0b843744a9d85a60c1c0194a9980b601640198a95860e0b2416986ca9527053c34c4a8d89b616da541c2c9174e0b2c05b4a1b80b2015c50d472f8e6e13f43974a1b81e203ec35f81c302c91c9e3908727093a126c38748f98d5a127435046eb8c220aec362c1f1044d19de39d849d0e2d029e24e86c5093a017402d80590cee2cbc5a386f505a60bac183830d0c2e028c37e838507b6)) (q (ReplayFast.packedGroup 6 0x1d457e41c5806a092c13b82e10aaa0714201876484ef092c01a855504ee07143b04277858a11e2125c03504962b3457a858306420c1c2aa814902a60b941718a55141a033c13b8865062a222c346888c84ef14cc29c827706da10e213bc059159a2bd42aa8075086e2bf4574852b046a21a430382cf06f609dc551424b806a15541258765083211e4170840288f315542ca87648833160c19083070aa615540a982e505c6218c36580f710d21f1c0e38419062e21aa125c58306420c1c1898315038a054c17285530aaa11e443e86db01ee092c3e544798aa6155420c86df110203dc12587ce88330dfc3348a090a5627ea0e2c58306420b141838555083207143b4894d0ecd10662c18321062a0c1c15c82b7083211e43d287b70f5615642e484cd0cfa199410f840509b111e627e87a9129a1e8220cc5530aae1dfa201c4fd0ee5055617088c101f6070c3e840c188f212a2053c0c1017e2b2201ac4450b0e14cc2c18539014e138c0aa85d101f2177422984a5006a1e243cc843906ca131a01ac4a502aa029c27185d101f2177422984450b0e14cc2c1803508061e1c350878f098e168420c828716dd100e22285870a66160c29c843906ca131c2ef403582aa029c27184070806174407c85dd006a1962252c155014e138c2e880f90bba1294304845301f2100c20386470f42196627e87aa8c8f00d43cc86470f4900d62ac80348c8f161c2c184fd09fe072432e8776894b12940aa80a709c6174407c87a909fa1eda252c0a702aa138c2e880f90bba114c25286098f1613f43c444a5894a1e642efc4fd0f3517763d384fd0f6917462aa85d10bab22a42e9c4fd116517462aa87750b06115c196876282ab029c2a981550f02154c27e877e8b7b08fc31844e382aa029c2a985550cf2138c2cac4fd0ed1138e053855309c603ec2aa86790aa6155e27e878089c7154c2aa86790e821d2439f840708061d142ad8035899a0ae415b8034814f111403780f1078e05bc0e685370b0615542718321062609fc143841f0aae165422980a701f619b22cac47709ee21522abc5530aae254c2c7c4fd12c1155e2ab85530aaa1a022abc5530aaa13dc43d44e3888a01bc07883c706b205bc0e580b0896f02141334237846e01921d8c3b1069d120e21b81a888ef155445480fb0fd911d62c3855306661a2c1a784791455109e27e84ff12410d661e88358884b154c2aa887f0f0603d43f044178fc203e43e643d388a6115c3cd43d18a6614e402c805d087d0f1e0e1816e875b03e43da43878aa615543f1888901f6250a1acc5530aaa1c1435d80fb0da50cbe2a9855510da1f5c07d890880ab1e1402a879e84930bf423b8248864b038c014431d824e167a178c5a3062a0c820a2c39502890b261f88571026a10fa159c49b0f6502de2b180b70b2102ae24980aa85470c2415082f0853704d40b54273847e0c0c17f854d01d609cc1e5429581c203941e6427189260e2a123c5410f2d084e24883a8841b133433941ed83d60912076c2fb01d9076e18388b083ab119441c41c58eda0c543b041c1859e0c7a073c0e7027506a619a835c832b0a8c02282c0831b0f441e284b882f30e542cf417381be04f20b3c13502d90596024827d040d053e530802901fe0b020a5c3eb0892174c20541478226119c1c740dd83da164205ec0bd0ea6114c3a740db9052211422a875c817b116422b882281572d941c640a78fca13f43f340a1872e0eba04ec3fd087d026e0e1831e812b01245344077938a140c49c4073818e091a031c0c705260f74236860c803f1cbc007c003115a018c00f800f0e420b842ae844d0d1e017402c805708ce05b40dd85750d0a120425e83d30dc60d241c040638e2e0b8434786e6803f22b400780030e4209c4347801f0aba0b8437285d10d69007e347870b14361bd4314829d0c8e120c15d805b00ae1b12007c003001e007c34786ca803f000c007869905c61b72007c68f1552285437a4003803e003c0018445095e0084390806300ee0b942ae8721088a025402d805900ae026c16982d90a7601cc356816503760c742ba867d0d0a02cc24085890e1a12ec242872680e70c1c039872081370b8402c80570d9e2aa40b281bb0bb101de36f849d1531018e00f800f000612bc39080630dbe127403b86df00e71114039407780b6016454a4073893a00ca031c2e50aba1c8422280630d5a1744233870c80c70b84078806315520584159861f08ce1b92031c49d088a016c02c8a9c803f003c00184450e321b4c17086e7070e1c54183894d0e25003e38b800f095e0084390805900ae19dc00f814902a62c2200fc6dd003e0b7c37a401f8dba1cec02d805900ae0b4c16c83070536028c3758690801f000c25780210e42016c02c86ab001e03c400f873b0dba018c37a82d305b20c1c2a782ab0146187c37e86910e16059c0bd810d08220f3455086bf02ea1c72031c0f100c6119c38540638e760b2430f401f8cee1c82007c6ab00061114257872100b6016402b816503761cec33b84bb0cb22dac051830705920282001c4af0e42016402b800302d6003c38b86ab089e1c42007c05900ae05ac00786a108b21c42007c05900ae05ac02e805b089a1c4435688f90d3e2d645a58b3114222a3404d400380061c64390800f089a1cea007ca8900061c6436f84af0042) (q (ReplayFast.packedGroup 6 0x7c001805d0029016602d805905a60bc4183826b0d2e1aa427e86a484d709ac00184450d4d1ab602b86c90a0a1caa355c5a50659005602c84630daa070c00a46a78d561aa4356894d0d4d1a5e234869680af016c02b86d68d2f016402b81cd02d917de24285f680bb117435c4021811a099a001c02100ba016400184630d2e003236bc1ff044d1b5602c805708c605b2138c11914ce09c2369c7950a961782363c5010d8d1a7e5c8841e8baf0c5c51a41ed86e20f2c14081ec849709fc12545218a421a7c4474435932e126c4d7414d829a01521a0c5d7086a0d02368cb570a562d421d6cb6507150d3e1d6834e8d9f2724366c4f513891b2e31e838e880315ec2a883ff88020ffc01446c586ba0e02360cb67136a261c22389608d7f26b44bc849d13951af628189c88d770b9445346b78432089a35ac5030f491ace268823d083d1a8e11f82628d4307fc16144518892114217cc2f901d51a7e45084a111091a764f789b08d37133c268863c8a532e3c51385e0864b154c294403b80ae00ec1924699909a13f442e431d81f21d1c07d876885d30c74174466b811a28620f7c23d09a207ba321c3f70239188e1fb866a898f0d24263462188ce084a25ac56109361642198c1bd08aa179a0c8c6210c46190c23d847f1736064425a8a22859f0fc4167845f059218f4198838c8d1f114c5cd40db826a036a262c49b09891a361c183888cef13fc27e89328ceb009400d81248c2b241c281890a803b13f427f8904802b005400e8057151d13160ba84c4882f07e4100802881ef0fc430a40f58cea105c07b80f510fd19d63c1874901f61daa1e8c3d10f6919ce27e88748ce323b427b88fa8cc319843d284f70f5d19ae045811c8cc313f427a87a28cbb1ddc27e87788cb7229c4ae89c88497150c29d85490a9e092a32cc95d114d03a607481408ca306041d9464f8612028a324ca470ad6240a323c96b134d18f60808111005118262b189b2819f0e440674073878a01ca2f7c4670bdd0b2622f82c88bfb162c3de45c3890a170a225c19b089517e62ac898284af123412b4279819602a20d6c27903590bf6184894c85630bf44c282b08bdf04441a5838e8bd70d141c645df8c9215d2260c0fb0819064607d8190863b0c744ea851313b10c76286850f13a10ba64eb89df0a1627720d6c3cf09b613020d5c1ad035600ca023c0d100e900fe1ca831d0802047c023803f05d117462fc83ca8b5b12441c645a1853e0aea2cfc2270b3b0a0c10e43a587de0e941d584710c9e1b0a2cac49b1759155e18682ab0bd514e629c845309fa2132253c4a707f2178229cc4fd10490f761e083dc8a5f0a1c2a5817889c713f44e644c787e60e5418e838a838b071433581370c7913165d384a98d2205ec06c852f05e5056e0ad82d2894b03944ab447984360c4c44141e986b615c41f8855306960d8c52f8009029228f40f480288897032c048c03f012110f64b589b88863009c122824d05022012212c5790b1110661a687c2832b06542a3403d808a00f40b54403804a006c08e40f9880603dc07c87ca88071f7c07a887c87b3217442283d5103d0eb622583ad08ae116449f43d18fe603d445943ad88960eb44b843b187c22dd21d6c44b08aa251a1cfc9270a0626521c3c49913110dee4c8896913490d6640284fa869f0d3c3ce8783088e1e321a7c34f10921df21a7c4530ef50cbe2a0854f05ad0b3e22f85ee84270d24109428d87de16b2145c23f07950a1e1ca83ca84fb16141da83bb019a023a13bc28d0bea09be07089fc82af153429f82d482a31c440a88157102d09ae00f80210b3908261cf839b090e0f320dfc1ad037d001e2fe83db041216e41ab800700c9092e0f5824e846b01b406941bf878606fa116c1ab04de08b2015c4db079e0dec0158357002208420e4c45708b2252206dc4630ca102f605e80da838b15c421e419780920d3a021c0430aa6065a0d7c0470249065e19983b082fb154c00c827c81d703ac0c04163839a0c7a0aac0fb0325054e254864a809f0fac224840a8027013c0094149820204cc22f816a819f00941ff81810b3d0006000800f8b060c9a000c0350aa6155400081af02c605540e2887f0ed605240a980f70f9a003c57a837f1411003e2c185550392227c1ec83d502fa2834067800f064105f62aa88770b0e14e41b4837f06e627ec4f38a03140202bc1de843106561ff40cb8a0f051627a41e6817d112d071601a800102c605540e28af506fe28240a984fd0f4d07160008163038a071c2c18321046a00d40d781550a6e003c1bf824b0f4e13dc3d880b1034e0a1c20f424b8b060c842a9815305be03e44fd88cf0a560c542788a12846b154c35580f90e15071621280f901f61d220b1c0010aa607140b1896101f6070c3f94163835e118c01a81af0b062bd456683d10a562bf40e58162801f2bd4566852b001d07162aa85d4835f00044bd84fd130d058e03a832082ab154c2aa88b3075a2582007c3d1049500060e281cd038608d42318555001e058c0ae81cb0286160c1908307006a14cc29d855306d20e1c337867d02f609dc15c8155061a0b64197822109e62a845408a8b150a290c4f8826b035e031c1e0800084ef0c1c2aa888b129a0c5c4464235838a070c0e58583064200d457a8acd06b2031c0378a0d098a170430582350497) (ReplayFast.packedGroup 6 0xa2418385db08620ba41ec8b5c88630b8c27b420f869e11ac07884ab0e422e44218820f0126115c40588d911c2239c24c8a6a88af12ac3c8867d0166115c535850106f51c861c180f10e420e4c27d4721869e11ac0498a6d0e961c823a8cb830a8e0454034837f05ed1d365c182c30a8e0454034854f06ce0e1c29285850e560dfc1c646b9848a1bca08acb830a8e0a9c161822701921ae410e8261022a0a1439e474b8e1a24b42f183eb104220aa39ec2a90e4f130c27d45cb8e4e1c4c2e684fd106e210442788250b9621322e6c85f1086209c2e6883a8e4f1c8c3a5873d0e9a1d4c3a884a90ebd1c8e28085050f491c864308845107a173441447138a0214143f589ad121625441988994840b1bcc27d41fd8e4607f410287208037006c2a685430a9e0fec221880d095a12241c88a2080730c7c01c83bc8d731674338821c8bcf1fb44cb890d0bce254a345c68b0ba1176e35c875c808f0c9c0238320885315542ed842884df09bc28c46ef854a176c4fa46b98eb21d6c46e875e8d2f19041e546718b5a0c7a315c6c90e2517a61c9814e89870d7c20f42db89860b6a0c7c26d031d0a5e5c182a708b5083e10782cb058e2caa107c62b1685063e05f8297041e063a0cacba5032a1bbc4ce45ad815a07422cfc555054a100226ec2cb09b9116e2cf8320870f0c9c22d8320868f25ec4cb84a11399073e2d281ce859b12443b385ad07be0d1c08382cd0bd10dee1c3837a8cab2e84298437b92de26dc250837a870f25a41c3837a87c32e0c160804516ed06a603783e10351106e3f5817513290ed6142841a83530e040d483b48ca3274c46346498bb60c121eac91d07aa252230dc0af0db6195222bc7ff1736200220cc8c51192234425a88c2863b041420b40f9863a03e43c042f78a861c9c1ad86c8859b153c20c424b854a1a5a116c55d0c9100562bc801482ef0bdc12540e9859a03a2061c0c3045905ce33884fd08ad04f60b98a790279057e30d86a10b8e07fc13081770496089c0af831e87370e6c32841d583aa139208dc11b0d720b0a20cc2a702361064364414f8d92053a3b3c54f07ee0fd42f441d586960d1408d86a903a9029618b80a4821b0434249819e8ec71e04027878a8ec31dbc4b6474f85c219b20a7c14f004617a23a4c469039a01bc09f46978d2e17d2087c203021d115e27a88ea84af16940e6825688a311444a284570f151d1e472845311991d1607d804e8e87168c3704741913a114c43e473f8aba157c46b450d8a1a270239dc16f01be05b239bc29d117117c622e85f08e670d241de411d8d5217ac08e8029068a000a2f5c46707be119c2f5863c8d3b259c34e472f9136114c43c471d81920982380c99f0e011c362ad871c85f30b8445541c983921c32138c2f9024e0b0208cc11904e20b04395c34b068a1b22393c54f0552294a391cb830586045436447218d92015c16044f7900613dc403471f88ce180238ec55d0abe2352313c62704c11c6647482e11145032e06582628e2f19442fd47158e2a0b84522471590d20b943b9471382360b02388c30714691c3e17188ec81c7038c08f43d387a6252c22c878087cf02b41f346fd97320f9a313c99b04c505260a480288c3f119c2fd86fd0c0102de1f5849d016e187c31380f102521d0a386c79908a61dfa385c3450da91c2645782e50f591a7634e898c8b9f173c169465187e6121432880e10765148602a82e50a4115ee2a9857b07e61542383ca590d211c160ae82d88e0325044a4411b82361c02381c49107530d341ef838d068e18f21a6c49107ea1aa431e834d075110b6216897308b21e3a216c44d08591bde1f986f68437086c058446188c201bc0e681668e03041c01446ff85ca1dfa37ec3450c791bee15789f88d771aec3d243c780de043423383c68df31e2417288868def154c2bd89e309d51bd6082800280d7118c09a847900d5131e24884c680d701ac05846f38a46107a378c6b90a8d14a619e8528839f073c19344bf854a2e0c10184bf0bea1bbe070811e8dd70e4c13e46e98dae1b72254c30914ea126c0ba84a888b72db40e840f788b603da373c08d092a068203dc18b00f509360f5824c84930c442b7864b00c2092431846e58b4e097a371c49116f91b865d785d68dbf106436343ad839602c2001c0030759175e00185d68803000c20043ff80060ffa365c0030d951a6e001869a859f000c16744178006105a31ec0030c79011e00180468563000c15841e9800607a2252c0030949071600181c4812b000c04a40ab800602aa36ec00314390c5e0018316829f000c0a746db800629a236bc00313411b560018a5c8d93000c53046c78006297a119c00304651ae60018a3e834f000c0d345a78006169a277c00309dd01d600180748163000c05846ad80062dba014c00300511aa60018b6483ef000c31781f7015d093e1838aa0845f093c117827f0835099604682648d13120434442fb847e27ac1454287850e0bec0bc4287872a14541c441458bc205142a580ed890e0e5414380ed0791028600183ff014200a2353c55106bf000c1af46a588be17ea34bc0ff0bd3000c526426b800607ec51f84cf0801017618a87f680b70d1c2d6405985f6061202bc003022a299200fc2e50cd9005624685e88007000c02b86ad09fa1b1a001c8ad0e5e0b9402c8aa90d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x15542318161063e0c3c2b98373066e083a047c1d7133100fe1a182228037005400d8ba501fe151c0fd810f005200fc00d854703f62e942e2808f17220452047c01b099e171402ac0bd044500fe00a801b174a03fc2a381fb0b8a043c2f984791722028200dc01b002a0b0c350810f029e01542f482228037006c01f82bd03fe0054087814f0af2155402a8573066d00fe00a810f029e0d6c23181ff002a043c0a784cf004e01bc02a85e9066600fa00dc01500de006c01cc71d044d006e5c185430a9e0054087814f099e009c2bc806f0aaa07b42f483350666006c01c803f87020f9c35c403982c20c7a00dc4cf004e0d9a00ac0390d4213ec01c86a1002a006a01cc03903fe13ec00d803903fe005600a82228073006c2d285551706153c2a485430a9a0a9c0ea848f01c601a42a38296803700e4160801b0bea00ec0ff820303f62e44278873c803700e416082a9007607fc10186c90bea006c18f8351038e13ec02a83970726024c4ad401b80722e9400d813d05820aa401d81ff0a9e17d40fd82b50ce2091401f821d06a2060425783df079a0d3c144822502a100fe01c801b0582153c235872b06a20e2a00dc03b03f607fc1018039174a0b042fa86c9055200fc1ad84fb0a9a04e400d86db0ba100fe2a6803f172213c4393403f89f619c435c4039807200fc081830d03ba023a081c03b007200fc0818107022a046401d81ff09f504660ff81fb17220c4c10180a0822b08842e7831e821708941c04107807607ec1018039007e040c083831303fe2e4405084fa820f00e42b8803b057a088416a40a18a46130a01fc03b03fe00e401f819503f60af41f080a117220c4c08382d90a7e0812083c2210075028601d822105a500fe01f82cd049900fe08380390076104c208824d007e14f405040bd87260f2a050c20303fe155427d85890dd61bc201fc039007e00ec15e813b00ad00fe01c803b057a15c401f83e100af088416c403f807607fc28d8222807300e401f803b03fe07ec02b82bd0aaa15cc1268343014213c41ac40a1864202842bf833680ab133c02a40a1892a0c7c0cd83ba807300ec0ff81fb007e015c10184a5007213ec050839702fd028601f803b03fe07ec02b810302720d6c05084ad0875028627d84cf06b60dcc05e83fa807300fc01c803b03fe07ec02b835b0142042c27d83970ba1028624481ff02060af405084fa81cb142c28640a1840607ec2aa826b085e028202ac37107960a0434b4039807607fc27d85550076080c0fd84a5057a00fc081835f0af2154427781ff06ce0d6c18f81f50072078c21d403986a20dcc1bc8039044500fe01d82bd03f6080c2aa803f022a047c07280e10ae60154200811b09a60c1427484af06d5015601f803b057a080c08a811f01c215cc0fd81ff0aaa08242be86ef060a038c274819d0aaa15cc2be80e30996023c1878307069e03c40f8820f067a046402a82e30f2219f433d80b316d6103420c420f8446026613e823301320eda104c03f022a03c41a7803b03f607fc1048b9109e2083a104c03b069e07fc18f85ad0c820ca208dc3870b0a12bc14a4115807e00ec15e81fb03fe15543b3810702360d1408a838d0c0215cc2c28581070e15442678428822b00fc2b98411020e00ec0fd811b0ece0af40ff8203022a15ec19c84af075d04562aa81150afa1a9c2144115870e15fc08a8550817b0e4c111408f84de0c7a01fc03b057a07ec0ff8203094a00fc047811f07c212fc0708519060e0bdc0ce8209017a14041e9420981c203c43c8867d0166088c0bc8a330a7e17441c182090b9a14144a88b9b13290bde047803b088a00fc101811f01c2146418381ff097e0af41f081fb094a03c41b4824d02f206743c8867d01660bdc104c37b09fa08244aa437b929a140427e884685ef0bdc4e5836d8a0a217a17bc6690066142424b84430a7e0dc41c185cd0a0a1c3c39142158d7a24ea104cb9b1331023e01d820303f61294083811b068a117417b835b0c02161419384e116f6085201fc03b040607ec1c3858505ee07fc15e83e1011e0824126803f09f508261c384a5023e03840128585095a10ec58f836106ca088c13e803904120d9e278869e811f0e1c01d81fb0b0a0bdc101811f0afe07fc2aa808f052a10bc071803b03fe0dcc1bc84d3171e088a047c3870b0a0dcc1bc8367015a023c1b6436781e219041b3436d877a088a1b3c4450653148c10742f7820e046c1a28a0a851312ac02a8b31169e13745a5424d807607fc111c2230a0213fc27e88188447088c4258507125d088e28185051039083e27d868d0b9506b6391875a833b1a642808505139104663c880330cfa199405984d9081a255208ac4cf09f500ee08a806d0bae00ea026c96b087a191c24c898a8077083c2aa82c3170615242a1854d054e151c08a803b065201a42a780f106ce0dfc111837d06ee0db417b833b027a0e0c126811904ce09840ce819b0332139c026814d895e0f32026c34f0956053402681ad12d610f4323898b12262592026cb591696013459f41ad86f6015436882e3035a2d242958b40829b12ac5998b5f029a2ce2126c3870a4a16141c6420f8e9a04645c185430ea20d3c2358547027a155416185490a9a0a9c08a803b00d201b42a7836704460df41bb836d0676083c1cb8391049a147c0498a6d0162) (ReplayFast.packedGroup 6 0x239446f87d5117217fc0ed84c4861f0bd416a82a485eb0c3c0b982e105e90c3e18782a5002a0ca4198c23f0ff202f431b82010dd10c3e00a830f06620cd417084fd0e810cd627e874686630a6c18780150b920ca433d8b6b06620b8427e82888663172433e80d9053613f445c88e511be23343ea817509650c3e15285a5091a15e42d58321039e14dc03a81a7083d0a6e00a829b05ff1d3c0b942f5802a17b214dc2a50536005417a82e105fd0bd6152829b028a04f214dc01505360b8433682a505360b8c17a858b05660a9414d82e105c60bd400a84fd10e21d0418742f58b1618b417a8660853705cc15283310b160acc00a84fd10d21f5414d88cd0e8e03ec2e4867d0c2202cc15d84d709810cc62c582f502e50ca609e82e105b904f627e813c861f0c2408dc669023600ca182c49108ce0ea2180c60508ca0aca17fc4fd0a0a05143fd42438486192217bc17102f10b561a482d485eb12342bc85ab0a6e047a16ec4fd0a0a1fea16ac5a516e21392167c1db0bb105161ca828b05f6152c0a242c18c6e1b5a159c3950a3612bc2e142898f96225444e84a9056629d4144887083171f2c44a887d113a114c347849b0966062c25d42a5802a07ec151429b853e1cda0fac3830ccd07a610c8a3c82bf07a407b401d803a0bc416e8039044501561728776807301bc01c401d82be01540af82c1053624a4111801d08b211343bb81f51241007600e815f05820a6c11187d9002a21cc2e4883f0cfa098413387f9047a05ec114890505c20b9427982f5117a1ddc183817506a20c7c49282cf04f206c214dc22302be007400a82c104120a9c41f84ff04c21fe411e861505ca006c23381f50c3e1afc4bc84ab083606142268b34852b1fd4172875483eb01bc01c80db14ee112c133415f85820074111815f03ea113414a806f044e140c27e883f04c2248c11e80c90c3e09aa14ac15f03ea116400d41f58582059e28184fd12550246048826682bf0a5c2e4867d02f6057c00e82c10a0613f4111883f0fb61fe413082a5045208f417282f509e60a5400d817102ea0c1c0fa835107e60b3c0a6415f802a0a8a0aac4ff117900760af82dd002a0b0400e84450e021cbc03782e10ca20a6c0b3844b04ce088a00ec2d502be0b04111883f0412099c3fc807904c2007411481550b9201520aac67d0d0a128c0bd80b3090213cc183831f037612f417b891d02aa1f6217bc4ff07561fac260895082bf0b040af80938a0613f4049415f85aa0b04111883f052e140c27e815f0ff2172448f87db120e19f407d86110166244426b85a085bb0b3416ac015054d07ee17081fa854f0a8c15342c381f6052a0d7c06f08d21cec0b781af0cea058c18986ad0d890b0616085a504460c840e7832706260b0a166c2e500350b0e0d386e4858318b400a82bd8eca0aa627e8714854f229c27f8872852b0a5414b42878506089a116c421045902f626780bc80b70fd402d40b78ac602da0f4c1e9059106fe00a84ea818b03140df4249849226720a2c2870289064607d8190854b13f430a42a38a0619ca14bc50309fa24f2140c55305010a560fd84fd05461852144c3070a121c92140c5790c3109f63bb87d9045e2482094c12901dd09de1f8845f0d9509c60e1832683630fcc2fb81b102990496092816e84df1c5c2fd860106660e6a135c3f108be15c409a8a32849b0c3413a415b844e056c18f424b8b9219bc38442458386059a120c87d17362252117c44f0a6108562bc86a6803b007430a40ef8aba177a066c2330779024604880cd0701016616e805901dd05b61c8816c841f1474058420982be13fc4944205874a12e203bc4f900ed07ae2bb81eb045d080e49a8503137907fe4c7895283f7140c27e88be83eb13f41cf41ed83da23642b388f683db15a42b5898083c712543354139823204e20eec8b710a9075e1ff8391095e295a0eac5630ac225d20d6c97b12a618a44d74195843a16741da418392a611544d741818b6a21620bfc5f706e617ea0b6c3430cfd057e4d68503125505460898ba4829f150432f413f8aba156c4ba413d8a0a202209dc4fd023214142298826827326b42808840821f043c0d6411f872a174208dc4970a121b4a08cc50509fa210a087c72309fa1d52083c4fd0a0a1f12069c0d30161038e0718915122d040e2a0853f067503fe01f8214815b02b429140e392c623f44af40a1866a174204cc4fd0a0624ea02ac677139500fe27f84fd1261006e32e84ff0d69005600a801b039e175a00dc01b0e86005201dc6fd0215006e01d81ff09f600542d186e1002a168c00d86390bad006e00a803b146e28d413881ff03f62e4400d8015146a00ec0ff81fb146e2e44101862b099e015200dc24d0a5e006c28084fd0eaa2044412883710820cc43e0401b80361c4c391401b8eb61f1440a882710860cc441d4015803618b400a401b802a006c0af84fb0037005400d803f0c6209041d68898812724ac229891e807f006c00a824b099e009c087803f012615cc2cf4093807e024c00d80150b8e01bc04c813f03961b5a04cc2a505fe0c04120863504ee05b201fc01b002a092c26785c706b602641cb803f07f5026600d8015054a092c01285f5145e171c0878183060a0c0413f80a1068617a404c40a18036171c1114093803617d400a824b145e171c1528579021e)) (q (ReplayFast.packedGroup 6 0x774219803d0b5e0adc38d89de80bb18b4055800302860b1417584410b7e0f1c069824f05e20404088814300ba147c174806f00c2024402684ab16aa019c588409188ce187c137823b0c610176178869b00ba119c037834501420a2404840d380060672057c585064502ae310809380060262030c09305920d6c014405d8202044431e84170d8e07ba01ec2ab063216ba001c01500060b74001803d009f0b94087403d802a18b4001803d027601ac01e850509fa0174001804f10be172433e80b30a0a13f408382dd10661d14413404f80c20c5427d851d015d00f6001803d009e141427e8119089a20ca027c003007a141427e805d0286013c0a980d30b9202ac1558833051a20ea055c5c90cfa036428280ab01b620d4416880f094211ca06dc559057e033e1678032809f0174001804f04460c0427d40ab8f7e1ee435887bb0d5e02aa057c0b103960c7a027c56f146e0c5437b801d019e013c0ad82190e0502ae2e48685090219ec5b5855901461274304830b0bb212e40c6826880bb1aac1e3800300ba156427e850505ba04ec41385c90cfa02bc26b84d50155017602e800301a713f41b640af8cca02cc204840d0a5a1dc2049c2ad03d100f628d83f108be2e7c0a88553026a15c40af801d0dee00f41358577037d021e1ca85d10a9612bc2f0406d80ea130a02dc0d10e65013e18f816102ba0cbc36f82d680970d1420b401b830e075c0144003802a000c00d804b0ae2016c0278495011a008414781f9040208840d2835504ea296c0ab81230c36105c4ad836f072228c202dc06f08c60912025c01b002a012c02781a50cda0b94330404f802a016a025c01b00060bc4355809b0386012c147806d034d012e183806f09fa140c14b809302ce248c05b891e8037000c00a804b05e2013c00d806909fa03e41e9824b0cfa1a1430880b30902021c336887d113a090420683f90a51021e27e83d305ca1e6c3c0891109ae24da034c1cf0b4a0c8418980b08037036c0348221003501a623c85a704cd013e1788003002a17e403484fd01f211442ba867d01661d8c172888b009e21f2034c2f10bf2012c0018015058a050c12b84fd16ce15d433e867b0d0a02cc06c8b6b0902021c034866d05ce222c44e88b50f96062c08d861707d6013c24e838501de03cc0da4069816613f403484cd0156135c15c840c815702cc308866509b224dc15b8405043d021e4b189451296127405181db097501a64bf87f10e8a2562025c003002a0074110804b0036016e16682a280970bc400a84fd0a060a5c151891f0fb60b0c491401b8ae2005453b86fb10a1000e00d8003015e0d2402d860503f6078a001c01b009606a40668069088a0dcc1bf837908ba021c11382190926000c1338a7304c2066c0d3831e810f07e41788493002a1aa4001811506260c34043814d036206640694087860e1484019829680d3006c24980690ae204b41f88a4106ee0d841a28105087e105c133822703360702034c01b019a012c249806901560864070814f044d01a600d804b03f202aa025c087040201a41a581170095038601182ad0432293a055c70b015503360378a0708ce194c1a5834507ee090c36a401b8036093c00a80cd04ce12dc04580e106fe086c11340e19762190c10940cd89220d2428d81f90402000c08a8313019a0214058401b85e206a400a801d03f20804110801b090a047415780e10ae229c2070c48507e605fc070814c8037007410081f905e206a400d83f108ba12b40e2401b83520074112821505e200542fc8521021611142ba8685090213f4281816700362eb43ed410b85e2007411280090bf20854110820103f207c40858265067a080c14d8307048e04541ef420389b2133427e820282170bc42fc801d040207e40f885530b0a0d44193830706260c342d382db04c609d4354810b067a1a2c26584d90537198c2378b6b0d061644216857482170054085838f08060d7210ac01d040207e4178846704d603a614480e902631aa42f540e98aa616141a8840f082a2ebc186816b0c4e03a41688131042a09d2144c467040207e4132858506a22ebc0d3862684cb1aa41c6424f89220d2403784670c420e3402d8101069a090e20b86b683531aac140883f08ca122c00a851b06922ec410983b10352188a0fdc05b092a0d245d8821303f6045c132823d0d5107ee0fc82010dea105a0fbc0150211071e1c98343099e28c20d2c08d04ce0a3c11c813d069219fc0fb8393063904f60468267092a04f40d241098552042415181fb02130ca405c80838386020c24a808d0342042418f4083838613b2036c06d010504f60e3828f047202c2057c37306f202ba084c5a9051d022608480888107020c1f140b9802a02e42d184fd0dc21c5205cc13d05c202e427e88b4827b04f451b824282e70e5438b413d827a090c2a986e3054904f609e824302e6168c27e88df11ca22e446687d510d205d41908191049d05ce121817309fa0a9425388d71172233439f87d510d21d141f588f5053e195a121c0b909fa240209ec2a504ae0aa205cc01505fe005409e82e1061e0a9417a829b09fa14143fd82890d261c5444e87cb112a02e425485c910e211143108bb10a9e090c1a6413d861e0a9417a84fd027a2394226851b11ad04f61528335066204f219ac5c90d0a120427e830f0536) (q (ReplayFast.packedGroup 6 0x23203fc0bb00fd033638681ec8197024445940c38006196205ec0dd0d22135452c40b7816e227203cc30700d701e403540b789fa226a05ac3090fb902b605684670bb902b6233809e8157026c3b540a1802a175204fc0150137000c15e4099850602c2049c4fd11fd001e00388ef112622a2048c089114d023e1c1828a80fb01f40618602811b14d405a81f28113000c0844087842e0652042c8cb116501e62d7823f017a0ac4181406b847e1c9417d8273083a01a6056862680cf26fc27e89d4803f147c14280c90de5004624e801e800f000c3b24005879e136c00382110022001411b835680cb000c32d406191fe0424476405787de12842cc4055800607da019c0330d3a25f2028c1df002a081a027c5e50a9a0a2a01bc3eb0ac21274223860900c2292434886930d2a02cc25884810c5210ac25d8037013e0d4c1a040338d3a023a001c015000500860658626803f215c226852713b5006e01985fe800701a400d806b0042000c35d801f059a0a9a00fc003009e13d400f87a2809f013c178801b00a2146c09e4051800601942ac80990a36028433c81c90bc6092c1f4867d0cf61a140598b6b09021034294808680672e845cd402181fe006c035804f0036146c010813d03b9008628d81dd000626bc3d387ed037a060c2b885bd0bce015c1fc808480370084316801b0042050c00182c500aa019c4d689790e5a24bc4e486c112a20bc4528857507d61afc4e58857006619f44ed85d901de09ec1e280b307ae06ac06b805080cf015400d802100ce000c17884ff1265019e21380030412000c0ea806f00ce1c04223895280cf1274001806701360c1c53d80b707a9019e001807900ce02244a740558042013c066801b0042013c02a801d01fd0156233806f03f20804074401b804218b402780210036015203cc85300cd0156010804f049e000c03782f100aa25e445387eb1392254416189ca80ab000c03c897b12fa17e4380805509ea25da03cc00300f21c0403389cc80f3206c0018079139a255401e8a7e80f3206c00180670aea19f4059805500f2022444d87450fc902261f58093093a04a203cc94901c6215a02ac0030aea19ec5b585bd00aa047c08d854b0a7e0222033c9af11521fb44a989bf01f628b430e86288037125404682f10386026c03382670c5e068418681f901fa006a02ac69d00f202aa010c0690122013c00182f10042026402a8761019e25ea02ac00300a9026644d879905ca26ba02ac0db00ca017437c85c901321274342868900a9017627f89308043023424a81a50042017406940db8d762722069c221022a0b4c07381a2819f113c3d3409185e20244001806501fe000c35d87610b921a14240820909fe09f2048c2f1000602441a7867900ca033c4d7897b0fda1e9c32a81ac819f000c37c814b01410246178800300ca024435d87610df2092c33d868516d6120406782b301a626a43d085310fd1034e51684f51355033e3b08521010e02ae48d89a8812326bc4bd87ed0f4e27244df822f0c4a28b2027c0910c5a013c0ce40a18dfe21e2048c13905e20242049c559093a052c3ab85d881230674048806b009f000c14a804f0a02229a048c19d0006024c0484099914e22ac04bc88710a6228a049c003012614044e54093800604fc28085070d7e1cb43948979137a113401985b70bb2276c13d8517035608c2048c84b109e20bc429884681130c1c0424087810e0b943e485951121021e3c987a10bfe076c25a406580ca22aa03cc5750cfa036403c869d019d01e64be87ef121e07944cc404f809e067202ac055126101963d482e5139900f63f7803d1155016628789c6807b03ec4aa400380b21694196803d002a000c03284fd07a10196001805901a61694190830d064e06ec18380150ba6019427e891880cb016c27e87f280b7016c2d081f104ce098403c8229032616cc279405b8c1e184c04b847b09e6064c114807904c5016602c800303b90166001809900b2016c001803d010d0166032800300b20674044809900af0c4c2de83f90ae205e4058859b01d6015c25b4089833a16f41fc8571013202160bc859b01d60b5a02cc2f100b600f40328003013201640ce831f062608cc0588085046901662d680150242148c402819d0ae2074431b84b70402088420b86c707fa04dc02c4065812600f402d80650006021a032c08900ca0c5418f40658006026401e8065095e0e5424385e1079215042a5854f01ce03b416b408985e200f42d6800300ca12bc04c85230da5019602d803d0006019404c8087802a04f40ce406588d60d3c00a812101ea019417884aa80cb192c0268b2280b7000c02d81dc80bb098c13381df0499016e01e800300ba024c043805b060e0c5428d80650d2a120427e89b50f6a277c4c3822f0fe50196026806509fa277a02dc491063e16b40e885a700b5021e2a984c7028a092418040658bfa164202ec003007a026400a81a5033900f601e846100ba00f40e680150d5606ba01ec2f100ba01ac0018089007a13f44da403d802a000c0a182c505d6034c128806f088216fc24f860709fa02640ee89df130e1b044ea803d0b7a127405b833f12320c2c0438065052212ac58540898006163a033c1c3011101863838608807b13340018961136a22cc360898707d6159c361863f08fa108c48c82ab033a) (ReplayFast.packedGroup 6 0x14c000826d13da02a4507801f14020e8c50285550196161c2a9846308d203040cf88cb00aa011a00fc017000a282400c89f300a6000413689ed0152283c2c385830aa6007c5018369141a05a426484370d81007e00b8005141200644f98053000209b40548a0f018e0f041ee80290c7627fc01585151425005e0008005141214ac5098583019e2ebc2c180750641002e0028587003e002c1b98021141a008c1dc400b8002002c024801f13c200940028a090aa600b40fc802f07420e9c00b8095140900be00f800514120004063800b13c20124012801913e609b4149860d08da00b4131806300e60efc50984e7140900b62aa885d0112212a012c25104aa01444fb4023819e000c4f08005141200042a9852b1426139c13189f704aa14e431680311089008600580cf0aa6007c2c1855502ca098c5d781a70641007e067801f000a28240218a05077e002c0248001003227cc136858301420974011806307420082011c01913e6002c0028049003e028412e89f703b2000450480c709ea017a010c2710042003a00fc00b00920944058400b8032089a000c0010b0609c40674001800200144fd8019152e029c06d801f0b720e142a98555044e0114428885b01be298c2888a4a8003033c0028ac913f6006454b80a701b600bc0058a390aa615540018001004a02bc05c8023007a011c05d82c705c22534451400b9452007c2dd81b30016161c2a98189034601c42a2802d00fe094455e83a1158a0ccc0be8475032e2b4404683c3014a18cc55d40018b0609c400185530aaa000405c86808003000c51c85530002233a017ca39019e010402c80248003000c00040258026154c2aa84fd0109004e2a9847712a500064fd802f000a029c00c8a9700020b2c2108a4b0282019c01280d50416004c1a9835d158101662c182708083160c1388553015e000c2aa8041017200f2020c00513f6029c00f85b907b6006454b85830aa615540018001044e02e4210804100ca0284190862d04ba0c1c0268aab129a074a023c5530aaa032c4a880fb0fd5008e2248034803f155402c40198442000c064801f04c2160c067845b0642003c0e58019004601b40c0803180f615540fb8b9c803f088400180c90a66160c0238099003e021c01840b1819e02862c1800f04e2273a018c0cf075a003a00fc0c90a6e007c20f8030813303241308583015e116c190800f0032085c34380a080b3009c1154047811a28a450f8253144900c61748ad51522094c55b4005808e160c37e8031000a0a1c1194047800a00c41f28287016100c62c18320800b00c41b78a010aaa009c1b28ad904422a6c002804715c100c62c183270642034404c80470b06000c2aa8027064e03441908537034e037418b841f07420d9401882e903ee030c02c80e5137500c656a8a13154e2bac05f8031031e0cac27e8734808f160c02340dd819e160c31686fc81b7155401340d780de033a026c70103fd00ce02680550065033e2aa809b804e026c2ee405980b2144c28589ca80b301644e140c589360fb406e403b8076177205ec73b024902be3a1809e815b033c45e4091802a009c056407d85ba1fd42808090805300a403e40a980520312009c0290025029601481b88147165c25740a1843a03240f38812813b27343f689af09522432049c309054215941f5849d0146111c05e406b89fa265a025c311009601aa046c08d04b2096c555408d94fa09545404081804e177203bc565036d01a615a80a080970c4435187250102083a014c015000600a40fb86ed05c21b6201dc015004d00a639c84fd0e61009e01382df05c60282013c02705ca000c04988ee804f050c04d80a0800f000c00381f7001b146c07f400780120054001800680130024505851b08ba17c438f800d073a04042c283f1028e17bc5cf800300720c9c20b8b8106b6040c21f400d8012146c38f8029004e0032014c00904ee0024505835b0b0a03dc22e851b0076000c01c400d89a20032004c029009600245cf851b0006161419382790042072c3518239014a0c6a025c04b015e00a61a283f10bde154c5208b7d020200a40048b9f0a3608f403486b280970d141f885ef173e146c13c835114820404131826703be00a2006c23d01ad00265cf851b0012007403b4009801a0d141f885ef00121b740ef835102610026004834507e217bc22e855300960784014863d026602740b5404b973e1174046804b026604040c28992801b003403780da801b0d840068311001a15b41f8845d0872164c2a981eb04c100365cf851b000600340548345001a03841a2863d04760982070c3f10bde000c13085a902ee09fc18d823b14de00a2006c361068a0384071800d0266105a071c6a50c9a12b2070c3450202105a06dc34503f20fc42f7814881532db405481a704bd035e1cc83ca813b0d8c1ba809c814b083c05240d3948e08b44c540cf89fe140c47640bb90ce03ec3e940b3816602ec04f40b3802a000c067844d0165033e00181f7002a28ea059c0b705c202ca05dc0030e9102ce47381f711c501ee40181f7101500de27f80370022019a01bc07b00220624177850f145a13f4348869502f602cc06c848103ca08bc01b80bb12a6265c0568172817713f400886cc80f7004401f4037893a111c1f58037081601ec25d408d87e62ec4137402d805a)))) (q (q (ReplayFast.packedGroup 5 0x19b2000c001005618b4014400180560ad404d819d005e002c4d78001139a003c4bd849d001a243400188ef016a193c04e81710d2a070c08686e70902254c0268205126100be007897b135e00344868001139a00c43f680371391003e0018001001a23bc007809d00160fe4033800d121a00044e689c9007e143c0ee82f700ed003e006890d0002273447783090aca26bc015829f00622e7c0058953018a29d41f684cb0d2205ec06c84f30cce08a426f838307962712006c02f00760054367803d0aae23bc0058001139a0104006843512a60fb400089af11520a744e6856513920674007858d0d22036410f86670996023a020c5a5175e1b5c0b1403d833a077400a88a912f6000400188ef053a00bc1a3803d0d560a043f68953025618b43d3403d801608fc00089cd0ac626bc019850907120e0c2d884cb00ad00d6392823f058100ce1f78609025e1a440b880d903ea013a000c19d0002012c0ee4001800226bc00fc62d005900064e4801f0002017200fc0151152243414f85a30aee002c00f87ed02ea03fc192895303221c44179401f8b4615dc00f80fe8063067407f80310136000c041403182da07f2017c19d03ba051407f402d802a026a015c015115100a615a809a804b123400c4001800223ca011c001084900860008b7c803f00045b94019800216aa00bc019002e027a00cc0690102005e00b800305aa006402a851b015e0b84008401780321884089801700f900660ce8017800212445be83050c42044c16a80030a36005c0ee80550e9e004200bc2d50a36000c00b83490c42044c2488467071a152c1f4823d0d660f2c28483830066002c00c80d308e211fc34a858d09c6277a00cc00b00aa0044238847f0d2a1ecc17c401191e223b4471801111a5005e04886048027121c005c013000607dc005401380d6268a007c50f00cd002e00a88da8003035c00040058176231a000c001000a002c00c8227019e07c40538143045616fc220858306420c1c31685550006003c02a871900aa154c05780030aaa004c17080b710f222ac229894c8027154c0578651129a23c2007c58306420c1c138814300ce0bb4175829d09fa004c15d860f16d619143a189cc800300140058001014e155401380650456170430585050531002e00c85330a7615544f9801700162794067800f02b2279c16c80208017033c005801f002e00644f985330a761554382815d13ce008616580608017005c0058a010aa62834203803512c21084059401f81e2005c0058a01000200644f9826d00a6001450489ed0152283c00f83a3140a00841c0848302d1008600580f1002e0014504801913e6) (ReplayFast.packedGroup 4 0xfc0dd81bd0016049c01c859b11490106001800c8043004c010400b8766002a01fc395001500f61fc800a8077032c002c4fd000300140004039800a177201bc005010900c60028066805f001407f402b800a0672014c005130d009e00287f2804700144da401d800a277a008c0051231003600288fe801300144b0400783ba001600a802700220b8405580050c5a02da002c01105c2032c0578055001a025c01181890012007401482010006009c00882e1015601bc2318005000e02f2004c00900530044170807c8013004417080270156095c05b801700aa002422980af001a008c0c4866d00aa032c45182fd129a01e443740118046015400180af013e01bc0c488ed00520044231800502de1cec015801710a2140401c88028057000c02a80ac805318b404f40238006015401187d30046000c02a88ed0a02200c0018055013e23b4041815480470b84011802909fe032a014c2e1004e02ac0018055019621cc04185010fe9008e17080550f91006e24a8022801f0ebc005400d802a22aa004c01510f100160e680050012005c1114005802a070c05c88bb002a070c05c80af0376003432888c711e200142ac801b001623b41fc85d909fe125c17f85e111790036057855f05c221e44558453114e176424b849b09fe002c43983f90bc2)) (q (ReplayFast.packedGroup 2 0x4c00e80290046024c008803505160bec2a580a3001d002e00e8579004a008c04980110066142401a400380061d0c0164003803e001400e802b000e071c0118003047e18dc351808b0dd1000e00a80030056001c00580830279002e01580050006003400a803b00220c240038027006e12a402d8013007a) (q (ReplayFast.packedGroup 1 0x24014802b07d6009401182f10042168c025801b019a003424c8011004e0834018400b8006000400280090056010401480070af2002c0098019007e) (ReplayFast.packedGroup 0 0x8017005d00060178001000e15e400280030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19160 : (runProg 6 (evenMask 217) (s19160,get4 s19160 0) p19160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h54 h64 h69 h79 h84 h88 h94 h96 h100 h103 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s19160 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5214,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z902 84),Z5998,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u121 Z2128 121),Z3519⟩,⟨⟨Z287,Z5381,Z287,Z287⟩,⟨(R u71 Z1171 71),(R Z6358 u88 88),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2346,Z3861⟩,⟨⟨Z470,(R Z5507 u120 120),Z470,Z470⟩,⟨(R Z1496 u94 94),Z6708,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u62 (R u54 Z2787 54) 62),Z4518⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5809 u115 115) u124 124),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R u100 Z1866 100),(R u126 Z3198 126),(R Z4865 u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5268,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6048,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z2189,Z3593⟩,⟨⟨(R u7 Z308 7),Z5402,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),Z6432,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2413,Z4014⟩,⟨⟨Z489,(R Z5719 u114 114),Z489,Z489⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),Z7155,(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96)⟩,(R (R (R Z2874 u103 103) u115 115) u120 120),(R Z4650 u114 114)⟩,⟨⟨(R Z702 u94 94),Z5834,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1924,(R u126 Z3293 126),(R (R Z4889 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5292 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1064,Z6172,Z1064,Z1064⟩,Z2240,Z3708⟩,⟨⟨(R u7 Z341 7),Z5464,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6506 u88 88),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2489,Z4118⟩,⟨⟨(R Z545 u79 79),(R Z5755 u114 114),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1735 u36 36),(R Z7584 u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2956 121),Z4741⟩,⟨⟨(R Z782 u32 32),(R (R Z5856 u114 114) u115 115),(R Z782 u32 32),(R Z782 u32 32)⟩,(R u7 Z1984 7),Z3357,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5312 u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z6248,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,(R u100 Z2273 100),Z3763⟩,⟨⟨(R u65 Z418 65),(R Z5486 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1398 28),Z6626,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2735,Z4314⟩,⟨⟨Z585,(R (R Z5786 u120 120) u124 124),Z585,Z585⟩,(R u116 (R u100 Z1847 100) 116),(R u57 Z3029 57),Z4784⟩,⟨⟨(R u65 Z845 65),Z5954,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u100 Z2067 100),Z3446,(R Z5019 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5219 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,Z6010,Z917,Z917⟩,(R (R Z2157 u46 46) u58 58),Z3548⟩,⟨⟨Z291,(R Z5385 u115 115),Z291,Z291⟩,⟨(R Z1177 u88 88),Z6380,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u126 Z2384 126),Z3868⟩,⟨⟨Z477,Z5542,Z477,Z477⟩,⟨Z1566,Z6761,Z1566,Z1566⟩,Z2825,Z4562⟩,⟨⟨Z652,(R Z5815 u120 120),Z652,Z652⟩,Z1893,(R u126 (R (R Z3210 u94 94) u118 118) 126),(R Z4870 u114 114)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5275 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1023,(R Z6058 u88 88),Z1023,Z1023⟩,Z2207,Z3633⟩,⟨⟨(R u7 Z317 7),(R (R Z5406 u114 114) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),Z6448,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2449 u79 79) u103 103),(R Z4038 u120 120)⟩,⟨⟨Z493,(R Z5732 u114 114),Z493,Z493⟩,⟨Z1659,Z7224,Z1659,Z1659⟩,(R u54 Z2882 54),(R (R Z4681 u114 114) u120 120)⟩,⟨⟨(R u7 Z710 7),(R (R Z5838 u114 114) u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1931,Z3319,(R Z4893 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5299 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u69 69),Z6188,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2245,Z3716⟩,⟨⟨(R u71 Z361 71),(R Z5468 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1347 28),(R Z6514 u88 88),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2506,(R Z4242 u120 120)⟩,⟨⟨(R u28 Z549 28),(R Z5768 u114 114),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1749 100),Z7623,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2960 121),(R Z4749 u124 124)⟩,⟨⟨(R u96 Z800 96),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u96 Z800 96),(R u96 Z800 96)⟩,(R u7 Z1992 7),Z3382,(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5324 u120 120),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1129,Z6272,Z1129,Z1129⟩,(R u100 Z2286 100),Z3787⟩,⟨⟨(R u65 Z427 65),(R (R Z5494 u114 114) u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),Z6638,(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,Z2764,Z4338⟩,⟨⟨(R Z595 u92 92),(R Z5793 u120 120),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u116 (R u100 Z1852 100) 116),(R u57 Z3033 57),(R Z4796 u120 120)⟩,⟨⟨(R u65 Z853 65),Z5966,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2083,Z3456,(R (R Z5042 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5229 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),Z6020,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2175,Z3564⟩,⟨⟨(R Z295 u69 69),(R Z5391 u114 114),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1204 u20 20) u32 32),Z6398,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,(R u126 Z2391 126),Z3882⟩,⟨⟨Z481,(R Z5577 u115 115),Z481,Z481⟩,⟨(R u96 Z1583 96),Z6882,(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2833,Z4594⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5820 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1902,(R (R Z3234 u61 61) u64 64),Z4876⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5281,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,Z6084,Z1044,Z1044⟩,Z2222,Z3651⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103),(R Z5412 u120 120),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103)⟩,⟨(R u121 Z1279 121),Z6472,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2453 u79 79) u103 103),Z4055⟩,⟨⟨Z522,(R (R Z5741 u114 114) u124 124),Z522,Z522⟩,⟨(R u65 Z1689 65),Z7287,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4687 u114 114) u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z5842 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1957,Z3326,(R Z4899 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5303 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z6212,Z1076,Z1076⟩,Z2252,Z3735⟩,⟨⟨(R u71 Z369 71),Z5472,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1386,(R Z6522 u88 88),Z1386,Z1386⟩,(R u121 Z2551 121),Z4274⟩,⟨⟨(R u28 Z556 28),(R (R Z5776 u114 114) u120 120),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1765,(R Z7714 u88 88),Z1765,Z1765⟩,(R u121 Z2964 121),Z4776⟩,⟨⟨(R Z806 u79 79),(R (R Z5864 u115 115) u124 124),(R Z806 u79 79),(R Z806 u79 79)⟩,(R u7 Z1997 7),Z3388,Z4957⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5337 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z6300,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2316 u46 46) u61 61),Z3833⟩,⟨⟨Z440,(R Z5498 u114 114),Z440,Z440⟩,⟨(R (R Z1469 u30 30) u61 61),Z6664,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2770 u118 118),Z4354⟩,⟨⟨Z599,(R Z5800 u124 124),Z599,Z599⟩,(R u100 Z1857 100),(R u121 Z3060 121),Z4809⟩,⟨⟨Z864,Z5974,Z864,Z864⟩,(R u121 Z2112 121),Z3488,(R (R Z5048 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5262 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),Z6036,(R u84 Z945 84),(R u84 Z945 84)⟩,Z2185,Z3583⟩,⟨⟨(R u7 Z303 7),Z5396,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z6408 u88 88),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,Z2402,Z3986⟩,⟨⟨Z485,(R (R Z5584 u120 120) u124 124),Z485,Z485⟩,⟨Z1592,Z7024,Z1592,Z1592⟩,Z2848,Z4618⟩,⟨⟨Z683,(R Z5827 u114 114),Z683,Z683⟩,(R (R Z1919 u69 69) u103 103),Z3258,(R Z4883 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5288,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1053,(R Z6126 u88 88),Z1053,Z1053⟩,Z2236,Z3689⟩,⟨⟨(R u7 Z337 7),(R Z5428 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1302 28),Z6492,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2475 u46 46) u64 64),Z4082⟩,⟨⟨(R Z540 u79 79),(R Z5748 u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u65 Z1704 65),Z7485,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2952 121),(R (R Z4723 u120 120) u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z5852 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1974 u118 118),Z3351,Z4923⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5308 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,Z6232,Z1082,Z1082⟩,Z2261,Z3758⟩,⟨⟨(R u1 Z392 1),(R Z5479 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1391 u92 92),Z6602,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2584 u52 52) u58 58),(R Z4291 u114 114)⟩,⟨⟨Z573,(R (R Z5780 u115 115) u120 120),Z573,Z573⟩,⟨(R Z1790 u36 36),Z7827,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z3019 57),Z4780⟩,⟨⟨(R u1 Z823 1),(R (R Z5869 u120 120) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2050,Z3425,(R Z5006 u114 114)⟩⟩,⟨⟨⟨Z247,(R Z5376 u114 114),Z247,Z247⟩,⟨(R u7 Z1148 7),Z6348,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2336,Z3854⟩,⟨⟨Z456,(R Z5502 u115 115),Z456,Z456⟩,⟨Z1485,Z6680,Z1485,Z1485⟩,(R u62 (R u54 Z2780 54) 62),Z4382⟩,⟨⟨Z620,(R (R Z5804 u114 114) u120 120),Z620,Z620⟩,(R u116 (R u100 Z1861 100) 116),(R u126 (R u121 Z3155 121) 126),(R Z4856 u120 120)⟩,⟨⟨(R u84 Z891 84),Z5984,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u121 Z2121 121),Z3503,Z5204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5216 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),Z6002,(R u84 Z904 84),(R u84 Z904 84)⟩,Z2140,Z3545⟩,⟨⟨Z288,Z5382,Z288,Z288⟩,⟨(R u71 Z1172 71),(R Z6360 u88 88),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2347,Z3862⟩,⟨⟨Z472,(R Z5508 u124 124),Z472,Z472⟩,⟨(R Z1497 u94 94),Z6731,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u62 (R u54 Z2789 54) 62),(R Z4546 u124 124)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5810 u115 115),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,Z1871,(R u126 Z3200 126),(R Z4866 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5270,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6052,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z2194,Z3595⟩,⟨⟨(R u7 Z311 7),(R (R Z5403 u114 114) u115 115),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u121 Z1265 121),Z6434,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2417,Z4018⟩,⟨⟨Z490,(R Z5722 u120 120),Z490,Z490⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z7167,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,(R (R (R Z2876 u103 103) u115 115) u120 120),(R Z4662 u120 120)⟩,⟨⟨(R Z703 u94 94),(R (R Z5835 u120 120) u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1925,(R u126 (R u96 Z3294 96) 126),(R Z4890 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5295 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1067,Z6178,Z1067,Z1067⟩,Z2241,Z3710⟩,⟨⟨(R u7 Z342 7),Z5465,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z6508 u88 88),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2495,Z4221⟩,⟨⟨Z546,(R Z5756 u115 115),Z546,Z546⟩,⟨(R u100 Z1739 100),Z7601,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u121 Z2957 121),(R Z4745 u114 114)⟩,⟨⟨(R u96 Z796 96),(R (R Z5857 u114 114) u120 120),(R u96 Z796 96),(R u96 Z796 96)⟩,(R u7 Z1986 7),Z3372,Z4933⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5317,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z6250 u88 88),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,(R u100 Z2277 100),Z3775⟩,⟨⟨(R u65 Z421 65),(R Z5488 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1404 28),Z6628,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2738,Z4326⟩,⟨⟨Z590,(R Z5787 u120 120),Z590,Z590⟩,(R u100 Z1848 100),(R u57 Z3030 57),Z4792⟩,⟨⟨(R u65 Z847 65),Z5956,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u100 Z2069 100),Z3451,(R Z5024 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5220 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z932,Z6012,Z932,Z932⟩,(R (R Z2159 u46 46) u58 58),Z3550⟩,⟨⟨Z292,(R Z5387 u120 120),Z292,Z292⟩,⟨Z1186,Z6382,Z1186,Z1186⟩,(R u126 Z2386 126),Z3875⟩,⟨⟨Z478,(R (R Z5574 u114 114) u120 120),Z478,Z478⟩,⟨Z1568,(R Z6836 u88 88),Z1568,Z1568⟩,Z2826,(R Z4582 u124 124)⟩,⟨⟨Z653,(R Z5816 u124 124),Z653,Z653⟩,Z1894,Z3211,(R Z4873 u120 120)⟩⟩,⟨⟨⟨Z35,Z5277,Z35,Z35⟩,⟨Z1028,(R Z6060 u88 88),Z1028,Z1028⟩,Z2210,Z3642⟩,⟨⟨(R u71 Z319 71),(R Z5407 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1274 121),(R Z6450 u88 88),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2450 u79 79),(R Z4042 u124 124)⟩,⟨⟨Z503,(R Z5735 u120 120),Z503,Z503⟩,⟨(R u1 Z1663 1),Z7261,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2888,(R (R Z4682 u114 114) u120 120)⟩,⟨⟨(R u7 Z713 7),(R Z5839 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u54 Z1936 54),Z3320,(R (R Z4895 u115 115) u120 120)⟩⟩,⟨⟨⟨Z87,(R (R Z5300 u114 114) u120 120),Z87,Z87⟩,⟨(R Z1073 u69 69),(R Z6190 u88 88),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2246,Z3719⟩,⟨⟨(R u71 Z362 71),Z5469,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1349 28),(R Z6516 u88 88),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2507,Z4254⟩,⟨⟨Z551,(R Z5771 u120 120),Z551,Z551⟩,⟨(R u100 Z1753 100),Z7627,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 Z2961 121),Z4769⟩,⟨⟨(R u96 Z801 96),(R (R Z5861 u114 114) u120 120),(R u96 Z801 96),(R u96 Z801 96)⟩,(R u7 Z1993 7),Z3384,(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z5326,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u7 Z1132 7),Z6276,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2291 u124 124),Z3821⟩,⟨⟨(R u65 Z430 65),(R Z5495 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z6650,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,(R Z2766 u118 118),(R Z4346 u114 114)⟩,⟨⟨(R Z596 u92 92),(R Z5794 u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u100 Z1853 100),(R u57 Z3034 57),(R Z4797 u124 124)⟩,⟨⟨(R u65 Z854 65),Z5968,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u57 Z2086 57),Z3469,(R (R Z5044 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5231,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),Z6026,(R Z941 u20 20),(R Z941 u20 20)⟩,Z2177,Z3569⟩,⟨⟨(R Z296 u69 69),Z5393,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1205 u20 20),Z6400,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u126 Z2393 126),Z3883⟩,⟨⟨Z482,(R (R Z5578 u115 115) u120 120),Z482,Z482⟩,⟨(R u96 Z1584 96),Z6955,(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2836,(R Z4602 u115 115)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5821 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1903,Z3247,(R Z4877 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5282 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,Z6092,Z1046,Z1046⟩,Z2224,Z3661⟩,⟨⟨Z334,(R (R Z5415 u120 120) u124 124),Z334,Z334⟩,⟨(R u121 Z1280 121),Z6476,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2454,Z4058⟩,⟨⟨Z523,(R Z5742 u114 114),Z523,Z523⟩,⟨(R u65 Z1692 65),Z7289,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2949 121),(R Z4706 u115 115)⟩,⟨⟨(R u7 Z720 7),(R Z5847 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1963,Z3328,Z4900⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5304 u115 115) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z6216,Z1077,Z1077⟩,Z2254,Z3737⟩,⟨⟨(R Z386 u88 88),(R Z5475 u114 114),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R Z1388 u92 92),(R Z6524 u88 88),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2556 u114 114) u115 115),Z4278⟩,⟨⟨(R u28 Z560 28),(R (R Z5777 u114 114) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1779,(R Z7727 u88 88),Z1779,Z1779⟩,(R u126 (R u121 Z2997 121) 126),Z4777⟩,⟨⟨Z811,(R Z5865 u115 115),Z811,Z811⟩,Z2030,Z3390,(R Z4960 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5367 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z6304,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2318 u46 46) u61 61),Z3835⟩,⟨⟨Z447,(R Z5499 u115 115),Z447,Z447⟩,⟨(R (R Z1470 u30 30) u61 61),Z6672,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2771,(R Z4358 u120 120)⟩,⟨⟨Z602,Z5801,Z602,Z602⟩,(R u116 (R u100 Z1858 100) 116),(R (R Z3069 u115 115) u124 124),(R Z4810 u120 120)⟩,⟨⟨Z873,Z5978,Z873,Z873⟩,(R u121 Z2115 121),Z3498,(R (R Z5054 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5264,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z948 84),Z6040,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2186,Z3585⟩,⟨⟨(R u7 Z304 7),(R Z5397 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,Z6418,Z1235,Z1235⟩,Z2404,Z3990⟩,⟨⟨Z486,(R Z5585 u120 120),Z486,Z486⟩,⟨(R Z1605 u79 79),Z7031,(R Z1605 u79 79),(R Z1605 u79 79)⟩,Z2851,Z4633⟩,⟨⟨Z689,(R Z5828 u115 115),Z689,Z689⟩,(R (R Z1920 u69 69) u103 103),Z3259,(R Z4886 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5289 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,Z6148,Z1054,Z1054⟩,Z2237,Z3691⟩,⟨⟨(R u7 Z338 7),Z5430,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6498 u88 88),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2477 u46 46) u64 64),Z4086⟩,⟨⟨(R Z541 u79 79),(R (R Z5750 u120 120) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1706,Z7508,Z1706,Z1706⟩,(R u121 Z2953 121),(R Z4730 u124 124)⟩,⟨⟨Z758,(R (R Z5853 u114 114) u115 115),Z758,Z758⟩,(R Z1975 u118 118),Z3352,Z4928⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5309,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,Z6236,Z1088,Z1088⟩,Z2269,Z3759⟩,⟨⟨(R u1 Z398 1),(R Z5482 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1392 u92 92),Z6612,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2632,(R Z4302 u120 120)⟩,⟨⟨Z577,(R Z5782 u115 115),Z577,Z577⟩,⟨(R u100 Z1793 100),Z7837,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u57 Z3020 57),(R Z4781 u120 120)⟩,⟨⟨(R u1 Z825 1),(R Z5870 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,(R Z2052 u36 36),Z3427,(R Z5009 u120 120)⟩⟩,⟨⟨⟨Z267,Z5378,Z267,Z267⟩,⟨(R u7 Z1149 7),Z6352,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2342,Z3858⟩,⟨⟨Z459,(R Z5503 u120 120),Z459,Z459⟩,⟨Z1487,Z6688,Z1487,Z1487⟩,(R u62 (R u54 Z2781 54) 62),Z4386⟩,⟨⟨Z621,(R (R Z5805 u114 114) u124 124),Z621,Z621⟩,(R u100 Z1862 100),(R u126 (R u121 Z3156 121) 126),Z4859⟩,⟨⟨(R u84 Z892 84),(R Z5986 u88 88),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u121 Z2123 121),Z3505,(R Z5205 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5217 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z6006,Z907,Z907⟩,Z2145,Z3546⟩,⟨⟨Z289,Z5383,Z289,Z289⟩,⟨(R u71 Z1174 71),Z6374,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2380 126),Z3863⟩,⟨⟨Z473,(R Z5536 u114 114),Z473,Z473⟩,⟨(R Z1498 u94 94),Z6744,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u62 (R u54 Z2790 54) 62),Z4554⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5811 u120 120),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,Z1876,(R u126 Z3202 126),Z4868⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5271 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6054,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z2198,Z3613⟩,⟨⟨(R u7 Z314 7),(R Z5404 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1268 121),Z6440,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2433,(R Z4026 u114 114)⟩,⟨⟨Z491,(R Z5726 u114 114),Z491,Z491⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z7185,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,(R (R Z2877 u103 103) u115 115),(R Z4666 u124 124)⟩,⟨⟨(R Z704 u94 94),(R Z5836 u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u54 Z1927 54),(R u126 (R u96 Z3306 96) 126),(R (R Z4891 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5296 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1070 u69 69),Z6180,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2242,Z3713⟩,⟨⟨(R u7 Z343 7),Z5466,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R Z6510 u88 88),Z1341,Z1341⟩,Z2500,Z4222⟩,⟨⟨Z547,(R Z5758 u120 120),Z547,Z547⟩,⟨(R u100 Z1740 100),Z7602,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2958 121),(R Z4746 u115 115)⟩,⟨⟨Z797,(R (R Z5858 u114 114) u124 124),Z797,Z797⟩,(R u7 Z1987 7),Z3373,(R Z4934 u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5318,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6252 u88 88),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u100 Z2279 100),Z3776⟩,⟨⟨(R u65 Z422 65),(R Z5491 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1410 28),Z6632,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2758,Z4330⟩,⟨⟨(R Z593 u92 92),(R Z5788 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u116 (R u100 Z1850 100) 116),(R u57 Z3031 57),(R Z4793 u114 114)⟩,⟨⟨(R u65 Z849 65),Z5958,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u100 Z2074 100),Z3452,(R Z5036 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5227,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,Z6014,Z935,Z935⟩,(R (R Z2162 u46 46) u58 58),Z3551⟩,⟨⟨Z293,Z5389,Z293,Z293⟩,⟨Z1198,Z6384,Z1198,Z1198⟩,(R u126 Z2388 126),Z3880⟩,⟨⟨Z479,(R (R Z5575 u114 114) u124 124),Z479,Z479⟩,⟨(R u96 Z1580 96),Z6866,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2827,Z4586⟩,⟨⟨Z654,(R Z5817 u114 114),Z654,Z654⟩,Z1895,(R (R Z3232 u61 61) u64 64),(R Z4874 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5278,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z6076,Z1032,Z1032⟩,Z2212,Z3645⟩,⟨⟨(R u71 Z321 71),(R (R Z5409 u115 115) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z6452 u88 88),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2451 u79 79) u103 103),Z4046⟩,⟨⟨Z514,(R Z5739 u114 114),Z514,Z514⟩,⟨(R u1 Z1666 1),Z7262,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2945 57),(R (R Z4683 u114 114) u120 120)⟩,⟨⟨(R u7 Z714 7),(R (R Z5840 u114 114) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1937,Z3322,(R Z4897 u115 115)⟩⟩,⟨⟨⟨Z88,(R (R Z5301 u114 114) u124 124),Z88,Z88⟩,⟨(R Z1074 u69 69),(R Z6192 u88 88),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2248,Z3722⟩,⟨⟨(R u71 Z364 71),(R Z5470 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1379,(R Z6518 u88 88),Z1379,Z1379⟩,(R u57 Z2509 57),Z4258⟩,⟨⟨(R u28 Z552 28),(R Z5772 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1756,(R Z7639 u88 88),Z1756,Z1756⟩,(R u121 Z2962 121),Z4770⟩,⟨⟨(R u96 Z803 96),(R (R Z5862 u114 114) u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,(R u7 Z1995 7),Z3385,(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z5331,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u7 Z1135 7),Z6284,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2295,Z3823⟩,⟨⟨(R u65 Z431 65),(R (R Z5496 u114 114) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z6652,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,(R Z2767 u118 118),(R Z4347 u114 114)⟩,⟨⟨(R Z597 u92 92),(R Z5796 u114 114),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u116 (R u100 Z1854 100) 116),(R u121 Z3056 121),Z4798⟩,⟨⟨(R u65 Z856 65),Z5970,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u57 Z2089 57),Z3471,(R (R Z5045 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5232 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),Z6028,(R Z942 u20 20),(R Z942 u20 20)⟩,Z2180,Z3570⟩,⟨⟨(R Z297 u69 69),(R Z5394 u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1206 u32 32),Z6404,(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u126 Z2394 126),Z3885⟩,⟨⟨Z483,(R Z5580 u115 115),Z483,Z483⟩,⟨(R u96 Z1586 96),Z6978,(R u96 Z1586 96),(R u96 Z1586 96)⟩,Z2837,(R Z4610 u120 120)⟩,⟨⟨Z679,(R (R Z5825 u114 114) u120 120),Z679,Z679⟩,Z1905,Z3255,Z4879⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5285,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1047,Z6100,Z1047,Z1047⟩,Z2226,Z3663⟩,⟨⟨(R u7 Z335 7),(R Z5416 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1288,Z6484,Z1288,Z1288⟩,Z2461,Z4062⟩,⟨⟨Z529,(R (R Z5744 u115 115) u120 120),Z529,Z529⟩,⟨(R u65 Z1698 65),Z7392,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2950 121),(R Z4709 u120 120)⟩,⟨⟨(R u7 Z722 7),(R (R Z5850 u120 120) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1971 u118 118),Z3333,(R (R Z4901 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5306 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z6218,Z1079,Z1079⟩,Z2255,Z3739⟩,⟨⟨Z387,(R Z5476 u115 115),Z387,Z387⟩,⟨(R Z1389 u92 92),(R Z6530 u88 88),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u54 Z2566 54),Z4282⟩,⟨⟨(R u28 Z562 28),(R Z5778 u114 114),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1787 u36 36),(R Z7731 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4778 u114 114)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2044,Z3422,(R Z4963 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5370 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z6308 u88 88),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2330,Z3837⟩,⟨⟨Z452,(R (R Z5500 u115 115) u120 120),Z452,Z452⟩,⟨(R (R Z1472 u30 30) u61 61),Z6674,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u62 (R u54 Z2774 54) 62),(R Z4362 u124 124)⟩,⟨⟨Z609,(R (R Z5802 u114 114) u115 115),Z609,Z609⟩,(R u100 Z1859 100),(R (R (R Z3092 u52 52) u58 58) u64 64),Z4818⟩,⟨⟨Z884,Z5980,Z884,Z884⟩,(R u121 Z2117 121),Z3500,(R Z5202 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5265 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u115 115),Z6044,(R Z969 u115 115),(R Z969 u115 115)⟩,Z2187,Z3589⟩,⟨⟨(R u7 Z305 7),(R Z5400 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),Z6424,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2407,Z3994⟩,⟨⟨Z487,(R Z5711 u114 114),Z487,Z487⟩,⟨(R u96 Z1642 96),Z7049,(R u96 Z1642 96),(R u96 Z1642 96)⟩,Z2866,(R Z4642 u124 124)⟩,⟨⟨Z696,(R (R Z5829 u115 115) u120 120),Z696,Z696⟩,(R (R Z1921 u69 69) u103 103),Z3260,(R Z4887 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5290 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,Z6160,Z1056,Z1056⟩,Z2238,Z3696⟩,⟨⟨(R u7 Z339 7),(R Z5458 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1322,(R Z6502 u88 88),Z1322,Z1322⟩,(R (R Z2480 u46 46) u64 64),(R Z4102 u115 115)⟩,⟨⟨Z543,(R Z5751 u120 120),Z543,Z543⟩,⟨Z1712,(R Z7518 u88 88),Z1712,Z1712⟩,(R u121 Z2954 121),Z4734⟩,⟨⟨Z771,(R (R (R Z5854 u114 114) u115 115) u120 120),Z771,Z771⟩,(R Z1976 u118 118),Z3353,Z4929⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5310 u120 120) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z6240,Z1108,Z1108⟩,(R u100 Z2270 100),Z3760⟩,⟨⟨(R u1 Z402 1),Z5484,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1393,Z6616,Z1393,Z1393⟩,(R Z2638 u52 52),(R Z4306 u124 124)⟩,⟨⟨Z579,(R Z5783 u120 120),Z579,Z579⟩,⟨(R (R Z1817 u103 103) u115 115),Z7845,(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,(R u57 Z3021 57),(R Z4782 u124 124)⟩,⟨⟨(R u1 Z827 1),(R Z5871 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z2053 u36 36),Z3428,(R Z5015 u114 114)⟩⟩,⟨⟨⟨Z268,(R Z5379 u120 120),Z268,Z268⟩,⟨(R u71 Z1167 71),Z6354,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2344,Z3859⟩,⟨⟨Z467,Z5505,Z467,Z467⟩,⟨Z1490,Z6698,Z1490,Z1490⟩,(R u62 (R u54 Z2783 54) 62),(R Z4414 u124 124)⟩,⟨⟨Z624,(R Z5806 u114 114),Z624,Z624⟩,(R u116 (R u100 Z1863 100) 116),(R u126 (R u121 Z3157 121) 126),Z4861⟩,⟨⟨Z895,(R Z5988 u88 88),Z895,Z895⟩,(R u121 Z2125 121),Z3506,(R Z5206 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5218,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u114 114),Z6008,(R Z915 u114 114),(R Z915 u114 114)⟩,Z2151,Z3547⟩,⟨⟨Z290,(R Z5384 u114 114),Z290,Z290⟩,⟨(R u71 Z1175 71),Z6376,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2382 126),Z3866⟩,⟨⟨Z476,(R Z5539 u120 120),Z476,Z476⟩,⟨Z1553,Z6760,Z1553,Z1553⟩,(R u62 (R u54 Z2792 54) 62),Z4558⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5814 u120 120) u124 124),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,Z1888,(R u126 Z3205 126),Z4869⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5274 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z6056,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,Z2204,Z3620⟩,⟨⟨(R u7 Z315 7),(R (R Z5405 u114 114) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1270 121),Z6446,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2439,(R Z4030 u115 115)⟩,⟨⟨Z492,(R Z5729 u120 120),Z492,Z492⟩,⟨(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),Z7223,(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96)⟩,(R u54 Z2881 54),Z4670⟩,⟨⟨(R u7 Z707 7),(R Z5837 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1928,Z3318,(R (R Z4892 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5298 u114 114) u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1071,Z6184,Z1071,Z1071⟩,Z2243,Z3715⟩,⟨⟨(R u7 Z344 7),(R Z5467 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1346 28),(R Z6512 u88 88),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2501,(R Z4230 u114 114)⟩,⟨⟨Z548,(R Z5759 u124 124),Z548,Z548⟩,⟨Z1743,Z7615,Z1743,Z1743⟩,(R u121 Z2959 121),(R Z4748 u120 120)⟩,⟨⟨(R u96 Z798 96),(R Z5859 u114 114),(R u96 Z798 96),(R u96 Z798 96)⟩,(R u7 Z1990 7),Z3375,Z4937⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z5321 u114 114),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z6268,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,(R u100 Z2283 100),Z3780⟩,⟨⟨(R u65 Z424 65),(R Z5492 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z6636,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,Z2761,Z4334⟩,⟨⟨Z594,(R Z5790 u114 114),Z594,Z594⟩,(R u100 Z1851 100),(R u57 Z3032 57),(R Z4794 u115 115)⟩,⟨⟨(R u65 Z851 65),Z5962,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2080 u103 103) u120 120),Z3454,(R Z5039 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5228,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),Z6018,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2167,Z3563⟩,⟨⟨(R Z294 u69 69),Z5390,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6392,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u126 Z2390 126),Z3881⟩,⟨⟨Z480,(R Z5576 u114 114),Z480,Z480⟩,⟨(R u96 Z1581 96),Z6878,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2830,Z4590⟩,⟨⟨Z657,Z5819,Z657,Z657⟩,Z1897,(R (R Z3233 u61 61) u64 64),Z4875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5279 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,Z6080,Z1038,Z1038⟩,Z2221,Z3649⟩,⟨⟨(R u71 Z328 71),(R Z5411 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),Z6468,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2452 u79 79) u103 103),Z4053⟩,⟨⟨Z519,(R (R Z5740 u114 114) u120 120),Z519,Z519⟩,⟨(R u1 Z1672 1),Z7275,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2947 57),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨(R u7 Z716 7),(R (R Z5841 u114 114) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1954,Z3324,(R Z4898 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5302 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1075 u69 69),Z6208,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2249,Z3733⟩,⟨⟨(R u71 Z365 71),(R Z5471 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1384,(R Z6520 u88 88),Z1384,Z1384⟩,(R u121 Z2550 121),Z4270⟩,⟨⟨(R u28 Z554 28),(R (R Z5774 u114 114) u115 115),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1763 u114 114),Z7682,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u121 Z2963 121),Z4774⟩,⟨⟨(R u96 Z804 96),(R (R Z5863 u115 115) u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,(R u7 Z1996 7),Z3386,Z4951⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z5334 u114 114),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u7 Z1137 7),Z6292,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2310,Z3830⟩,⟨⟨Z436,(R (R Z5497 u114 114) u124 124),Z436,Z436⟩,⟨Z1447,Z6656,Z1447,Z1447⟩,(R Z2769 u118 118),(R Z4350 u115 115)⟩,⟨⟨(R Z598 u92 92),(R Z5799 u120 120),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u116 (R u100 Z1856 100) 116),(R u121 Z3057 121),(R Z4807 u114 114)⟩,⟨⟨Z859,Z5972,Z859,Z859⟩,(R u57 Z2095 57),Z3472,(R Z5046 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5234,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z944 84),Z6032,(R u84 Z944 84),(R u84 Z944 84)⟩,Z2183,Z3581⟩,⟨⟨(R u7 Z302 7),(R Z5395 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z6406 u88 88),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2401,Z3974⟩,⟨⟨Z484,(R Z5581 u120 120),Z484,Z484⟩,⟨(R u96 Z1588 96),(R Z6988 u88 88),(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2842,(R Z4614 u124 124)⟩,⟨⟨Z680,(R (R Z5826 u114 114) u124 124),Z680,Z680⟩,Z1914,Z3257,Z4882⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5286 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,Z6120,Z1049,Z1049⟩,Z2233,Z3666⟩,⟨⟨(R u7 Z336 7),(R Z5426 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1291 28),Z6490,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2463,Z4078⟩,⟨⟨Z535,(R Z5747 u120 120),Z535,Z535⟩,⟨(R u65 Z1703 65),Z7483,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2951 121),(R (R Z4722 u120 120) u124 124)⟩,⟨⟨(R u7 Z723 7),(R Z5851 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1973 u118 118),Z3341,(R Z4902 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5307 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u54 Z1080 54),Z6224,(R u54 Z1080 54),(R u54 Z1080 54)⟩,Z2258,Z3756⟩,⟨⟨(R u1 Z389 1),(R Z5478 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1390 u92 92),(R Z6532 u88 88),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u54 Z2579 54),(R Z4290 u114 114)⟩,⟨⟨(R u28 Z566 28),(R Z5779 u115 115),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1788 u36 36),Z7823,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3018,(R Z4779 u115 115)⟩,⟨⟨(R u1 Z817 1),(R (R Z5868 u115 115) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2045,Z3424,Z4970⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5371 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z6328,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2334,Z3840⟩,⟨⟨Z453,(R (R Z5501 u115 115) u124 124),Z453,Z453⟩,⟨Z1484,Z6676,Z1484,Z1484⟩,(R u62 (R u54 Z2777 54) 62),Z4366⟩,⟨⟨Z615,(R Z5803 u114 114),Z615,Z615⟩,(R u116 (R u100 Z1860 100) 116),(R u126 (R u121 Z3151 121) 126),(R Z4853 u114 114)⟩,⟨⟨(R Z885 u20 20),Z5982,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u121 Z2119 121),Z3501,(R Z5203 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5266 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z999 84),Z6046,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2188,Z3591⟩,⟨⟨(R u7 Z306 7),(R Z5401 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),Z6428,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2411,Z4010⟩,⟨⟨Z488,(R Z5714 u120 120),Z488,Z488⟩,⟨(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),Z7050,(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u88 88) u92 92) u94 94) 96)⟩,(R (R (R Z2872 u103 103) u115 115) u120 120),Z4646⟩,⟨⟨(R Z701 u94 94),(R Z5832 u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z1923 u69 69) u103 103),Z3261,Z4888⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5291,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1058,Z6168,Z1058,Z1058⟩,Z2239,Z3707⟩,⟨⟨(R u7 Z340 7),(R Z5461 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z6504 u88 88),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2487,(R Z4114 u124 124)⟩,⟨⟨(R Z544 u79 79),Z5754,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1732,Z7561,Z1732,Z1732⟩,(R u121 Z2955 121),Z4735⟩,⟨⟨(R Z779 u32 32),(R (R (R Z5855 u114 114) u115 115) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,(R u7 Z1981 7),Z3355,Z4930⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5311 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1123 u88 88) u94 94),Z6244,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,Z2272,Z3762⟩,⟨⟨(R u65 Z415 65),(R Z5485 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1397 28),Z6620,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u54 Z2726 54),Z4310⟩,⟨⟨Z583,Z5785,Z583,Z583⟩,⟨(R u100 Z1845 100),Z7850,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u57 Z3022 57),Z4783⟩,⟨⟨(R u65 Z843 65),(R (R Z5872 u120 120) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2055 u36 36),Z3443,(R Z5018 u120 120)⟩⟩,⟨⟨⟨Z269,(R Z5380 u124 124),Z269,Z269⟩,⟨(R u71 Z1169 71),Z6356,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2345,Z3860⟩,⟨⟨Z469,(R (R Z5506 u120 120) u124 124),Z469,Z469⟩,⟨(R Z1495 u94 94),Z6700,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u62 (R u54 Z2786 54) 62),Z4418⟩,⟨⟨Z635,(R (R Z5808 u115 115) u120 120),Z635,Z635⟩,(R u116 (R u100 Z1864 100) 116),(R u126 Z3195 126),(R Z4862 u114 114)⟩,⟨⟨(R u84 Z901 84),Z5994,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u121 Z2126 121),Z3517,Z5212⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19160 ok19160)
