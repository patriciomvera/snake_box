import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s28748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244383) (lf 57349) (lf 57349)) (node (lf 35736342732817) (lf 98962758008884) (lf 35736342732817) (lf 35736342732817)) (node (lf 1581121) (lf 7231817306008113594376) (lf 1581121) (lf 1581121)) (lf 17248821409)) (node (node (lf 1187977) (lf 94563100622855) (lf 1187977) (lf 1187977)) (node (lf 1515687) (lf 9371999937318829768768) (lf 1515687) (lf 1515687)) (node (lf 963883583311200390) (lf 7305577262904345001996) (lf 963883583311200390) (lf 963883583311200390)) (lf 1712305)) (node (node (lf 14026940553) (lf 6711509003) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 8634085150467459645526) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 8191048005539336503318) (lf 15101206673) (lf 15101206673)) (lf 2105599)) (node (node (lf 1269787) (lf 954848889621086236) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 1103490771363348516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999920078253867210) (lf 7674737338654227218470) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227943))) (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (node (lf 123708011454621) (lf 864791190724673590) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933327044768) (lf 828753600028393480) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1603336999258325028)) (node (node (lf 95117487743109) (lf 98962757812235) (lf 95117487743109) (lf 95117487743109)) (node (lf 10994736874783047434250) (lf 1144037459110920264) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129207314800843) (lf 7305658327697637818380) (lf 129207314800843) (lf 129207314800843)) (lf 2023603)) (node (node (lf 12013723795) (lf 1008923973335646294) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 123153356193888) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 8191210135125922136086) (lf 14698569875) (lf 14698569875)) (lf 3547567)) (node (node (lf 18143888187405) (lf 810742498980167724) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819341467) (lf 134705074077790) (lf 12819341467) (lf 12819341467)) (node (lf 69825498701911) (lf 936853188446388286) (lf 69825498701911) (lf 69825498701911)) (lf 3506485))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 1008906378800791606) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 855785093397463048) (lf 15235375299) (lf 15235375299)) (lf 130857656139946)) (node (node (lf 81605370723245044590002182) (lf 105557948629003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 1144031961552699468) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167947789) (lf 8191291194421656813580) (lf 5167947789) (lf 5167947789)) (lf 7986798647)) (node (node (lf 10537312389) (lf 9060679782) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 1103492968507588616) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 7305658338692754096160) (lf 52232641372183) (lf 52232641372183)) (lf 3244303)) (node (node (lf 103914386137229) (lf 963864884029259820) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 5534653800828964536328) (lf 12953559213) (lf 12953559213)) (lf 122610245099727) (lf 3195205))) (node (node (node (lf 13221798021) (lf 123154362793995) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 1053947873035124800) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561454579844) (lf 7453376393276635529224) (lf 116561454579844) (lf 116561454579844)) (lf 13503584176538449985582)) (node (node (lf 1140957193) (lf 9328951368) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 128650914381900) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 7305703368091958116372) (lf 13893198023) (lf 13893198023)) (lf 140753864720572)) (node (node (lf 14429708439) (lf 8043645193033766928412) (lf 14429708439) (lf 14429708439)) (node (lf 34638307581975) (lf 134702523662358) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101255893) (lf 7674728330355460833316) (lf 15101255893) (lf 15101255893)) (lf 3244315)) (node (node (lf 6375596055) (lf 1053936877919043628) (lf 6375596055) (lf 6375596055)) (node (lf 12953575599) (lf 7231790284410349322248) (lf 12953575599) (lf 12953575599)) (lf 193520556818464) (lf 3244369)))) (node (node (node (node (lf 548869) (lf 3408225) (lf 548869) (lf 548869)) (node (lf 10625612834976808796176) (lf 1144013269854945332) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1441187619047604256) (lf 6125039683181291503624) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 6913040483)) (node (node (lf 352267) (lf 963864887317676076) (lf 352267) (lf 352267)) (node (lf 1450149) (lf 123151745384520) (lf 1450149) (lf 1450149)) (node (lf 44535120437257) (lf 8781316788803793485836) (lf 44535120437257) (lf 44535120437257)) (lf 974931)) (node (node (lf 7674638256168252833928) (lf 128649974611979) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1369121227842879504) (lf 1144031961552830550) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107603027) (lf 7010483406417541988374) (lf 6107603027) (lf 6107603027)) (lf 2105537)) (node (node (lf 10671595675) (lf 981870487385358364) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651826838) (lf 1103496269055787046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999919527894007962) (lf 891813892698193962) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162411))) (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (node (lf 123708011454609) (lf 1008906378532192310) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033730115) (lf 7674593206973476683784) (lf 5033730115) (lf 5033730115)) (lf 61029808136231)) (node (node (lf 702640716170477700) (lf 100064618414134) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129204227498147) (lf 139646433263688) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053962173398212746) (lf 828759097855049740) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1108019663920054450)) (node (node (lf 1220629) (lf 123154362826848) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 1144042956669141092) (lf 1466419) (lf 1466419)) (node (lf 186922681647124) (lf 8191246163922941165590) (lf 186922681647124) (lf 186922681647124)) (lf 3227913)) (node (node (lf 1279039888305586188) (lf 8043645201829859950636) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819194011) (lf 1103496271069052996) (lf 12819194011) (lf 12819194011)) (node (lf 52232909938767) (lf 999906881764573252) (lf 52232909938767) (lf 52232909938767)) (lf 3522871))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 1144014369366769718) (lf 12013887651) (lf 12013887651)) (node (lf 55530236715075) (lf 936849886690279432) (lf 55530236715075) (lf 55530236715075)) (lf 876645)) (node (node (lf 1433745) (lf 1008911878707740736) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 1144034160575987788) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 7674521155976508391444) (lf 6376005711) (lf 6376005711)) (lf 16577650871)) (node (node (lf 14295670933) (lf 774704902915325980) (lf 14295670933) (lf 14295670933)) (node (lf 169328347856916) (lf 1103463281961631756) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104419007622332438) (lf 7231916398394055458848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178773)) (node (node (lf 8117414157133615939724) (lf 94564845715500) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 6272523563778688778248) (lf 12684992669) (lf 12684992669)) (lf 140202699612319) (lf 3260743))) (node (node (node (lf 319495) (lf 85767007469575) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 954868680830386240) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56629748359235) (lf 8191264170624869285896) (lf 56629748359235) (lf 56629748359235)) (lf 16040943791)) (node (node (lf 2214731785) (lf 139646433034247) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 981901273710936148) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 936849887495585812) (lf 16040714439) (lf 16040714439)) (lf 1720444884563640382)) (node (node (lf 1237141) (lf 954848888547246108) (lf 1237141) (lf 1237141)) (node (lf 11437512784544503578646) (lf 1103503964563554326) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15034138836) (lf 828759099599880230) (lf 15034138836) (lf 15034138836)) (lf 3391773)) (node (node (lf 10805829783) (lf 819754094939258932) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 8781316786604770230280) (lf 106115691372703) (lf 106115691372703)) (lf 15101321437) (lf 3375445)))) (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 10805829789) (lf 981883681524891700) (lf 10805829789) (lf 10805829789)) (node (lf 106115691389105) (lf 7010483398720960593928) (lf 106115691389105) (lf 106115691389105)) (lf 7181459523)) (node (node (lf 1400971) (lf 94567328940076) (lf 1400971) (lf 1400971)) (node (lf 12416589961) (lf 139646433067080) (lf 12416589961) (lf 12416589961)) (node (lf 58829979623499) (lf 7305586270103599759372) (lf 58829979623499) (lf 58829979623499)) (lf 679987)) (node (node (lf 3422724115) (lf 139646433067019) (lf 3422724115) (lf 3422724115)) (node (lf 1450159) (lf 1008926171352268890) (lf 1450159) (lf 1450159)) (node (lf 14430150867) (lf 828753600967917590) (lf 14430150867) (lf 14430150867)) (lf 3195139)) (node (node (lf 14698127515) (lf 85769960849436) (lf 14698127515) (lf 14698127515)) (node (lf 12416639157) (lf 1103489672657010736) (lf 12416639157) (lf 12416639157)) (node (lf 15101305045) (lf 936849889374634032) (lf 15101305045) (lf 15101305045)) (lf 3178801))) (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 100063611813942) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 7305676339897124077576) (lf 13356277955) (lf 13356277955)) (lf 7449960523)) (node (node (lf 253969) (lf 963870384875814966) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 116554944118860) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448843) (lf 882806691430170636) (lf 5436448843) (lf 5436448843)) (lf 8523817079)) (node (node (lf 46732801187861) (lf 128649974808587) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 1103463281693196296) (lf 3691405347) (lf 3691405347)) (node (lf 14832804037) (lf 891813891624452122) (lf 14832804037) (lf 14832804037)) (lf 3178765)) (node (node (lf 121506840682651) (lf 94563100852268) (lf 121506840682651) (lf 121506840682651)) (node (lf 104466222497946) (lf 1103503967784779846) (lf 104466222497946) (lf 104466222497946)) (node (lf 105785658223678075989245982) (lf 1071965575314260038) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 85770966892555) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275619) (lf 105559827742784) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 7305766411889671651336) (lf 55531042054213) (lf 55531042054213)) (lf 827437)) (node (node (lf 1695883) (lf 1144019867529101376) (lf 1695883) (lf 1695883)) (node (lf 846773498580123788) (lf 123153356161100) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731147) (lf 7305649324896429572116) (lf 7449731147) (lf 7449731147)) (lf 25233924214)) (node (node (lf 1237015) (lf 8043591149838238384156) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 1103469879568367636) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038103) (lf 936849888300892192) (lf 14967038103) (lf 14967038103)) (lf 3162391)) (node (node (lf 2214846491) (lf 8043735273822407524396) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956087) (lf 7305541231908302716936) (lf 69823350956087) (lf 69823350956087)) (lf 8265145767599913156766) (lf 3490121))) (node (node (node (lf 1368199) (lf 963856091224653852) (lf 1368199) (lf 1368199)) (node (lf 12282290339) (lf 981890278594658368) (lf 12282290339) (lf 12282290339)) (node (lf 56630687948871) (lf 5903624713299868942348) (lf 56630687948871) (lf 56630687948871)) (lf 140203773485231)) (node (node (lf 5436088337) (lf 116557561364556) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 1053958868151599188) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 7674728321559367811092) (lf 53331750395977) (lf 53331750395977)) (lf 140204310388959)) (node (node (lf 12416458901) (lf 981870486714155036) (lf 12416458901) (lf 12416458901)) (node (lf 105015777091751) (lf 1103472079396962336) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275482) (lf 909828290939273254) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490079)) (node (node (lf 12819095707) (lf 98961147363380) (lf 12819095707) (lf 12819095707)) (node (lf 12819292335) (lf 6493929528659879837704) (lf 12819292335) (lf 12819292335)) (lf 15101321377) (lf 3539285)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 1053941275965554740) (lf 10805813393) (lf 10805813393)) (node (lf 7121298999747529801888) (lf 7674566185375712411656) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 128658095751330)) (node (node (lf 80999653353768227677749252) (lf 98961147199499) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 828759099600830600) (lf 117654455763016) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233317385855918090) (lf 828752500785184780) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2007251)) (node (node (lf 10403094675) (lf 116557293060180) (lf 10403094675) (lf 10403094675)) (node (lf 1450157) (lf 1144034160576069722) (lf 1450157) (lf 1450157)) (node (lf 14698602707) (lf 891813891356016662) (lf 14698602707) (lf 14698602707)) (lf 3318163)) (node (node (lf 1286173) (lf 810742496027377708) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 1103512762401538096) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 8191237171017337569328) (lf 1826911) (lf 1826911)) (lf 3326257))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6644097059) (lf 963870382527004726) (lf 6644097059) (lf 6644097059)) (node (lf 13624729795) (lf 7231916385199915925512) (lf 13624729795) (lf 13624729795)) (lf 131407411962059)) (node (node (lf 385031) (lf 100064887078966) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 1008923970718318668) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996941) (lf 7305766414088694906892) (lf 5167996941) (lf 5167996941)) (lf 8523800679)) (node (node (lf 10182981059645083369476) (lf 8053882891) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12148170915) (lf 1103478674856214536) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 7305649331493499338784) (lf 1761367) (lf 1761367)) (lf 3293453)) (node (node (lf 121506572230797) (lf 94564845682732) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548469) (lf 1103512764146368586) (lf 1548469) (lf 1548469)) (node (lf 123710025195679) (lf 8781541999571487998020) (lf 123710025195679) (lf 123710025195679)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 9060319243) (lf 11074117765) (lf 11074117765)) (node (lf 12148056227) (lf 981890277923455040) (lf 12148056227) (lf 12148056227)) (node (lf 97926681079912863791333380) (lf 7453367386077380771848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61030076833839)) (node (node (lf 1695903) (lf 117656804573256) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 8053882956) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 7305658332095684329492) (lf 14027448523) (lf 14027448523)) (lf 2105533)) (node (node (lf 10256777031044682629126) (lf 864776895194464284) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 1103490770289606676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 7674728328156437577760) (lf 135804653068487) (lf 135804653068487)) (lf 3293463)) (node (node (lf 2080595991) (lf 963864884968865836) (lf 2080595991) (lf 2080595991)) (node (lf 11732696719620923834398) (lf 6051198663690790535176) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 9371950412022486253726) (lf 3293515))) (node (node (node (lf 9740205138888510980100) (lf 1144000076319801372) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368229) (lf 105559962189888) (lf 1368229) (lf 1368229)) (node (lf 963883583311200390) (lf 6493920523659648335884) (lf 963883583311200390) (lf 963883583311200390)) (lf 1958065)) (node (node (lf 11879456909) (lf 123151745384455) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 981902373222563926) (lf 16040452267) (lf 16040452267)) (node (lf 12396576851988690042896) (lf 8191291198819703324692) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1153061708850118878)) (node (node (lf 1319049) (lf 1053928081825824796) (lf 1319049) (lf 1319049)) (node (lf 105015642841255) (lf 1103503965234642976) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510733373595) (lf 8191210143922015158310) (lf 121510733373595) (lf 121510733373595)) (lf 3277089)) (node (node (lf 14966841503) (lf 954862082686812212) (lf 14966841503) (lf 14966841503)) (node (lf 17114325151) (lf 7674521149379438624776) (lf 17114325151) (lf 17114325151)) (lf 15101304993) (lf 3391835))))) (node (node (node (node (node (lf 90117) (lf 3277151) (lf 90117) (lf 90117)) (node (lf 53328528777233) (lf 98962892226612) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356162593) (lf 7305604282303086018568) (lf 35738356162593) (lf 35738356162593)) (lf 141302345375905)) (node (node (lf 1138699) (lf 94563100622859) (lf 1138699) (lf 1138699)) (node (lf 1368201) (lf 116553870311496) (lf 1368201) (lf 1368201)) (node (lf 44535120453701) (lf 7453151215494289850380) (lf 44535120453701) (lf 44535120453701)) (lf 17248690353)) (node (node (lf 11879587985) (lf 9328951372) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622125) (lf 1053959967663226966) (lf 35737416622125) (lf 35737416622125)) (node (lf 123159329751184) (lf 6125039690877872898070) (lf 123159329751184) (lf 123159329751184)) (lf 17249067233)) (node (node (lf 10404098780955983101962) (lf 8634031075386093895708) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651925158) (lf 1103478676869480486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867162) (lf 8191246172719034187814) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260711))) (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 12953329809) (lf 100062269603894) (lf 12953329809) (lf 12953329809)) (node (lf 9445602263833815416992) (lf 7231871349203642138632) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 61029808365639)) (node (node (lf 95118293082253) (lf 98965375451188) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745468587) (lf 6845923400) (lf 11745468587) (lf 11745468587)) (node (lf 129207314768067) (lf 7453232280287582666764) (lf 129207314768067) (lf 129207314768067)) (lf 1859795)) (node (node (lf 12013756563) (lf 119853479051271) (lf 12013756563) (lf 12013756563)) (node (lf 1581233) (lf 1144037459110953056) (lf 1581233) (lf 1581233)) (node (lf 8043744303020015894674) (lf 7305793441184017317910) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3383707)) (node (node (lf 1279039888305635348) (lf 819749695282135084) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12684976283) (lf 134706147819630) (lf 12684976283) (lf 12684976283)) (node (lf 53332690001951) (lf 891820490707484740) (lf 53332690001951) (lf 53332690001951)) (lf 3522869))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 100062404050998) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 882806691161735176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 130857655943338)) (node (node (lf 1187979) (lf 105558217064455) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 119853479051340) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 8781587004781436207116) (lf 1695823) (lf 1695823)) (lf 7986667575)) (node (node (lf 12147990677) (lf 1144042956669140999) (lf 12147990677) (lf 12147990677)) (node (lf 1466531) (lf 1103496267042521096) (lf 1466531) (lf 1466531)) (node (lf 65427317907479) (lf 7674593220167616217120) (lf 65427317907479) (lf 65427317907479)) (lf 3260687)) (node (node (lf 6936696433977169445004) (lf 981879282807177260) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559197) (lf 5682227753418909384712) (lf 12953559197) (lf 12953559197)) (lf 140202699612375) (lf 3162439))) (node (node (node (lf 1105927) (lf 810733698323546123) (lf 1105927) (lf 1105927)) (node (lf 810742502000967812) (lf 105561169952832) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14228693124) (lf 7674737322161552801800) (lf 14228693124) (lf 14228693124)) (lf 13503584176538181550126)) (node (node (lf 2214731789) (lf 9060532296) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 1144042956669141068) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 7674638249566820237332) (lf 14966972619) (lf 14966972619)) (lf 2089087)) (node (node (lf 14429905047) (lf 8265006121918684200988) (lf 14429905047) (lf 14429905047)) (node (lf 65424633159703) (lf 1103489670912180246) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761493) (lf 7674737337554715590692) (lf 1761493) (lf 1761493)) (lf 3277083)) (node (node (lf 6375858207) (lf 94566053871660) (lf 6375858207) (lf 6375858207)) (node (lf 12953575583) (lf 7305577260705321746440) (lf 12953575583) (lf 12953575583)) (lf 1585320401457250336) (lf 3260753)))) (node (node (node (node (lf 548871) (lf 3440993) (lf 548871) (lf 548871)) (node (lf 10625756950164884652048) (lf 954862083760619572) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1441187619047604256) (lf 6272613635771236352008) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 6778806339)) (node (node (lf 614411) (lf 94564711235591) (lf 614411) (lf 614411)) (node (lf 12416491657) (lf 6711509064) (lf 12416491657) (lf 12416491657)) (node (lf 1477224663142154308) (lf 5903633720499123699724) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 974899)) (node (node (lf 1204243) (lf 128652189450316) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 9371999949413457674326) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107619411) (lf 7231844335302459260950) (lf 6107619411) (lf 6107619411)) (lf 17248821441)) (node (node (lf 120407194837147) (lf 8634058096983858167836) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 1103503965637296166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 7674737340853250474026) (lf 15101305051) (lf 15101305051)) (lf 3195179))) (node (node (node (lf 1597575) (lf 3473779) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773776) (lf 100062269636662) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033746499) (lf 8191102041038283653128) (lf 5033746499) (lf 5033746499)) (lf 13208400242012121219142)) (node (node (lf 774698310208405636) (lf 100060658843655) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15772000427) (lf 1144042956669141064) (lf 15772000427) (lf 15772000427)) (node (lf 1053962173196812426) (lf 7231916387398939181068) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2007253)) (node (node (lf 29139004465171) (lf 123154362843232) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 139646433427556) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 7305631313796454940698) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260681)) (node (node (lf 88521223397525) (lf 8265006130714777223212) (lf 88521223397525) (lf 88521223397525)) (node (lf 12013887643) (lf 1103503967650562116) (lf 12013887643) (lf 12013887643)) (node (lf 69825364451415) (lf 1071964475802632260) (lf 69825364451415) (lf 69825364451415)) (lf 3162431))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 15235113123) (lf 1144014369366786102) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021443) (lf 999900281473581064) (lf 55531042021443) (lf 55531042021443)) (lf 876621)) (node (node (lf 1695889) (lf 105559827677195) (lf 1695889) (lf 1695889)) (node (lf 103915728511117) (lf 123152013983820) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 7305604288900155785236) (lf 7449747535) (lf 7449747535)) (lf 139654554370230)) (node (node (lf 99516339626117) (lf 8043555121041219354652) (lf 99516339626117) (lf 99516339626117)) (node (lf 169328347742228) (lf 1103466580496564236) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134471) (lf 7305703374689027883040) (lf 14430134471) (lf 14430134471)) (lf 3195157)) (node (node (lf 8117414155484147122316) (lf 1053936877918847020) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 828739306377019400) (lf 1564735) (lf 1564735)) (lf 140202699579599) (lf 3293511))) (node (node (node (lf 581639) (lf 85770967285788) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 8043744292016778559552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834058006599) (lf 8781650052977196253192) (lf 47834058006599) (lf 47834058006599)) (lf 17114718415)) (node (node (lf 3288473609) (lf 139647037456456) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 8634058127770183745620) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 7305766418486741418004) (lf 16040845519) (lf 16040845519)) (lf 1720444884563509310)) (node (node (lf 1319063) (lf 85768618442780) (lf 1319063) (lf 1319063)) (node (lf 11437512780695877238806) (lf 1103512760656707606) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 855785095410728998) (lf 1794139) (lf 1794139)) (lf 3440925)) (node (node (lf 12819112095) (lf 864790089602433076) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117047) (lf 5903633718300100444168) (lf 140200686117047) (lf 140200686117047)) (lf 123710025212113) (lf 3391829)))) (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (node (lf 123705863954589) (lf 981883682867068980) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744825) (lf 7231844327605877866504) (lf 141300197744825) (lf 141300197744825)) (lf 7181459491)) (node (node (lf 1663115) (lf 94567060668460) (lf 1663115) (lf 1663115)) (node (lf 1515697) (lf 116554944118856) (lf 1515697) (lf 1515697)) (node (lf 58829174300739) (lf 7305604284502109274124) (lf 58829174300739) (lf 58829174300739)) (lf 1666396739890462770)) (node (node (lf 5570207763) (lf 139647305891916) (lf 5570207763) (lf 5570207763)) (node (lf 12953460911) (lf 119853613351002) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 7305658333195195957270) (lf 14698586323) (lf 14698586323)) (lf 3227907)) (node (node (lf 14698143899) (lf 1144000075715608604) (lf 14698143899) (lf 14698143899)) (node (lf 12953526455) (lf 1103492971191943216) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 999900284157935664) (lf 15101304989) (lf 15101304989)) (lf 3211569))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 6644080675) (lf 1144014369366573110) (lf 6644080675) (lf 6644080675)) (node (lf 13624713411) (lf 7674611221371986198536) (lf 13624713411) (lf 13624713411)) (lf 7181459531)) (node (node (lf 385041) (lf 981884783385329718) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 1053958868151468108) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 891813890684928012) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495)) (node (node (lf 46732801122309) (lf 128652189450340) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691405331) (lf 1103464381204840456) (lf 3691405331) (lf 3691405331)) (node (lf 14832803989) (lf 7674737332057157451802) (lf 14832803989) (lf 14832803989)) (lf 3195149)) (node (node (lf 86322065875085) (lf 954857684640268332) (lf 86322065875085) (lf 86322065875085)) (node (lf 103366039781530) (lf 1103512763877933126) (lf 103366039781530) (lf 103366039781530)) (node (lf 123710025195735) (lf 936859785516154954) (lf 123710025195735) (lf 123710025195735)) (lf 3375425))) (node (node (node (lf 11074084997) (lf 100064618266635) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 1144019866924679232) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 7674701293364533772296) (lf 55531042086981) (lf 55531042086981)) (lf 630829)) (node (node (lf 1302663) (lf 9060319304) (lf 1302663) (lf 1302663)) (node (lf 846771849111306380) (lf 1144037459110920268) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6375989319) (lf 7674584206371291693076) (lf 6375989319) (lf 6375989319)) (lf 3080313)) (node (node (lf 47832446984211) (lf 810733701544968220) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759972) (lf 1103478675661520916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577650887) (lf 999900283084193824) (lf 16577650887) (lf 16577650887)) (lf 3211543)) (node (node (lf 2214846487) (lf 954857685714108460) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956079) (lf 7674476113383164837896) (lf 69823350956079) (lf 69823350956079)) (lf 9371954918371161194654) (lf 3162443))) (node (node (node (lf 1630343) (lf 85768618082311) (lf 1630343) (lf 1630343)) (node (lf 819750800901554310) (lf 8634058116775067467840) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98530627489893313900199942) (lf 6051198665889813790732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1144045712696787118)) (node (node (lf 5436219409) (lf 117653516156939) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 116556286427220) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395921) (lf 8191237155624174780436) (lf 53331750395921) (lf 53331750395921)) (lf 140204310388927)) (node (node (lf 1319061) (lf 1008892084881031196) (lf 1319061) (lf 1319061)) (node (lf 135802505339063) (lf 1103478676466827296) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224209946) (lf 936849888703545382) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3178785)) (node (node (lf 14966579355) (lf 954862082686779444) (lf 14966579355) (lf 14966579355)) (node (lf 12819292319) (lf 828744803935240200) (lf 12819292319) (lf 12819292319)) (lf 141302345490641) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (node (lf 12953329821) (lf 98964100382772) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933595545776) (lf 8191075019440519381000) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 6778806341)) (node (node (lf 81000833945388945089052676) (lf 963869282075574283) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 1144031961552699464) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 7674584201973245181964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007219)) (node (node (lf 12013707411) (lf 116554944118795) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 9371999951612480929882) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 936849887629803542) (lf 14430134467) (lf 14430134467)) (lf 3326211)) (node (node (lf 18143888236565) (lf 7896017206044386557996) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515701) (lf 134703329247300) (lf 1515701) (lf 1515701)) (node (lf 53332690034775) (lf 7674737344151785357360) (lf 53332690034775) (lf 53332690034775)) (lf 3375413))) (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 963870382661222454) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 7305703361494888349704) (lf 14161600707) (lf 14161600707)) (lf 131407411962027)) (node (node (lf 385055) (lf 100064618659894) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 117654455763020) (lf 3288703013) (lf 3288703013)) (node (lf 5436448837) (lf 7674701295563557027852) (lf 5436448837) (lf 5436448837)) (lf 8523800663)) (node (node (lf 10537312403) (lf 9329115236) (lf 10537312403) (lf 10537312403)) (node (lf 12148170899) (lf 134702523547656) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 7674584212968361459744) (lf 52232641470535) (lf 52232641470535)) (lf 3326221)) (node (node (lf 88521223348365) (lf 1053936877918814252) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548461) (lf 1103503968455868496) (lf 1548461) (lf 1548461)) (lf 140202833862871) (lf 3522881))) (node (node (node (lf 13221601413) (lf 116557292929035) (lf 13221601413) (lf 13221601413)) (node (lf 12148121765) (lf 1008911876090331200) (lf 12148121765) (lf 12148121765)) (node (lf 14228693186) (lf 7674728314962298044424) (lf 14228693186) (lf 14228693186)) (lf 69826438291535)) (node (node (lf 1695919) (lf 119855827861576) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 139646433263692) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 7674593213570546450452) (lf 14027448519) (lf 14027448519)) (lf 2007261)) (node (node (lf 10256777044239291965446) (lf 864776895462899740) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002857885867424645268) (lf 1103512760522489876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 8191237162221244547104) (lf 122609976533143) (lf 122609976533143)) (lf 3326231)) (node (node (lf 4228112411) (lf 981879283478380588) (lf 4228112411) (lf 4228112411)) (node (lf 96114251527134608588390430) (lf 6124985639985762959368) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1843297) (lf 3342667))) (node (node (node (lf 9740205138888510980100) (lf 810742494416699403) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 1053947873035321408) (lf 12416589991) (lf 12416589991)) (node (lf 113263053914246) (lf 828743704692031500) (lf 113263053914246) (lf 113263053914246)) (lf 16040730801)) (node (node (lf 14026940557) (lf 123151745384459) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 8634058128869695373398) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292496) (lf 8781587009179482718228) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1153061708850118846)) (node (node (lf 1515681) (lf 85769960652828) (lf 1515681) (lf 1515681)) (node (lf 105015642841239) (lf 1103512761327796256) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 7305793449980110340134) (lf 122610245066955) (lf 122610245066955)) (lf 3326241)) (node (node (lf 1318945) (lf 963869282075770932) (lf 1318945) (lf 1318945)) (node (lf 140200551833775) (lf 8191029983444245594120) (lf 140200551833775) (lf 140200551833775)) (lf 123709890896033) (lf 3440987))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 1053941275965358132) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926223028272) (lf 7674539163777948139528) (lf 175926223028272) (lf 175926223028272)) (lf 9445746397716005126304)) (node (node (lf 106507) (lf 94567328743468) (lf 106507) (lf 106507)) (node (lf 12416589989) (lf 117653516157000) (lf 12416589989) (lf 12416589989)) (node (lf 40136939708425) (lf 7674512144379207122956) (lf 40136939708425) (lf 40136939708425)) (lf 140753461969072)) (node (node (lf 14027071633) (lf 6845726731) (lf 14027071633) (lf 14027071633)) (node (lf 35737416605713) (lf 117655798054998) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 6493974572352735019030) (lf 1728595) (lf 1728595)) (lf 17249067201)) (node (node (lf 85232590831888008332066826) (lf 8043744272225569259548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925142) (lf 134702523793446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253801626) (lf 7305703380186586021930) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309863))) (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 15100813457) (lf 954863182198439990) (lf 15100813457) (lf 15100813457)) (node (lf 1597507) (lf 7305658325498614562824) (lf 1597507) (lf 1597507)) (lf 61029808365607)) (node (node (lf 95118293049477) (lf 98965107179572) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361732267) (lf 128649974808648) (lf 129204361732267) (lf 129204361732267)) (node (lf 981897982089117834) (lf 7674593209172499939340) (lf 981897982089117834) (lf 981897982089117834)) (lf 1859763)) (node (node (lf 14161240211) (lf 119853479051275) (lf 14161240211) (lf 14161240211)) (node (lf 1450129) (lf 8053899364) (lf 1450129) (lf 1450129)) (node (lf 1744981) (lf 7674728322658879438870) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 1279039888305635340) (lf 819749696892747820) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819259563) (lf 1103490773510832196) (lf 12819259563) (lf 12819259563)) (node (lf 69825498701903) (lf 909834889216999492) (lf 69825498701903) (lf 69825498701903)) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 1053942375477182518) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 891813890416492552) (lf 1613893) (lf 1613893)) (lf 129207784521898)) (node (node (lf 1187975) (lf 105562176585792) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 1053962166686400588) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 7231799298206673846292) (lf 5436465227) (lf 5436465227)) (lf 17114783959)) (node (node (lf 14295474325) (lf 1144042956669141003) (lf 14295474325) (lf 14295474325)) (node (lf 1466515) (lf 1103503963624030216) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672326) (lf 7305676353091263610912) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293455)) (node (node (lf 8117288054694580748428) (lf 1008900880974053420) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685058221) (lf 5903588682303826657288) (lf 12685058221) (lf 12685058221)) (lf 122610245099679) (lf 3211591))) (node (node (node (lf 73735) (lf 819740903148535836) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 1144019866924712000) (lf 56628540137507) (lf 56628540137507)) (node (lf 1630279) (lf 8191246156226359771144) (lf 1630279) (lf 1630279)) (lf 17114718443)) (node (node (lf 3288473613) (lf 128651921014856) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 139646433427532) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 882806691967041556) (lf 16040714443) (lf 16040714443)) (lf 69826438225983)) (node (node (lf 7896026205551422750854) (lf 864776897073512476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437260579116744491030) (lf 1103490770423824406) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843415) (lf 8191246171619522560036) (lf 1843415) (lf 1843415)) (lf 3326235)) (node (node (lf 86441664369572614550798358) (lf 1144008871808630828) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114341567) (lf 7674512142180183867400) (lf 17114341567) (lf 17114341567)) (lf 1585320401457250336) (lf 3293521)))) (node (node (node (node (lf 155659) (lf 3490145) (lf 155659) (lf 155659)) (node (lf 87046201075363972919820304) (lf 954862085102796852) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 175926222913568) (lf 6493974564656153624584) (lf 175926222913568) (lf 175926222913568)) (lf 7181492323)) (node (node (lf 1155211) (lf 94567060504620) (lf 1155211) (lf 1155211)) (node (lf 1515685) (lf 128649974612040) (lf 1515685) (lf 1515685)) (node (lf 1477220814650114056) (lf 828744804203675660) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 811091)) (node (node (lf 1543675923) (lf 9060679756) (lf 1543675923) (lf 1543675923)) (node (lf 1369129474381430800) (lf 1008926170010091610) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5839151171) (lf 7305631311597431685142) (lf 5839151171) (lf 5839151171)) (lf 3162371)) (node (node (lf 10537361555) (lf 1008892085149630492) (lf 10537361555) (lf 10537361555)) (node (lf 106115288719541) (lf 1103512761730449446) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853205) (lf 882806693846089776) (lf 14832853205) (lf 14832853205)) (lf 3244331))) (node (node (node (lf 1204363) (lf 3506547) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 100062403854390) (lf 1335331) (lf 1335331)) (node (lf 6644359235) (lf 8781397851398063046664) (lf 6644359235) (lf 6644359235)) (lf 13208400238163494748198)) (node (node (lf 774704907479523466) (lf 100060658843659) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 15772016811) (lf 981901273039798348) (lf 15772016811) (lf 15772016811)) (node (lf 8634058124478159274122) (lf 7305703363693911605260) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007221)) (node (node (lf 46732801122323) (lf 123154362990688) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187619) (lf 139646433427558) (lf 3557187619) (lf 3557187619)) (node (lf 186922681532436) (lf 828753601236353050) (lf 186922681532436) (lf 186922681532436)) (lf 3293449)) (node (node (lf 88521223397517) (lf 864785693166534700) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466222563498) (lf 1103512763743715396) (lf 104466222563498) (lf 104466222563498)) (node (lf 105784551419033653416149022) (lf 936857586492899398) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244351))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 1144014369366933558) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 1071957875511640072) (lf 46734412161093) (lf 46734412161093)) (lf 876589)) (node (node (lf 1302667) (lf 105562176798784) (lf 1302667) (lf 1302667)) (node (lf 846773498580123812) (lf 123152148201548) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5302214727) (lf 7305631310497920057364) (lf 5302214727) (lf 5302214727)) (lf 25233924214)) (node (node (lf 117108525670533) (lf 774704904525938716) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 134702523580428) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038151) (lf 882806692772347936) (lf 14967038151) (lf 14967038151)) (lf 3227925)) (node (node (lf 8117414157133615890572) (lf 94566053675052) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356211759) (lf 7010393326728413020168) (lf 35738356211759) (lf 35738356211759)) (lf 140202699579551) (lf 3342663))) (node (node (node (lf 1122439) (lf 85767007469579) (lf 1122439) (lf 1122439)) (node (lf 10847144912193109417990) (lf 963875880085143616) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687899719) (lf 5534689831825006821388) (lf 56630687899719) (lf 56630687899719)) (lf 17114718383)) (node (node (lf 5435957257) (lf 116557292929100) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 981901275053113428) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 7674701299961603538964) (lf 1712209) (lf 1712209)) (lf 141304358953199)) (node (node (lf 1237129) (lf 1144000075715379228) (lf 1237129) (lf 1237129)) (node (lf 11437512784544503480342) (lf 1103475377529241626) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232909840411) (lf 882806693175001126) (lf 52232909840411) (lf 52232909840411)) (lf 3490077)) (node (node (lf 14966595743) (lf 8043645206227906461748) (lf 14966595743) (lf 14966595743)) (node (lf 140200686117039) (lf 6051207670890045292552) (lf 140200686117039) (lf 140200686117039)) (lf 15101321425) (lf 3424597)))) (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (node (lf 12953329823) (lf 1008905279289163828) (lf 12953329823) (lf 12953329823)) (node (lf 106115691323553) (lf 7305631303900850290696) (lf 106115691323553) (lf 106115691323553)) (lf 15772442819)) (node (node (lf 1155085) (lf 864790093561856052) (lf 1155085) (lf 1155085)) (node (lf 1450121) (lf 116556286296136) (lf 1450121) (lf 1450121)) (node (lf 99739700883462732043010058) (lf 7231844329804901122060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023669)) (node (node (lf 1812127763) (lf 1008922873824018516) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 1053962166686482522) (lf 12953460909) (lf 12953460909)) (node (lf 14295916739) (lf 7305703369191469744150) (lf 14295916739) (lf 14295916739)) (lf 3252619)) (node (node (lf 14698111123) (lf 9371999917527620468764) (lf 14698111123) (lf 14698111123)) (node (lf 12953526455) (lf 1103496269726875696) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 7305766433879904206896) (lf 14832803997) (lf 14832803997)) (lf 3244337))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 954863183272247350) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 8191120055436793167880) (lf 14161584323) (lf 14161584323)) (lf 61030076604459)) (node (node (lf 647185) (lf 1008906381149601846) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 116556286296140) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996997) (lf 909828289194442764) (lf 5167996997) (lf 5167996997)) (lf 8121147479)) (node (node (lf 10182836931262867980292) (lf 8053882887) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282405043) (lf 1103469878763061256) (lf 12282405043) (lf 12282405043)) (node (lf 14295802005) (lf 828752502127362080) (lf 14295802005) (lf 14295802005)) (lf 3244301)) (node (node (lf 103914386186389) (lf 1008900880974020652) (lf 103914386186389) (lf 103914386186389)) (node (lf 104465551409306) (lf 1103496271471706186) (lf 104465551409306) (lf 104465551409306)) (node (lf 123710025195727) (lf 999913478834339920) (lf 123710025195727) (lf 123710025195727)) (lf 3408193))) (node (node (node (lf 13221568645) (lf 105562176487435) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275589) (lf 954868679756578880) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042021381) (lf 8191210127429340741640) (lf 55531042021381) (lf 55531042021381)) (lf 1957999)) (node (node (lf 1433735) (lf 116557292929096) (lf 1433735) (lf 1433735)) (node (lf 846773498580074636) (lf 6845923404) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731143) (lf 828753600833699860) (lf 7449731143) (lf 7449731143)) (lf 2105589)) (node (node (lf 47832447049751) (lf 819740899189112860) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 134702523645972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430036119) (lf 7305766425083811184672) (lf 14430036119) (lf 14430036119)) (lf 3227927)) (node (node (lf 4228128799) (lf 954857687056285740) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956063) (lf 5534689829625983565832) (lf 69823350956063) (lf 69823350956063)) (lf 9371954918371161129118) (lf 3195211))) (node (node (node (lf 1122313) (lf 85768618082315) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 981890279936835648) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 6124985642184786214924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2105583)) (node (node (lf 9731940489) (lf 119852807847943) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 1144030862041186388) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 7674737328758622568468) (lf 53331750363153) (lf 53331750363153)) (lf 140204310257855)) (node (node (lf 1220745) (lf 85768618475548) (lf 1220745) (lf 1220745)) (node (lf 101717107859607) (lf 134702523744288) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 999900283486847014) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211553)) (node (node (lf 12819095703) (lf 98962757976116) (lf 12819095703) (lf 12819095703)) (node (lf 17114325175) (lf 7231799291609604079624) (lf 17114325175) (lf 17114325175)) (lf 123710025113761) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 15100813469) (lf 1144013269855141940) (lf 15100813469) (lf 15100813469)) (node (lf 9445602264933595545760) (lf 7674584199774221926408) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 6778806309)) (node (node (lf 81000834017446539126980612) (lf 981883680853491723) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994466657705893576714) (lf 119853479051336) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416439491) (lf 828753600296828940) (lf 120410416439491) (lf 120410416439491)) (lf 2023651)) (node (node (lf 14161191059) (lf 116557293076564) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 123152148234336) (lf 12953460909) (lf 12953460909)) (node (lf 14430134419) (lf 999900282413105174) (lf 14430134419) (lf 14430134419)) (lf 3449251)) (node (node (lf 18143888236557) (lf 8043591158634331406380) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581241) (lf 134703463465030) (lf 1581241) (lf 1581241)) (node (lf 69825498701915) (lf 8191246178216592326704) (lf 69825498701915) (lf 69825498701915)) (lf 3391797))) (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 9371909859828724056118) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 7674638242969750470664) (lf 15235342531) (lf 15235342531)) (lf 131407411765419)) (node (node (lf 647199) (lf 1144014369970962486) (lf 647199) (lf 647199)) (node (lf 3288702989) (lf 1053959967663112268) (lf 3288702989) (lf 3288702989)) (node (lf 44535388872717) (lf 7674737324360576057356) (lf 44535388872717) (lf 44535388872717)) (lf 8523800631)) (node (node (lf 12147925139) (lf 139646433263623) (lf 12147925139) (lf 12147925139)) (node (lf 1499315) (lf 1103489669972656136) (lf 1499315) (lf 1499315)) (node (lf 52232641470487) (lf 828753601639006240) (lf 52232641470487) (lf 52232641470487)) (lf 3162383)) (node (node (lf 103914654638221) (lf 94566053642284) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548445) (lf 1103512765488545886) (lf 1548445) (lf 1548445)) (lf 140202833862863) (lf 3547567))) (node (node (node (lf 11074183301) (lf 117656804573195) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 105559827775552) (lf 11611185285) (lf 11611185285)) (node (lf 116561454579844) (lf 8191237149027105013768) (lf 116561454579844) (lf 116561454579844)) (lf 69826438291503)) (node (node (lf 7600842271574581133446) (lf 123154362794056) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 8053899340) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 8781397857995132813332) (lf 14966989007) (lf 14966989007)) (lf 2007229)) (node (node (lf 84023517546408279781031942) (lf 7822284264148849655836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 1103469879702585366) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 8191246169420499304480) (lf 135804653068439) (lf 135804653068439)) (lf 3162395)) (node (node (lf 6375596059) (lf 1008900881242652716) (lf 6375596059) (lf 6375596059)) (node (lf 11732696719070564040734) (lf 6493920521460625080328) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 53332689952801) (lf 3178833))) (node (node (node (lf 1188989884648439812) (lf 864785695515344940) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1450151) (lf 105561170149440) (lf 1450151) (lf 1450151)) (node (lf 117661100425350) (lf 7010429357724455305228) (lf 117661100425350) (lf 117661100425350)) (lf 2105553)) (node (node (lf 10805715081) (lf 6711508999) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 981902374564741206) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502259728) (lf 5903651740395191353366) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1153061708849987774)) (node (node (lf 1515657) (lf 1144000075715411996) (lf 1515657) (lf 1515657)) (node (lf 135802505322663) (lf 134702523777060) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 7674728331454972461094) (lf 122610245066907) (lf 122610245066907)) (lf 3162407)) (node (node (lf 53328528793629) (lf 981883680853688372) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200551833759) (lf 5903651732698609958920) (lf 140200551833759) (lf 140200551833759)) (lf 17248821457) (lf 3490139))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (node (lf 53330676293649) (lf 98964100186164) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028256) (lf 8191047997842755108872) (lf 175926223028256) (lf 175926223028256)) (lf 1859683)) (node (node (lf 221195) (lf 954857688062918700) (lf 221195) (lf 221195)) (node (lf 11879620745) (lf 119852807848008) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 8191020978444014092300) (lf 44535120453641) (lf 44535120453641)) (lf 974947)) (node (node (lf 14027202705) (lf 128649974611975) (lf 14027202705) (lf 14027202705)) (node (lf 11215908654132681342992) (lf 1144031961552814166) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 828750302432985110) (lf 5839167571) (lf 5839167571)) (lf 2105569)) (node (node (lf 10404368998033136959498) (lf 8265123215508996046876) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076626847213796245654) (lf 1103489671985922086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990912328639266970) (lf 882806693443436586) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326247))) (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 15101075617) (lf 981884780365316150) (lf 15101075617) (lf 15101075617)) (node (lf 4765294659) (lf 7453232278088559411208) (lf 4765294659) (lf 4765294659)) (lf 56631493189671)) (node (node (lf 6346382602072256233604) (lf 864791193073483830) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11611234467) (lf 8053882952) (lf 11611234467) (lf 11611234467)) (node (lf 1053955576127045770) (lf 7305676342096147333132) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 119855827959898) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 128650914381924) (lf 12953460881) (lf 12953460881)) (node (lf 186922681647172) (lf 7674737329858134196246) (lf 186922681647172) (lf 186922681647172)) (lf 3211529)) (node (node (lf 1279038238836817932) (lf 864785691555921964) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819259547) (lf 1103492972534120516) (lf 12819259547) (lf 12819259547)) (node (lf 69825498701855) (lf 936856486981271620) (lf 69825498701855) (lf 69825498701855)) (lf 3424567))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 100063612010550) (lf 15235080355) (lf 15235080355)) (node (lf 46734143692867) (lf 909828288926007304) (lf 46734143692867) (lf 46734143692867)) (lf 1071985919098699946)) (node (node (lf 1302673) (lf 105558217064459) (lf 1302673) (lf 1302673)) (node (lf 103915460059277) (lf 119854821228620) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465223) (lf 7305586274501646270484) (lf 5436465223) (lf 5436465223)) (lf 17114783927)) (node (node (lf 12147925125) (lf 774704902646890524) (lf 12147925125) (lf 12147925125)) (node (lf 169328347856932) (lf 1103512759717183496) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104422856248672278) (lf 828759099197227040) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326223)) (node (node (lf 8117414157133615939732) (lf 94564711497772) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685058205) (lf 6124949611188743929864) (lf 12685058205) (lf 12685058205)) (lf 140202699612367) (lf 3227975))) (node (node (node (lf 188423) (lf 85770967253020) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 8265096213702441074752) (lf 56628540203047) (lf 56628540203047)) (node (lf 47833655337027) (lf 8781541966586139164680) (lf 47833655337027) (lf 47833655337027)) (lf 16040943823)) (node (node (lf 5435957261) (lf 9060679752) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 963886876543598676) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 891813891221798932) (lf 14966972615) (lf 14966972615)) (lf 1720444884563640414)) (node (node (lf 10805764245) (lf 85767007830044) (lf 10805764245) (lf 10805764245)) (node (lf 11437512784544503578662) (lf 1103496267982045206) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843413) (lf 828755801064947750) (lf 1843413) (lf 1843413)) (lf 3375389)) (node (node (lf 10805829787) (lf 819754093328646196) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 8191020976244990836744) (lf 106115691372719) (lf 106115691372719)) (lf 193520556703776) (lf 3342673)))) (node (node (node (node (lf 286731) (lf 3514795) (lf 286731) (lf 286731)) (node (lf 10625756967207516225552) (lf 963869283015376948) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691421881) (lf 828750301493461000) (lf 106115691421881) (lf 106115691421881)) (lf 6913024067)) (node (node (lf 1269899) (lf 94564711235595) (lf 1269899) (lf 1269899)) (node (lf 1351817) (lf 8053686344) (lf 1351817) (lf 1351817)) (node (lf 1663051) (lf 7231799293808627335180) (lf 1663051) (lf 1663051)) (lf 811059)) (node (node (lf 1812111379) (lf 8053686283) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 8634085152666482901082) (lf 11879702701) (lf 11879702701)) (node (lf 5839151123) (lf 8191075027137100775446) (lf 5839151123) (lf 5839151123)) (lf 3187075)) (node (node (lf 120407060603027) (lf 1053928081826021404) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 134702523875376) (lf 12416639157) (lf 12416639157)) (node (lf 14832853149) (lf 891813893100847152) (lf 14832853149) (lf 14832853149)) (lf 3309867))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 1053942375476985910) (lf 2617548835) (lf 2617548835)) (node (lf 97322144410151951708749891) (lf 7231889363602151653384) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1925227)) (node (node (lf 774704907278172292) (lf 954863185621057590) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15771984035) (lf 1008922871206674508) (lf 15771984035) (lf 15771984035)) (node (lf 44535388921925) (lf 855785093665898508) (lf 44535388921925) (lf 44535388921925)) (lf 2023543)) (node (node (lf 29139004465157) (lf 6845923339) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557187603) (lf 1144042956669255786) (lf 3557187603) (lf 3557187603)) (node (lf 14295916741) (lf 882806692369694746) (lf 14295916741) (lf 14295916741)) (lf 3326217)) (node (node (lf 103914654638235) (lf 9371810775139363586092) (lf 103914654638235) (lf 103914654638235)) (node (lf 104466222563482) (lf 1103496271203270726) (lf 104466222563482) (lf 104466222563482)) (node (lf 105785658228184424395685918) (lf 999907981276201030) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3309887))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 105558217130048) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 7231979435594699227144) (lf 55530505183301) (lf 55530505183301)) (lf 827469)) (node (node (lf 1433739) (lf 105562176946240) (lf 1433739) (lf 1433739)) (node (lf 792728653582860428) (lf 1053965465221333068) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 7674566191972782178324) (lf 6375989323) (lf 6375989323)) (lf 25233924214)) (node (node (lf 7822230220957683957892) (lf 810733699934355484) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 1103490769752735756) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577716439) (lf 891813892027105312) (lf 16577716439) (lf 16577716439)) (lf 3277077)) (node (node (lf 1302559) (lf 1144008871808434220) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 7231754255613330292744) (lf 35738356211743) (lf 35738356211743)) (lf 9371954918371161194702) (lf 3424585))) (node (node (node (lf 1237127) (lf 954848891969896476) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 8265123235300205346880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687883331) (lf 5682263784414951669772) (lf 56630687883331) (lf 56630687883331)) (lf 140203773485263)) (node (node (lf 3288604689) (lf 116553870311435) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 1008922871475208276) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 7305793440084505690132) (lf 53331750412361) (lf 53331750412361)) (lf 141304358887615)) (node (node (lf 1515671) (lf 954848888547278876) (lf 1515671) (lf 1515671)) (node (lf 101717107957927) (lf 1103492969715548186) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275530) (lf 891813892429758502) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522845)) (node (node (lf 10671579287) (lf 864790091213045812) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117023) (lf 6124994647185017716744) (lf 140200686117023) (lf 140200686117023)) (lf 17248821471) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3441003) (lf 548899) (lf 548899)) (node (lf 123708011454623) (lf 98962892423220) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 7453205256490795139080) (lf 141300197744801) (lf 141300197744801)) (lf 15772442787)) (node (node (lf 42334217805837) (lf 98965106786356) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515657) (lf 1144030862041055304) (lf 1515657) (lf 1515657)) (node (lf 99740291179273090748661770) (lf 7305631306099873546252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007267)) (node (node (lf 5570224147) (lf 116554944118791) (lf 5570224147) (lf 5570224147)) (node (lf 11879686289) (lf 119854821310554) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 882806692101259286) (lf 14295916691) (lf 14295916691)) (lf 3260675)) (node (node (lf 8043492070650799079562) (lf 810742495758942252) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515703) (lf 1103503966308384816) (lf 1515703) (lf 1515703)) (node (lf 1008927827197329564) (lf 7674728336952530599984) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3309873))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 3422871587) (lf 954863184614424630) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 828759097586614280) (lf 15235326147) (lf 15235326147)) (lf 13355938164155175485482)) (node (node (lf 385035) (lf 100062269456395) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 1144030862041055308) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 936849886958714892) (lf 42336231399437) (lf 42336231399437)) (lf 8121147447)) (node (node (lf 10182981046450943836164) (lf 9060679780) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1482931) (lf 1103473177297993736) (lf 1482931) (lf 1482931)) (node (lf 9003002017000365523092) (lf 7231862355198526914592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260685)) (node (node (lf 103914386186381) (lf 94564711465004) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581245) (lf 1103503968053215306) (lf 1581245) (lf 1581245)) (node (lf 140202833862875) (lf 7674737351848366751806) (lf 140202833862875) (lf 140202833862875)) (lf 3440961))) (node (node (node (lf 10000375941) (lf 9060286475) (lf 10000375941) (lf 10000375941)) (node (lf 11611185315) (lf 963875879145537600) (lf 11611185315) (lf 11611185315)) (node (lf 97926090784102505085681668) (lf 7305793433487435923464) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 69826438324327)) (node (node (lf 1695879) (lf 117653516124167) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 128649974808652) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 7231871355800711905300) (lf 7449862223) (lf 7449862223)) (lf 2105565)) (node (node (lf 10256632915856606773254) (lf 819740900799725596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002839869819446395028) (lf 1103489670777962516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631495) (lf 7305793446681575456800) (lf 122609976631495) (lf 122609976631495)) (lf 3277079)) (node (node (lf 6375612447) (lf 8043744281021662281772) (lf 6375612447) (lf 6375612447)) (node (lf 11732417495893667069982) (lf 5903624711100845686792) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 9371954918370892693662) (lf 3244363))) (node (node (node (lf 1188959098322862084) (lf 85770967498780) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416508069) (lf 1008911876358930496) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768159698950) (lf 6272559594774731063308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1958097)) (node (node (lf 10805715085) (lf 119852807847947) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 1053958869091172436) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 8191246162823429537812) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140203773386943)) (node (node (lf 1515669) (lf 85768752693276) (lf 1515669) (lf 1515669)) (node (lf 135802102669479) (lf 1103489671583268896) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350171) (lf 1071957877524906022) (lf 122610379350171) (lf 122610379350171)) (lf 3244321)) (node (node (lf 14966579351) (lf 1144013269854912564) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 7305586267904576503816) (lf 17114325167) (lf 17114325167)) (lf 15101305041) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 864791189114060854) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933595480224) (lf 6494001586253917896712) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 6778560549)) (node (node (lf 81000834017453136398098442) (lf 98962757812231) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884478223274941366282) (lf 123152013983816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509461699) (lf 7231871351402665394188) (lf 129206509461699) (lf 129206509461699)) (lf 2023635)) (node (node (lf 10403111059) (lf 1144030862041055239) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 1053965465221365856) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 7305766419586253045782) (lf 14698569923) (lf 14698569923)) (lf 3514795)) (node (node (lf 15944730714125) (lf 810742497637990444) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819341483) (lf 134704134553680) (lf 12819341483) (lf 12819341483)) (node (lf 53332690001999) (lf 891817192172601406) (lf 53332690001999) (lf 53332690001999)) (lf 3424565))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 981884781036519478) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 8191147077034557440008) (lf 14161633475) (lf 14161633475)) (lf 130857656139978)) (node (node (lf 647215) (lf 105562176553024) (lf 647215) (lf 647215)) (node (lf 3020201997) (lf 117655797940300) (lf 3020201997) (lf 3020201997)) (node (lf 5436448781) (lf 8191246158425383026700) (lf 5436448781) (lf 5436448781)) (lf 7986798679)) (node (node (lf 117108525670547) (lf 139646433263627) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 1103490769484300296) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 7231871362397781671968) (lf 47834326425623) (lf 47834326425623)) (lf 3211535)) (node (node (lf 121506840682637) (lf 954857684640301100) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559221) (lf 5460866824533992112136) (lf 12953559221) (lf 12953559221)) (lf 140202833862815) (lf 3457347))) (node (node (node (lf 13221666949) (lf 119855827861515) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 105559961993280) (lf 12148056197) (lf 12148056197)) (node (lf 13222035588) (lf 8781532959386884407304) (lf 13222035588) (lf 13222035588)) (lf 13503516619794991923246)) (node (node (lf 1187857) (lf 9060515912) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 139646433280076) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 7231916391796985692180) (lf 16040730831) (lf 16040730831)) (lf 1810621)) (node (node (lf 12282224791) (lf 7896071240443822080028) (lf 12282224791) (lf 12282224791)) (node (lf 30239992635415) (lf 1103478675795738646) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 828753601907441700) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195163)) (node (node (lf 4228112407) (lf 94564845912108) (lf 4228112407) (lf 4228112407)) (node (lf 12953575607) (lf 828743704423596040) (lf 12953575607) (lf 12953575607)) (lf 193520556818512) (lf 3211601))) (node (node (node (lf 1188989885118226438) (lf 94567060275244) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12416508041) (lf 1144019866924908608) (lf 12416508041) (lf 12416508041)) (node (lf 117661570228358) (lf 7231790286609372577804) (lf 117661570228358) (lf 117661570228358)) (lf 2105521)) (node (node (lf 11879456905) (lf 9060515916) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 1008923970986836054) (lf 16040583343) (lf 16040583343)) (node (lf 15101206735) (lf 7305604289999667413014) (lf 15101206735) (lf 15101206735)) (lf 1153061708313116862)) (node (node (lf 828750302433935496) (lf 8265096193911231774748) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802505322647) (lf 1103489671851704356) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 8191237165519779430438) (lf 122610245001371) (lf 122610245001371)) (lf 3211559)) (node (node (lf 53330676293663) (lf 1008905279020564532) (lf 53330676293663) (lf 53330676293663)) (node (lf 9371810785588483047582) (lf 828747002958528520) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15101206689) (lf 3162463))))))
set_option maxRecDepth 524288 in
private def p28748 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd663568358894f024c25344ab812612aa139c07104e50ac604882b082cb01bc0b240a9811a02a2053c08d014d02b604680ac8a6f1aac29b43558d5a0d521adc6ad06b50d4e35683529b8b023c6e24197811e065a23ec07308f911fe039847e9bcf1ab46f34479887211e26dfc0711b7d3c0e38186e09d573aac03b4f01810e043c0cd81829d0f185401c47298e5220bc3ca830c838b03ac74341c3838a1b7c0e14ddf8bea377a77fc7dd09f53bf621083dc86170b74185448180e6120277dc7550f593be61dd83b09def14642c34ef58cca1ebe38086fe884320143d7441988421b6420c47db8f621f6a3aec83f0eb93906720826e9de7023c0f98eec9de307a406e4eef85f219ca135c06904d538f626e86848e87100c71e40c18e860302776c1071dd7137406e4ee99cc202723a7c81d0e9d3b9e24384f89dcb100c1044ee38112206a714c7c30e491cf60608e290e793b8618880dc96371d7c3e24b0f88563b0257dcb1b161e168457d4e659cca030271fc2e11c7d3b760838edc9dbf1f143eac8410fa93b7604882ed01b912a604984a880f70194060873d107e1c9403d80071d710c7e18f80dc9ccf03047338158895b024c2564edb80e20bbc06e4ed9891213da769c1db010e3b4a76bc5db09f9256620189589dab0d843c24ed3822a3b461b0881a9d9f18a43a24ecd807a0272765c6290cc51d1606087451d93201440f86629d8f3a2c3c64ec580ca121c23a4e459c8a03023a3c74701811b9637283dc9d8701940ac4ec18c6a126a6eac5dd1ba93afe74587e09d7b1cf40604ebb85660c2275cce4104d5209e42188270d253ace0328eb29d6f3a2c3ca4eb581d201fe032807e9d67010403b4eb181d20b6c3c24eaf80ca3972738c403061939462ee84fc8f0b019473888050f0a09a400980071ca139c6032872d0eb239c2732ce6504d93ab63aa87609cab00640608e550e211e3e402878e8f9b1ec43e64e619cc2030239fc73f0181395e0608e570305375606084fd1baa1cf2755ce8d04113aa603280e1013201e4753ce8b0e693a96285859b0ae13a8e2cd8b22853b022414e4e818fce1ec439d42c9811a03e41648e809d4320d43db4dcd8182373403c4e9f8a1238e238fc71f0fdd3a766fe85e09d3721243fcc8430ff120d641b88349d331d1406047eb90861faa716ce2d068d3a5e35d85a10dd53a5641e8dc29d270c8c20d474b8e9621043934e9189d6175238cc0f50e311e2641f87889d1f08d4314826e8f0320bc3c04e8d8eee3a2e41787289d0f01a4743481b80ce0304733815c8e2b1e0438a881b0cbd3a261a387939c5a1b3a399c7330f260c22743c03f00ed3a160778e729d0721043994e8180b2029a3c5c8410f15399673287809cff08842114e7780d239da73ec1d1033a030404d8e618e7a20fc398477d81ca0ae41844719811a0144053470f8efa1e1438787190e4a1f2c73047418e820302730ce6100f51f1e41787c69cf71e1440287ca9cf31e5c1844e77846a09aa73ac42b0a8211da739c0c10e7a1c3c3c883089ce301dc00281569cdf1ccc3c9c8410f2539b60498e6b89b20372734ce670181398e73180c08eab20bc3aa4e678eaa399641787409cc71d0c6f481568f2f1c643cb4e61801211d23a8c83f0ea1397e033804101d2397603b80c11b9b37343924763903a1d8a726ce4d0ef9396e0ec81569cb320fc3be475f90821d7a3e1c83f0f85395e3af8e5590821cfa729c7730415391672287448eaf1d5c40e87829ca3055c03b8e4f8ea2393641f87249c971dd4724c8410e95391e19184229c8b09a4721c7190f09205642188149c831e1406087190e8938fe11a82689c7b0c1c06087911b9b20fc39e47a98d623732390c7210f5138ee12282470d5138e62948e378fde1b4438fc71f107521163588e2f0e471c8c4224e35897e178a719c163070d38c635986cc9c5f1ac43754e2d90661e76421879c8e3b20d438e87b708091c8e39188310da138ae18084049c531c3c3ee84f89c4f141c2944e25878e1b82711c6bf08da1512710c6910691387e35886d09c3b378c01c4e1b840a178270cc5e1101a1c7c3dc84069c2f14242b84e158d7a1baa709c40706d21ecc3d2c8470f49384610284069c1f05140e34e0d908a211c3cd4e0b86560d22414c6ab066e05241aa47f790521a4a3f6c8370fd91fce42387f68f3f211c3f94327906e1e7a189c32706260372704c033006a1862703c24b05f20ac2702c3c30dc1380e17a82b09c031b346ffc5df1bfb20d441b880a9bf71af41e883669bf3141c2934df7803e00d422e423f847e08f41d94df5875e0ecc048823d05ee0ac26f9c3e5075d180e21c86029be31df441f87909bdf0eec1d947ab907e1eaa6f6c3c10dc111ee039847a9bd71f246f4c81d0ead379e1dc833706a5379606880d70071378e11f82410d5111e603984e108f1378627580dc9bbf13746eec1ed0ba1376e26284fa8fff20fc3ff4dd9818a034c1154dd78f86375641f87dc8c07024c27084a48bf7180c2fd86e08be717cc2f586e09ba3024c2198dd09ba7136c2e9c073086211ea2e7c5d301b2173a6e8c4d90949373e1e486e09023210c4084dcd8d9e1ba46e5c8311b93211c4224dc78d6a1b426e2c125032d370e35b86d08a2f145428b80389b831b4434583469b7f090c17a82729b7b166c6ddc50b0add) (q (ReplayFast.packedGroup 6 0x403e674848919c93706274847e8f6f101c3da87b70f3a20d46e04fa78a323e9a806cfff01ba023c1d948ffa01a234c22888fea01b114c22688dea01712cc2578c7ea0133e7c6e14e299c5211ca74dce9b0ae10db608280f719090d961b2868b06d9337616d82df19b9401e01e84b3013540162b684948e6f1d8c39b809a9e6f076479b500380f2400675f84f89fff024417b80dc9ffb03ac03b4ffb821a04546374ff98e221c9a7fbc7b5080d3fd601f80769ccf019c7334ff383b2060c75681589d8f3b1c14e4ff1856e3fbe11a829c9fdb018401c4feb8e061be27f4c2d904620ad414f4fe78aaa3f960f7811f02c93f8e2a684e708fd118e27084629cd3074c734815a9fc30cd41e383549fbf158422e47ed8a0e3a5c29487ed10953f7618a84229fb7050c1aa4fd984b60d4a7ebc5910dc13f5628c85829fa70f2c74b4fd185ee0ffa231c43908f5116e22d802308c524be2ce85e0920b24144974fcf866e0eca7e6c7eb0a4d3f2e28985369f9306440e54fc782c63f16364855e9f871b241c24fc18b4217827dfc32b07a20da27dec3bf06a93eee364816307093ee61558dee9f6f0ef47dac7070dc13ece1e583ae9bfb37f436845738b3a15ca7d8c58f1f4d391e3848e4688b311643df87de9f5f1c243704fad9012202c3f588350a521a243684fab8a26160218fc30f063d3ea61dd86e09f4f06442c14f9d8cda19ac06e8f9d0a0218127d2c66d01b93e8e35a8fa18da23e7e75084069f3b087c10980dc9f370ef437041a78262069a7ccc3cb080d241632789049f2f19947cac2ab0c813e4e15583ac9f2308f41584f8f906a205a7c6c31508353e2e7bf876a9f131bd41d74f87810e02147c2c20503493e0e7528f818ff63dfe41a86d09efb137428080dc9ef714242ba4f7980d21f2c3e38e431eef1d04007826a9eeb022c268880e9ee7023407b80dc9ee3016c0544dc589ce079c2ab8dc50afa087c2e84f6f83da04147754f6d8ea21cc21ebc2dd08060f5a7b5c2dd08063da674c842107ad3d9e2c981cc9ecb11d4714ce2900f13d8e2c58197003e02a27b0c05101513d7e2e085190b0137162be8dc49e4b0264792820a9d57100c0ea8eaa9ebb077c1b081569eb714642c585b30b013d660738049097a027273cce790eb13916043806905ce076c7224e878c2e3a1a7abc5950dc110f621e843b0d51395e04482e31cad39c6738826a9eab06fc0544f5386c2043471f875702ad3d4626d847a9e9f1fdc3fd856e8b7b16f43818f4d8cd61be27a5c5090add39361178eb31c9a09a27a4c33506a53d1e264880e9e8b01bc0fa80dc9e871b1438185bb0df93d0601e8489097a01e479fcea70135394e3a88e529e7b199432147158e2a39da799c3ff077a3cca778c06f1de11a0e34186e09e77038401e80769e730b943a04f37822a060a79ac3ff1e670cf41d94f3187920b4a1f1c3e301b93cbe17881f91dd93cb60fc8de09e57109c2394f298cce0372793c20b01363c9674187748ee310bc3b84de185fe3782791c4e70ab611fa790c74d0e693c7e746820a9e3b12f404d4f1b89b6120278cc1591bd21c5a78bc4db0a0519f633e86e09db30b6476c81c49e2b10c422e4f13806e117a76cced90e493c462a0815c9e1f203c7294f0d888e04da785c1591d5a0612784c8030cc13c1e3a787169e0b10c42404eff856602aa76cc2351db13ba66f182629dcf3a2c03c4ed98f120a82769c71b0f353b364078efe9d8b1b1437c4ec3837a029a760c6f705fe0ffa75ec7f50d253ae674580769d6303ec0554ea99cf21cb221bce4f00ed10d621b84350d513a3e03b8e4f1cb51bbe17f86ef07fd39f638186c50b761be273dc80d0bbd39d60828502871303941c447338a12113429343898e6602621c0c3810d420e22738ce7b08e939960428ee89cbf01a475c4e5180d23992587c0e31cf9211e0798ee68e1f01ac387484383a6397a420c0ed1db120fe2648e50906f0b74738482f81163b02416c08b161d20ae1738ed2904b01ac7474823899e39d2410c0851d51207e0e98ec2903b074c7584819898e3b12409c0851d9901de032807680fb019403e407980ca01e20c1c087030509a60348268813b021404e429f81120a7a0c2c0870309061e043818688eb01ac23a4099810a026224bc08b092d11ce035847288ef01ac23b426f80d209ba136c06904d90576033815c82b3019c0ac415b80ce056a0abc06702ad125604584948933022c24c409b810a026a04fc085013d0a8604482a08937022c24d47f7906e1fda3e7c8370f9d1e9e41b87a68ed3210c3b44713905e1c4a3a6c82f0e99203e41f8ebc8e1b20fc38647d3907e20623dec83f0fa51eee3de87ba8f471ef43d1476f8f7a1dba0f2c80f03c92036407880c8ffb203c3fe47f5901e1fd23f7c80f0fdd1f4640787d08edb203c3b6442f904610ba403c82310251c6e423871a8f631ec441048058f62201a3f3c7b10fcd200e402881e8f8320744014779903a1de2388c8410e211efe42087c08d2720b4349477190561a4a38dc8250d2510be3df842e83cb1dc40f240198e36006238bc71700311c4e38980188e231c4400c470d8e1a0062755c0e900ca3aaa71fc0691c7d396e08a80671cb53c060e88f0090530ee44144e078122381a701c0911c05129604984a4815f023405740ab811a02aa1abc6ad06ad) (ReplayFast.packedGroup 6 0x29a616cc2d1a56067c64b4c2d8342066c6494c2b8da6309e38f8df8983f1c043704c178056006c22f4c118ea2055a605c53910fa122429784f500e601bc015801b02ee158c23090c51a4605ec01f810d1aae10dc40f4bcd8d621b9a452c36105ce39a243ec4f10a5e01b40398c6510b201c4612806f17ee13bc27a80d701a6018c015817702f62f8c60a810d03a621f429c85d10bae15ac37188a51cc61cfc3a3835f06c21f543d88c510dee319c33086630c5e1834852850d092a129c63048a580e201cc0368c2505d20b9c63386f718a121f6036807300de2fdc0e9810d00e2309406b80d31cce0ba417082e718ce30c462886f70baa15ac1d48f0b18051c5611790988a5f120c24384ef09e213d406b80d300de01b4031887d0e121c0433a867f0e2a14bc60588a50bae312c5fd8c3f02ee05ec5f38c1b021a074c42c8bcd18d60b7c7314bcd81aa034c1ae83ff216d22965e688a4981715ac038806f00da018c6108c2b17de30b460f857f05be309c045842b092a1f6c3a381d302f63022603c56308b92ff674e86d2914b120c24384ef09e213d40368c43114a3172297c4f509de121c241887d0dae1c0433a871509e2035c069806d0a5e175c5e68c43114b158c4524bcd8ac6233a297cc5d0b063f5429785688e2b035c069807100de01b403185d5189630ac62e8bfb18d60ba438a8c07010e076439f875f02ee05ec5f38f0118351c56036807101ae034c2ea8c2b18d618a4174806f17f6018c0bb817b17ce306c843810d03a631a404587151cc630d41d490b690fb120c24384ef09e213d406b80d300da009c43e8c4318ba2cf44528bcd0ba2175429c8bfd1802065c2ca8f9a97fb1b8c036806f17ea01c46118063010e07644158c4f0dee317c1748ece979b144c2c681770a6d2296036848300de121c5fa856902f605dc29c854f182643140e9810d02b21d4c3ac87550faa200c3bb88a50ad63c2c600857f18b22f1e2158494914b01b40378bf503a601c461180d701a6009c2ea86e3178e30040cb8199215608244528401189e3b0462f82e91d952f1e043882b2046313c17486f718bd2f160ec9022919f00ac00d846090fb00ac00d887d08c12296031836105ce214c734487d8a62121c35584ef09e213d437083bd10f9224e44988a504a624da44ac79d068d21f629890cf0d561b8443580d3018a08ac29a83bb0772031400d80a701a601c4037806d00c6009c43e8bfd07420e8c0cb8895178e2f045e48bc5179a043404482e303a60d84731489580e201bc0368063010a01140d08c1b18122fac6058c110afe0434171823503be415c60b487d80da2f5c5df8205119e21f444a904f0da5433e355906897fb433c5e2819f17f9433e0d0819b1785433638490689e43026c79081368cf30ba416d8c4d0cf230da865d0c318893d9600b80071ec943260fd817ea1630ef485850c791aa04c443350c580e64314243848919dd4316039806d17c6120c5f050c3890e12246d150c18e4a1f0c23950bf9d661c94133880ea17b09bc3ab815ca177035c85cc0c50a0542de037806d17f60d8462a4e7b8dd639ec42650b5867a0e1a859c7bb109d42c62c78191038d429e81390a7101d1d2e09b874b00ed42be1db841ea15b163c37050ab80e201bc1fa833d071542a6038806f066a0e1a853c3cd06cd429635f8ebd1c45428e038806f07d60e02850c6350541427e39587c9090e11cc004807887af07541eb509d9c9e056a84dc2db1ef1426616d8e5e8e1f1c3c1354e1383b2076c7095097867a42561dd83aea12708bc848c2e904d5423e27b8ee79dce1f82846cde508f5422e274847a9e9b1c047a650898196032437b8672a10f10cc2525085820610542f8822aa1071b1c37d508185be03943a0507f892e197c40187d8a0fb15b40c3507b8112021c61983a918091b960f182eb0dc941e60ec811502b941de03381e11d3141d622086a8a0e70314061843300be00e2838c57f0c0541be170826ea0db077c0ae4f0b83b204540cd8f0a8e2b18d438a4f9f9f3e1b4a835c4e50c7211042535069876e1b82833c51120cb1b243544ded8e1637b2830c1630d924182823c6890d16411a831c5930c093f861c88fe0a0c314642c084630abd15be2ce856ea0bf0f442034db19b5631342428db0a0bb30846b684851add416e6b38d710c6a35da82cc25b06b5178e2cc85e2a0af10ac72a5055844e108a349c6930fde149a826c6532099414e32a86e8a09f0afc41948918b16413a442c891110941463c983489123193c448474589a21d12827c093011e16dc2c2504d8ca2240a825c5090a514126049808f0b1a4102823c529208b0d243d187f0a087023404882d0a083144c2c3503d87820234048903ca07f024c0488f3ca07b0c54168503b8d6e40f21b4d03b06d140f61b486d120771c8441e50398b3a15c277bc093011e3bda753c03d00f23a9c40947f78fee212a7eec3c11fb940de3328684a06b393c0ab503380b602aa15fc79d057e0d2a125c24904961aa2818cdbd0b361fe440485e0a05f022416c8e98a05b3ac41e480a8a057133421584771dbe126a814c5f10bad409e034822f0e194096268842b0c5211da811c1151ccd408604584cf101d407e07280ef178940760a3835aa03703e416180aaa03318bc1585017820640560f580dca027040c808c1ed01b9))) (q (q (ReplayFast.packedGroup 6 0x122c5f081711825122e036848b0bfe05dc5eb448b890601b4444817118310d3e0e0885d182e01cc0368c451886303c24185ff189107065ed885d182e122c039806d03ae0d3c59d8bdf188a310c2698483084e31242fb86df0cf22f2c5ee887d03820f14670467980da018c04280e30cf21d1a36fc06d00e631140378bf30a82134c3e684770c5219dc626434f90ba305c245807300da221c5ec86df17c60d3c0fd8599198a2f762fe86e08dbf305c42e86df17b317dc5eac17711112236037806d17ea120c5fc46df982e2174443848b0dbe3ed2444c06d218a2f92443c06d02ee2cc236fc06f00da1b7c1a78bd48dbf0a342a0859903f61b7c36c8605018a006c8168887052601b45ee834f869e0ef4670488780da2f64443817717c1221e1dd88890ac2221c228888c97b301b41dc83bd19c22f6415c8bbe97b72174038806d184205dc5ed485d80e601c442e8c5f1ade05dc66c4c5f98be010c42e848b00e633d469585db0bee17fc2fe8ccd03ae331c6738b9d0dc2332c67083511bcd3386013801b0ace053a665c0e9033233ba663c0e90bfa17dc2ed807302ee2d6437083bb19de066403980c50036029c640806f198e33840748cef1daa067467583a1199533360398ccd02ee353a695c0d7217233d662f848910ba01cc6d6817719e933c61b0881c99df3c7c03b4cdf8e4a01da66bc2b901393316383860498bf01cc60b885d1b4605dc677485d890e121424584d3182e01cc038806d00c633140f0854110ba31a46b686770d0236c46c6862901d6317c61f485d8916305c2428487198a01c40bb8cd719e21594149885d19bd33ee1498d9699e342ec6784cf98b5a20143ad4cc580de345c0bb8cc499ef01bc03681d703c22faa670c07100e6336416d829319c11c7e38f86d299e71a742af4ced97d242ea674c3bd032d338e3f887a306953376015801b0a621172667c6a70d42157a42ec4d300c607842a0885d187f03ac16d880f1cce1c940028076924308d472f491985c239da43ec0c5003621f2449c6b70f271e4c705486b8056006c35584608917122c449806d10d624642f6817718952466449848b10d6248448c81770ace120c03688cf18852466449886b00da30fa47fc191067a0eba476c8ff11da113c48c4921999e21ae245889310d61214244844500e633742f6892099bb01cc0bb8c6890d7122c44980730056006c43585ed02ee159c23090c31b4d336e6a884871a9d33266ab84871ab124ae0bb81731aa524860bb8dae90d7159c435491585263662435c8cf02ee36a2245c48b125a21ac495846d0d66248436688330fd633242428563122933264498177091624b449586b30d9a20cc3f5886b112601c40368c210c52313433b8c490906310c29a89158a5a2452435c893199201cc0368177188a430c4354ccf912601cc0368cce9993224c29a88ce912701cc015801b1126332467a845f21893326039889319ee17b485d4cbfa05a19f25f3c5ed0a05224e449848717ce42ec67c848719d232fc1ce82931992338a5f3c893090a121c015801b19b617b45f38cf099b733cc5f4c02b00362f9e2b3845c912701b44498bdf0056006c5f38be5180e43125f3c53900da2fa45f34239847208dc38d4cd38d9a1c6c4184be782f62f5a449c06d17ce00ac00d88930bda159c5f284612189224e245892108da24aa245c0d7018a01b42ed852f0916224c2818be497d301bc0368bd503a601c45ed807317c6018c340867717ba2fa466e80ef09aa18a46688477002200547334cd18f921f1c6f48741001a0562449c5db091601cc0368893199f05dc6224c61851a3072449c52f091601c403681771892308433b8c4d0c52224a3e8c7d1107530fe0bb8c48961f021c58749418faa1dfa49bc2e71da9122e245817718c1224e64989408f9f1e741a5448b98c214bc4498c3f192624dc2ef880b0f9e187c2454c3f80e630fa449cc610a5e42ec4498cbf851a334a449ccbf00e2336c0208cf905b633246678c930732224a667c40101d60acc1838eb90f2933260388cdb05b603ac117806f1992034c0bd8ccf03a620747598ed506ba1c946768e591d8209ac3148cfa997f0a4c6714c6b98e2074c6364c618a5e035c0628c610a0633a2630cc6118d5324e6ff86d298d715a429a80730a5e42ec634cdad18cf12146d34c618a5e00ac00d856310d6121485d84611b4d317e84d801108ed21f60e080a690d7035c06280730a0636b2297c07300da00ac00d852f10d63114861887d19ce14d4230487d90d601cc297806d188a36bc0378d1900e235bc27884f501a604a401f810d10fa1c94393872d0ea23a0c72487971eba367c62f8cb318c205fc84281ad033234c409b81d90a4a056429c856898c301cc0388d6f018a006c6c782db1dfe0c2262fc06d00e6311401f80d30136204c0cc81a1033e353c69883a9210a362415b8d8e90fb01b40398ff5188921ae297807300de21f44358d2890fb05dc43e8c172189316675c87d6987f0a346684c0b8e023ea243ecc0b09ea13c4297887d0ad214940bd80c500e6006c01f810d10d635744868cbf187e06640544c3f80e201cc6c1803f026e1d3c3958eb3038a35941428d9c921b0684790486b981613c42b486ab01ae034c2e885d70b1a307c2c686ab0db22434369883b101a0ef443585e1040a41a44624c358776) (ReplayFast.packedGroup 6 0x337433f86e105963b0a09cc171007e01dc39287510e4e0064243817100e201bc09c8bd1082a346c6b9810d1eba368420b85f1059236d220bc1710032121c0378d1b021a21ac724803f0056006c22e85250a6204dc0cc8dd9082e41a220acbe317a10b260f0854102b104e600c848500e235b42438da70e5a1e5c39287d31cb20354039806d005219dc3408db11b1a135431482df061239dc32f82b32032361a00cc0d7018a01cc00c82c9088e04e48618be11b5904e60b88073088e0064164803f17c636b40768cdf088e00640b8806f00e6346408682c917c636b407681390be236bc0f084c90a5e18042fc8b9d018a006c3ae86e107420ef41dd8d31014e3cdc0cf8cb282730064223807302e20b240378d1917c636b4076810d00e235bc03181391b5e0784264852f082a363c16d81c50e4a203c04480871b120ea46984415888e00640b8806f00e63464086803f05922f8c6d680ed027236bc0f084c90a5e034c06284150456066446785250e9514be03780731a3201c46b780630702367c173836110a6398a09cc44700e60b240378d1917c636b40388d6f0b3214bc49681390f6e0f2c1b0838111691ede0398d8f03f6367c20a88c908163a843694139803205c40378073088e346401f82c917c636b42cc852f125a03b408680711ade07ec036830105b6071439287270e5a0a643a88e490f2e093c4678f5d0a4a04e43db830c97c7035c0628be18bfe140a5ecc0c50056006c054845d03322f625eec86b018a006c7aa8cbe97b70ae404c4bd783c2055a223c17b059301cc1648d4f088e0a4c6a545f3979e140a249c1df126d111e0b8807300de0b24686810d00e235046a78019038a0b6c39287890ea23d746aa84470926325c61683a91fe23512249c17100320b240398d4f088e06640388d41038a1cb43cb82db01d6031400d8ebb014d111e039806f1a1a04340388d41038a1c943938e49007e04dc29288cf1aae1134223828d1a72216481342c982e2006401f807300e201bc2f982c917ae124c05d81d303aa344c6938d15091224340e28d230e4a1c9c72c8e49119e149409b8013022209a481d85671259124e00c817101d200fc039807100de2f6c6c08d271b36043424981c497b700640b880e9007e24346774bd98a4a04da5ebc2c9003203a40b8803f00e601bc5ec890d05262f5c68c490d8bb624325ecc2c90be600640b8806f00e6349c0e9810d01d200fc24980768ee31d44724881f026e14e436fc5250ad1124e39287270e561d447248779103e04dc105853906c714942ed8568859317cc00c817101d20314039807100de006c0cc81a103360d8c6c08d27197a34cc0e980a70566124c16482c31ac6362c759822f05c23b1a249c06f00e6349c0388d811b362f6c0e28ed50e4a36dc3c483a91fde362a1b1c1710342066403980c500de006c1b180a919210d8e0cc8171034201cc062807100360d8c0548ca086c7074c0b8810d033200642448bd9034203a401f807300c61b7c6598293195a2f6c0e2881d1daa1c94393836306be32e43a883a9103e329c0448ed910fa203c28684930c221dc25edc07305b60b9c1708d95075236125ecc19900e6031400d80a918592f5e0e98cee97ab1c945e9c75d1e6d2f460b88129125301bc036817e9113031400d81b7186917ce039806f1112074c0e881d519fe347c1d0888903a601bc03981d71a522d942f990ba9113035c0628503003205c4074803f125222225e7c5f717b924a675c87769113176c00c817101d201cc038806f041606844448ca1185a324449483a1074632e47a98ca69253034c0cc802700e605c44448c2d032e162c0d08073169e2f72444c1990dbf031400d80a8803301cc0368171018a006c59f8c45003205ec60a88891252318c2fb86df01c62f448168bdc8dbf17dc2ed806d00e62cfc36f8bdc9253176c036807300de2fdc0e9810d02b21d543bb875b100a2cfc06980c5004e03c410586df033206840cd8bd11806065c7b1856b0dc217bc63284c90b592226036807300de2fdc0b88c45003205ec60a81d3021a05643aa87772176318c078890d041606640d0888917a124362ee852e911301b4039806f17ee074c08681590eb21e5c062801b014e0acc486888918612436036807300de2fdc0e9810d02b21d4c3c58071184a0b847f74889818a006c05382b300e201cc0368c25058630ec16d80ef061121860d08860910f031400d82c5014d21f604482350e212186071809a90bb04dc3e8c74d0ec11236015801b0b22117200cc0190ace123236fc06d00e601bc5fb81d3021a01c461286df04161ddc3ba87550ebe3d7462883a11e02300a36fc07300da06845e880c50036066461a454383423c9a246c06d00e600ac00d845d11da315a224c04501c6243200cc0d7018a140c036807318c605c4622806f17ee05ec60a86df0bba132429e854301e204340388c25125a123402686cd106208e443080631252113c22484fb0fce006236fc07300da14e40b8812901ae034c632852f0ba215a449685130b1a1ad429b8445091b1b343e8848c82e3035c0b880c50a06217460b807300da1b7c6228c430906312236fcc1710ba2f5233cc07300da304c60c84831829122e2418c28869f2f4c2418bce838330e42418c3c82e3217460b807300da07041a7848b182a05c45f1448b80da)) (q (ReplayFast.packedGroup 6 0x134483f4c2f81c63c92616c1db1cad14c60718530985303b484f4c23810a420260ec0f30619211e265884691db1ad447648b5811a22d260dc04719ad30660ee907c982f1aac8334c1581ce3c72609c2f1202d30360f69028981304547f94c0581ce3d0241fc0f1107d20de0778836905f1344417482d899a20b2412c2e51049208e0358822904300f44104bd18b1a2f4242cc4c510b11d2e0f9874a980707cc0e24c01878e3f6a430c04510c12fee3848fdc97f30bf41394bf787a238525fac1f91d812fce07d902c97e3163c7d3481381c2204a5f7c3b71be52fb60a18fe097d718ec7034be797ba2f9c0554be98952129c28984330a6d2f9e01080230562036c2534be58c521c3a5f1c19117c3160c35383b297bb032406582b1006e129a5edc4eb05f203725ecc4e70a9a3c125e8c191110d0e0e19e838297933e046de4bc39f1e1b425e0c6a7070d2e2e07d80ac8e1f3d943874b2d89d607e437b85d4925b08d483749158e061bf2486c05d029d23b62838548919f1afc35a86bb16590b061d982c11be923264fa8a93026225aa45ac06d01ea3782446c22f05ce09a2444c0f51ec1221e28985828a871ac42a1487d88623c6a435c7090d09216621484af09291f4e1ff83b707651ede1218e028e97138c2bf85d48e47164c1e48fb4882f00fc7fe434f85560b32165cead030d07063048cd2827318a48484019838204e400c90bb182e1c8a0b8c1d5108904e60e08139003205c43a5834f090a0b2c5e7806f10d62d8a165c5ed0bfe01bc165841703a207540eb8d010742348220bc06f1a1e07740f18cfd07423422165c485007e17b42ff806f00e2018c20b8d0b1a06343c165829309a6322c682808501c21dc616d8e5c882f121420b80c500de006c8168be9191d105e074803f0bb60684677434f8e9601bc03681c116662f3c1a78417178201bc03681c10e96006409c85ff0bda2fec67b84d317d605c402280e3034201b4037807117de018c1498bf105b61cfc7418bdb051a2fb23a5c01903822fa4391c06f111a12142438d248cff1a6434a855e8cf306b405445f38a12149a2a1c7230dcd14c6022854288d71c7436944478bda15ac2e841c1982e07020e2c57f032d07060e2813902e2006406b80c5088e070423585028a5f157c2b4446b82f611ac297810d0bda159c47681d300e201b46118c3918ba0b6c077854109a6399a297c10d018a01c4036801b166a302460682db0a5e42ec2f68c1b03c2134c2a08e67205a407a297c0d7018a17ca246c5db0a05122e0e980ef1ccd11ae20b80d7018a01b428188590ace2f3c42d844d1679105e0438085011201b41a78bc307462f221a7c0c5003640b20e0c1c5003201b424581c1010a021c1a78889180a120c60041c18032071420b806d088e070416d813902f619e407781d302e20434031846b091a01b40318c5b084e0134297448b8032071420b806d088e070416d813902f619e407781d302e20434031848d18b6109c02685310cfe122c235820910fa1c440cc81a1186608bc1a78887183919fe0368089010e21546198c050e120ea420f4531882e0b6c077806d0806314c83d85308c031c0437c453180da316c026842703a6105c086806308d614be388822f18c111ae3a9846b0e7d123600c81c5082e01b422381c105b604e40bd867901de074c0b8810d018a006c241890d0a5e100c627848d041606640d080a9069d14be16d80ef03a601b4031820f0eee122c3aa8089010e3d746178c010752313a246c1d3021a01b4031848b0112021c61783a91801122e3bb87730eaa203c235c46b02b1111e1498138882f01c4036848b1845071609c817b003205c42428417091a111c16581c5052635220e2c071059634fc08680d7018a0714392875105922f9c6ad4447891a105c00c8485027205ec038844719da34fa223c41719da123400c848502e200fc09c817b021a018c64a80e1088e0a3469b448d882e006424281710272035c0628063091a14bc28180e9007e0434015801b0bb617b42b3860108ba074c08685310eaa1ddc10581a1052632aa300c0e9059610dc298c2c912290b2e43582ca891b03a420b8019090a05c401f810d00e242ec2f68567091a14c41648b8b059635fa298c0e9086d12362f685db03a605c4086801900e2233c64f8d7f0342394c1644469810a022c6514417803205c401f813902f6105c23480e9091a180403b8487090a01c42988d7c8c0303a42428487007e018c297807719f614c601f810d0e4e39245ec452f83a603a408681c505b61c9474587511cb2207c236846b1eed1236146810d091a03a424380d701a601c46528c9b1d661c943a88e590592207c7ae8cc10a7211b465d85d721261bdc661448d81d200fc08681a100ee1c943b88726888f02142234469890a01cc60b8cc8888f08bc2238eb308ce3fe2223c22f010a038475987250ea23964813815908d202ec13544178ace12142438417052600ac00d84611b2d105e2b3817b051a03ac01f80770e4a39643a8810d00e2233c24384851afa35646b082db103e08bc236826a882b07ec2f3413980da04e420a8c490032120c60b8c428597035c062801b0a0640b4383848d0dc104e609c80e901d6038400c8487090a0b2c6c88d8d19522f746a342cb8d0204e407480e10032121c0628073003631a45cf8cb719b6) (ReplayFast.packedGroup 6 0x3ea44e5412b85362f842178d5b0b1a144c2c18bd11ab2358c1598d3f03021634289848f040a250c0948be90a6e032c24e84d9187204ac3588d49120e332a095c44515c62ca422f8aab025637fc27882511a75250e61d8cc718be1daa305c64f163d10be14d89ca82572a045978b29132a25144a18aab040a1b4c4198839107620f43b4880d0f7630ec7c285e10bce3844206812b025e039c0f184c905ba1cfc2b187111616182c2868467085d0c4618882989257167467f44ab87a23a5a14dcd571a360a6c6c3829b17c224ac25484ab0ace1c047a686c509ca1ebc1e586af12be16541de8c9692bf123c6fa896312c22f244af44ab97c2159c324829b12562f842558d22997f13c42ef44ab895610cc21f85950a6e04a4247864b1aba2b7c32586d110661e743fc83491b462b0c348856e982f0cf460b492b8c920a6c5f084a9095613942b3892b0e023d343d78d390d5e0f2c180871d1a5524ae219843f12561b5c69c83011b461ac46ae8d451aa124ae24785370ac632fc6da8d511aba1674102892a997f32fc591820519f938b62d58afe9b0b1a941d6429b97c21aac2c690cd0535317e3458c5e95bf1ac43598ade9997081435886d1106620ec41e8769101a1eec61d8f850bc2179c708812f0992169c0738cca85370a6c6c24d47867a0fc41d6429b8536355a30cc56316090a6e68d8be1053635445f086ab1a8e2f4430c86491a4635741028ced1a97192c515461997c216343558fa90e02368a14dcd510b1a1aac7d487011a8e368c6ae864917a2348c19e83bb05360eb46a586190796213c60b8e971787192c55d429b891e0a6c32586b117862b52701c20520bd37fe2c6851300c2017429b47fb8b3a1fec4258573197338bc0c08fb297c32f8465c8d809beb34e46f9c3010e3b1c743674da99bfe387a65ccd7f17c336a45f08cb90e0237cc4e54afd8a0e2bf26f0c7011bc136a65f08cb90e0212a469c83191b0935862298451151932ee7038b14997332ec4e58df517c232ec2478e03091e381c6b08da9197234da703c64f1589380e58a8b29164e32e458f4dfd88a2149a65dcd85197637d65f087071be712a46f0c3191a71334e1958cd299772f846d1848f1aae35743588cbb1b6f19246dac64b158536c65948da98c9e2b8a6d1c6490c962b6a6c3c7091b0e12a268ac1971a2a0ec2296d0450a5936862d086e68327064c1fc85830d3e1bf26cec1fb1f3132b619586c10e351fd61e58e2a8fdf20343fa87ef0d76141c2d08cac9b37094c686cd0d1b851a661de81910d313656191886a87070e4c1c14325864a3b824eacd9513a9366627686550d0902be02c80ae9b2f193432589489b2b094c6c5c32b068d2f8e2c783bd17c5362621f90749b0f0c8c69c46998b061a643704be197c227866c289cb93c2194432789ca93c327843298ad69b0b192c324864d138d360e02c80a89b032acc3278af09a971e8c3dd83bb040a102420683290602352c1a34d7f8c9619245584d7d826230d68238c3488131dbc3dd8205077637bc1d6818107963e14204809506020b426b2cd5d1ac72c7c6b0c64f159d357632586491595356e69b8b269ab334cc4c74d3f9a7e29ea6abc64b0c922b626aac0fb01513546325864914b9352e12782cc8c33110430c84a70042090406580a905a518662208618997b04c48238cbc9a930814368883310761da44068f85097e179a6a3c7070b163ea26a2c205193d34e626c84e50d092fbe3508bee9a4f0fd436386fc943328043258a1897c335146938be11a72351a295ce210a55351e6938be11a8e192c5938d259a4a263a6a3cad912ea34960988d249a8b3504324864f15653506558864b15e134fe3278a609a73192469981311a4a34de3278ae09a4b411c36888330f3a38846924d338c9e25e2695c64b14b934a62298df89a4f346c502ca190c9e2812692c7eb0a52149c0988d23131e114c4bc4d238c92192c4ba4d1b8c9619245004be18776163c0c8858317c2148421f82a7094e37940528141039534560cb8f349a270cf41f983ac9a1f1ac435c8b249a1b0cac7164d0b812a3e12684c6c50d5131961e08c64997b32f43684d0581b20ffa344c6890dd5340e6fe85e09a03178467fc5a115f133f65839031163133ee3588f7e99ef00644754cf58032239a45fc019117d33be1028ced87a24022472c01911c933ae7e687b499c7146c01c4ce186320b5266ec6bd07a21ba2108c21101b9336e08281c88ffb1ff442686e699b30c7c3424cd78c1a1acc6694cbb9f0232ea666c32b1da6382a665c3d31cc933260f7811f032d30d636888330f3a1fac61a4cc79f1630ea662c2050351330e098834a870b0fcc1c24cc1a01e2f7a65fc64914fd32f63e78832997714242b74cb98a1215bc3588f80995b149c2a284830bbd32ae01c8345194f14743544ca58b3a38ba64bcf4d0e02325a651c59d10893286079873c993f103475086ce98c7141c6314c9b851a05fa64bc6950dc131862838c60992b38dc2964c9186360b52647c60d0cae18da645c1311c4d31a62288df898cb0c5416a4c638262318635a8e3898bf0c9c1a44c5d863a21aa62dc0671cd12f0e32b860d178618da62bc3950701314e00c8896989f04c46274c518032219a627cce30a5930f600c88d4987708140d14c3983ce08aa61ace210a5130ce076908e9863)))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c7138529026222cc622885f10a33ec442848b38d2a22cc432858f1c09311609986af0656183e00c807300da018c1ce9041188a099403e88270e4a183c3864529822e0434294462791ba234c3134c8b80e201bc816442d91a610b446e86278032419a216c8d3085a14ee00c88d8885b1b1c62988dd19ea1abc2cd859f0a7622ec493832b1b8e40ec41887a506d610b42839075123910b6173879f0032152411c871b085a39c229dc8dd0b3633d42cc8c530d5e14ec36888310f4a1e7c2a48c8b06560dac3138cd299171abc36386d110661fac45987050d8e1a5434f83b71f622194370858d191622ba29dc07300de14ec1ce8d18a0eb1c1434a9056a0df18a42a14e8d80de0d8468e420981d208247468078a0cf23642d088eaa0af16348344e69862a0a62458c8b10b4222f2469ccf51cd21b1400c88eb11ba1a5406b80c50a06234c329887f07821c2462e86e10caa16342a1904f8b3a236a734ccf51cd2314a823c59d1da539a6364801911521abc36888330f3a00641959047209e415c83288d50a1239a446f50658032236a82bc3c30d2a163c7d7504f8032431c70550478032238a822c6c500e601bc28c904491bb006446e50458b86157a820c07300e240e66b790318a8235d21c3c07100de1a9434e8386a05b0f7c62b50298b1a1b82811c7012105407e05482d49f270eec7c94f1f9f2a0aac6c24c29898e30a260ec2df18391076382841c878f1c0478f435b878e0d6a7b1c58f1ec522d60fc88b4869f0eec1a74c1b81ca306a2d9c58b0b652c262c78b0886ab0ee41aa501980d242fa452c06911491d1604587449cc7019c7314e1383a2384a7b5c1d51ed533460338cd0a02f074c7df500f8912010c03c4e299852121c6f4881f002a00147144bc5810e2f1215fc0531c390a6e15e82bf05353246381858b19213ff612d82d49fb30f147ec4ff9878a1b827fac05f08b93e963358fa49e671c0c7eb43ef87de0fb406e4c918b6e181220ec3b708390d062ce8e148677028c64840cf86820cea066c69f0d42049a012c3bd011e024406680cf1e6600927cdc0f501553d7e2c78f5e9eef1d7c3934ef78b1e3bda110c3c304423d9a7afcf770b0e3d7c0f980dc9e171364281451797d2165428b8f9b00713bde77b8f0b007130ee01c818d1875146e28d84429b470cf471948cf8d92368a1f1c8cf07c53f5633486408b6716cc7ea4ff3877a3e0a7f8c47b0baa157a7f7c08f01220eca7f0c6d903993f360498fcc9fb707e41d74fd189ba175a584c18f161137860638de0982b012460a4355866e0d527e6c43300713f1e2cc88449f7f04340ac443f887e12927aac6a70d4a3d52793c0c71e4d3ece66385868ce70bfc33946bd8d7a3efa7d3c54117893e7619a90649e17163c290818f1bca35242c34de58b1e3ddc2c184a7031e379257ecf0b15fa2bb20c5c18b0b053e6e09f83bd031a049c0b581c686d31ac41b48e1e994f00fc03c433b8d92329a19cc339067600e21a0c33f06813ac602d8eb09b270324065867286830d0401c4d5389ba140a61fc069187d312e6ba8c4b1b26347440e8d529f3313c42f34f8f8d9214741a086a89f17142c2d58e229f07164c7da4e338d9238ca1adc14306b53e067e38568842308641084f778b1e1602584c5210b050f8e3598b0887c30f841f14f658b2637b218dc3c901460c6c1684f638322161a7b0c0c9018e0ffa7aec24f05313c0e2c983bd1e053d562218be89ea712bc6194f41886211f279bc4ff0a02403279ac5930d563eda763c3bd1c8d0d4e76383529e430f44202445388a63c8274dce8109f527ce4fc844f13e51b9e35d85ab0a163a6c3734f2781961762792c3bd07f206241d74f2188a22a3a78fc3f70cda1bea78ec5990e06164c7ce86f8934319444d04f0b8a12142c5734eff8c9e270a770c64f13f93b6632789ce9dab16ac65c4ed38a1232e641988310ff2372465c85709d9f03c439e4ecb87263a4e3848e9299f73a5c67d884a9d8f096412f80389c8f0e747234d3b8d9234ea761c1291c4d3b0674084f69d771ef43984cd38d6e334a75cc66b0ba11f0606087c10b593ab635d850b0b563a6c3754e9f8b562ae273bc181038d39a630488269caf11442f94e5389c61742725c5950322410271cc59b0bc133ae2838cea9c6f10f42404e218196175a6fac6b51f05378606c85029b6b1adc0948e9e9b630e6c6004da38a361aa26c3ccff1ac7016c0e54d5b87663f441d74d4989c6129a69fc44d1bf134ee1cb8e329a73166437e4d1b8d6e346a695c44d1a3738dc2f94cff838e072c07b80aa99fb142481c4ccb8b862fc21b3c32b0d6e0d9a663c4e30bad009604780251875292e35886b70d66292a555c4e31555325e0fd81cc98bf07ac0e34c3b875e0ec40488be897df032c2e84be986860d1401c4b0b97de2c2a20ec3e508392f8617682b0965f04dc725820a96171c141f286fc955710cc2534a819c4215c24e5c329068d0e0e1ef8382932b16ac5e6496389d212024afc5a10a8525161278e8892870cf41fa83ae885f0cf41fa83ac85371ed4206412b97c2159c14d8d5b025612a4217829b1ac6378414d812b19760a6c6d8812b0952139426c829b091e31741dd8d3f0b3a387c422883507a21fec19e8a450c9e28ba095cbe10ace2f842c686ab219a0a6c5028be105361634355812b0e02) (ReplayFast.packedGroup 6 0x121c5f290c798ea43161408c7aa17f05bc63d508385fe1bdc8418672a17710d401c50b9852e31ea85bc629084e135423b4e3d8e0203747d28e3d1e993b663288ed8a0530c648144e3b8aa6152c35445578aae156471d50b59b862922848c3bb2121273632789cc8317163c0c545cd8e021732773c0ed1dce22ea859c16f167542ae26b880e9d4f038475350a780ae053a852c05f029d22ee25788baa0f741ec169509f9d0213e284dce6719a2426600a8472a12337bc0f883aca11f0aac168508581f6354a841c6a50c761f4a840c31920ff093c1a7507d8ca2193c4d849338c9e192c4994f31811a0244798507b803a00bc83d4d219a422fda83dc31904c53fbe19e8feea0eb0244047906f867a37ba833c5d70b16161a832c19d04150b3e18c82cea0af0f047c64ef98122023c77c50518122023c827c3b707613f3e048808f07723f3a58dc82316363062820c5190b110d6e12d835aa0770eec16182f1076607c406e502d85560eec1a782d301f202a2814c3c504b60b32762c5c31d89409e08681e102b1225640888950d1e18827edc57f1bb93f5607680eb172908de1178237068d299e1918a669507193c5414f9b85d20b6c5cc4f899d0621827b4c0ed201d3d762598c329eaf089c7234f498d2e3f52789c12b0b0127ce35586ad13e6282a2e5c5cb1e992bde3248af6951f193c5474a318c9e28c2542c64f15093c463278b04961707b40f38b0a9dd71aac1e48f569d8f153423c4eb787ca106a754c24b05613a760108f129d2703ac75940cf819e00e22e6c6c50b9a1bf2746c1f31fb508362ee820c9ce3019407582d9018130966128eb29cd71aac8144bcd8b3a2f32720c6b50b363802597c10d03a62cba702c58b0b26065a6e6c0511f3536be2ca85369b3f0e3c7a44be589aa2f926bcc0e100f134e626d847e9a4342cc82f4d1d808201e268cc03d013133de08a8158991704540c24c5589c615fc8434c4b8eea1d7c7804c4589c6421a613c56b032d309675b8306924f007c01a845e923b35bc1b08d9e802f004400b8e5e91c7135c26585de86d7019c034836a91a70f0418a82cc8a1b1d54389850d1f7d23461ce8e92919b162c2db8582918b03ac7548078917b086c76348bb898a13e2459c06104c50d661dc835891631a8c2c18587088235223fbc7f70dd522be27184a487d308541f48418871b0efc1c648a789461602443c65518b921e6191870907820e7420d438d871a3d2243bc3c1063a1c2420f487180c23f32437cc271c3d21960f3808f020a39aa42fc0f309f1216e0328dcc8f3303cc18484f90fce1e6242ac10100da07e47754853899a10ac2394851821e07440c2474f823e300a3a4c1e11e211b7e08085e58bda354a2a3c0fb09b202a401184a48a77199432044f38b1a221a237c3011eb90f561e183838d563d5a11cc3cb1a71054e74e8dc681af1c0437e406398a614ec67a815300c6035c1cb80191151035e0a98cf50a76018c46e8dc71062372467b84ab073a22fa031c8dd1b8e20c46e4801901ae034c2eb806308de23aa031c06311ba035c06985d700e208e41c188bc8473371c4188dc900e601c403785a11d2e36bc6ba83cb20de0e0445d406391ba371c41886b501ae034c2eb807300e201bc03184f30bca22c442988bd114e150c4228d1d1b5e35d42a382eb09aa0f5429f906f047239022f2c8dd1b8e20c46e488330f3a1ad4038806f00da0cac23788d11b164144127812902fe07ec4378c9e88df01c42d0846f1d2d13ce038806f216911be7468d7486e71a8434f81911f620ef47c441e58996081c39e415399ea054c45f81e511ba00641b9846f09e6166c29d44f386e64192237d04f08dd0dce62983730b1a163c00c8c511afa23521b9c8dd03ca0dcc102801909e6219a1b9c37303c911be36288ea86e71abc46e86d1107a1eec206883b101a179c0798063080e0b740f184c90d3e1664419876906e6160c0c085810032035c015873d094e13cc23784bf1f0913ce34f85991f6111be1e585991dea21e42d083d110e21b2443243739f0e21420f2c8dd02a61abc06b80d300c61b4441d880d10b614e40f2835d0d8e175c1b98855119a2344422854305d6196c46285df0bc213cc0ea8f6886e70d7435786d1107a1eec038806f00da11bc203840503f60c0462583731af2315440e8d2088df01c403783cb072e0e020f2c8dd0d5e1b4441d880d10be386c42d853910621e7c3d288330f3a006462988a911c6215c1958d8b20a211c40f285470dbe11ba2a3c83d0f7620ec40682070bca143e079840c83cb07fc0aa83cf1c260792238c10d0a1e151a237c04b003201cc038806d00c604dc3a4874f0e5601e42378545184a1434813446f88e211bc853486f86020a6242fc153117d216e0a988bf10b614ec36286af0da220c46e4801911522fdc475485b80321b2446c46278322183e1de83ae885b123c31f441d8c7a129a0a9c8d302a6322c365415382a633d435788dd0da220ec40685e103f60e7420e415398a6237467a88d3085a189c29d86af0da220cc3ce859b0b32054c49386c711761a7c42f8fb10b1a21dc48e85298262382a0a9c6af0d8e1b44419853d0a82166c38285990d2a14a442d801911b61e7436386af0d3e3ec442f858d115e21bc19581531c1604bc307485f8e0a1a54834485b90be415c42d45298fd6)) (q (ReplayFast.packedGroup 6 0x7a6668847281b3390c496407b8f2a01ec2d48c8503d2320406c84890ba631fa03dc5a9190a01ec2628c830992321c0f48ec7190101ee3ca807b18e216a464281f5060e321c13fc07f039f1cbc0b0c7e7107d05663f384f680f716a464281f502c2056463a81cf02f2079c0f58bbf18de31f404382e700f507d607680f104fd05860fa8bbf02f231c40f48c810b5232140ac8c7501b211ec23f8463086210ec29c8c830116402c0b08c6d114a31f40f881f918de1624643856d150d07d60f48c81039e03641ba847b08c610c46418c7f011607d21bac15918ea0b9c1338c7d06ea44220fac04310b507a62d48c85105631b40f48c7101e207bc6378087039e056463a806903ea31f417381f7190e42745df84871ba9427641590f49d1f120c795482b8b523214263815918ea073c4158c7101e23a3c2a08c8703f207cc63e8c6f1ff60b9c1b080871cc53a3e2d48c85105631c426380f11c521e52415c5a9190a131c0ac8c7502f2079c0f681eb177e31bc6438c7d01da15044154bf9a1d62efa2d4c5a90f2b42e45df45a982b231d403481cf0f2a31f40f581f503e207e46388c6d18de3fec64380e9010e2fe464088430b5237a440f8c7b0a720a4c43e8c7918fe0b6c72dc0431cb916a63ca8c7d03f2321c0f881eb18e203a45fc8c81108631bc043815918ea01a40e7872b1d6631cc2d480c09087135c2678c891086320a2d4c15918ea0b6c2d44bf98f2a31f40f88c6f010e07ac63880e903f2321c0fa8c6d1ff6056463a81cf09a615041648c3f1bd231e43958eb31cb51e563ca8556908710e484547958f2a31b40f48c7101d207bc637808703ee321c0ac8c7505ce01a40e78677106e322485587908f2b056463a836105ce2fe44218c7101d233c472687949cb70a246394bf98eb2390c0ac8c7506c2073c49b888d01d61e5663985a9851231e21bace4f00fd0c1e0ac8c75039e07dc0fc8c6d126e31f20accd1d02b20ad607780eb04ff4394638415998f609fc0ac8c7d05ba2efc72d872d0f2e42746438e8b00ca0dd413b8c731d1e1d743a8879518e216a41838275856a09166df8c7682b33a3c3a88375039e07d40f88c6d1ff609d40ac8c89048a2fe22d4c1cf03d2079c0f5884318da31bc7fd8c7d079a056404381870b521d02747c725220e396e13e827918f23a4c6394375a1a231cc1ba8d1c908707a40f38e5a86eb210c5df804106ba03ac03b87250ea2442463d837518da3a3c882510983ea07c472dce5b18d943868708c7ca13b07e40f6909c978b135426b84d11902321c7638c8284eb09d40f58bc518e1441e4218bbe84eb210c13a8087220b31bc0f3909d8f2a31c213acbbf18fa0bac3ca8c7103ce07b46378c8709ae44140208c7304ea42740758c78a20b07b464384d705d6019c0e78e5d01d634725e2c84303f2321c26b81f118de021c0e780d9177e03a45e282df1a39396e72d8c6e8f2b2efc0748c7d04f631e441b879521a23a2c881ceb318e509ee13d8c7aa13b021c0e7909d1d5d2f167d38c81010e2f147578539008644067828c7e9cbf397c66fc80f000e337a4b1c0ed10b509161218c77047631cc29c8037005e00a44b18c810a82321c2758f2d0dee07e41228c0d21ee042285ec1f502c9427602090fea0f30b741758c791912041c26f8eda9de3055c0e9817b18e13b5e1cb8c7a9c77040c7784e37898a37c621484969a3b09f463c484384fe31ea2abcc79052631ea137c1df00ce0d842ab874110361e04009826e8aaf003400790bc890303cc16b82fb05ee31d463b90df18e624646f890e286fb0b5c17782f118ea31f411a836106f309bc3ab907885cb153464342478bb6083a122c0ff177e01040818c71020e321406f80c903a6440463a8245098a131c2ab8c83190209cc23c835d0a72427403b424581be03fc5df8107190a040c638910118ea074c0208089019603245a4824719020914139835d00ee210c39282e30ea231f40ad837906fa14e471b4247820631c407f8bbf03a602240328107190a037c06580c7090e38a42a08d1d0a72321c392872f1d16203c3f390f905ca31f464486f71dae175a122c0df01fe2efc0838c85020631c48808c75048a091c01b80cb169238ec24045579692131426384c919063204643855708f1440604481d305c23934421893706ba13242658c7b18fa321c644841188222fd214ec2d9056a0a72877c5390a8243ba6eac4c91ba9419e0fc86f70c7a419c2ec50ff98f609dc639428b851631ca3e5c7c90f9637a47218159002609aa87ec4870bda321287dc1d505ba203a87cc08905c61d0276ec2db05c231e476e8c76a1ef137c37b85ed0bad3fb621a8feca1eb05b463650cfa1ce31e4079804100f21c943e190cf191213ac2728c871906214c2a090f382d631b2878c0fd06da2efc873804121d943be0b28c6c90ab134c42a8c86a1db03b403c50eb852231ea874c0f309f9439e24390e582f22efa871c2b5061143861b88c7aa17711e46404921811224822bec0611692073c0eb81d503a607446438c7d18da31bc26e85ed0aa201bc047811f0bae17447f286f50afa0dec6f190baa1bf436486ec0f305d2121c5f24855899a131c6418c850126215286dc089010e31dc1d48c6ea1b32efc145c28b18f5435e392807ea1ab1bdc60650d3a17e31b2868c27718f5433e63c82df01e6) (ReplayFast.packedGroup 6 0x16a4640813918ea18a44824139850a321c1ed82f518ee0bf46448089016e0bbc63c82b5217e31b403382fb18fa077c3a387db081e203c3b980db021601ec09c8c710806399c0ef8539048e1742207c0cd18de16a4640856b0afe20b4641413987b60bd463b8089016e0bbc63c82b5217e31b403382fb18fa077c3a387db05fa322406d8285190e033463785a9190204e429c85f106fa3774641856b105904e61ed82ef18f20ad485f8c6d05f631f40ef82f518ee022409c43db80663b5c13943d789d643521bec4e31fb50de61428c87019a31bc01a808b19060c1e27182a18afe1292148c027005a01ec06f81f501ba13746424139816e04e2142d0c7050a31c41508c790b5232041838c890c5242fc63680b718f60de4074829086f307842a08016850b0c1c64482a118f216a464090bf18da042c14282f118fa0d843728efb0e910a162d48c81060e322431490bf18da07842a080cd18de02dc013828503ea32144328c830f96208a183c2a118f242fc63681e10b5232042a080b702160bcc1ed8e6705170334637803505150a461488bbe85833bec1eb42a1856a0a1685f8c6d03c216a46408541019a31bc05b8035002e18a46448285051702240458c771906139431e819509590a1685f8c6d016e07842d48c810a8204e60858e66802f3de400b8476819b033409c8c89218a31d485f8c6d03b2021c2d48c81016e042c013802d00f60bcc1ed828501ba041c64284c718f63e9c7318c8706ba0d842088c7c850b04e464490bf18da076404385a91902019c05b84c309ca13ac26f87471906321c64287cd0509033609c8c89217e31b40ec80870b52320403380b718f20ad41be87470f9a033427284eb09be320c6438c85050b10ac2a082b108e5033663c82b5217e31b40ec80b7010e019c1be8747100a1cfc3c590c518ea0a2c63d836118fa0d741428139191206040668035003e009c016807b16920de464382c118ee0c1c8628c75046a16a464090bf18da15040ec80b7006a1b8c2d8856b0ada0a8464142c18b52320485f8c6d169201ec0c080cd0272322463c828505160d748628c7506c231f463d8379190e1504016802701ba0ad40ec80b7010e019c1be8747100a1cfc3af810b006a0b0437185b10ad615b4641863d09590b066c9863d05810de6016802701ba00d400f803321122fd4841840f17d232ac1bc83b286fb42fc63690c518ea0a2c1b08c7d06ba31e41428139191206042d48c81006a007c013802d00f6130c26984cd01ba321c64186f7211218f4183cbe90fa50a2e63c8285218a31d42d48c81217e31b4013802d00f60a2c63e83070986131c42a80dd06da2efc40e8c70860f31e41458c7d056a04e464490bf18da076404385a9190202dc0858027005a01ec40d85390a82321c2758f2d0dee43dc60690b902110a2e14282b5218a31d441585a9190242fc6368027005a01ec26184c701ba3214080836d177e33c46384285856a04e464490c518ea42fc63681d90b52320405b810b006a01ec06d82ff05f231f463b8361093620ac0c384d3099a131c2b58c871906321425686710bda3a4209cd0c518ea42fc63681d90b52320405b862909aa04e41428c79056a2a1c1b087b718f90a1609c80db0b5232048628c750c5242fc63681d9021601ec17682f118ee31f411a837d06c20c1c29c8825150e321c3bf81f50ebe32142238186827316a464090c518ea18a485f8c6d0216009c016807b0272037c0fa80dd190a137426c8c871636320a09cc5a9190213548628c75217e31b40ec808700ce02dc74c8e43050a31e4145813919be2efa142d0bf18da431463a8c7b0b52320426a81d9016e021c0338e991c8618a4142909318e52a1e2d48c8109aa42fc63681d9016e021c8628c750c523942452c6f71e4d20ae85f8c6d010e076408580b71cc51ede17882f718f231dc15a89208f5b42fc6368027005a01ec3d645a9806a16a423d407d9bd21cac03e47ad9e5e041c63e8edb06c231d23b2c0431dce41c4641463b875231da2d4d0bf18da02dc08584c309ce138426d8c87190632140f0808b03ea399c01a853908f9157603c800704d1147627384e1190e15b4641449b8ec21e0411a849986c209a2145c2b50c521c5414542e198de0744170443ba1ce2f945df42a1895a18bc15043db804e00b403d80df03ea037426f8c8485c305ac63840b785ae00cc05b8273016e09ec63c82dd21c10b0660c8c828563121c3ca4127a12a1edc1da40b785ae009c016803300f631d416d82e118f231dc05b8127063e0ac2093cc7505c231dc1738c7d075200d40168027003e2fa405b82e9191200cc03d8b490c760b0464383790a3a32ac2ae812686f31bdc83385210bb10b0663a82e118ee0ba4644863d190618bc1738c7d075231bc16d8c79005a02dc0138c1318e20de464280bf0176042c2ee856d18321d943ed8805093612642d6842b201602e629c8f05190102de63a82e91912139464184e9190210ac2758c87004e0b8463b82db18f20b9c63e80bf017202dc0858035003e00b45f483a9073e31bc2b68c190ec21d943ed849b0c5e0b04639822f0e2601045fc437985d2322403d84df1db90dd675f90e886e3075c6ea430785d21504314837884ef1b8c63881d306ba037c0618c7900f601d40848c7b06e231f483c840307b61eb474582772205))) (q (q (ReplayFast.packedGroup 6 0x155c8628c7505b60ad485c8bbf00ca002464084e11906139c64390210f2220dc05b4235835e32140d880091902155c8628c7505b642e45df82b500ca022411a902f0e821e3c7458f6918fe10c4231908b1906428464441af8cee002464090b9177e155c15a8dd318fe010c62c80091902136c23d84251a72091c6418c8900f601cc137826d1ffe31dc00b8b49105e15ac78b8275190e075c0ee8c7118de17ec0d7819684eb156c2fa8c6a84df155c8628c7505b60ad41238c83011642e45df8065036200246408dd31cb631fa136cc7d03be078c6368f23190d091e004822188c632020d8c009190206c44218c8683eb118c64141b1978a32240048c8101b315346e040cd8aaa0592004c221002e01ec0d8800906ba036463681650aa205ac0668c8681b306c40e980b68013431463a80d9190a07d485c8bbf0aae0b6c1368e590e4a1e1c3d887cd03620ad433b8c890e1e121463f8e4d00ee31cc004857d08ee31c429c816b18da078464384dd181a1b8c33141f58c5207d2110c4d3190e036464284dd21722efc11090fd0a05088606c8c850aae431463a82db21722efc15a8be503eb19dc64441b18aae431463a82db21722efc15a80650362322431484d5120a397a0d8c0d90cee321206cc4650aae431463a82db21722efc15a807b21ba036424384c7191207d463b809105f203740378c6d0362215c11041b183be06c463e41f5a18a31d485c8bbf0aae4374644846501b207d463e82ff048e06c46368f45011e0b820d8c01700f62d240ec81e103a631bc6438c710cea0e8437081b10aee065a123d0c518ea022426390b9177e121c2ab82db056a0886032822083eb431463a8089098e42e45df84870aae0b6c15a806503ea088640790d683eb077c869415d808605520adc48721d905562448ee682730b7c3a040d9990231d409c8c7301b2322486e879482730b6c03581f50986005c03d90df191213942758c83190e022c21582b1024a3a6440787411c861c943e3847321de0d742ae90d8824b075c0f090f318e1036616d830109ca320c2758c870562022c0fa84c321722efc02090cf10b603360eb8c70817f0e5c20c40bd8862422a05bcc7102f631ea05ac1d7204100b66388bbf016a02f405f802d00e202dc63a8c7918f6033463e841106ba1e12066c0b5017a01c4017c93718e900b6017807b005a0bcc776402f802e00bc00e80310126320c266908d190102de05a80bd002e01ec038807318ea320440e8cf1099a00641ae8c7d190601fc5fa86f70e56100405b87791ff631bc10785db01b100b66388bbf18f200b4261807b01ba033463a812502aa09dc7be835d017a130c03d85d70baa04e429c856b1ff631bc165815a82ab31f42018bbf016a02fc8688c7304ea309209cc4c300f605542eb412598e22efc261807b005a1bdc09285d7027205563a58c83099a1534640413980f63fec06c8c6e824b01ec7be40cd805a01ec40e8cf118f60d7463e8bf5082603347fd8c6f1efa036637b80bd0986175c59685390ad60b2c40f40cd80f62d247be8b2d0aee41a205bc74b0442300a016c2fd05fe31d46788c7c802f2d2401a85a9190203346378123024a005c26184d509a613342638c89190e320c642857f095a18e435486f10bda1d2a00bc0cd18de42fc63680b70216009c016807b050a321c0aa80d9002e322414584eb01ba04e4642836d1de631c42458c78827303641428c87002e3224145829102aa42fc63680b7021604e463881d31ccd04e606c8285190e0a442d48c8102f2439c5df81390f9a1cbc03f41398b523204873801719120a14643815509d60334637803510a60a84641401781b20a146438027019a31bc0ae8c791de632142d48c81027231d4314829102aa42fc63680b7002e074c6388179087505762d48c81027231d43148285190e03641488155217e31b405b8027005a005c0e98c7102f23dbc5df90dd190903660aa813918ea16a464090bf18da02dc12380d905de3224314826f18fa0bc417b8c7918ee120448c8c850f0e1f3481290b71906374463f40d981b6055409c8c75050a321c2d48c81217e31b408580b103ea0ad46428c790f5a0bcc176815d191231dc3ac862901b10bbe0aa813918ea42fc63680b702160bfc17c8c7d18ee077c1b08ee2848f055409c8c75050a321c0668c6f217e31b405b810b0afe320c045824705de322417f8c7d03be3b42177c247019a31bc1428c870afe320c2b58155027231d42d48c81217e31b405b862904de40ac63e863505ee31da123c0db02aa0a1464390bf18da042c05881f5056a321463c87ad05e60bb40ae8c8918ee1d4c3ea840e82ab04e463a8285190e16a4640807b0a7205540fa82b50522321463c80db0bda1eb417982ed0ba2322463b8629125a250420741558b52320485f8c6d0a7204e463a8285190e0334637810b004e00b412381d303be05546388c7d02f217c41eb8bbf06fa3224641862908560bbc7b78c8510321f246f48ef118f50bbe2f880c901b630346ee83ed031e30e2123c379217e31b41238c7d0b52320403380b70e823a2c177813918ea033463780b7124218ea177c46d00fe1e52123c5a9190242fc636813918ea019c05b8361048e322414587411d161e04177846d111a157486c8c7285df02dc09c8e5118e9091e09c8c750b52320405b86291ca2) (ReplayFast.packedGroup 6 0x9d2207c12b1f550fb61e087091f1905c60eb817087b73d7c250800901b90f662ff8e7485f70a64139c2fb04e50f5e32489ba87430cf47dd432184460c821c8c705076e3ada1c2c6070d0e414c32043839d0e1912190c32108450df62638e2886f3074c105437783f21bdc1bb837903222cb427585650bb10de61de81c886ef163c2c98b2c86df13bc2d28da886db0fbc2e68fa486c31acc744435981ee02b21abc4d30a8211da186c4d909490bf6267900485eb056c26390c085e3072402b81c68397017402c81ca85df01943b842ed84e238ca08ec11d19c50b96777867307590b86327864b16510b3e1e08e6a859704640cb42c180ae35520f3c11903ce065a15ac0f70563015c05442a18cca0a7636287010df50a46329864f13b50a2e32284e5210d062e2dc818a850b30dc6c884891b1909ee02480e3033a1cdc0c2427785560b3a13ac7071fad088632786491589052e0a5822084df0974670426d8cca1bea135cd8b1c1a3372130c15f067a0e12123c6691e51051e19a8391028e0d5a122caf90ca2275a121c3c9038d08ee19a83911c6508d61e2825b1b3d0886130800683eb33a41d641b18b761c0c69341af8126138c808418783e6394a0aac6ad1ff104e62858ed4824b0ef47d88f631d1a331a05cc1451b5d02de155864480ff0ef41c1407b8992078c407402f85fe4052016c0ef0271005e36b8fe0801f03c47a3400d80b63f32004c5c51f6100168638c7b000a0b6c1498c78800b0024002800f1902003400b836c801b001485c802d001204240068c83001e0882006d0bf18da42e426884cf001900b60028009020e32140078c81002f13247f18c86801f42fc63680092172131c26a84d3190a0db4006cc89005a321a003c33706b10016002807f0e4a1e2485f8c6d03b231bc006800718ea436c0178c79075231dc87f823105390016006800718ea436c85f8c6d0012037c85c8bbf00ca397400280411cc631cc1ae800e800f42e45df801718e608bc00480df001a001c3928e5904d21e2403d8c79053a31dc13590bf18da436c1d4901903b231ba00bc00901be01ec63c801708021ca4003c00901be42e45df807700fe000c003401780f631e400690bf18da002485c8bbf21b6001c0ec81e103a631bc6438c7106da01fc3928e59002e320486e8c8917ea0d7471f863a802f002485f8c6d03a631c41b681e1190e076463780cb018a030c85c8bbf002e2d246e280b701721d9463f40b980c210c401c8de30ab23c1205bc009217e31b40e98c7106da078464390b9177e12245ec8c7e80ff002485f8c6d03a631c41b681e1190e037c85c8bbf201e01fc63f90e717b23202003c07b18f242fc636800901be032c85c8bbf00ca203c3a08e5d187e1c943c080070a7201fc135846d08fe320203dc00d21b600be85f8c6d0012040c63881d3020e321406f80cb21722efc032880f1cba1c94002804300fe399c63f84870171003685f8c6d0012037c85c8bbf18fa077c0178d1d0012037c85c8bbf217e31b463e81df005e01ec85c8bbf001a0104639800f847600240648272801b42fc6368c7d03be42e45df80650012037c72e8c7d217e31b4001800f001a31cc05b87251cb212648688c74816f002406f90b900ee2efa006c08b1906003485f8c6d18fa002405b8c71024a31d41b0888d0f0639646f4872520da43c429c90ba824b01ec0448244816f42e45df808718de022c641800d000642fc63681df0012037c00b84031d563acc0cc87250e56300c3d587510ef2321c40f820f0b420f6203dd0bf18da31f40ef800901be031485c8bbf002e0d7403d8c75016e0224045800d18ee320c121812518fe21c40aa8c7282af17c41be415582ae393c7594125816e0034001835d217e31b40ef800901be42e45df812518f2041c6428489206a01e2092c0b7001a0d7485f8c6d03be0024092836d18e20b040ab412586ba42fc6368c1121722efc3928f68816f0d7485f8c6d03be002406f90b9177e01944078725024a02dc7b48c7e824b002406f90b9177e0194642836d020e31c47b58c78816f42fc63681df21722efc032800901be203c39280cb018a030c00b8b4909da09ec0848c7b06de0ddc05b8c7321e2174c64040b784763fb203dd0bf18da31f40ef800901be42e449b8bbe802717742d7400980123204009807b09ce0494643407b801232042ab90c518ea004c05b8c6d03be31f403d80731ffe31dc16d82b5030e1cb43cb90e318f60a3463940b7816e06bc64280091902155c8628c7505b642e45df801700f605941ae81870e4a3964134800708f23c14641815518fd061e05b81af190a002464090b9177e3da488040b78026002464080b718da078417240b7801215546404013835e32140d880091902155c8628c7505b642e45df82b5002631fc021848910b6022c0fa4013836200246408557218a31d416d90b9177e0ad4032843100261d040048c810116320c27085d280270024640847b0f020024640847d21722efc0328557056a06c48628c7505b6002464084e11906022c39f875f09ce321c8108791061a100406d823518ee01ec05b8c7d048e1b8c1ff835d075209a463780130a3a061a123c557218a31d416d82b521722efc03281b1001232042708c8301161d1c3d884e9191239cc15980db046a31dc5a486610c5e152c2a98ea8816f)) (q (ReplayFast.packedGroup 6 0x6c0148173077e01b200dc02b0052009c00d814f0786086c036c709084500ae1ce8028803333d4014806f00da223446e817f0ad207ec10d801911aa219c01588a90d6e1b3468188330b321e740398fbd0a52225a015c02900e201bc62b90a300560f2c7e388ea911b33d4014807100da223400c88d510ce0a6445f824f197a225a45fc0290e160efc82a488d8e160f0c73f487f8b3213b4700407380e601bc667486f8d563cca432c5970dc1217e2c58fb490af16347e545b987961dc2297c3bd11fd111608a844489cf131c239446f8ad61292222c56b03090e1e0e38bf3038500a60148397070d102e1e482cc870f00644738029070e0064454801911be194443f831908161924472440ba0fe34321c3c39b18a502c6058807886af340c11c900882930f2c77a40d582860d52069c1d7041503162f890b0805701cc038806f09ce3f12014c8bf005200ac49480d3029224a40948cf50032215c039807100de01b461e80d511ba3eb40a18c51040a386c6838d4f1a7a303c06285e709a607842138043115203b41ab40d5987a33d449481290032159463088d881a700ac494812919ea314c0698c351879034e45f802b19ea159c46e8929003201cc03781450ac6314446c820502a6341c2a08d4e818b01c4037838107963e7a015c06f00e200ac1c083cb03f622fc67a801910be0352015c02b187a07ec67a8019117e22a406280191b8611bc8048ced1066314c1e588eb0fd63d0c1aa8ec311b1031667a86b7005607ec45f80d3018a01cc03788dd0456340c2cc846f18a6300435386a10a5d00ae0fd8029088a33d400c83871152159c2b18dc311ba2364015883b0a26203471c88da870f00a4222807100de139c2b3802b81a603144464029917e00a4015806f00e20e041e584e7070e30f40fd88bf0032102c6ec8565080e33ac46c440b83f601cc10e88dd1f02166470c4387917e00a401581fb00de01c41c083cb19ea00642b180d59f462362015ccf5125200ac61e85670a6a051446e8d4d040a3142015c129005630d4629402b870e01bc03884e7003242a42dc86c711b221bc4754029803233d445486b7117e034c062802b003600a4368883110763724406891903f605cc06a85670ac6237411588d9095638e446788eb11b6144c0a985991dea379206ac91903f633d400c88a90d6e1b4441987eb187a17cc46d80d51bf2236206accf5003222a435b88bf0da220f43dd883b101a0354069807100da159482288dd07fe23ac1e887a90bce21946208d6b21ba102a48cccf5003222a435b86d110661e7449481291c16314c48c814918792466494812919ea006445486b7192911be35b86d110661e74038806d06560d1c2378c9e919f33d400c88a9117e01bc03683cb21924022446c0b904552196039807100de247468f485f80e2368a157c2af0765215602f8d6290a30aac7dc83b10d361a9419e81f90dc21bbc7ca484387561aa2031c843073a01b403885670ac6018c851801918a633d445488df1a1a366c1278e6910fd210e1ce882886430e74190482f954a19344db43ef8caa09aa1b6c3fd0b990a761b683ef053920b61fa826c905712cc409457b8af632dc0798ca88af703940738d9083d32c5c2ce8b208023426c00881e8887f15ec271843e8fdb2c845828af30fda2caa412c3bb0759198e35a8662903f131425984f71d020272067c8cf019d207640e85d08a43148440f4823843a164c121481f8a3e00e240ec5d90e061bea40dc4cb09f9139605b84e51f292066180907e8fe7020411281088fa7140434247cb8b923ddc03b46178c2e0aa432047b78776423a1dac3c520b107d60fa83b4883b139420e47ad81222f6a3d5ce2d16451e562ce859b15351e3e6e18dcb19b91e2e2658ca08c8f2fa46ad40d181a212842c285871e5a1a8c3234077807e03a403b478781120b643a047858bf63b7c429477f8efe1e0e56c87818ca6278a3bfc6511399093630b824c8ee31ae42ce86ea8ecf193c563476582c60e5c7e14759983639bc3be471f8dfa20342cc8e1a8d131c7c6fe45718d1215c23a4c4070e6f3a8470f47298c922812387c25704ba00e2378cdf72149068e0d1876b0ece0c9c3f98a808dcb192457144c192fa35f455b42e7942a254c10289ee85c70b9c1718d66835313040d446999afa264a343c6651d8919e671a81a88ce7048485e45458a1616ac2a246638d6e1ac451e46618ac611f22adc1d10ab5191635d8da08c77022473846358996217a19dc3c3067517ee2668bc68bd712bc71b42cf8e120b3a2ebc4c71d1d09b6380826c8bab17ac842435b87360d6a120c2411165172e01e8d788b93066c42843e9872a0fa200ec03100390ad62c68faa837706ec15a41e78356079a2e3c6c50b95171607d8f70857f01b415f45bb877a30ea0e0c5191ebd009635981c0803b007401245b98d5a3e721f1c6b107c5064e2e481928b63136c1ec45af99f23efa2d4c0f71ee115f607b8678830f15fc0c3455d80ba38722adc0e320c915660ec8cf686af01a42ac835704ce39722acc7cd0e5e01da10ac2150831155e15b8d188a97016c28ec43308bd13a617c863d1f21139e34f8bc08937432c6d644998862117a240c5a11cf5103e2c6840e88cb163c34c44478b8e3d3221dc2051a410e861cb83cb0741104e284904b0ae204a473b44118d56) (ReplayFast.packedGroup 6 0x4e2648012841b03c4106437d81d20df2039c58f00e5178e1dd85e28d0f1c04343467380c62aa21fec70307f914361bd8672822f045c286428b85161902177c0eb05dd1e2e16f878a8a33023448e43db8a320f6a17ac48705e9318607790fa801f075c007401383ae004a106c1d7041931463558c5098bf113469f85f315f131661fc83f7115d009e2c790b100e607ec05285e10b32009a036c39b077201b41aa438b8a0e334a0d2c18103490c561e08315071514b6195852c98af28d44f4892b9afa255a377c1f10ddd1eae49587aa94871adc3598a428f9715b43e5426f8792029413740218042095c80f45cd87f21732629cd2515e128ee35986b50d6e28ea37ec6fd059914b6098852c89df03dc16843cf9b8620f43dd883b101a1adc7088205079a0f3c64f85e709ea13bc7394c518b2231063838fa8987b03ec6c14c3b8d621ba261cc3bb21220b34168869b0e46360a4fdcdc3107a1eec3c784d719da3c84336c1d71d090fee02c805d03990e061fd866d2045057e0af83f30701266e1a389fb0ca6266a37ecd8305a10ff636383fd0b7e1bf2612c5911f6d27964f2865315b530664ba86531299304e4e98653156130464d6865314b92a2e4db86531515303e6ae8b1e980319548114bf99c123e3a11cce1b047238425f4c319069d2f964ee8bdb8ca62b2a547ca8f0a5d2f1e3298aba978b0aac1e588249783162c3704bbf876e0f7c76547ab8f562c32004c51900112d2635185809653031c7104b1b8d56144c3544ac785c22b6a552c4c114112a8e1f883f301b92a6e27f80dc952b1ac42ce8e00930719244c14a3d8a2628f2549c1f901b92a3e6ce90b0805f08940174a8787ea14ba541c3cb19f528f63558dff1dd101ee16e807a828f097c0a349bd840a26e62d08152936b0eec78f494783023ab24a2c32b128923260948dae87170e741c547ad9c1628120a5c33702963ee40c688dc818b03145e843d78b2237b21c5c70b20a9049e19e81f703e6049c1c5415599920e2a015c665054209b477a86a10d3a00ac1d7406380c60edc541406380c62a9c5418651077626f2031c7ad0e02055403f8a830776232432883d7128e159c4da89b9040a199438086b31c62351441d883d060220343dd86851c2213b41e5806291932a0c1dd870102aa01fc4b589b70c9a2a942b38a9f040a158c464859914792a0e3808155082239ac543907d15062232543c70102aa39ac2088a8b0ca6192c4db8aa51507239c36281c6950316640a94a3d953e054c54c41c78e02071a4ebc3b9082127361ce905693770aac2044937926e25064a084b3095e32c24a0cda5097a32d249bccb71b6612dc6d3441f85b2359a189c59b1a050a760f88c5e82ab05541f29051076e1c1449b85c70b9a0a741898223083d24de2b48155125b0edc7ab429d8b8e0a72056c0f9015905560aa8a83152505560aa87ad94a2193c527401980321eb2290c0190a41033e00c80ce8abb00642ae470f80321c3a068c01901a1191e00c864687b700641ed432580320c921c1c019070506be00c81ae823b006408e42478032091a14ec019053924a600c8e6c801b00640064871803221c2017c019005d248600c8e3c923b006481d491980323e9247fc0191ded16ee00c85ba8423006410848eb80323d520e0c0190381145e00c851687c300641f0433980320ce2472c0191e6d236e00c8be891ab006480948cd80323ffa457c01920190c7e00c831e90cb00647b9458980323dba1e3c0191e590c4e00c831281bb006406e4039803200e20aac15506af2a3c553415582aa23941ab83c70c9e23521e3c6c50e02332c44681c720f90d5e3628701151627d46be896b1996194c32589b7154a071e33282ab115d05560e388e5078e0d5c83e83370d5a1b1438081550b2e170c28c8ec50dfa34248358589075240a21abc3b90d5a1b143808aa7153e25ac10283570b8621921abc7011a4e2a8c51186b306ad0f1e46688e520fa006419b8f250b8e3f3c18f83b90d8a0f1c06e80a31ff9233654588cd11ca332c54e88db154d239e33287011f2a0aac352869d1e7a37bc0c386f891cb071c2b444138e021b1c1fa8d270a5e3ae437d41c78826071a45fc2890d0922be01486f888271c04446907d0cca0a9c1558f9500521a7437c41c7838e104c2b288be88272a2c32988df136d071e00c8aa711c20ef42c9821d0aca2a6445789f5186a371c09488332162071c7c187eb0ff22a740c486951e3a104a457c701115d237e19b839b1fb123760388f9491b7096c11a80071b6a288a405ce3910161ad47bf48d9911a219a46ac9f11afa259a467c6650e023bd437c869f0d3a160c1d4853a919b194c4db48c98cca1c0477a86f907961b1c8048a22911b193c44648bf954e2a644648c6090cf219c54548af8d5a3892153c6650b6e01bc1538ef50d3e14ec1d488cc905f20bc1ebc65107ad22a61e59056914f006438085bd1efa336244bc0f9039100a679e80290a7522363248a8c90cf192c5524851877621422f1c2ab1b0a02da229ca9508a62a9a1a9c0190a42229c01c42a78b1616dc351869d0b0218e40374073877a3f22038c0191d0d01b609e806c80df16dc7f5406d80320d4a031c5e31de900ae0c3863e80531854457402780322f8c7d882a70a41006e2138456803300a4191801900c600a200cc02b0032))))) (q (q (q (ReplayFast.packedGroup 6 0xcd6338866f01b90c96332886a8583032418782f70df90ab61e5900884bf19445e3425b964226441028a7c815b02b45c586848293386c10285990292101a003c00707360cdc7ec877e84b3160c2294235960a389c57942258d8e0ff42de832501ba14043f941b386aa00e20adc69d0a7503563328a9680db190432186150949001e1cc806d046a009c12d80d5066e001c7dc81b304ed03560368399046a009c06a83c504b6056c332870106320b04342415fa05a015c13b415b876a01b209ec04102b504266578c9d191a124c5e5406d80da2782067c2470c8101b61dc806d071e20a4084406d819e3f3c01a806c82131b2c1dc8bed015e097c12c838f0d5a0cd41a8813d08863f3c036815f00e20ab43338247064a020433b86751b82116c08486e106aa08942cb42ad80e2057c24d863f055a127c06e83250fa615a2221c2790d950d562908442866b0e3c1aa423b889a11444ba41479db22792067c147066a1ab411d8fcf04e201c406743838072128c1c145338ca225221dcc3990d5a035401386650e021b2c45f83b9179e14ca365c38f1bcd154e82486ca871f154c4eb8399071e14cc013455387320e3c01380d50a661994153828d1cfa001c0948a3b0aa61b42299c3b901aa1ab438086e107360d5429980d507721c0435686e1066e36c42cb86870ad1222e3d68798910b193c32889c49047194432789c88f5b355c69b47999aae2c9a148c291158512d625a85308e373b6432786510e263c844d147138c9e19444d3455390661fac2a9861a8d9701c458d46478766191c16540d5873603521d6c3ad07fe191e1d681f10765047635683b9179d03561dc80d50239161e0c8858f0a3e128c2c3443d81b6341208ec11d0c8e0cdc3568fcf00da10f42b286ca8c8f04744148de711be1ab4147845b179e15e22a9d04b1c4e091208ecfcf00da0cdc414839906aa379c46f86470d5a0a3c08e843d0aa61b2a30dcc130a37193c32889be823b00dc22d81690ad2047428d857986be15de83e8a8a8a3719f46f085971ab615e42bb8cf30a35110e25184428b07160c30d8af28c8f097c80e4633a09a221230dc44d08a22b622c1c44f08a22ad224ecea3163107067d985828013002424e81c088472bbc2268aca877f113c2288aae87330c8c1cc83bf0e12108c0b983548c270ea482046118b2a116a24ec49d01b917ce2f98c208c17258c42d80e1196d17ce6b784871ae5126e3208643012601c2114c2291231106e6c78d8d090a30da002c03f007a00121e6c0e9041d0bee17d841a87172c1458b85ab16550d7e24d835f18ce31221afd0c30906310a0a1c06313ed035e36380d6804f009c0a18a2f004e050c3278a4486b7158c51c4143804e191a09ac2bd0819009e4f088df06b6009c09a86b70d9e20cc3ce8a051ab214a46c041358ace009c1ad8a050d6e1b3c419879d026a050c32785630715050e1ad802706be281435b86cf10621e94195836b10661da41598979159e31c45464135804e0d6c502835f056604d40a1438b931e14a457841438d6e1b3c41887a506560dac41e87bb10762034419876912f22b3c55e82051c2235142f085e7079a31c42cf8798826b0d6c013835f0d6e1b3c41d880d0c9e263c58f82051f322362013c35b026a009c35b86cf10661e740a1882303222b143f58ad70ace2acc6b085f2826b1adc3678833004e0d6c3ce814310461fac1e4864f082206446c088d90e662c52013c13506b60e2c56785631566242c56b86b70d9e20cc3ce8143107620340138cbb1ac2346a1c5c35b0c1604d41ad86b70d9e20cc3ce81430ac63604499883b101a009c65d8d1b089a2362199c58f032222c20a1c12902861eb209ac6130d6e1b3c41987eb03320d6c308890915ae2af448385071bf21154225861b071604d419988268c231adc1af86cf10661fac309835b0c66193c5818df9107620344188dc90c221c0425d8e410bbe32ec2cc84648c672c046948b1e8c270d6c6c086b706be1b3c4188dc906b62aa43088acf15c612ac55e46118c9e0b8458184ab163d0d7e1ad8a6106b6193c53d435b86b615941af45bb8122023483d82d086b727841ad835f1aa2370c41e87bb10762034324864b1aba348c1028e1b20be3e7c2cc8adb07961b1406b435b86b60d7c2b18d511b8620cc3ce8d7f0c9619246ae8a0106563434705804b025204b432488fd1202240c0cc8dc31076203441987f910621adc0138ac30a121c6c30886130c661c4c7bd87611c26060a199c33306623c1a14ec5bb053a00e209ac7eb0d6e141c7138827066604d20d2c4f31cca06921e7c50b19590d7e32586b70d9e19241e788310f3e20e44038d7f11b22aec1af8ad4905f35fc326cd7d1a450f3e2b38bc31aa231bc324864d1b2e20bc44789dd11160f3a637cbc31aa20acc6374c719f0e0f3a637c64b0c9223646ae8d2311fa24041e74bc39aa22f0c4f04c6b822e00b25e1cbc31552159c35b86cf10623724324864b18d635721dac39b07690b0616082d498db29a452ac64f14a9191e3248d4a853b063414e864698d712ac56d42f5884e0bd21afc5070d6e0d7a54bc7010d0923b60318a9686bf183466b846d0c5a0d7c4764bc38c922f0a554c7011dd524762c88fa880db0cdc036412787e6049a0a5cfcf02951f4e38387d2903703cc40d45458d7615122abc0e10aad) (q (ReplayFast.packedGroup 6 0xa84329802106a22fa40134351804a306430d899f18c62762113c021044e009a150c00706a20084150802707221aac012864b13c2263c1dd8561163e0db456383df8e0239ac1ef894286db0cf41c942a186a20f9c1c8865305420fa420a903f06d91056371831287d30d441c8802507ce194c15083e902be194c4ee8147040a0e843a443eb867a1d92156c9dd028e33bc4d242a1804a0fac1f4815f13ba269410282ad05410fa601283e887d70fac0af814687d7009470f883d0f760fa40af802513ba380c1dc43e982be30621b6c6c907761aac33285c70e020db460f86f9063e0b542ea903687cf15841c8c391004a1fcc50c439197d214821a8c021004a0d440108227804a089c329815f1359089e003822686a3192c53d4227804200944b289ef1afa29a20a4c6651cf90096012833d06a20524355864f004219241c889e1159e29844bc83bb07262b8c6058701128616341ef86c7044e2af21efc5cd17f2065a1c9c20507761ac470f87491a8a20cc1e583010ed2425416a81811a150e460a48651004a0084327835102be0c4c2998713110a08142b189b91381089e1138dc6871b31044f043518ace0526003864f02920d4439486491afa2aca0a4c64f004a0524552833d07ea3e4c18943518c9225e210ac33d04ee40b47dc8f93069e085400f81f1032e381427285b509422d22189c493028d09460318a908293193c01286b11c3e1944419879d0fd60cf4128814885f73e4c3fa834e84a309445f4861b04ab04c41a5861f0a5509465f4825e829300844ad89491f260d3c018c3cb1be5009601080250c9e001c10b865104aa0bec018802104a21adc3678027107a1eec41d880d0ca22fa44428149129100c601884c085f700840138be9134d09560108007004a193c10b82510d6e1b3c419879d1b1620f43dd88310f4a37243c9832b0ca21874413825507a22fdc66e86bd1e42402416f853d01de39e480b42558042009c5f4871284a30084328802717d2268a10bc02713d6279c4ff894f0d6e08143679009107620f41e8880d0f76052450440318042009c0af86ac805725540988a24804b00840138be90c9e00ac0108007004e19441e2825f1db227241958665054e39f401289c30a162702015c0071c3e20f43dd88310f4a372435886e30e261c6c32883c504be0f445fb8d0d110622044e4832b19ba1af43c9900909ae0954128802503a631aa010c031004200ac469835118c900ae1db83e500562782056c3230721008601080ad15b6051c36582e0815b085c010803105f62b2c05682cf158616746d4854309da221a17dc2fb042e0b3c018802110f20f2c2b187ab10890bee0188021042e387c329883b13ba20344db8cbf0b42158c4ec4273800e280a010c02104e6193c0188ad30782085c1678e47159207ec2b18adf06262b02139c14700430c8c384865105f60f046328889073a2734190829900422efc13942fb8646387c4188dc9042e00c417d8884815b2efc05642fb8c9e1c2435590cd0b1a1bfc4e14217977e0e7419182170e12001c17d81471c3e20cc3ce84a48477194c4d24217977e085c1ce83230e12001c11d82fb8782319419082fa8477194432783c50aee252411d852d0c35085e0188007073a085c50a8a1d140227d470f84f10ca620ec4cf880d082a2fea17dc02111120bea10bc323000e192412f834f140902fe2288c2a806300c41c68323072602fc1f585670aca0f7c1f186cd0ce2186c41987eb042d0f7e19180bf07ce0fac1e583e91db20c8c3d486551b2a1f4c3198a9a87270e4c38583df20ad097e328864f1331085e12f86531c4e2804098897480630c54056803107ca0c8c3859051042e42ba018c0ad006217b46ca403187ca1eba004c0310011045e03381168903031c61c4371800e3ba21a9c0f106e109ee2c2835281a3032c068422383a209ea10ac0f90a3102b60568147073a195419187a90796414410a84190446091c4f040ad925a0d541e580ad028e2114382881f052216744ee40ad94961b3441d880d10661e741ce892d06aa0f2c1918709000e051c0568685108a1ea427684810a52114c337452989ae001c442864f078a179c2d389991292272444188811c16080c0d0865d1ce632a2240c65117b614a42b1848104bd207e442864f0b3a270a382c651052216745ed44a58a5219ba10ac39d0429114e2c686ab21990d561db88d086a31c141f282a310ee2c2c432866b06aa31720afc2ab205a114c0af801f0046215c1f686a506a23ee21f6c0b709ca12921cac39507be0fb23f9c82f18a50f5e35583d68dff2f346cc8a948deb0f2c32a89b48d970c741a746ad8ca2273a338c521138d14a670f88330f3a186c3298975140214a4515466f93a6267c4a68529134919064cf86531401108e16f8ecc877f0efc211423b8c361484228823b1afa28022c2c08f012616122d7c2910ca23bfa290c64f0c36194c4cf8d7d1299127e1c7801889271b1c416442d87960c0423542b581ce207a11cc5b509420ad2114c6550859089e41e87bb107620345678a61047225e205fc227017d085e10b822885170aac1454453a05a016c13b415582aa4252221c70b17810f16327865113450ee64d2865314550ed60f085ae8737028c66d438f818e2fba1aac4df09ba1bfa0e3c6f50dee229a0adc2ab02b6071a1a8d091032d) (ReplayFast.packedGroup 6 0x35c426884b7161e34b404e8f3a8a53041c6b482df0202308407d8c9d007a02140828d3d01be14a2299c5cb184102763938e830e4a14b46b681071ad20b7c0808c2100ca03ec64e803d010a041469e80df0a6631844078d6b03a6344404e84b71ae21d3c0cc85570a79027604e82b70a7b0ea46b3453389aa13446b790711ae114b62968d6f09aa041c6b482df0202308407d8c9d007a021406f85331d5e041469e81d703aa07440e98d751ad634b468885ed1fca0fd45944533820a34f429981d703a635d42a88d108a6714b46b784d5020e35a416f8101184203ec64e803d010a037c757452d820e35a416f8101184203ec64e803d010a041469e80df17b235d4294c4d703ae3aba28ccc211ae617cc24485078ba635b223dc191055611ea261c0071415063e1e482d5059a02940c74019919a006440e43278a1204c466642bb8ed61db419387b905760d2a23dc85117c5116622c8adc85470a8c168446f832a0e0a22cc64f1649052e1148f9305fe052a20dc0e91e1d105e36086b914990f6e0cf810f010e01ac26a82df01821d8c2378184871310a425b82fd1d76026a1bbc4dd15250c360448f3885f322d41bb427d852a3134314827d18410aee15d840c855b0a147fb42898a1616ac7a742858fd61e7412a423d950a2a62109c3cb0625070e0868bd6800b001403c4109895e22ec2148458812301ac04584cd0e8101ce139802680a70f6c3d58b06802f005c1cf83a905ee084c4f0809109de008c030805300ba01640e5807303861b5c2ca81090cee0c342c485070c7e3c5c351869d0a31042645f908b051a15e200bc0170cee19d403f845b09de0a3c1468023211615e200bc4ef00b201844f0862f033208f40038289051e09e414682ad09de008c01d82f908c611ec7a884c30d0a005c2bb82850af624dc660816b0212026c39a87311d161ef420b8c471be2310a17cc4ef00760a3413c828f051206642bb905d0726106c16d82bd0711084e277805d00b2084c0e183a31ecd084e048821f042614a417c82471f2114a638385ff117d14864428be48a3315a40b5855e8a0f03ec08281c300ba13be11e800704c502de7dc86a5016d130618e83c105a2234c61e8c5c894b0e747ee44a180b22fcc61e87012159127641988310ff2372410b40e581ca1e1a216c4c5095e210220ac0f31ce60acc6e643e98ea21f0c2a084d321320b221f3c04300f23da40748d4287bf2b6c51583d114b90f6e3d5849c872732cc5e5848519610e466738bdf090a33920efc1df10b500ce019801f04c50e366b784d31ae90db627786fc86c33e4c4454225870208921acc6730b3a2a721a8c2ab1f2610241e5884f1d2d0c960318a5284e30cf418c87b71f263ee415580a307e6033c30a818d00e21c3c0528276849b16540a688551b5d092e19f82711bc6092c12641b390ae053409f807103650c4e19e8f9285db141c35f86928383163428981c0855b017413142a9867e0bb20c7c2a904f500261ed800911fd04ee00f818f027633fa150c18d076509ee2c78b0904f509ce45e802a84530aac1d64217979a08a42b7402b800e193c1398217005600841278d0d0042093c32880271452255450f89a3145a0d847188329137620f2139c21704e60a4635b8945004109ce01582170c9e00845148955049e28b43598649145e35f47448e31144a0f141948831059e3724513815b1f2616e4519402b8c9e085c010824f1a1a0f145168021049e38c4419879d07760d2c208802a842f0a443278273042d0a4632789e70d6e1b3c41988110042093c501860904be188438389f108a227e44f9891c84e7193c1398021049e279c35b86cf106619444cc88110c9228144188dc914061824310831d052228241928c3d0f6d0a4618e870913fe27c422886ff13f20b3c4fe42738c9e008412782731c62182412f83d713f220cc408862108a227c2113ce9d1165054e15586fc804b123c2b74021800e0084012821514ba25d41138acb040a280414882a115b60ab455d81531f3e16641e580d6855b085401282ad14020a8456d829112ea35f455886ab13c20eec1ef42ad842a009450082a115b60a444ba8d7d1562057c20a42a185220084012821514ba25d41138acb040a1ac46a2833d0726271c15d82bd072e32641ac8d3485230854012802114ba25d41138acb14561adc0138d7d156234346a2815f0576271a113c007004a08545008291042a00944ba822706261aac2c8838c844f0854012822715b625d4189886f07761052148c215004a28041138215004a00844ba8a0115b6009c0a48290844f0084012821514ba25d411382919576318c1484227854228ac70f833d10661e74358822706960ab44e383bb08220c4e6be8ab0855b0aec38e83cb0ec90a8644981310523159c5584227826215845584215800e089c329864b05420094010821505220ab41898b0305c2263c60783f5040a2a0406b4313867a0c4c1a7842d1f250ab653d89ad11ce29fa148c021004a0cf41488e1f107a1eec15682fb131e0db460742ad804a30644ee89bd13b10a465368a7b135a29dc5418f92842b192c1508215004a286458189e1131e318c1dd841115e1085611382a10ca608542b38350844f001c1138021004e194c150802507220f9c0af8c1913ba276415682051016054c14885990b1a233a1f3c5670723))) (q (q (ReplayFast.packedGroup 6 0x4c07a80f7184234f475a809d1ae6000c14f8d6f05fa35b4263801301be1c94396872f0f2e1f9c1ba84fc86fb14e42a8837d1a210dd62ed87c300b603dc69e80f91ad202746b984c700d6004c06f83531ad60dd46bb84e90a9635c2274c2df00d63dd40ff8c1c86eb004c28e86f71ae22ca429c885286a70f2c2018c610832230217ec0f5184235bc00980df008601e4392872f1d161f9c04e8d730f86175c29c80f71a7a03e46b484c700d6004c06f88bb09fa35c42ed81871a5a021c0e88c61005a1e1c6b58d770a5a359a14fcfe3000702746b980cb018e03246ba84c90006177469e80fd10ca308464e829f05cb004c04e8d7301be40042e5429f800603946b780c70192032c04e8d731aea177469e8865193a12cc2318d7081cb031c06480cb013a35cc6ba85dd1a7a219464e80fd184200f40818d6900260a7c6b882e501ca35dc16f88c51ae612f46b68d6905660ae415b8d5f1ace018427742e5853e35c406380c9019602746b985dd1a7a219464e808501fa308403281031ad2132400982e505660ae415b8d5f1ace13a47c88d770c5e0b7c3c588470b4e3c243f242e5818e0324065809d1ae6177469e8865193a03f461080131d4d0a7e04e8d730bba34f40818d69018e03240658865193a03f461084c9002610ac259829f10561cd439887c70f7a214c2cd8494853f02746b984b30026032415982b9056e357c6b38f910c5e125c2af87d6800735d42838d6f000632741728d3d01fa04f40838d70827b03f4610803d027a02746b984c9002630cc072c1031ad203f4610809d1ae6132400980cb097a0b1c6b68d670866129c31780e50abe1e32072c2b705b201ac14f8fe9045a357c438855f01ca07740f08d2d023e3442172c08500d602746b9801306a604f404e8d73099215bc61080ff1ad20b7416c8d6b1ace0dd43ef87d51d060b946b8842b09660bf429e42e5813a35cc06f80c90c7a0b1c60d8d5f1f220acc1d48529013d0b1e25e841d086635b209ecd77027a35a407f8c21020634f4009809d1ae620fc3f082b58026157a09ec08500d602746b9801305be206c1a987e11a7a3a2c07e85328007141c6b78d75000635c407a8c21013a35cc6ba8013056a04f46b642b58992010c7a9413d9ae2022c07b8d3d01f235a4035809d1ae6004c09e8d6705b20d4a09ec05b01ea02746b982b5027a0b14277413d984204f46af42b58e5e1f9c15a4003813a35cc264801301be000c27e42b5802602746b984c90569000e07b8d3d01ea308404e8d730026037c00180f91ad2032c5c282dd05be0b646b58d771ace18f42538bdd1b120b1c37982e48a0f35d428385191ae210e42bd8c9d01f215e22bdcd750a0e14646b884390ade308407f85799ad20b7c16c8d77083a359a2b7c09d1ae6132400983750fc2157e74585ca8a5306746964519813a35cc26480130a321f843ef8e8b0faa14a46b480f901fe14cc64e4529813a35cc16e82d91ad6359c2af85291ad9157e42c856d0a7b0ea469645298196174a28cc013013a35cc06f84f70966327407c90e91ad1141e04e8d731aea13240058c9d01ea03dc1ba8c211a7a02746b9801301be000e03287e10fba3a2c007800300f10dd6009809d1ae60ad606f84fc801702746b98d750992004c06f80cb010a002c688806703c2203c3a387dd100a13dc25e84b31ada35c4301856b0b5a14e4782400b813a35cc6ba84c90026037c06580c90186002c69e80fd1c7630846b4803d06ea01e2083cc21007a02746b984c900263d72005c085013a35cc6ba84c90026032408385390a0e1ef400780650002002c61080ff1ad211e46b884b3056a125c15982b9056e18bc6af8f911acd141e009809d1ae6037c06587dd09ee12f47828d6c820f35d40eb8085013a35cc264801301be141c40787c10fba15ac27b84b3020d141e009855511ad12b666a81011ae1041e3018d708027041c04e8d73019612b405e8dc11ada14e42aa854d0a32118c6888d7501fe03d407e8d71128211a40338d69193a34f408c87310f7a1ffc00785eb00260b6431786e31dde359a256c107019635dc28384ad1aea02746b984cb01be122461080ff01ea03f46b48c9d1a7a12f408c85dd1d3512b604e8d730996041c06f8bd91d8e35b46b88489011612bc610817901fe03d40b68d3d1ad23274688811905be019c0e98e60820f02746b980df0be635bc07f80f501fa01ac26384831ad2327469e8d6d010a14a474181071aee0b7c39f81c583a6155a083c0ff1ad201ac04e8d73098e03f469e80f5193a0214294873118c235ac39d87e70f7a015406f81c50a7a35d40838d710bf615ac59685db1bb5041e07f8d6901fa34f407a8c9d010a31846b584330a5a359c25681068aaf05b4688453d81fe35a407a8c9d00aa02746b980fd1a7a14a40e2873b0fce131c06f85dd09f514b631e9088895b011c3c48085013a35cc06582d91fd22c3c007862f1a5a35d42bf84ac838b02740e28d728a53015408c81c5896614746b841199836041e1478d5e820306640ce8d2d0232071204ec09d0cee35da04ec101184203ec64e803d01be14b429e905d00f214f46b784d50a5235d40838d6905be0404610806501f6327404281051a7a037c392809d101e0744696453d8a5235d42968d6d020e35a416f81011842019407d8c9d007a041469e854d08f2) (ReplayFast.packedGroup 6 0x35cc00981610ef5004604e8d73001a35d426480030026037c07a80f901ee30846b48d3d00ca177400880811ad6100c10683530ee502060eb850d0a7216b4402877b0415004604e8d73001a35d407b8d3d0bba03d406f8d1106f21ddc745837c801b000c009809d1ae6037c00883711a7a05940068d6d03be30841f380430e4a1c9c395875d1d061de40918d2d01023054104820b193a176c07c838f1ad215ac20181851ad604540904081801a35b4009809d06e2077c61083e70e5e1f9c39587790006004469e81651ae6037c0808c9d01f235a4040838f0bb6206c1078d77080622946b54081820232741b88d3d024634b40cd8cd500ae000c08d800d1ada077c17e8013013a30841f387250f7a02046b980c30ad621646b88439067219848534123801a35b4009809d06e2077c61083e70e4a1ef404080031ae6031c09181971806088a080c00d1ada004c04e837103be30841f387250f7a020469e80031ae6031c0ce81011a5a35c409181970ad621620efc3711a7a03d464e81df034213ba0efc00d1ada02746b980f5193a12f407f8d69000600441b88d3d02ca004c60a87310e761d743f386351aee077c28683a7114a34442228d2c83bf03fc04083710026077a040c00d1ada0dc469e8013013a35cc0cc808101fe03d46b48c9d097a305439d87e70c6a35dc17c8d6b0832100c5274081810234b40cc800d1ada000c00883711a7a0594009809d1ae6037c61083e700863014392872b041232743ae877901f2082c6b485db08060e3c6b5856b0a1a061408a8d10810306640068d6d000600441b88d3d02ca1a9435086a7002602746b980df170a0204610806507ce30147458c9d01f20bf46b4884320e2359c6b884c50f0d02060cc800d1ada0dc469e8013013a35cc06f80ff01ea35a464e84bd182a0bd439c873b0f2e1f9c31a8d7705f235ac201830a801b00340408c2083bf35a469e8d6b083225620b2c1d503a635ac090c50d1a2104060d08100801b0dc469e81211a22074c03a8065000602746b980df17b235bc26384e901f235a40ef8e8b0f0e359c12481650116021c6b88d2d024600320b2c00300ea0dc469e8bd91ade13a407c8d6900ca048468881d3013a35cc26380df03be3a2c3c38d6702ca0e946b5416580ea0dc469e8bd91ade13a407c8d69013a35cc263806518c21c941be412180ea01941b88d3d0022000c009809d1ae6037c063850d024205946b5833f02d2335401f8bd900f235bc39284c709d203e40068d691ae2022c630437187b635b406180cb019223546b480c710ca327407e8c2100061a843538013013a35cc5c285cb0e4a1e241b884b31ae210cc1838d491a5a18bc20f8821033e335408d805f007215741248d5f1fd2359a20fc00301860ae46af806111b50dc600985cb0e4e3a0c00186a10d4e2e147538c1b0566357c030837087b7030c06580c911aa35a40638865193a03f461080030d421a9c009809d1ae62e1425e83db1a5a3014753819f05660ae466a8d5f00ba0dc21edc0c70192032c4328c9d013a35cc25e80c311aa35a407e8c2100220bd440987310f7a17c41c78187044715ac11142f580061a9435086a7170a0adc1ed422390b235c2008c2f5002215346b74011802235b407a8c9d009202746b984bd0a72175c3e287d51d06088a17ac539002235b404e8d73184215346b7804305e9004604e8d730022131c5ec8d6e87b7210c6b3437d9842077e0098eb4802314e4001809d1ae6077c2a685511ade34440088c21185237a42ac83a71a5900466b780030026037c07f80fd1ad234f40e9801105b20dd61d28d66829f0664003814e85cb308401e80850026037c42d41df9ad6030c06580c906ea34f446a8d6905ba0b9464e80fd184200f4042801301be15440ef8d1086eb35ac29c801301be07541ba8c2101fe35a416e854d0aa235bc0088d1086eb02741638d7285cb02746b980f501ee308469e82c78a9a0df46b7429f813a12fc6b9410182023352111c0f5193a03f469e886119aa037c063809b095a06640ce856b02330b2c696400380060a7c6b78375193a0b941638d6d013a35cc25e80ff1ad2004c1118d770c6a1f7c7418118844701ac04e8d73098e12f41ed8d6b0026037c1118b2d114a176c29c84f71bae175a1edc0fd1a7a03fc6b48085002602746b980df05ba075439e4223813a35cc25e80130ad6088c696857f1ae21e1429c84fc844702746b984bd01fa34f4111810f09dd0b1e17280fd1a7a03fc6b48375193a021404e8d73053e35bc263806b0006037c0658055087e12cc6b88433188a0c1c22e856b1a5a14d40e88cd50b920f6c3b18d7701820b1c20f443f85ca0dd464e829f1ade000c0098b85087e13f603180fd1a7a02746b984c70026037c59485db09ee1f7c741886109df05d466a443f80aa153c21a845e85cb0dd464e809d1ae60a7c6b784c718420b941ba8c21193a004c2af800306ea327404e8d73096635c425e8d6d08660c1c6968aab087e030c06580c9053e35bc2748d3d11aa35a4263806b09de035460644ef970a153c2a886a91a2218e40ec8c231aed13a664e8c21007a02746b984c70026037c15a837d0e6a1ddc3eb87e109d235b427784f70ab612cc27ccd2d18aa35c2277c09d1ae6176c1c7856b097e12b606f80c710c2026c2fd84ac89d3131c25e84f886eb)) (q (ReplayFast.packedGroup 6 0x344404f81d3001e33540618d6d096e14c42ed80ba818714e4688887d1ade1b7c81840bb80023c5c6a99038813f003c66a90170ea63a0c25c88608133405c68840959ade13640008b85012a027c61086df0a0635d404c8c9d00a202ac3918888813f02546b784d9001e3354000807501d2027c392872b0f861de405d81990342327405485470b8a2e2c011857f1ada41742538d75071a109c1f484731a2214e40f78fe512520aac1dd8d468177136400085030bb617b410581d71ae9027e007807719a902560fd800f19aa34b4087819b03a20254610803f01d202ec3bb87751d161d7c03c8185013e417205dc1fb012a3084074800f19aa34b40e8819b09b20004246820a812b34b426c800f0002140c2fb8095193a01441c380a8813b0bcc17f8d69013a35aa04fc56b1ba102760778ee48133176c04c85ff1a79026604284d300d6003c66a800103ae038c0d08f0f04160b5c3bb89290eaa07bc68885411f7d02560078cd50bb617fc69e8c4b0ab5017e688810d0591015e2a08556807b015422e401b801e33540fb81ed03e6344469e8d2d03360de2009c179184100467b48ebf0859003e008800f013235b2007c01302ea308402b8c9d007a03842ed801b1ae617fc2fb85ed1a7a35d40eb805f1ae2133c21484b7012a34b404f83cd001e02743eb400f9ae2003c5c28495092e15ac16581f11ad6100c6b4867b20b60e8c341409f8eee02767458f3a812b06741c4405f802600442b28478803700440ba8c21003613242628d751d8e35c202bc001001e0ac2008c175184235bc0088d730be6131c00d8d6d0a6a006c6b680ed001e004c2ed80011ee23fd464e84330b9635c439784b302b10046009800f002235b429a811d0de1004600985ff1a7a17b46ba8175184203a46b78485008601e439283e90021006e00780130bb6006c7b48ebf1081003e5c28013001e327400080570e4602aa007c0130332176c0078d6d02ea308402f8d3d012a35cc03d85f3013310c429a8ff480f703842e5807b0e5635d43bc80d2812b025469681b500262e145e7409580be34f40ba8c21001e35b404a80130b26176c0c0855b03921ddc36c8e8b0eaa172c04c80130a6a17b47fa8d7502d210c46888d6f022a0b2204cd06317b217ca02fc175001e35b402f8199002606ac696809902ce344204cc5ff17a635cc61080e10e621c9480385cb1ae217cc2198fdf08f101266bb82df1ad1003e00981691a2205d402481990bb630846028d730bfe34f40e98c2f0d02003c6b440818b96038479f407b81e2172c393872b1d061de4803855b09f1011e000802d05ba35dc1e38d6a8037000425e82b11939005e78b905c8027005c6b680130ad205cc0ba8d3d1842006c0ba80171ada0004023905d1e2e35ca02ec34d1219006e02180e90a72000403c87250e5e1f0c3f3801b1ae63c5c6a98d6f071a3caa00dc2c7107e35d200bc45b0027004c6b98017002635cc29a8d6d008e14942b181751842010c7b487270f7e006c22b8d6f085211e46b84047891205d461040178a6a12ec6b64013800214d478b8d531ade35d40ba905d0ac608f42a0801182d23442007c2b3056e0ae46b380171abd0036073909f0135000e0b58d108003000464e80f5184200346ba80031a7a02746b980130017073c75a4001801a35d40018d3d013a35cc2ee84c90026037c042829f09ee1f7c3ee87e31d061de4005820d01360004023803d001e357c61082871ad20c0c04f400b802233540018d3d0016031c0cc819d0231004604e8d73001a35d40018d3d0bba132400980df008a06840808d6d00223b0404d4011801602746b980cb09660172001c00d1aea032c06380c910ca040c64e8d6900063354008876100f60bd469681dd033e043c0c1407b80221cd406380c90196219464e80fd1842002c04e8d731eb220ac6b6805da10e35c2008c0c70192032c4328c9d01fa0ad46104003801600346ba81e71a5a077400180c70192032c4328c9d010a03f4610803d020635a404e8d73001a35d426480130c160b7416c83751ad5002e2b5800b002234b403d8c9d033a067c69e8cd501fa040c040805d05310206001856b00160044696807b193a067c66a811b001a13cc0a7407b801a000c2b5801109e634b4005819901ee34f40cd8cd502360cdc8534011813a35cc0068d750992000c1d38d6b0756078c6b38011193a03d407c80f7184235a469e863b0bba100c3bc83cc8023000c1d38d6b0756359c0068d7503c602746b984c901be00446b480ff1842019415a90f88023000c1d58d6701120e9c6b582e3001a35d40f1809d1ae6037c0088c2101fa34f42ee80810806083a008c09d1ae600346ba84c9002600f44b1400b813a35cc0068d750026037c0088c9d010a030c69e80fd020630846b48065007a002c05d816b1a22041c6458d2d05ea039404c8d6b00f61cc2083c55f0ec103961d38002817700340728d6f1aea000c0ee81e103c634b46888d6b06f63f9a005c0c31a7a03f40088c9d001a35d409080bb0016041c6b7813d1ae1048606f809d1ae6004c0068d750992004464e80c31a7a03f461081031ad2048c0808d6d000616b429c81211a2214346b582dd05c9048e2af8800824300346ba80cb0a7215047828d6e820312f47608c14818700346ba81d7013a35cc2ee80df041602060068d75013a) (ReplayFast.packedGroup 6 0x144024800f19aa02746b6804d000635c400284cf03ae022c61080e91d5d01460018d7100a232740b680c280a32e140288bf3037219f2059c7d10b9102ae02b8004813f155423f409b80a20a1c6af82310135012634086770091027607a8d11001e335400280e5202e1d543bb809d015602cc1bc85db000635c4000809f193a3ac4281831909be0122055c00501ea3444072800f19aa04340018d71099e075c0458e670916038c05540e58a72150407240f582da308407a8d2d03de023c074800f19aa00fc0018d71000a133c0eb808b00023abc16b80dd09be35dc16f86811ad103d6610800f19aa000c6b887cb0009039643e8d6e815732746b483191d6102760078cd5033206842e28c9c80eb3274023c4b7089100f67c4873e800b35d40018d710116003c66a8fe31ade01ac266842b000a00f46b9800d0be603c464e81c5052a0a3c0b68d691abe3444025810d008e35ac45a8d7705be398c2458e550d8611b429f833104661fdc3a24047800635c4045883718c21e4201ec0e71ae900166ba80010bca003c66a8d7500ea308401f80e900f21c943ae8e8b01ca3f8c6b7800d193a016c01e8d1103a60014023403d9aea03940068c9d00b6023401e823d1fc635bc0018d71099a10ac0078cd500ea308401f80e900f21c943e184750d7e3a2c035808b00022e140fb804703a205940ea8d2d1ad6047c7f283c706fe35dc21a8623007208b4386811102263af42384047811a000c6b884cd00d6022c000880f05ae011c06e8d6909d635dc186809ba036359a03ac0e50002039c0068c9d00ea06647b8407581ce003464e8d7301ca07140018d711fc635bc266806b03f6022c0558d2d03e601d42758d7701360b7c20a4075811a03c403a80031ae210ac266806b0116000406e82d70e8e03043e6877908ea027413e84151ad102ae0008055001e06047b880ab0c22090a006c00f19aa068400640e780021792072c00101ca1374073850281cb000c6b8803d1ada039c07287df1ae603c445d40e79ada000c6b88fe31ade13340078cd50bb617b46b980f1095e004427b8c210fbe1f8c741877910c23274444819902da0de468840e5800635c400080951aa635ca04ac7d510b215ac03185ce807b3f8c6b780031ae2003c66a85390aa2214c01e8d10800b07cc07a4003801e33540018d3d000a32740d080950019006e033800b80ca34440b68c20800b000c69e80051ada02546b980f1003613842718d6f1aea039424181d70bba082c0cc88890016308200dc0951ae6000c69e80051ada003c66a80e7003614e42a685511ade344426384831e5600f66f59016803700f40738b85003630844448dcd079203f42f785e90dc103f600d8c211b9a0acc444819900a202546b984c700d6039c0018d3d01e2003c66a81871a5a090c043810f03a2163c2e884a903f235ac6168d670c7a406c6bb8d6905d61d0a00dc0951ae600146b680e7000634f40078cd51ed21c943ae801b0bb6061c07acf011a59006e04a8d73000a35b47b4872b0ef2131c03580e7000634f40788093001e3354000801b01ba0b5c07a8d2d0afe0c1c2ec84a90046110419a8f95015503d604381d10336106a073c0031a7a02546b980f1000a35b46ba81d70bba0394105819911123084244827e81cb1dcc072803d000a35b43bb8e8b1ed230843e38d7500ae175a04ac0031a7a000404a84790aca3c5a001c00309b20f62001cd7301ce00f400184c701ce03d40028d6d02f230847b487250ea23a2c076806500020b246ba85f1030e06bc69682d7010e07643a040f5801e3354086800281cf00146b680e50e4a3da400940e58a7200146b687c30ea2175c6b7854d00f635d2069cc2101370a546b4403d88f235ba00ac2c90a821d6c3e68f2a800b003c66a854b193a005423c8d6f007a35cc00680e70342067c69e8d2d02f230842f980050e4a05ac68883e902ae35d201ec54b193a005423c803c8103043c0cd885d1e01011661080451abe000434086771ad235dc07582df1d261cb43cb877d061232741599032808b01942ed800f19aa00045c280610d0213fc38386771ad2011422f84991aee1b8416f84331ade2fcc26a8c9d08d20f642f68d3d1aea075c0d0841a808b140c2c8845a801b35cc073800f19aa011404080d30a7203946b7800d1ada05e400a8d3d02da35c468884b3202e3db404d400d898e0032072c00f19aa01142a685551aea344403d810d0ea63a0c7248c15026e35b429280551e29034e0408d7301ce003c66a804501a635bc23c8d710966131404d873b0fce13ec6b98fe31aea177406fc1791a79034e6b9800f19aa011426380d31ada003625e84830019034e6b98081001e33540bc8d3d02da344408681d301a635c4259853106c61122069c08100aa1472040cd73001e33540228c2101a612fc04040d39ae630846028d6d01ce17cc2318bd91ae235d480387350eaa3d0403dc00f19aa14e42aa90271a21005623180151ae600f626c809507b234f200ac0151842158c01e401581ce034c6b784c7001e335402284330a7201e439287c308e6005406f8d110aa235d403d80e51a7901ee0078cd50342177403d40e58a7210cc6b780d301ce003c66a804500f2131c39287c308e6005400180df985237a42ac82c91a5a0c1c6ba403d886600f2069c43309da17cc02a8c068187)))) (q (q (q (ReplayFast.packedGroup 6 0x26454f8cfb047a026c03d8fb92122032406d8669061e01bc0678617069e0164351869d0c2a2374237811f1fe1026e2008091154e009c3398a230d4a0cdc7ca89f50caa4204135409980c610040138095144619cc6208005049e026435283371f2a0fbc4fa4099812a1c8c1dd807b05823e4a04ac2ab0d363d2403d4091867a2a9c46c8bc50ce60eec3d488450caa0e545288091153e02547c186971f2a236204ac3bb0ce61ea432a86b10d9e20f43dd840506021f4c0a988d88123166433986b119f60d6411e8bf112d601f61028fa080f70eec114407993fe193c50a406f87760c3c15140499afa003a017c58b0e06064c037802f19222244024402f80de00bc03d406f800e0a9c2db858b00f201ba017c8910cd600ba03dc007054e16dc2c5891500f31a7c7894075866a237202fc3e11546009a02bc32b05d901462268c4e809b0cf40aa40498a022462023c6dd0d510116003812a807f06442c78c0b12860dcc380869b0632111c232862718b22fd41cd8684807b17045f84037840e143c2f340238a12127200bc2051f3e1b4c1e5871f107500561fa833d03e9004e01b802304c5004605282d0801f2bbc3278aae801b163c23d400b977e09ca002c5930041000e35984168003004c610800b000635c4045800f19aa00046b680050a7200346ba84cf002212246b985551a2204340f080490d02399c0758d68802300346ba8005001e33540098c21007e002c03e807a801b00142a6800a800b00346b9800b000a16c469e400d800635c40008d6d002630842448f6900221c9439385db0f7a025403188590f2a35d2000c00f19aa004c610803f001600046b980ed001a2f646ba843700f500367a0800a8003004c0058001008a3c5a005c0051a7a05ac0098d111ade000c6b8800f19aa308401f800d0016005c429400b801a003c66a8c21007e002c688810d000635c46b7842b099a01ac04585f30cee35dc0738d7503c20b2478c87530eb608b43ea87cd092e11dc317905b0cb2399c07580e11ad232741618be0801b30840058d11000635c46b784cd000a34f429c85411aea07b42f8800d0be611b46ef8fd10ad61b8c33b80490bf635dc76487d8801b003c66a803f000635c46b784cd01ce35cc07690028017003c66a8d11021a000c6b88d6f099a001469e8b85001635cc0068d6d096e327404680131842417400a8d7503da13742fa8589007a14e46ee8fd109420c4201ec04d1e56005e3e487cd1bd21cbc0588fbe8027001406f400d9a22002c6b98d6f000a34f40068c9d002e004a00dc5f51aa5005e070800f19aa04340018d71099a001469e808b000217fc6a980bb1aea07840248e66801b34440058d73000a34f45c285c5037e06f433e400b800635c40028d3d096612bc64e8d6d00b616a42be81991a5a002c0768012801713b40078cd5000a34f40bc8c210be600fc5ea8078800b003c66a8001000a075c0058d73001a03c42ee8c9d002e35b47b8819904161ddc3aa803d1ade006c02f403d8016003464e80171ada016c24c401b801635bc00d816d0be5006e0018d7108563a2c3e3800b1ae603c40078cd509ce02ac6538c20802f002c0068c9d000a35cc2ee80f1000635c426781d7011612bc0088c21002e120c6b7816d052a34446b48067084635dc6e0807b0eb61f9c6ed401781e213dc3f1877904160664444400b809202746b6800503ae000c6b8800f19aa005c00d8c9d01c612dc43084b50e6a1cc42cd8755016a405c005401b8092027400281d7000635c40078cd5008e35bc01e809100361d54028905c808f01240018d71013a35b4214800f19aa013400284cf03ae022c0008b85008e14e42aa807b1a2237a4033810d01821c5c24580e91ad2026c610401b8092003c66a809d1ada013400281d7000635c401e80910f8e3a2c04c4017802e01240018d71013a35b4214800f19aa013400284cf03ae015c64e80751ade00f4048801b0f8e3a2c3ea8495089a026603c88530156308203ac0031ae2133c0078cd500022e1402385390aaa34441da85db1e2d015e21484b710c23aec24a40479e36008c78b80a917e63e0a00dc049000635c400284cf03ae022c035803d0e7d005e0078cd5013a35b40268005000635c400b8d2d021e066c2b680b3026d005e04e8d6d000a075c0018d71001e33545c280170bb612d464e804701d203bc6108d6900362f3a023c017008e34440b685f70bb601240078cd5013a35b402680031ae2001426781d70b32022c610806508361d040cc8e8b199201e47ad858120ba147c78d4047802e17dc2fe85db0092003c66a809d1ada01340018d71000a133c0eb808b00022e140868b2f008e399c0cc8c9d0a7215046b78f1b00463ea4053405182da015c04c403d81d203bc06940179bc2005a00dc319036e1c6200bc049001e335404e8d6d009a000c6b88005099e075c045805100ea005c00d803d184201943a08e8b0eaa01e482e84db00f611fa01ec03d1112327200dc0ef0402080c5338d68802f014404e807512fe005c07782071ad20c8c4ae4017813a01d400d89690092000c6b88d6d001e33540268005099e075c04580010e821d3409b810d1a2205b400b403d809202746b680031ae2001426781d70116003c66a80e3096e006c01e40759ada000c6b8800f19aa000442b8197003e042c054807480a3) (ReplayFast.packedGroup 6 0x27041e789c280af060c01786c5032a1a74332863f08f21b1c29d8dbf030a2bf422c818f00c6096422d846d1af637e46dc86250fd232b45188a4700ae2c120cac6c71116064e0568026831f063c579819302e22bda0c9c18f08b2060c0178aed0d8e28dc3628ae7000e28345798609079e1e6c4ea418f83061c0c00386c70d5e1a5436888330f3a064c51a8a0b031e362a0c9c1830e061b1c01585930d2a373c30d418f849e186c0028dcf0041061e5618c5f00c506163628f11157d060e362856882e7001c4d0800714361ca40b8c69d1f2d05a61f2835482cf043409e40ad917a02b4146802080f701ec42b411d83c204720a5ccdd17ee135c1e8832b0f761e8c3908405080e362c6fd80ef03ae052a087c0f30992043a054c3dd0842043a02fc05f0151059602f8f1882c3017c20d404180be01020acc05f13f5055e02f8f0e82ab017c177402d80be00b20a9c05f1d5d045e02f8116829f017c72a414b80be1c5209ec05f091504de02f8c3e8247017c766412180be41da08fc05f18b5047602f8e668237017c39e411980be1c4208ac05f0e8d044e02f873e8223017c3a0410f80be3a62085c05f1ce5041e6988d2f090a2ffa082c767162d040e561864b162903fe0038ee081f327443288ae881db124c4f040d3931635f457540b99afa2622059c651142102260448b188117159c03940898c9e2b22043c2ab08de3ee2042c5a50cb6150a041c6b103fa169c681405f8172017c41986d280bf03fc003805f010621ec32888a080bf020c04287f90ed2022402f84010172001c628807901a6158c006889b01e22272041c083010e19443278882810f223c3298900810702243ce808500be02e41dd88311b9210040418087001a39ac010824f1bfe0d1c1948fb91f2606541e5855311ba1bb432a8c3b01d9021e02f80b9010a20f43dd879d0112021c12782fb00421a9c19486a506920a2c464408781121e7404280b90ac60eec3fc83470d22021c32788f311ee03c420888fa810f021c04585751249021605988ef016603e404580870ff23dec3b4808900be100404288f7000e22640d3800d10d903e64808651110502ce32780b30ca6223a059c0b3000e2282059c91b0116021c3fc8f7b0ed2022402f8401010a069c492800d10e9022604480b30c9e2422059c649011324c405c8089102e20d43694089816624140458089191e192c48840b3920a03fc41988150172017c200802701160224498860d07ea300431b405f8172017c718890480bf03e44198105000e114c3b481030e1202e404180870116021404488a11236069c43a858f032243345a5846501661a6c5b78b6d09c6161c3138be700be0b1419d41059066001c082824f0f3a2efc05c8273116e362c45041058ff202e400587090172021c04589251ef6246c1ea80208207002c05c40ff8da602e207cc0f9118d03ee328805881f3193c46540f5800e01e2076c93f0c9e2442071cfb905560d141d883f900e902ce0c8858f0786020c043808b010a022438490cd08ca1a6c5b68b6f1696138c059841d01f203ec43540b9921e193c49c40738c9e194401580bf0b2a1aac03989c5077a038c2cc8bd11386167405c40e3805619441398073134602fc35b86cf10620ef46e489a70b2a1aac5fb80b9983e273a039c02b017e1654355807304e6373c07180b9124e3a74073c0e70a9621c413b40e78556178c05b86ef0c85038e35185130a2a0fb205fc0730ca203fc073800f0c9e271454480bf157203840718ad281cf193c07a80ff0ca2039c12880ed1361039e07a868901fe142405f80730056194407384510d121a343698833102218841278be900e5039e4e089c30d0e039a080c999001a27f207ac0730ca2193c5128101049e343407a410197d226fa07fc2730ca22954039802b04e6193c4d38a4f0d1214240068a5881e337d40788dbc81fb193c52b40f5800e27e2078c181091e02da011c3c9001a29642ce80230d4a3b4a076c073005609cc70f8833106220ec3fc8dc9101a03b451688ab115a00345138bcd19fa2a5449787710cba076c0f240ed80e61e3c32a86171c3e20c46e48bf70b4e166441d880d11c60f441a0883d0f7600ac80480371e4207ec18082df01da23dc47a8e7281db0f242c7818f07f609ea073c9cf13460f4442285990b3a2fc44e140e5866e052a071ca2907a2194447c88fb159a38c442287a9107a135c32e87bb080a19b43a440e18d0e056a04dce1f107620342d08cbf10621e7c4af884505d6151404d8f8b01bf119c61840db877a144c2c38191024a093446d409d813a215a069cf8710c5033e4bd8a63040a2b42061c36d0949030618e836d17f502ee3848eea80c30c6437e401f803e01846ff8daf032d02d65aa86e081670f841d740b18c9e2ada055c6c70776250c1fa842f1a4e07cc24f86fa81531ad4366883b101a3f044af85a102e2197432d8ecf0bbd029e3f887eb0ede202433c409d877a16542898e4b1f6206442198d4910a2361a008c3c90021026e35a8bc88037041400d405d8236017204cc397055101060208eae812316fc0e3407b9bfe117a02cc577154e19cc02c8a5110ce0c74384834f00f61a947ca8655051a22a43d4407b863a1edc1a782ab0e123e4c7dc83cb051a1ea47ee8655035a130202cc09114462384339806308020f4455380270556)) (q (ReplayFast.packedGroup 6 0x154416f84d516c604f45cd810d02850106355845b014a027c0bd80ed017e0374091807700862dcc0b780eb0cee2d745bd81e105be135c146804116e1010e33b804300b2121407181d701d214042ed8065026e2ecc16f84d702ee01040b08b59170206640d08d83169d04de021813709ae133c2318bb8826f075c0aa813705be0a045c6413783ae03a40a940e383ae03a406e86771732135c0a980dd1f360a045c14077817e029404f80ed02f61aac2b4816f0a7205dc03b806501ba2dcc5ae8b5101d619dc0f08fbf16f61d5416f84d7022101de04f8177017e029407681230086037407481d700ee2d4c33b8b5b05be135c0a9407781da075c35585690a72027c0b780bf014a019406e80770e4a3a2c3a88fbf16be19dc0718b6a8247048c09b84cf08c62e9a09bc17b16ee04dc33b8bac828705dc5ab413783ae03745c880eb05be01041468b7e824705ec5bb81d701ba2e440328ba50cee134c5d6802d0eaa05bc5b1854102ee3efc5ab40ed813e02fc05280ed02de2da2076c17b16f2074c06e8b970cee2ef416f80eb00b203245d58043090a054c5d884d108c62eda04fc0ed017e02943558059024613fc22d8b9b090a027c5ce412380b21aac2b48555173a121406a40ed814a02fc0768043174203745b08b8f03c219dc5d182df09ae03745c780eb02a503b635580d4817f2d1485980a501da2ccc355856902462cfc2a080bf1675048e355856909fe11fa076d0b3168a029429c8b331676078403380dd167205ec0bb8b3516623efc3aa8677168e038e26b802c817f2cfc269806b01ba2ce435585ff08b62cd459e81d7084e19dc5a3802d0f8e11dc14080be814b038c59d80e3014a05bc59940e381ba1b5434280a501c6048c2aa816f01d9048e5b3867f00b202f42448b6281c7029406e86d50d0a1b6c3558dc101c62ccc2b4816b0c09038e02c86db0daa1aac2b4860502d62d9c2438b64814b037436a868500b2038c6e08137014a1b6c36a86ab024504de07186db0daa1aac59d81238ad205ec30240fb974a2ea42438b3c81c7054433f8463029203ec07181e117762d140ae8bb681f703745ca8b3902ba2e4a071c6ab01ba054433f84630daa1a140a48259002a422c212853900b2019c07d8b43168a2d040a184af02460b6c0718b3682471324085811502461f6c24a86510b3a2b6a07dc48917762ed426780fb026e2e220a4c0dd0daa1a140a8867f017a14e45d48b3d17222eac26481e1026e2e1c1408b9a828703747ea80f31671046e329810a81f70a045cf40ed814a0162071c2811675037614a82930d562cec3408b9f00b2122406ac45b17350326355845a817f2cdc59f8629168d02965cf8487173902562ce85090fed02360e9816480c7028c0528313067a2a8c7dc84e5031a01c202cc059111a01640318357017e09cc04680950aed02fe02c80bf0c9e259c1ab805901f602fc06480d50da603743278833067a038c15583130776351c84883cb11ca1ea432a8a4f0e0e20f43dd88bf05f5038e0038059132e0a142b389b281bb0164327857712ce2a241ab86d3107a0cf41558409149d03560318357017e25b402c86d31066001c0a1828511da158c0648325107a1eec41d880d0c9e159c11e86b511d22a841028e111c3635142f381e30b3e0b74079811a81930d5c0058058817f001c2bb80ab879216ec138409187761c1c19e82ab06260bec22c8d471a260f2c35c88e50dd2023e32a88be811b016400bc0731fe600aa00ac00701221b4c419879d0fd6023400a8017011e0954502408f8c92023200bc029011a02443248d32802b02340488029130602b400a8c6d001e015c00b408d8052001c0468981011e282a046c007005202440498d23002a00a402b8d7d0119024e6298a048123124c0148015000e00ac0488079001e35f44c64091805200ac521805700421c0433286f910fe22fa047c0ad002a015c0248d7d002e31b2046c0ad000e01e44a989ef002f1c0400b40758396098a023c343055d00fe15583bd008e0b4c3db831704ba00fc05b809301c500fe15583bd008e0b4c12e87b7062e023c01f4047877a023405180a501c600fe0c6818900e900a60568029032600fc0568015017e064c02b87010cca1be42cc826d0796290c367883b101a14842ef84ed01aa0c042358c10807f00340ad40298926278400a80ad0e020f2401f83f507d602aa00ccf250825005600a8057003203b41c083fd00ae16f400383c90b7603740518224803316f42c98703005e064c0a4866504da1be403685bf0752006410f87d3077a225a00ac029008e0054015804d800e190200ac02100520ff4381802f00ae0052023c02100521c0c0178057009a0ff400ac1b107ea1bec19e8057000e00cc0098015032e148c5f580471285013602680910042093c686802b1472318c4ab40918052186a026c149032500a60148057005e008413c83f5009900a6381802f00ae064c13685bd207e199437c85bf012200a406488cc80af06540b8818300ae05cc00386c70d2a3c0c015864082e7001c02b8a1b02e6015e0ca817100ae1b1c0c28187031f34341dc41878d8e015c0c28d0d078906160ca869d0cca18fc29d8057031e060c36386c50d5e1a541278005183e123c01786d110661fac3fc8185030e3d2c2cc839f1de90616368883104a6193c1e2861d1046) (ReplayFast.packedGroup 6 0x544f2804b91263434025832b0d6e0dac3dd8ced0f1e0f44422836902963c846fd84d705be075c312826501de044408b8cd280930acc00a806b106620c441e8dc90f4a1eec0388a35122e2bd419586bd02963c8466e8ced17ee37ec0f082670cb60122038c7eb004e003401482ab0a121ccc56d8a2b07be0e14669406d80363eba035ce1f2169014645e8021049e09cc028818f00d50146035805900a222f4010824f015a09cc0368021049e09cc70f88330f3a01c465e8d8b148228ac51a84f1059e2a5401440718042093c686895680db3434524405180363d9400d870b078201ac13980ad00b20f5c3708443000a00a412780510d6201b44c08d2b12e901b600d870b07821b84002824f07ae01ac1398cbd1a1a28d2028c99315ea014456d406b873209cc320839904e601641e08a171c6220cc41d87eb101a01ac03c8a011f3207ec723406b80360f043848bc1005209cc1eb8a010e66282a02ac0630f6d00ee1558825075a10f417f806c8067006c391402d80c609da014c01b007600b40448105005216541de8c1e805b01f4589801b00760204159807d1fe62c34019810500d601c403e8a71147e0f4467d8af9005a099c02a832b07a233ec61a836919da1e3c422812d040e135c08e408180fa04140358071010229c44918a3f07a200b4589826702b22112040c08100fa04140358071004e1b8c01d83c901ca2842040c9db00fb006c0388105007601cc39185ae80e336dc03885ae80ef084c67d4071800e01c470380ab007501c601d83c90b7609c458a4033800e00ca035c8bd007700ec082406788a2016201dc06b00ce00ec6be8ae90c9e2ab2035c9890c9e25c2033c00701fe284201dc567007501562b18ae8809303bc085403b80aa001c01d89ed12c229bc53a8d7d18da012453886511352158c535806700aa013c1898a830111012602a8a730c96296201dc007007601e44c38b110092015400f8066807700ec08240698ac6239a01dc05500d201ac033804f00e201dc03e803b129501f6369883d0f7635f4708821301f101de1598651017203e2038c055009e022403386d31062372403889890ca2252c2b183131fa62612038c6d3107a1eec41d880d040a38441e583131f82158c122406b80aa013c034808900d619244c580d3040a158c57d8bfc80d71b4c41d880d131208146be8ae90ac63402034c00700d228143248a1080d3001c4a8820500ce001c24980890e920f2c189803280cf0154020802b147d01565df8055020a00ac1488a3e80ab001c509802b142100ce059899c803f013c00f869d0ac61b4c4188dc9106a0cf4003805513c2359401980650776019a02ac021049e1b4c4188dc910661fe43ce8055028e14842d782170d22142c4cd405587760c4c15583ed07e60fc401a8d14803f001c00f83bb009e158c36988311b9220d419e803b00aa3594032806782721fec5e68a950c6212c455e406585c21b9456d4055803e0eec02785630da620f419e831305560f2c1f183190dfa032c03686550f5201543278b2314fe10244c9405594ca25f403e8ad280770eec044803306260aac1e587a90caa01b418c80cb0df900ce1108102803f006c027856300421b4c41d880d067a27840a386330a42007c3548505093a16ba00fc01b002600cc29286a3048201c415f855d00760e5c130805908fa007c1af8391020e13b404085e6809f001c00a8701009e124c1fa80d720461b1c093866b0042159c02a85630ba1015600d858d1f5228f2027c0410056009c00a8a2b00aa08ea020c35d005600841278041000e34344f74041808200541ae8027009e01562b1856711cd013e0108041000e004c057824f06ba00ac01387010cca0a3445f8059044e3d44686828f12a6267c500809707250106020835d0056008412780071a1a2872021c007143901061ae80270c5e1adc1e880410d9e1ea44228fa1106220f426b81d70f4a1eec20282df01de197c3d88803022a048403483648083010439b8f208083001c1e8835d00561adc3d488451f42197432d81d701de00841278d0d1402227c08d402d87a20d9c3908e948037006c0b6802d0082006c06e86d50dbe1a12016c01b051e0a5c021802d16f9010e0ba801a805b006c0bc801b00860324141829700b201940cc805500821b6c36e86d517462d845d08b9b016a00045ba82df00ce078426b804f021a08bc077802d022604643a68f0c80cb222400d404380360a3c14182970db61b740bc81cd01ba1b7416a805500862d3202ac0dd171d010e02080dd00860b7c7cd8b8c80871d6410a877e808301040be801a8083010400d86ab00b219dc5cf8043173a02f46e08b9b0a9a05e45d083bf0bba2dd2021cb9f00b2006c355806b0ad205b429c8b610086120c5cd404380361b6c36e86d50d560154230842502ea0a3c1418179016a2df40008b75009608bc086808c808319dc00d86db0daa01045ce8fe302f21812020c059173e1aac24180d48037006c59d801b00821aac0218b3f00b2032459e8483168617b42b48551166619dc5a384d501ba2ce416f853902f605dc59a81671661006e00d804380821aac021854d0bda15a2021c04101ba1b5406c86848037016402085990d56006c24484850b062ebc2f68c93077d006e02c86ab08b6010406e80fb17222e9400d85ed0cee2ddc2b48bad0a72))) (q (q (ReplayFast.packedGroup 6 0x82009c50b0a8a388c06f8dba800b00142b380070026093c00c802b0da620cc12f87cf003e04a403d401980320016002851a80330ef40a285630ace01cc04e801900e61b4c014833d0ca23b6432781391381006619e856300310016003800504be1b4c41987eb0f3a19443278255129100161de8071007200142c78075005100e601c83bd012d00e62928015003a0ef4039865113c21b4c41d883d101a1eec03a8029032204ec2c38047007205041788a8f03f600f44d589af1f8202ba03ac073067a1b4c29280151db2411c4424071800e01d4038802880eb0ef40c8858f047e01d2038c3bd0a4a005476c808d00e62214369833d208d01b650e807907a2329202bc017007a0cf469d8279004100f600b8057007901461528ab2807b014410e8563001e1b4c41987eb007a00a402c8e5700d901462b1821b002a086400e805080db087402b81fb04361b4c41e87bb14ee0e84203405783f608742b1821b00ae1b4c41e87bb107620341ae80150bce2ff4264806d011224f453f840d080e03cc038408983f61b4c41d880d17fa166449780290b1e4182038c2dd03c602a2036c1fb17fa16645f886d310661fac0148e5700b1015e636800f17fa1b4c41d880d0bce20f43dd835d002a101c20682dd03c6015c48f8efd021d015e369883d0f76101c1e5883b101a24bc2978028805f01c40178057117a29f2017c02f00ae29f41db80890ac6165c03640898aca00be3bf8799000e286c582805714fa2efc523832b00e20c5401482ab005e2cac35d8b21004a1954321848f1f2a181c14440258a161914373884903021fe401280b680e300bc05f4057816a1dfc02b809f00e21644579405780ae03943cc82ab132200bc06a802908022cac59081e904b610ec0d18a47030241ba038c799005e2cac05e82ab00ae264406a802915b202e43da88491a1e0e140488327148d015e0178b2b00ae02340654057877a00bc06a802916562c141c586bb00ae1bac42787bb080e10140fd80ef0112035a02bc02f01a62caa017c88b005e015c56c856311ce1e0202bc88b00ae02cc4c840578e02015c5798169005e2c8456c8007143629f40cc820502621dfc44580710b32029c11a85c30776165c03e402f805e1dfc0ad888a817f035453e83b7017e1dfc4458709063a0aac06140d59656037420080bf1642096c06a83cb07a2291c19e80071436038c072877e81c702fc4c880e306c2278a06ac0bf0802096c59084070f6a1ecc3b4879d0fd6372474b8b05000e02fc200825b1322286c56c877f0ac6039457981a90a5502fe3bf80d5017e29f41e480a50e022cac01980ca81ab03545958701014a0f243bf40d581ba2c1405f8a7d000e286c59080d301aa3a5c2d08a47109234843ce81fb1c1604a485840bf8b1e02fa072c99102622bcc0728567164103964c8813115e604bc159820501ca1e843ce876d101a1ed4203840d05ba039c0148e390c31039e49a86190bc2179c02c85990b46167c27884f5034903964c8813115e604a449d80e510ae222c0af89271d3a0aac6ff838281cb26440988af31116158c0af815b160a093c59589cb06a1038e14d82bb198903762c5809f0efd032e06e80d3164224ec065877f1116034619e80c91f72018c01481810f6e034471540dd948e158c579853901a62c840cc80cb1c2a3484424884b03f61e743fc87a7000e286c35e8e0b181204a470b80d9a16200a206acb2101a62c1474b884f0f762fb450d8407040e07ec1de80d50052035e582850b16423a5c42487f90b423ab46dd818101ae165470740d796422c1474b884d101a21243f585a10dc62bcc3f687ef0266149c08485de81ab034c58280d507e62c8474b884f0f761b8c0c88a8f038204a43f640d5867a14bc30789470051034e3bf80bd111503463da87b30ff237242b840cb8bb616642d081e917e22c12064c1910b1e0aac006904f063603441f040bf878601b205ec3cb07a20c4c52340b987761e743258b2717d210441278cc315e502d60038a1a816700fc3c140af81fa29b200dc01b049502ae00d885e814b006c856409f8036310204bc01b1f69023600d8ff28113006c7c1408180363ea203fc01b0cf901f600d86e080a32a8c1f540178036005c024404b803600ac391807280930144024804b00fa158c536407d80a2012c51086b700b201f453b86d110621e7c0208049028a01fc04e802880ff166c2858e2314f101f6028804b0092288400d8c250081012e025805100921c0403f804e80e31994300404b80e2051c03e800700920204044806b106220f46e487a5009502261e8807919f6158c5074081803601f40288ff3008101f61dc807180a20124038804106b6006c1dd80411492371c4188dc900fa09d4520407180360144024856300d620c46e48071149228e403e8723148101f60138e970dea257a038c0490ac6198c0288007004e01f436788311b9200340148081143a01c450740819a1a206438e407d809201440138eeb000e0f2c1e88f93143a1a9c1a183451126039c46440718b563852024c05100b2001c024804118ad012600a804918da27bc03588311b9220cc0388c108093066400a8049113e27a450e83d11b86402442287a9106220f42cc81d709ae37243dd8f2101de0b7c0ab84ab0b3a283c5f8802880930054024806b106220f46e487a50772) (ReplayFast.packedGroup 6 0xd1c11b868f0d220ca4345801f00262c742b1800915fd007e00c800513be002469d89d880271b4c419879d046e20f43dd883b101a1da400780130082002c002801f14f2158c00480ae803f38446a282051c360af418285e7099239147c2401d800a0064026401b8f3a1da400980050032003c003834b12a627bc4cf82e701ea04d4662401980360eec00580171fde0cf4007802104ba095c009809f0102007c04380188037004c005800f002e16442c6801e8033003c00280130016005c369883b101a01640038707003e103c6b28599197e17844ba820514b900562b3800a801f003c00a8493002d003e00a800b002e1b4c00983bd067a00741388019001e14142888023005200140298cb9028d003e00a8013003a0064014800b002e09c41de86d3107620342ca800f0d92305c00d86150ac2145c0a685370a42051c02d8c97125d003e00a8013003a0064014801704e21b4c41d880d00b2001401180530a42051c65f800e80473cd400540198016005c19e83bd0026144c01c852f1c9606442d9818b018a08e41f888af08f2011c09f90730365005600580170b2a00542898019067a0ccc60b8125013e278200cc00b1552278200ac0290016016400289e10ac62aa4563800f0c962c0c04d808d1ac9003e3698059000a003c55d400d832200a2005c02d0032002c01e8568801700c400c8027005a0164006824f004604a40158f310da600ac00a800504e20cf485880291aca002c563400d804604a436988330fd61e7441d802b001a005400283470d220ca429383bf089a2b6c48187ef04e22aec005805701b100b600c80330055009e00c802d006e093c0138be9005500de013802b0792003400a80051a1a01ac45c88330f3a0d1c0648329007500660168037006200ac0028043008a0124439896504260062024cd7d00190116020800d000a24aa021c00d002a001434c40378062001c00280930c9a0032018c02b002a001457a8917009200b4534803100331ac401582b30f5221147d0871d09ae075c00c403187960c4c6a0402d80560f0418a856900ae391a015c61b005602340118017005604a400a8037006222f40164037800a2792018c6d3107a1eec29083bd067a2a3c8238028805b0014608402b8046001400681311831008e61a800d800a01340028007001a27bc009cbbf002d00361598007000a100450080590da620cc3f5800d000e00142618013004634fc2b28a0e8047001400389ef1c3e20f43dd883b101a254c44f86b100f20b9c01b808306de3e7c64f83d30215004e00a80050085003604688bd000e005400280431c3e20c46e480131432001400389ef11460034138802900da27a2009c007000a1902007c8311b9220cc3fc80130b5636ec3188994801720d41e480050b3a04e43fd8ed30016158c55d84911605002e57884911561002636988310f3e20e4403835d08da388c315862d0a920ba41348757038500163278009000a003c01683bb004600ac2b186490822002c5328a5714c201dc52d4023801200142b1802d001e023405d807314b602bc5328a5f067a257c011865714b6230c014809b00bd00b600480ad0059003e0048401001e00b60028aa9009d003e0078009000a0eec2088009000a158c5608ad300e60cf435a86cf10661fe441e802d0052008c4be840905560192016c00501e21b92011c513024900660778018801f002400283bb0822003c00485630046002400284010ac6009c0168e1f1076203441987f90796425c0c08649157a2b3c75285a10052386c7258978805b001437180230796425c3a580448047192455e8cfb159d003e2008009000a158c0458313079621143d486550c2e3144007802919463a7a007c33d20ea00e40438dff00410026002804b000e008c00780090c9200c4327802d156500c600a80b08047002400a864f0062008c5044031801219240078023140a00b6383800507760cf418983cb07e60fc43d488e5011d008e3698833049e00b2007c6d31066192400587eb0f3a0054002800f0c9e00c453289eb14b6298412a802312b500c6004824f0da620cc007864f002a19243f5879d000a01444898a0915c609541a3897d0d16018c18980310f6d01460058009001e01443588009049e1b4c419800f0c9e1924002883d0f7620ec40687eb0f3a019c12a8347112a25e44348973065e0cb422a844b062600dc1e589770e3a1ea4203808505be07fc0a74067867a01e450289bb129d0146127800507921b4c327864905660cf40288079140a411c08040518da620cc016c0671129003e0058009049e19240028c6d001e193c36988330f3a20f400a88f113f22adc559834706520c4c15583cb0812328c4b780c90051002600280211e62002401480510c9e00b2028c08d004100260028021079202ac038800f00b2163c22d8f3106320e5c13782d5059a028c03a864900fe15a46d38099001213c4028407580e2001402c844f0c922fa45594071800a116c01083c90156029402c84510da620cc3f58c690b1e0d7418c83971b1a19d403f85691b56369c0b1805709960b7c0798d17023e3532016c649000a00841e486d3002a0cf40168d6515c616747698ab2800b002c0024039867a027454380db027e0534364855280330b7c085401390621e7c6e488330ff226542d5801305d638ba002c019000a)) (q (ReplayFast.packedGroup 4 0x3844734007800e00441e58005005e00841dd80010b7618243278013001e002400d80190d72008c0648029012a167419480d10075008e0098023055a002a018c3450541004618c80310776410c04682c1082202ac008802f08b600ac37e82d1059a1f4c44480a1006a0cdc19e834500ba0ffc5fa828d02b604ac0bf80cd11d500d61d986471992326a018c31900561202008c319006207ac0178011045603dc3db800480230eec821802f006e0fdc17f82f707e201bc2058011037e06ec0d6823f00020a7401a849b003d00de1dd9043006207ac0178219042200dc21e8055000900de1e4904307ee2aa40c1892080631c1c2fc8080805f0c5400083c1207a0c7438489cd094a0c840f5802f0d0a091c00f402f80620e7438489cd07820c8445e802f00fa3c2c06085970c2615a2018c70907820c8445e89cd207a0f1c62e82c106ed00be05d83c1073a00ac060402d8c9e0022015c02b05560052015c6490001005600a80278c9e0006000802e8047000406740218002116200fc0010f590076000877e8037000455a40198002281a00bc001157d00560008ae080270004531400f80022b42005c00112f500260008ae4800b222c000c00f0042005400b824f051a09e402c80050032003c60c86d3106620f43dd801b00021e74002800b003a) (ReplayFast.packedGroup 3 0x3a000400f800700060eec1558005018e0182002c9b50cce3be4123831f0f6e0aac412834507760ec42f180c70142309c00488da800700043248003007e0052001c0330002007c001800d077a002a001c3bd00060014005c2ab000e0ec2001c18100160004013800f003e167400385e3136a0c4c010848f0caa000c3fe8572801700b40004009894600a2003c005000e0044034800700220f2c017801920ea0cf42b180010c9e004c0078009002e16841a880d1001500660158007002200bc7b083bb06322fa412e90430dfa00042b180310192193c00b849b0052003c00486550049001e0088007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28748 : (runProg 6 (evenMask 217) (s28748,get4 s28748 0) p28748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h93 h102 h108 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3753,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z772,(R (R Z5367 u102 102) u114 114),Z772,Z772⟩,⟨Z1606,Z6771,Z1606,Z1606⟩,(R u108 Z2499 108)⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4209 u102 102),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5649,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1817 u115 115),Z6894,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u120 (R u116 Z2923 116) 120)⟩,⟨⟨(R u71 Z367 71),(R (R Z4531 u102 102) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,Z5798,Z1182,Z1182⟩,⟨(R u120 Z2076 120),Z7185,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z599,(R Z5015 u114 114),Z599,Z599⟩,⟨Z1388,Z6374,Z1388,Z1388⟩,⟨(R Z2342 u125 125),Z7613,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z800,(R Z5437 u114 114),Z800,Z800⟩,⟨Z1657,(R Z6808 u28 28),Z1657,Z1657⟩,(R (R Z2584 u52 52) u58 58)⟩,⟨⟨Z285,(R Z4291 u114 114),Z285,Z285⟩,⟨(R Z1049 u29 29),(R Z5692 u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1911,Z6964,Z1911,Z1911⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z427 65),Z4594,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),(R (R Z5841 u114 114) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),Z7262,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3339⟩,⟨⟨Z663,(R Z5206 u124 124),Z663,Z663⟩,⟨(R u93 Z1476 93),(R Z6558 u28 28),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2407,(R Z7736 u28 28),Z2407,Z2407⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z5488 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z6839 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z317 7),(R Z4423 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R Z5724 u102 102),Z1103,Z1103⟩,⟨(R u54 Z1943 54),Z7028,(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z477 76),(R (R Z4702 u115 115) u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),Z6006,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z7416,Z2207,Z2207⟩,Z3385⟩,⟨⟨Z695,(R Z5259 u102 102),Z695,Z695⟩,⟨(R u126 Z1541 126),Z6714,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2438,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,(R Z5604 u102 102),Z907,Z907⟩,⟨(R (R Z1762 u100 100) u114 114),Z6863,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R Z2849 u56 56)⟩,⟨⟨(R u7 Z335 7),(R (R Z4492 u100 100) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R (R Z5748 u102 102) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z7121,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u76 Z526 76),Z4983,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1358,(R Z6194 u28 28),Z1358,Z1358⟩,⟨(R u108 Z2269 108),Z7541,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3445⟩,⟨⟨(R u7 Z723 7),(R Z5299 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1581 93),Z6740,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z779 u12 12),(R Z5372 u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6780,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4218,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5656 u100 100) u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1831,Z6900,Z1831,Z1831⟩,(R u57 Z2940 57)⟩,⟨⟨Z386,(R Z4539 u102 102),Z386,Z386⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5810 u115 115),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2089 57),Z7193,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u93 Z628 93),(R Z5030 u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1392,Z6430,Z1392,Z1392⟩,⟨(R Z2347 u125 125),(R Z7645 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z804,(R Z5457 u102 102),Z804,Z804⟩,⟨(R u1 Z1666 1),Z6813,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2632⟩,⟨⟨(R Z295 u102 102),(R Z4322 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1056,(R (R Z5697 u100 100) u114 114),Z1056,Z1056⟩,⟨(R Z1921 u102 102),(R Z6982 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z440,(R Z4650 u114 114),Z440,Z440⟩,⟨Z1235,(R Z5859 u114 114),Z1235,Z1235⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7275,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3353⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5239,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u93 Z1487 93),Z6610,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2412,(R Z7745 u28 28),Z2412,Z2412⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R Z5498 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1715,(R Z6843 u28 28),Z1715,Z1715⟩,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨(R u71 Z321 71),Z4442,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R Z5731 u102 102),Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z7048,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z482 76),(R Z4926 u102 102),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6030,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),Z7436,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3412⟩,⟨⟨Z702,(R (R Z5263 u102 102) u115 115),Z702,Z702⟩,⟨(R u126 Z1546 126),Z6719,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2443,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4077 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R Z5611 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1768,Z6871,Z1768,Z1768⟩,(R u120 Z2855 120)⟩,⟨⟨(R u7 Z339 7),(R Z4509 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R Z5762 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z7132 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4992 u100 100),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R Z1364 u28 28),Z6222,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),(R Z7578 u28 28),(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,Z3452⟩,⟨⟨(R u71 Z736 71),(R Z5321 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,Z6747,Z1585,Z1585⟩,(R u108 Z2481 108),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z785 76),(R Z5391 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1637,Z6784,Z1637,Z1637⟩,(R u57 Z2524 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4232 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z5662 u100 100) u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1879,Z6910,Z1879,Z1879⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z395 1),(R Z4551 u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5821 u124 124),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2112 121),(R Z7217 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3319⟩,⟨⟨(R u93 Z635 93),(R (R Z5045 u114 114) u124 124),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u76 Z1423 76),Z6502,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2386 126),(R Z7692 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R (R Z5462 u102 102) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),Z6822,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u54 Z2722 54)⟩,⟨⟨(R u7 Z304 7),Z4334,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,(R (R Z5711 u102 102) u114 114),Z1072,Z1072⟩,⟨(R u54 Z1927 54),(R Z6993 u28 28),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u57 Z3019 57)⟩,⟨⟨Z459,(R Z4679 u114 114),Z459,Z459⟩,⟨(R u57 Z1250 57),Z5958,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2173 108),(R Z7355 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3372⟩,⟨⟨Z682,(R (R Z5247 u100 100) u102 102),Z682,Z682⟩,⟨(R (R u93 Z1497 93) u125 125),Z6642,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2427,(R Z7753 u28 28),Z2427,Z2427⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3899,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z873,(R (R Z5592 u100 100) u114 114),Z873,Z873⟩,⟨Z1726,Z6849,Z1726,Z1726⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u71 Z326 71),Z4466,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1126 u118 118),(R (R Z5736 u102 102) u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1993 7),Z7088,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z493,Z4944,Z493,Z493⟩,⟨Z1331,Z6110,Z1331,Z1331⟩,⟨(R u108 Z2222 108),(R Z7448 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3422⟩,⟨⟨(R u7 Z707 7),Z5269,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1560,Z6724,Z1560,Z1560⟩,Z2449,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4086,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),(R Z5626 u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1782,Z6886,Z1782,Z1782⟩,Z2866⟩,⟨⟨(R u7 Z343 7),(R Z4516 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R Z5775 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,Z7147,Z2041,Z2041⟩,Z3254⟩,⟨⟨(R u76 Z584 76),(R Z5004 u102 102),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1372,Z6294,Z1372,Z1372⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7591 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3465⟩,⟨⟨(R u71 Z745 71),(R (R Z5352 u100 100) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1590 93),Z6753,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u108 Z2487 108),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z795 76),(R Z5404 u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1653,Z6788,Z1653,Z1653⟩,(R (R Z2556 u114 114) u115 115)⟩,⟨⟨Z268,(R Z4271 u102 102),Z268,Z268⟩,⟨(R u84 Z1017 84),(R (R Z5674 u100 100) u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1895,(R Z6949 u28 28),Z1895,Z1895⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z418 65),(R Z4566 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5827 u114 114),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2121 121),(R Z7250 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3326⟩,⟨⟨Z652,(R Z5197 u102 102),Z652,Z652⟩,⟨(R u84 Z1431 84),Z6530,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,Z7709,Z2401,Z2401⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z827 1),(R Z5475 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),Z6831,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2757⟩,⟨⟨(R u7 Z312 7),(R Z4348 u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,(R Z5718 u102 102),Z1088,Z1088⟩,⟨(R u54 Z1934 54),Z7002,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z464 u12 12),(R (R Z4687 u114 114) u124 124),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1270 121),Z5986,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z7404,Z2189,Z2189⟩,Z3378⟩,⟨⟨Z687,(R (R Z5253 u100 100) u115 115),Z687,Z687⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6670,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2431,Z7802,Z2431,Z2431⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3931 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z892 84),(R Z5600 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1735,Z6857,Z1735,Z1735⟩,Z2838⟩,⟨⟨(R u71 Z331 71),(R Z4478 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5741 u102 102) u114 114) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z7100,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z515 u12 12),(R Z4979 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1339,Z6142,Z1339,Z1339⟩,⟨Z2232,Z7463,Z2232,Z2232⟩,Z3428⟩,⟨⟨(R u7 Z716 7),(R Z5279 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1577 u29 29),Z6734,(R Z1577 u29 29),(R Z1577 u29 29)⟩,Z2453,Z3668⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4118,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5638 u114 114) u115 115),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1813 u100 100),Z6890,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u120 (R u116 Z2911 116) 120)⟩,⟨⟨(R u71 Z363 71),(R Z4525 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5790 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u56 56),Z7164,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5008 u102 102),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1378,Z6338,Z1378,Z1378⟩,⟨Z2330,Z7602,Z2330,Z2330⟩,Z3472⟩,⟨⟨(R u71 Z751 71),(R Z5363 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1595 93),Z6759,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u108 Z2493 108),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z773,(R (R Z5368 u102 102) u115 115),Z773,Z773⟩,⟨Z1614,Z6772,Z1614,Z1614⟩,Z2500⟩,⟨⟨Z194,(R Z4211 u102 102),Z194,Z194⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5653 u100 100) u102 102),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1819,Z6895,Z1819,Z1819⟩,(R u120 Z2924 120)⟩,⟨⟨(R u71 Z368 71),(R (R Z4532 u102 102) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1184,(R Z5803 u114 114),Z1184,Z1184⟩,⟨(R (R Z2078 u100 100) u102 102),Z7189,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u126 Z3293 126)⟩,⟨⟨(R Z620 u29 29),Z5017,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1389,Z6406,Z1389,Z1389⟩,⟨(R Z2344 u125 125),Z7615,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z801 76),(R (R Z5448 u100 100) u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1658,Z6810,Z1658,Z1658⟩,Z2625⟩,⟨⟨Z287,(R Z4292 u114 114),Z287,Z287⟩,⟨(R u93 Z1051 93),(R (R (R Z5693 u100 100) u114 114) u115 115),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1914,Z6965,Z1914,Z1914⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z430 65),(R Z4625 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5842 u114 114),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2131,Z7265,Z2131,Z2131⟩,Z3341⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5211 u102 102),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1481 93),(R Z6566 u28 28),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2408,(R Z7741 u28 28),Z2408,Z2408⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R (R Z5494 u114 114) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R Z6840 u28 28),Z1706,Z1706⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z318 71),(R Z4425 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R (R Z5726 u102 102) u114 114),Z1105,Z1105⟩,⟨Z1977,Z7030,Z1977,Z1977⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z478 76),Z4717,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6010,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2208,Z7418,Z2208,Z2208⟩,Z3386⟩,⟨⟨Z699,(R Z5260 u102 102),Z699,Z699⟩,⟨(R u126 Z1542 126),Z6715,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2439,Z3642⟩⟩,⟨⟨⟨Z88,Z4059,Z88,Z88⟩,⟨(R Z915 u114 114),(R (R Z5606 u102 102) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z6864,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,(R Z2850 u56 56)⟩,⟨⟨(R u7 Z336 7),(R (R Z4494 u100 100) u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R Z5749 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z7123,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3211⟩,⟨⟨(R u76 Z529 76),Z4984,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1361,Z6202,Z1361,Z1361⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7547,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3446⟩,⟨⟨(R u7 Z725 7),(R (R Z5301 u114 114) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1582 93),Z6741,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2478 u46 46) u64 64),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3760,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z780 u12 12),(R Z5376 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6781,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u57 Z2515 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4229 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1010 84),(R (R (R Z5657 u100 100) u102 102) u114 114),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6902,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u57 Z2941 57)⟩,⟨⟨Z387,(R Z4540 u102 102),Z387,Z387⟩,⟨(R Z1206 u56 56),Z5813,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2095 57),Z7194,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3306 126)⟩,⟨⟨Z629,Z5032,Z629,Z629⟩,⟨Z1393,Z6438,Z1393,Z1393⟩,⟨(R u126 Z2377 126),Z7668,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3839,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z808,(R (R Z5458 u102 102) u114 114),Z808,Z808⟩,⟨(R u1 Z1672 1),Z6815,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2634 u52 52)⟩,⟨⟨(R Z296 u102 102),(R Z4325 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1058 93),(R Z5704 u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1922 u102 102),Z6984,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z446,(R Z4654 u115 115),Z446,Z446⟩,⟨(R u57 Z1239 57),(R (R Z5862 u114 114) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7300,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3355⟩,⟨⟨Z679,Z5240,Z679,Z679⟩,⟨(R u93 Z1490 93),Z6618,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2413,(R Z7747 u28 28),Z2413,Z2413⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z5502 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1720,(R Z6845 u28 28),Z1720,Z1720⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨(R u71 Z322 71),(R Z4447 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1116,(R (R Z5732 u102 102) u114 114),Z1116,Z1116⟩,⟨(R u7 Z1987 7),Z7061,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3069 u115 115) u124 124)⟩,⟨⟨Z483,Z4929,Z483,Z483⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6038,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2217 108),Z7437,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3413⟩,⟨⟨Z703,(R Z5264 u102 102),Z703,Z703⟩,⟨Z1553,(R Z6721 u28 28),Z1553,Z1553⟩,Z2444,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4078 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z5617,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1770,Z6882,Z1770,Z1770⟩,(R u120 Z2859 120)⟩,⟨⟨(R u7 Z340 7),(R Z4510 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z5764,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z7138,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z4996 u100 100) u114 114),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1365 u28 28),Z6230,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R Z7588 u28 28),Z2295,Z2295⟩,Z3454⟩,⟨⟨(R u71 Z739 71),(R Z5341 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1586,Z6749,Z1586,Z1586⟩,Z2482,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z788,(R Z5395 u124 124),Z788,Z788⟩,⟨Z1639,Z6785,Z1639,Z1639⟩,(R u57 Z2525 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4246 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5666 u100 100) u114 114),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1883,Z6925,Z1883,Z1883⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u1 Z396 1),(R Z4552 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1217 120),(R (R Z5823 u114 114) u115 115),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2115 121),Z7220,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321⟩,⟨⟨(R u93 Z641 93),(R Z5046 u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1425 84),Z6510,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2390 126),(R Z7694 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z821 1),(R Z5463 u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1692 65),Z6824,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u54 Z2725 54)⟩,⟨⟨(R u7 Z305 7),Z4338,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R Z5713 u102 102),Z1076,Z1076⟩,⟨Z1928,(R Z6994 u28 28),Z1928,Z1928⟩,(R u57 Z3020 57)⟩,⟨⟨Z460,(R Z4680 u114 114),Z460,Z460⟩,⟨(R u57 Z1251 57),Z5962,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2175 108),Z7378,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3373⟩,⟨⟨Z683,(R Z5248 u100 100),Z683,Z683⟩,⟨(R (R u93 Z1498 93) u125 125),Z6650,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2428,(R Z7754 u28 28),Z2428,Z2428⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3915,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R Z5597 u100 100),Z882,Z882⟩,⟨Z1729,Z6851,Z1729,Z1729⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u71 Z327 71),(R (R Z4470 u100 100) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u118 118),(R Z5737 u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1995 7),Z7090,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z509,(R Z4946 u114 114),Z509,Z509⟩,⟨Z1336,Z6126,Z1336,Z1336⟩,⟨(R u108 Z2223 108),(R Z7450 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3424⟩,⟨⟨(R u7 Z710 7),(R Z5271 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1562,Z6726,Z1562,Z1562⟩,Z2450,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4097 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z969 u115 115),Z5628,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1787,Z6887,Z1787,Z1787⟩,(R Z2877 u115 115)⟩,⟨⟨(R u7 Z344 7),(R Z4519 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R (R Z5777 u114 114) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2045,Z7149,Z2045,Z2045⟩,Z3255⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5005 u102 102),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1374,Z6306,Z1374,Z1374⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7592 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3469⟩,⟨⟨(R u71 Z746 71),(R Z5353 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1591 93),(R Z6754 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2488,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z796 76),(R (R Z5406 u114 114) u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1654,Z6790,Z1654,Z1654⟩,(R u54 Z2566 54)⟩,⟨⟨Z269,Z4279,Z269,Z269⟩,⟨Z1023,(R Z5679 u100 100),Z1023,Z1023⟩,⟨Z1897,Z6954,Z1897,Z1897⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z421 65),(R Z4567 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,Z5834,Z1222,Z1222⟩,⟨(R u121 Z2123 121),(R Z7252 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3327⟩,⟨⟨Z653,Z5199,Z653,Z653⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6538 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2402,Z7713,Z2402,Z2402⟩,Z3563⟩⟩,⟨⟨⟨Z35,Z3863,Z35,Z35⟩,⟨(R u65 Z840 65),(R Z5476 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6832,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2758⟩,⟨⟨(R u7 Z314 7),(R Z4350 u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u54 Z1089 54),(R (R Z5719 u102 102) u114 114),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u54 Z1936 54),Z7004,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u76 Z467 76),(R (R Z4688 u114 114) u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1271 121),(R Z5990 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,Z7406,Z2200,Z2200⟩,Z3380⟩,⟨⟨Z689,(R Z5254 u100 100),Z689,Z689⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6678,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2433,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3935,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),(R Z5601 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z6858,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,Z2842⟩,⟨⟨(R u71 Z332 71),(R Z4482 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R (R Z5742 u102 102) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z7102,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z518 u12 12),(R Z4980 u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1340,Z6166,Z1340,Z1340⟩,⟨Z2233,Z7465,Z2233,Z2233⟩,Z3430⟩,⟨⟨(R u7 Z719 7),(R Z5286 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1578,Z6735,Z1578,Z1578⟩,Z2454,Z3670⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4191,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1001 84),(R Z5639 u114 114),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z6891 u28 28),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R u120 Z2914 120)⟩,⟨⟨(R u71 Z364 71),(R Z4527 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5792,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2054 u56 56),Z7166,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z5010 u102 102) u124 124),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1379,Z6346,Z1379,Z1379⟩,⟨Z2332,Z7605,Z2332,Z2332⟩,Z3475⟩,⟨⟨Z758,(R Z5364 u102 102),Z758,Z758⟩,⟨Z1597,Z6761,Z1597,Z1597⟩,Z2495,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z774,(R Z5369 u102 102),Z774,Z774⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6774,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2504⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4212 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5654 u100 100) u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1822,Z6896,Z1822,Z1822⟩,(R u120 (R Z2928 u118 118) 120)⟩,⟨⟨(R u71 Z369 71),(R (R Z4535 u102 102) u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1196,(R (R Z5805 u114 114) u124 124),Z1196,Z1196⟩,⟨Z2083,Z7191,Z2083,Z2083⟩,(R u126 Z3294 126)⟩,⟨⟨Z621,Z5021,Z621,Z621⟩,⟨Z1390,(R Z6410 u28 28),Z1390,Z1390⟩,⟨(R Z2345 u125 125),Z7636,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z802 76),(R Z5454 u102 102),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1659,Z6811,Z1659,Z1659⟩,Z2626⟩,⟨⟨Z290,(R Z4306 u124 124),Z290,Z290⟩,⟨Z1053,(R (R Z5694 u100 100) u114 114),Z1053,Z1053⟩,⟨(R Z1919 u102 102),Z6966,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z431 65),(R Z4627 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2136,Z7267,Z2136,Z2136⟩,Z3351⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5216 u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u93 Z1484 93),Z6602,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2409,(R Z7742 u28 28),Z2409,Z2409⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z5495 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R Z6841 u28 28),Z1712,Z1712⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z319 71),(R Z4426 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,(R Z5728 u102 102),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z7045,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u76 Z479 76),Z4719,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6018,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2210 u44 44),Z7427,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3388⟩,⟨⟨Z700,(R Z5261 u102 102),Z700,Z700⟩,⟨(R u126 Z1544 126),Z6716,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2440,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4062,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,(R Z5607 u102 102),Z932,Z932⟩,⟨Z1765,Z6866,Z1765,Z1765⟩,(R u120 Z2853 120)⟩,⟨⟨(R u7 Z337 7),(R Z4498 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R (R Z5752 u102 102) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z7129 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3231⟩,⟨⟨Z545,(R Z4985 u114 114),Z545,Z545⟩,⟨(R Z1362 u28 28),Z6206,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7549,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3449⟩,⟨⟨Z728,(R Z5302 u114 114),Z728,Z728⟩,⟨(R u93 Z1583 93),Z6743,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2479 u44 44) u64 64),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z782,(R Z5380 u124 124),Z782,Z782⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6782,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z2518 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4230 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5659 u100 100) u102 102),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6907 u28 28),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4546 u102 102) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5817 u114 114),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2097 57),Z7195,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3317⟩,⟨⟨(R u93 Z631 93),(R Z5036 u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1421,Z6446,Z1421,Z1421⟩,⟨(R u126 Z2380 126),(R Z7689 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R (R Z5459 u102 102) u115 115),Z811,Z811⟩,⟨(R u1 Z1675 1),Z6817,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z2637 u52 52)⟩,⟨⟨(R Z297 u102 102),(R Z4327 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1064 93),(R Z5709 u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1923,Z6985,Z1923,Z1923⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z450,(R Z4666 u124 124),Z450,Z450⟩,⟨(R u57 Z1244 57),(R (R Z5868 u115 115) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7322 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3357⟩,⟨⟨Z680,(R Z5241 u114 114),Z680,Z680⟩,⟨(R (R u93 Z1495 93) u125 125),Z6626,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2423,(R Z7749 u28 28),Z2423,Z2423⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,(R Z5508 u124 124),Z859,Z859⟩,⟨Z1723,(R Z6847 u28 28),Z1723,Z1723⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R u71 Z324 71),(R Z4450 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1124 u118 118),(R (R Z5733 u102 102) u115 115),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1990 7),Z7075,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z484,(R Z4931 u114 114),Z484,Z484⟩,⟨Z1322,(R Z6062 u28 28),Z1322,Z1322⟩,⟨(R u108 Z2220 108),(R Z7445 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3415⟩,⟨⟨Z704,(R (R Z5266 u102 102) u124 124),Z704,Z704⟩,⟨Z1558,Z6722,Z1558,Z1558⟩,Z2446,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4079 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),(R Z5619 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1773,Z6884,Z1773,Z1773⟩,(R u120 Z2860 120)⟩,⟨⟨(R u7 Z341 7),(R Z4514 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R Z5766 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z7140,Z2030,Z2030⟩,Z3242⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5001 u100 100),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R Z1366 u28 28),Z6246,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2310,(R Z7589 u28 28),Z2310,Z2310⟩,Z3456⟩,⟨⟨(R u71 Z740 71),Z5344,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1588,Z6750,Z1588,Z1588⟩,(R u108 Z2485 108),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z790 76),(R Z5397 u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1640,Z6786,Z1640,Z1640⟩,(R u121 Z2550 121)⟩,⟨⟨Z247,Z4262,Z247,Z247⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5670 u100 100) u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1893,Z6938,Z1893,Z1893⟩,(R u121 Z2949 121)⟩,⟨⟨(R u1 Z398 1),Z4562,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),(R Z5824 u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2117 121),Z7241,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322⟩,⟨⟨(R u93 Z644 93),Z5053,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u76 Z1426 76),Z6514,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2393 126),Z7698,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R Z5467 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z6826,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2735⟩,⟨⟨(R u7 Z306 7),Z4342,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R (R Z5715 u102 102) u124 124),Z1077,Z1077⟩,⟨(R u54 Z1930 54),(R Z6995 u28 28),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z461 u12 12),(R (R Z4685 u114 114) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1265 121),Z5970,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2177 108),(R Z7401 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3375⟩,⟨⟨Z684,(R Z5251 u100 100),Z684,Z684⟩,⟨(R (R u93 Z1499 93) u125 125),Z6654,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2429,(R Z7760 u28 28),Z2429,Z2429⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3923,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z884,(R Z5598 u102 102),Z884,Z884⟩,⟨Z1732,Z6853,Z1732,Z1732⟩,Z2825⟩,⟨⟨(R u71 Z328 71),(R Z4474 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5738 u102 102) u114 114) u115 115),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1996 7),(R Z7097 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3200 126)⟩,⟨⟨Z512,(R Z4955 u102 102),Z512,Z512⟩,⟨Z1337,(R Z6130 u28 28),Z1337,Z1337⟩,⟨(R u108 Z2224 108),Z7454,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3425⟩,⟨⟨(R u7 Z713 7),(R Z5275 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1563,Z6731,Z1563,Z1563⟩,Z2451,Z3663⟩⟩,⟨⟨⟨Z141,(R Z4099 u114 114),Z141,Z141⟩,⟨(R u84 Z997 84),(R Z5630 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,Z6888,Z1788,Z1788⟩,(R u120 (R u116 Z2909 116) 120)⟩,⟨⟨(R u71 Z361 71),(R Z4521 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R Z5778 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,Z7153,Z2048,Z2048⟩,Z3256⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5006 u102 102) u114 114),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1375,(R Z6310 u28 28),Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7594 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3470⟩,⟨⟨(R u71 Z748 71),(R (R Z5357 u100 100) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1592 93),Z6756,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2489,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z797 76),(R Z5407 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1655,Z6801,Z1655,Z1655⟩,(R u54 Z2567 54)⟩,⟨⟨Z270,Z4283,Z270,Z270⟩,⟨(R Z1044 u29 29),(R (R Z5681 u100 100) u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1908,(R Z6961 u28 28),Z1908,Z1908⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z422 65),(R Z4570 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1223 120),(R (R Z5838 u114 114) u115 115),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2125 121),(R Z7254 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3333⟩,⟨⟨Z654,Z5200,Z654,Z654⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6542 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2404,Z7715,Z2404,Z2404⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),Z5480,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z6834,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2761⟩,⟨⟨(R u7 Z315 7),Z4366,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u54 Z1092 54),(R Z5721 u102 102),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1937,Z7017,Z1937,Z1937⟩,(R u57 Z3031 57)⟩,⟨⟨(R u76 Z469 76),(R Z4689 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5998,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2202,(R Z7413 u28 28),Z2202,Z2202⟩,Z3382⟩,⟨⟨Z692,(R (R Z5256 u100 100) u124 124),Z692,Z692⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6706,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2435,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3939,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),(R (R Z5602 u102 102) u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6860,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2843⟩,⟨⟨(R u71 Z333 71),(R Z4486 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5745 u102 102) u115 115) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z7106,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3206 126)⟩,⟨⟨Z519,Z4981,Z519,Z519⟩,⟨Z1341,Z6174,Z1341,Z1341⟩,⟨Z2234,Z7471,Z2234,Z2234⟩,Z3441⟩,⟨⟨(R u7 Z720 7),(R Z5292 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u29 29),Z6737,(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2463,Z3689⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4202,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5641 u114 114) u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6892,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,(R u120 (R u116 Z2921 116) 120)⟩,⟨⟨(R u71 Z365 71),(R (R Z4529 u102 102) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z5794 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u56 56),Z7173,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5011 u102 102),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1385,(R Z6362 u28 28),Z1385,Z1385⟩,⟨Z2334,Z7607,Z2334,Z2334⟩,Z3498⟩,⟨⟨Z762,(R Z5365 u102 102),Z762,Z762⟩,⟨Z1598,Z6764,Z1598,Z1598⟩,(R u108 Z2497 108),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z778,(R (R Z5371 u102 102) u124 124),Z778,Z778⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6776,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2507⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4214,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z5655 u100 100) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1825,Z6898,Z1825,Z1825⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z370 71),(R Z4537 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1203 u20 20),(R Z5806 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2086 57),(R Z7192 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R Z625 u29 29),Z5029,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1391,Z6418,Z1391,Z1391⟩,⟨(R Z2346 u125 125),(R Z7644 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z803 76),(R Z5456 u102 102),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1663 1),Z6812,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2629⟩,⟨⟨Z294,Z4318,Z294,Z294⟩,⟨(R u93 Z1054 93),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1920 u102 102),Z6975,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u121 Z2963 121)⟩,⟨⟨Z436,(R Z4630 u115 115),Z436,Z436⟩,⟨(R u120 Z1228 120),(R (R Z5858 u114 114) u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7273,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3352⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5236 u102 102),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1485 93),Z6606,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2411,(R Z7743 u28 28),Z2411,Z2411⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R (R Z5497 u114 114) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1714,(R Z6842 u28 28),Z1714,Z1714⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z320 71),(R Z4427 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1110,(R (R Z5730 u102 102) u124 124),Z1110,Z1110⟩,⟨(R u7 Z1984 7),Z7046,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u76 Z480 76),(R Z4925 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6026,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2212 u44 44),(R Z7434 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3390⟩,⟨⟨Z701,(R (R Z5262 u102 102) u114 114),Z701,Z701⟩,⟨(R u126 Z1545 126),Z6718,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2441,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4074 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z5610,Z935,Z935⟩,⟨Z1767,Z6868,Z1767,Z1767⟩,(R u120 Z2854 120)⟩,⟨⟨(R u7 Z338 7),(R (R Z4506 u100 100) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R Z5759 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z7130 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u76 Z573 76),(R (R Z4991 u100 100) u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1363 u28 28),Z6214,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7568 u28 28),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3451⟩,⟨⟨(R u71 Z733 71),(R Z5316 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,Z6745,Z1584,Z1584⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z783 u12 12),(R Z5384 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1633,(R Z6783 u28 28),Z1633,Z1633⟩,(R u57 Z2521 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4231 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5661 u100 100) u102 102) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1871,Z6909,Z1871,Z1871⟩,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4547 u102 102) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),Z5819,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2099 57),Z7199,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3318⟩,⟨⟨Z632,(R Z5043 u114 114),Z632,Z632⟩,⟨(R u84 Z1422 84),(R Z6494 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2384 126),(R Z7690 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z5460 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1680,Z6821,Z1680,Z1680⟩,Z2719⟩,⟨⟨(R Z298 u102 102),Z4330,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1067 93),(R Z5710 u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1925,(R Z6992 u28 28),Z1925,Z1925⟩,Z3018⟩,⟨⟨Z457,(R (R Z4675 u114 114) u115 115),Z457,Z457⟩,⟨(R u57 Z1245 57),(R Z5871 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2164 108),(R Z7354 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3359⟩,⟨⟨Z681,Z5246,Z681,Z681⟩,⟨(R (R u93 Z1496 93) u125 125),Z6634,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2426,(R Z7751 u28 28),Z2426,Z2426⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,(R (R Z5587 u100 100) u102 102),Z864,Z864⟩,⟨Z1724,Z6848,Z1724,Z1724⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R u71 Z325 71),(R Z4462 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1125 u118 118),(R Z5734 u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1992 7),Z7077,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z491,(R Z4941 u102 102),Z491,Z491⟩,⟨Z1326,Z6074,Z1326,Z1326⟩,⟨(R u108 Z2221 108),(R Z7446 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3417⟩,⟨⟨Z705,(R Z5267 u102 102),Z705,Z705⟩,⟨Z1559,Z6723,Z1559,Z1559⟩,Z2448,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4082,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,Z5625,Z943,Z943⟩,⟨Z1779,Z6885,Z1779,Z1779⟩,Z2865⟩,⟨⟨(R u7 Z342 7),(R Z4515 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5768 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,Z7145,Z2035,Z2035⟩,Z3246⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5002 u102 102),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1369,Z6270,Z1369,Z1369⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7590 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3458⟩,⟨⟨(R u71 Z742 71),(R Z5346 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1589,Z6751,Z1589,Z1589⟩,(R u108 Z2486 108),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z794,(R (R Z5403 u114 114) u115 115),Z794,Z794⟩,⟨Z1642,Z6787,Z1642,Z1642⟩,(R u121 Z2551 121)⟩,⟨⟨Z267,(R Z4266 u100 100),Z267,Z267⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5671 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1894,Z6939,Z1894,Z1894⟩,(R u121 Z2951 121)⟩,⟨⟨(R u1 Z402 1),(R Z4565 u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1220 84),(R (R Z5826 u114 114) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2119 121),(R Z7249 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3323⟩,⟨⟨Z647,(R Z5196 u100 100),Z647,Z647⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6522,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2396 u102 102),Z7707,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z825 1),(R Z5471 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),(R Z6829 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2745 u61 61)⟩,⟨⟨(R u7 Z309 7),(R Z4347 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,(R Z5716 u102 102),Z1079,Z1079⟩,⟨Z1931,(R Z6996 u28 28),Z1931,Z1931⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z462 u12 12),(R (R Z4686 u114 114) u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5978,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2187,Z7403,Z2187,Z2187⟩,Z3376⟩,⟨⟨Z686,(R (R Z5252 u100 100) u114 114),Z686,Z686⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6662,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2430,Z7777,Z2430,Z2430⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3927 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z891 84),(R Z5599 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1734,Z6856,Z1734,Z1734⟩,Z2836⟩,⟨⟨(R u71 Z329 71),(R Z4477 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R (R Z5739 u102 102) u114 114),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z7099,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z514 u12 12),(R Z4960 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1338,Z6138,Z1338,Z1338⟩,⟨Z2226,Z7461,Z2226,Z2226⟩,Z3427⟩,⟨⟨(R u7 Z714 7),Z5277,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1574 u29 29),Z6733,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2452,Z3665⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4102 u115 115),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z998 84),(R Z5632 u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1791,Z6889,Z1791,Z1791⟩,(R u120 (R u116 Z2910 116) 120)⟩,⟨⟨(R u71 Z362 71),(R Z4523 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R Z5784 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,Z7155,Z2052,Z2052⟩,Z3257⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5007 u102 102) u115 115),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1376,Z6318,Z1376,Z1376⟩,⟨Z2325,(R Z7596 u28 28),Z2325,Z2325⟩,Z3471⟩,⟨⟨(R u71 Z749 71),(R Z5362 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1594 93),Z6757,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u108 Z2491 108),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z799,(R Z5432 u102 102),Z799,Z799⟩,⟨Z1656,Z6807,Z1656,Z1656⟩,(R u54 Z2579 54)⟩,⟨⟨Z271,(R Z4289 u114 114),Z271,Z271⟩,⟨Z1046,(R (R Z5687 u100 100) u114 114),Z1046,Z1046⟩,⟨Z1909,Z6963,Z1909,Z1909⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z424 65),Z4585,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1224 120),(R Z5839 u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2126 121),Z7258,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3337⟩,⟨⟨Z657,(R Z5202 u114 114),Z657,Z657⟩,⟨(R u93 Z1475 93),(R Z6550 u28 28),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2406,(R Z7734 u28 28),Z2406,Z2406⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R Z5482 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z6836,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z316 7),(R Z4422 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u54 Z1095 54),(R (R Z5723 u102 102) u124 124),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u54 Z1940 54),Z7019,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u57 Z3032 57)⟩,⟨⟨Z473,(R Z4691 u114 114),Z473,Z473⟩,⟨(R u121 Z1276 121),Z6002,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,Z7415,Z2204,Z2204⟩,Z3384⟩,⟨⟨Z693,(R Z5258 u102 102),Z693,Z693⟩,⟨(R u126 Z1539 126),Z6713,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2437,Z3627⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),(R (R Z5603 u102 102) u115 115),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z6862,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,(R Z2848 u56 56)⟩,⟨⟨Z334,(R (R Z4490 u100 100) u114 114),Z334,Z334⟩,⟨(R u7 Z1139 7),(R (R Z5746 u102 102) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z7120,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 Z525 76),Z4982,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1355,Z6190,Z1355,Z1355⟩,⟨Z2241,(R Z7491 u28 28),Z2241,Z2241⟩,Z3443⟩,⟨⟨(R u7 Z722 7),(R (R Z5298 u114 114) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1580 93),(R Z6738 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3690⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4206 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1004 84),(R Z5642 u114 114),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6893,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,(R u120 (R u116 Z2922 116) 120)⟩,⟨⟨(R u71 Z366 71),(R (R Z4530 u102 102) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z5796 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2064 120),Z7181,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u76 Z593 76),Z5014,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1386,Z6370,Z1386,Z1386⟩,⟨Z2336,Z7609,Z2336,Z2336⟩,Z3500⟩,⟨⟨Z768,(R Z5366 u102 102),Z768,Z768⟩,⟨Z1604,(R Z6769 u28 28),Z1604,Z1604⟩,(R u108 Z2498 108),Z3750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28748 ok28748)
