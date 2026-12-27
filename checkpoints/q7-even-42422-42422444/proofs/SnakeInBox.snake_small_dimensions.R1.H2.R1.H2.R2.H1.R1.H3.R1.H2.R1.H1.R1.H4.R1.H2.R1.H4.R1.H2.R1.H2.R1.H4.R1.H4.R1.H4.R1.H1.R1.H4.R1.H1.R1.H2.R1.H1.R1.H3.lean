import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s35564 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178857) (lf 81370840498196) (lf 90117)) (node (lf 12416491657) (lf 900818889976905780) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 9150666041026793046100) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 1130525563669954602) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 139275) (lf 15033171979) (lf 8191147090228696973344) (lf 139275)) (node (lf 1466419) (lf 963870384271835190) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1130485978969063432) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 138001997692998) (lf 1728691) (lf 1728691))) (node (node (lf 5973155863) (lf 125354795368476) (lf 855780692129726512) (lf 5973155863)) (node (lf 1414164371814629402) (lf 131954818023496) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510288981) (lf 1103483073708097556) (lf 6510288981) (lf 6510288981)) (node (lf 3293443) (lf 8191183105831576469512) (lf 3293443) (lf 3293443))) (node (node (lf 1564823) (lf 11543756844) (lf 1071967769371279434) (lf 1564823)) (node (lf 125908377247941) (lf 963880279876485192) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709823778976) (lf 1130500274231050272) (lf 123709823778976) (lf 123709823778976)) (node (lf 3359031) (lf 765688908372852748) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3252619) (lf 6494019608349008805910) (lf 1597603)) (node (lf 102815948431523) (lf 8486529193584326639668) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 9150621006130030886998) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 134701986414640) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436088337) (lf 1008923970718318603) (lf 891800694129475616) (lf 5436088337)) (node (lf 1387139475112869924) (lf 109963645616186) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 46734814781461) (lf 1103490769484300296) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 138003608223832) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029725442067) (lf 954848891365916700) (lf 7674737348549831868472) (lf 50029725442067)) (node (lf 12685058221) (lf 14227947604) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 1130534358286712852) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 936823496263729160) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 8043744281021662281772) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 9150666034429723279432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603336999258325028) (lf 137999447556128) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 909804096448970764) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 11543085067) (lf 8781541974282720559126) (lf 11074117765)) (node (lf 130304007577771) (lf 7896044233139708969014) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132620) (lf 119855224012890) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856716849) (lf 1103512762938409016) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704687637) (lf 8043555121041219354652) (lf 891802892078989348) (lf 5704687637)) (node (lf 1499191) (lf 918836585679126586) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 1103469879031496716) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905708437688) (lf 7010429355525432049672) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888236565) (lf 9150620974244193681436) (lf 8191246185913173721150) (lf 18143888236565)) (node (lf 5033730115) (lf 131956025983066) (lf 5033730115) (lf 5033730115)) (node (lf 14832803997) (lf 1130512368188047382) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 7674512144379207122956) (lf 3473693) (lf 3473693))) (node (node (lf 125906229436579) (lf 1035922479409578028) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259987013) (lf 1008918475173527628) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214755541699262988326) (lf 1130525563267301412) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244369) (lf 720657310145576980) (lf 3244369) (lf 3244369)))) (node (node (node (lf 221195) (lf 98963160465419) (lf 891797394520850458) (lf 221195)) (node (lf 4228259887) (lf 131953610063926) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 1080989263351119972) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 1103492972534120516) (lf 679987) (lf 679987))) (node (node (lf 5838921751) (lf 8486322014807327686684) (lf 999890383721447462) (lf 5838921751)) (node (lf 9076626847213796245654) (lf 1026922978078392378) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 1103503963892465676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523735103) (lf 720650714149552136) (lf 8523735103) (lf 8523735103))) (node (node (lf 103914654638221) (lf 102266124582956) (lf 936856480538820676) (lf 103914654638221)) (node (lf 55530505183301) (lf 136354877866086) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 1130507970409906202) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 8781343810401557757964) (lf 3375405) (lf 3375405))) (node (node (lf 10847144907794593103878) (lf 112162266251316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 9150548947436481200212) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 1130525563401519142) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490139) (lf 828743701202665492) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286727) (lf 3391851) (lf 6789122477532624715798) (lf 286727)) (node (lf 96768164659336) (lf 8486421107193269551156) (lf 96768164659336) (lf 96768164659336)) (node (lf 99740291179273090748661770) (lf 8486484176279750525014) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177901) (lf 1103483075587145776) (lf 16175177901) (lf 16175177901))) (node (node (lf 385035) (lf 868359) (lf 828750298272432160) (lf 385035)) (node (lf 12282405043) (lf 8412724203990356328502) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 1130493675550572552) (lf 5839151123) (lf 5839151123)) (node (lf 2007253) (lf 134703731114058) (lf 2007253) (lf 2007253))) (node (node (lf 3825377289) (lf 136349911810076) (lf 891809490222497840) (lf 3825377289)) (node (lf 103916399648923) (lf 117661435084876) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769417) (lf 1130511268542185492) (lf 66526963769417) (lf 66526963769417)) (node (lf 3449251) (lf 7674701293364533772296) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 9150485875051465343020) (lf 122052770775128) (lf 1318945)) (node (lf 8412670172896167502018) (lf 8486529204579442917448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778806339) (lf 1130507970812559392) (lf 6778806339) (lf 6778806339)) (node (lf 3359035) (lf 792710507210866700) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 8191147084731138834454) (lf 1409359877)) (node (lf 102266125508770) (lf 1026919679543509044) (lf 102266125508770) (lf 102266125508770)) (node (lf 1495237412451287052) (lf 9150666042126304673878) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324271) (lf 1130507972423172152) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812111379) (lf 1026943867054456843) (lf 999887084515426336) (lf 1812111379)) (node (lf 103915996995749) (lf 119859250413626) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544182333624451366932) (lf 1103496267042521096) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781975) (lf 134705073422430) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404369013426366930954) (lf 8265123215508996046876) (lf 909828285704781880) (lf 10404369013426366930954)) (node (lf 1564735) (lf 119861129461846) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 1130493676490096662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293455) (lf 5534689831825006821388) (lf 3293455) (lf 3293455))) (node (node (lf 12013887651) (lf 963864886713696300) (lf 12013887651) (lf 12013887651)) (node (lf 118210990497987) (lf 8265096220299510841420) (lf 118210990497987) (lf 118210990497987)) (node (lf 1099008066820260004) (lf 1103478676735262756) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342663) (lf 1071933684510818316) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 963864884028997643) (lf 82470352125974) (lf 13221798021)) (node (lf 130303739125901) (lf 8855274924974350483510) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 1026943867457142880) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107185) (lf 1130512370872401982) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136283283) (lf 6715425576528734748700) (lf 936838888352776228) (lf 117110136283283)) (node (lf 34638307581975) (lf 9150539925943575281722) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1130496974353940492) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056379) (lf 6789077433839769534472) (lf 2056379) (lf 2056379))) (node (node (lf 1279039888305635348) (lf 9150666010240467468316) (lf 936853182003937342) (lf 1279039888305635348)) (node (lf 14161584323) (lf 126458870415456) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701915) (lf 137998776336406) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 8781316788803793485836) (lf 3195173) (lf 3195173))) (node (node (lf 12148056197) (lf 1080958476085968940) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453641) (lf 9150611993433217990732) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941383) (lf 1130496976098770982) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424597) (lf 7674584206371291693076) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42334217805837) (lf 12482723847) (lf 84669375381530) (lf 42334217805837)) (node (lf 7449468971) (lf 8855337975369133785142) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298487312) (lf 9150666050922397696102) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007267) (lf 1103503967650562116) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 102265050841116) (lf 792726999885283370) (lf 118209782145171)) (node (lf 3825655861) (lf 1080966172667363386) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 1103464382010146836) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040505) (lf 7674584199774221926408) (lf 1040505) (lf 1040505))) (node (node (lf 8117288054694580748428) (lf 837764095804915756) (lf 8191264204709729747014) (lf 8117288054694580748428)) (node (lf 112713432342723) (lf 1032298) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332689952801) (lf 1130514567479771162) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 8191075021639542636556) (lf 3522861) (lf 3522861))) (node (node (lf 12282290339) (lf 123157382692916) (lf 12282290339) (lf 12282290339)) (node (lf 114912455614661) (lf 8486511196778003169364) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642341) (lf 1130534359494672422) (lf 66528037642341) (lf 66528037642341)) (node (lf 3514795) (lf 855765298966937620) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3539307) (lf 8191075027137100775446) (lf 548883)) (node (lf 1400875) (lf 8412670159695316156468) (lf 1400875) (lf 1400875)) (node (lf 119860459299010) (lf 8412724221582542372950) (lf 119860459299010) (lf 119860459299010)) (node (lf 1080994217999302828) (lf 1130511270421233712) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1140957193) (lf 16643981323) (lf 855771896036704288) (lf 1140957193)) (node (lf 12550856883) (lf 1026920779055136822) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 1130496974085505032) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1130534361910591562) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972959241) (lf 900805695837372444) (lf 96764003287088) (lf 5972959241)) (node (lf 9224227824150620029098) (lf 13691076684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 1103496267847827476) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 882780299661443080) (lf 3211529) (lf 3211529))) (node (node (lf 1297089471455658000) (lf 8486421102795223040044) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 8412670172895966150788) (lf 1026930674659786824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 1130514567882424352) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 7305793435686459179020) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 828744801788035094) (lf 2483134469)) (node (lf 26941055131661) (lf 1035926878798266420) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 9150593986731289870426) (lf 114912724082829) (lf 114912724082829)) (node (lf 16108085478) (lf 1130514569493037112) (lf 16108085478) (lf 16108085478))) (node (node (lf 12013707411) (lf 1080989262411497483) (lf 792723700276658212) (lf 12013707411)) (node (lf 103916265447573) (lf 12483117114) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 1130525561388253192) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 138004682096744) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 8855446047466539712540) (lf 101162049798200) (lf 14698127515)) (node (lf 1432179320012849198) (lf 14362165334) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15101305051) (lf 1130500273559961622) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 6124985642184786214924) (lf 3293463) (lf 3293463))) (node (node (lf 55528357404707) (lf 981879285223211052) (lf 55528357404707) (lf 55528357404707)) (node (lf 117661167575234) (lf 8265105227498765598796) (lf 117661167575234) (lf 117661167575234)) (node (lf 1892455) (lf 1103489671851704356) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 675621313871790100) (lf 3260747) (lf 3260747)))) (node (node (node (lf 319495) (lf 1080958476085461003) (lf 7010483408616565243930) (lf 319495)) (node (lf 6936768500368374268044) (lf 112162400469046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 9150666047623862812768) (lf 6375989323) (lf 6375989323)) (node (lf 132507124990128) (lf 134702925807678) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117110136283269) (lf 8043591149838238384156) (lf 7305766428382346068006) (lf 117110136283269)) (node (lf 101717107957911) (lf 8265123232001670463546) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 1103489670241091596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007277) (lf 8191029983444245594120) (lf 2007277) (lf 2007277))) (node (node (lf 88521223397525) (lf 7822230229749414133804) (lf 104460584681534) (lf 88521223397525)) (node (lf 15235342531) (lf 15033417824) (lf 15235342531) (lf 15235342531)) (node (lf 69825364451407) (lf 137998776467478) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 6493929530858903093260) (lf 3227943) (lf 3227943))) (node (node (lf 125906229502117) (lf 1116987274044571692) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 1117004865827848268) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720846534) (lf 1103489671985922086) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359063) (lf 747678907909849108) (lf 3359063) (lf 3359063)))) (node (node (node (lf 95118293049477) (lf 963872580610506763) (lf 7305658338692754096160) (lf 95118293049477)) (node (lf 1450033) (lf 8486421108292781178934) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 131949851967594) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 1130534361507938372) (lf 2023651) (lf 2023651))) (node (node (lf 1543675913) (lf 837755299711893532) (lf 855777393594843178) (lf 1543675913)) (node (lf 12416639157) (lf 112163608428616) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 1130491477332590612) (lf 53332287348809) (lf 53332287348809)) (node (lf 991329) (lf 8781397851398063046664) (lf 991329) (lf 991329))) (node (node (lf 8117414157133615890572) (lf 116559775957036) (lf 999907975236354118) (lf 8117414157133615890572)) (node (lf 125907840311491) (lf 8486421118188385828936) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510223393) (lf 134700510019610) (lf 6510223393) (lf 6510223393)) (node (lf 3309873) (lf 7231862344203410636812) (lf 3309873) (lf 3309873))) (node (node (lf 11879637157) (lf 131953475846196) (lf 11879637157) (lf 11879637157)) (node (lf 114362699792580) (lf 8486529211176512684116) (lf 114362699792580) (lf 114362699792580)) (node (lf 13282160193960349040712) (lf 1103489672254357546) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457381) (lf 882786896731209748) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 738672808166719510) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 8412724202890844700724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14631395522) (lf 8855464093750886432854) (lf 14631395522) (lf 14631395522)) (node (lf 62129856929871) (lf 134701986283568) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731785) (lf 1080976068271767563) (lf 7453376406470775062560) (lf 2214731785)) (node (lf 12550824083) (lf 1080963973644107830) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 1130504670667014152) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 134704133898320) (lf 8523800663) (lf 8523800663))) (node (node (lf 10330573028832359645192) (lf 918820094346887196) (lf 7453340390867895566392) (lf 10330573028832359645192)) (node (lf 9224227823600260169882) (lf 119860995244116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558297154224209946) (lf 1130525562193559572) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195149) (lf 891787499989942280) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 8412670155297269645356) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 1035937873914544200) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 137999447425056) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 7674737324360576057356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 1080949679992307723) (lf 855766399552307222) (lf 10000343173)) (node (lf 1351106279510409228) (lf 1116991672091082804) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130306155323533) (lf 1035947768177016922) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 1103503966845255736) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 131949851967499) (lf 7305793448880598712356) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 7896107285733515526202) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 1130534357481406472) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66527500640313) (lf 6493884492663606050824) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698373275) (lf 8855464061865049227292) (lf 882809986475393086) (lf 14698373275)) (node (lf 12819325111) (lf 123159932829786) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 1130507970141470742) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 7010429357724455305228) (lf 3195163) (lf 3195163))) (node (node (lf 12148056227) (lf 1008900882987483180) (lf 12148056227) (lf 12148056227)) (node (lf 126458200121538) (lf 981896877409255500) (lf 126458200121538) (lf 126458200121538)) (node (lf 57731273252903) (lf 1103492970386636836) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457357) (lf 693635713455046676) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205138888510980100) (lf 918833285130780683) (lf 765696604954247194) (lf 9740205138888510980100)) (node (lf 8707709974640019669132) (lf 123157516910646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 1080989262411546724) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 138001460822078) (lf 974931) (lf 974931))) (node (node (lf 954862087049461892) (lf 6863008536317934354460) (lf 891803991590617126) (lf 954862087049461892)) (node (lf 105015642742935) (lf 981886981804605498) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 1130514566540247052) (lf 118211661586583) (lf 118211661586583)) (node (lf 1941693) (lf 6789122469836043321352) (lf 1941693) (lf 1941693))) (node (node (lf 103914386186389) (lf 8043600165833586163756) (lf 7674737355146901635140) (lf 103914386186389)) (node (lf 1613893) (lf 136354743648356) (lf 1613893) (lf 1613893)) (node (lf 15101321435) (lf 1130494776270176282) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 6272586616372495335436) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 8265105231896812109908) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720617126) (lf 1130514568285077542) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359067) (lf 792714904183635988) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112160656171140) (lf 1080966172666970123) (lf 7453250305681208459296) (lf 112160656171140)) (node (lf 11216124826914795126800) (lf 8043744286519220420662) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 131955422757064) (lf 1130480481410842632) (lf 131955422757064) (lf 131955422757064)) (node (lf 2056403) (lf 134703462678598) (lf 2056403) (lf 2056403))) (node (node (lf 3825475607) (lf 116558702215196) (lf 8191264189316566958122) (lf 3825475607)) (node (lf 136351858475188) (lf 123158724870216) (lf 136351858475188) (lf 136351858475188)) (node (lf 5973401673) (lf 1130494775867523092) (lf 5973401673) (lf 5973401673)) (node (lf 3219847) (lf 7305739390291907379208) (lf 3219847) (lf 3219847))) (node (node (lf 1826977) (lf 125355869110316) (lf 8781650087062056714310) (lf 1826977)) (node (lf 112713432342661) (lf 9150539933640156676168) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709958095056) (lf 1103473178908606496) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424565) (lf 8191093036038052151308) (lf 3424565) (lf 3424565))) (node (node (lf 11879637129) (lf 7822320306140008218676) (lf 11879637129) (lf 11879637129)) (node (lf 114362699776136) (lf 8855473099850629562452) (lf 114362699776136) (lf 114362699776136)) (node (lf 61030076604459) (lf 1130514568553513002) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408231) (lf 7674755343157132083220) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 999880488116797460) (lf 155653)) (node (lf 12416589961) (lf 7822338320538517733428) (lf 12416589961) (lf 12416589961)) (node (lf 58829979639883) (lf 1080980467258097748) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164155175485482) (lf 134701583761450) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 139271) (lf 15301640199) (lf 792721502327144480) (lf 139271)) (node (lf 3691421747) (lf 8265123229802647207990) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1130488177992351752) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 1103512763877933126) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214764553) (lf 126454307012636) (lf 7674737344151785357360) (lf 2214764553)) (node (lf 1414162721943142426) (lf 136352864600136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426865737) (lf 1103486372243030036) (lf 66526426865737) (lf 66526426865737)) (node (lf 3318163) (lf 828737105206640648) (lf 3318163) (lf 3318163))) (node (node (lf 1826967) (lf 7527172396562072010796) (lf 114356189331536) (lf 1826967)) (node (lf 117111747289221) (lf 9150566955237920948296) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 1103483074513403936) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 765688909446594572) (lf 3408183) (lf 3408183)))) (node (node (node (lf 106663500726404) (lf 3375481) (lf 765694405930991638) (lf 106663500726404)) (node (lf 102266125508770) (lf 1026919678201331764) (lf 102266125508770) (lf 102266125508770)) (node (lf 44535388872717) (lf 1035945570495938646) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833871) (lf 138000521297968) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5436219409) (lf 117654858416139) (lf 8781541979780278698016) (lf 5436219409)) (node (lf 1387139475112869908) (lf 112162668904506) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48933972254741) (lf 1130512367248523272) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 16442523736) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738724379) (lf 8043744272225569259548) (lf 891813887195267128) (lf 50031738724379)) (node (lf 12685058205) (lf 131955623329876) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 1130488178931875862) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 999873890375893000) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 8265105209906579554348) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 1080973870188331080) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603338648727093284) (lf 1130534359092019232) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3227975) (lf 8191264172823892541452) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 900814488306286603) (lf 909809594007109654) (lf 13221601413)) (node (lf 103915460059301) (lf 8043618185729653817398) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854107422429315212) (lf 1080983765792981082) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584161841) (lf 1130534360702631992) (lf 7584161841) (lf 7584161841))) (node (node (lf 46732801187861) (lf 8412490002516081475612) (lf 8191246171619522560036) (lf 46732801187861)) (node (lf 34638441930791) (lf 918836587021303866) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106587159) (lf 1130491476795719692) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905708437688) (lf 7453151213295266594824) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888236557) (lf 1035913684658733084) (lf 891817186803892286) (lf 18143888236557)) (node (lf 5033746499) (lf 136354072559706) (lf 5033746499) (lf 5033746499)) (node (lf 14832738461) (lf 1130514567211335702) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 666609716570521612) (lf 3490077) (lf 3490077))) (node (node (lf 12148121765) (lf 8855473077860397006892) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 8486529206778466173004) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526599) (lf 134701181108260) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342673) (lf 6789140490831622602772) (lf 3342673) (lf 3342673)))) (node (node (node (lf 352267) (lf 1080962874132037643) (lf 891797395594592282) (lf 352267)) (node (lf 7449485359) (lf 136351656640566) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 1117018060370149476) (lf 62128917192777) (lf 62128917192777)) (node (lf 1666396739890462770) (lf 1130514570298343492) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256777044238822162438) (lf 819740901202378780) (lf 8781650069469870669862) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 1035930175990972474) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 1130525561656688652) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523604031) (lf 6272631650169745866760) (lf 8523604031) (lf 8523604031))) (node (node (lf 103914386137229) (lf 7379535393577343860780) (lf 936856481612562500) (lf 103914386137229)) (node (lf 55531042054213) (lf 15436071014) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018385) (lf 1103489671180615706) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440941) (lf 7010483400919983849484) (lf 3440941) (lf 3440941))) (node (node (lf 10847144912192639614982) (lf 116560312827956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745161) (lf 963886876946251860) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 134701315325990) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277151) (lf 8191183112428646236180) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286731) (lf 3441003) (lf 7010483406417541988374) (lf 286731)) (node (lf 101166211170440) (lf 918833288486420532) (lf 101166211170440) (lf 101166211170440)) (node (lf 99740291233317385855918090) (lf 981902373625217110) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 1130504673351368752) (lf 15906676941) (lf 15906676941))) (node (node (lf 647179) (lf 868363) (lf 8191183119025716002848) (lf 647179)) (node (lf 12550840499) (lf 8486529194683838267446) (lf 12550840499) (lf 12550840499)) (node (lf 14430150867) (lf 1103473177297993736) (lf 14430150867) (lf 14430150867)) (node (lf 2007221) (lf 138002265997386) (lf 2007221) (lf 2007221))) (node (node (lf 5972860937) (lf 10470015004) (lf 909823887658270768) (lf 5972860937)) (node (lf 103916399583387) (lf 123158993305676) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288969) (lf 1103490770289606676) (lf 6510288969) (lf 6510288969)) (node (lf 3514795) (lf 855758701897170952) (lf 3514795) (lf 3514795))) (node (node (lf 2214830097) (lf 8043699245025388494892) (lf 130849266532440) (lf 2214830097)) (node (lf 7822338331541218279556) (lf 1026930673317609544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181492323) (lf 1103489671583268896) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 828739303156154380) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 7010591492808599076886) (lf 2483101701)) (node (lf 12483649698) (lf 1035926877456089140) (lf 12483649698) (lf 12483649698)) (node (lf 1495239061920055308) (lf 1117010363788755030) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110621361578709332299202606) (lf 1103489673193881656) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812127763) (lf 123152416636939) (lf 87967910264864) (lf 1812127763)) (node (lf 103915996995733) (lf 123157785346106) (lf 103915996995733) (lf 103915996995733)) (node (lf 1531270608053633044) (lf 1130517864806744072) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 138003608305758) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404369013426299748362) (lf 8486484144393913319452) (lf 936849883469054008) (lf 10404369013426299748362)) (node (lf 34638576148527) (lf 123159664394326) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029609626) (lf 1130494776001740822) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326223) (lf 5682263784414951669772) (lf 3326223) (lf 3326223))) (node (node (lf 15235113123) (lf 8412697176895033917484) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 8486457149184428113996) (lf 127007083520195) (lf 127007083520195)) (node (lf 1099004218327990436) (lf 1130500274499485732) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457353) (lf 5903633724897170210836) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7231862348606289805445) (lf 981879282806915079) (lf 1071939182068957206) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 9150422830154240180278) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 9150612004428334268512) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 1130514569895690302) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516339626117) (lf 6862999529118679597084) (lf 1071946878650351652) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 8043744288718243676218) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 1130500272888872972) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056429) (lf 7010438362724686807048) (lf 2056429) (lf 2056429))) (node (node (lf 1279039888305635340) (lf 1080949680932519964) (lf 8191291221909447508030) (lf 1279039888305635340)) (node (lf 15235326147) (lf 15033253984) (lf 15235326147) (lf 15235326147)) (node (lf 69825498701911) (lf 1103503964563554326) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227941) (lf 5903633720499123699724) (lf 3227941) (lf 3227941))) (node (node (lf 15369412773) (lf 1116987273641803820) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745223) (lf 1026932873683042380) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726941351) (lf 1130500274633703462) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473749) (lf 738671708655091732) (lf 3473749) (lf 3473749)))) (node (node (node (lf 80999653353768227677749252) (lf 12482723851) (lf 7305649331493499338784) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 900819989488533558) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298454544) (lf 1080990362862747750) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007251) (lf 1130525565414785092) (lf 2007251) (lf 2007251))) (node (node (lf 14429905047) (lf 7379535384781250838556) (lf 828755795830571050) (lf 14429905047)) (node (lf 66524279136309) (lf 102263037968442) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106603593) (lf 1130485979774369812) (lf 48934106603593) (lf 48934106603593)) (node (lf 1040497) (lf 738665111585325064) (lf 1040497) (lf 1040497))) (node (node (lf 8117414157133615939732) (lf 8855274919476792344620) (lf 909835983359918150) (lf 8117414157133615939732)) (node (lf 117111478853827) (lf 136355548954736) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510338081) (lf 1130517866014703642) (lf 6510338081) (lf 6510338081)) (node (lf 3178801) (lf 720652913172807692) (lf 3178801) (lf 3178801))) (node (node (lf 15503515811) (lf 125356405981236) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 8855446078252865290324) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227529) (lf 1130500274902138922) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375461) (lf 855765300040679444) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 720658410730946582) (lf 548899)) (node (lf 32438747504683) (lf 954862084163272756) (lf 32438747504683) (lf 32438747504683)) (node (lf 13691871426) (lf 8486511197877514797142) (lf 13691871426) (lf 13691871426)) (node (lf 1957999) (lf 1130512369932877872) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 1032203) (lf 8191210140623480274976) (lf 2214731789)) (node (lf 12282388643) (lf 1035927976967716918) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 1103478674856214536) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 134704133767248) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155873) (lf 8265060165114212745244) (lf 1071953475720118320) (lf 5973155873)) (node (lf 9224227824150620029082) (lf 136353133035596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909840411) (lf 1130517865612050452) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 882780300735184904) (lf 3227913) (lf 3227913))) (node (node (lf 15100813469) (lf 918828890439909420) (lf 15100813469) (lf 15100813469)) (node (lf 8412670172896167501956) (lf 1035937872572366920) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007363) (lf 1103496268653133856) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 7453367388276404027404) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 7305766419586253045782) (lf 2483200005)) (node (lf 24741897609229) (lf 1116991671688314932) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1008926171754922074) (lf 112713566560397) (lf 112713566560397)) (node (lf 1966319) (lf 1103496270263746616) (lf 1966319) (lf 1966319))) (node (node (lf 14161191059) (lf 125352782102539) (lf 792723701350400036) (lf 14161191059)) (node (lf 101716973625493) (lf 131953878499386) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 134699302060040) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121032793) (lf 5460866824533992112136) (lf 8121032793) (lf 8121032793))) (node (node (lf 120407060603027) (lf 9150593952646429409308) (lf 1071957873766629432) (lf 120407060603027)) (node (lf 1432213954964701230) (lf 131955757547606) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 14832853205) (lf 1103483073842315286) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 6272559594774731063308) (lf 3408153) (lf 3408153))) (node (node (lf 55528894341157) (lf 8412724198492798189612) (lf 55528894341157) (lf 55528894341157)) (node (lf 126457260597442) (lf 9150548943038434689100) (lf 126457260597442) (lf 126457260597442)) (node (lf 57731273482279) (lf 1130511269615927332) (lf 57731273482279) (lf 57731273482279)) (node (lf 3375437) (lf 6789095454835348815892) (lf 3375437) (lf 3375437)))) (node (node (node (lf 581639) (lf 1116987273641295883) (lf 720660609754202138) (lf 581639)) (node (lf 8707709976289488486564) (lf 116560447045686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 1117015861346893920) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367919390896) (lf 138001460691006) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 810733704834072708) (lf 8412526031313100505116) (lf 855775194571587622) (lf 810733704834072708)) (node (lf 105015777091751) (lf 8412697184591615311930) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 1130511268005314572) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007261) (lf 675614717875765256) (lf 2007261) (lf 2007261))) (node (node (lf 88521223397517) (lf 810742499382820908) (lf 1071961172301512766) (lf 88521223397517)) (node (lf 14161633475) (lf 126459138850916) (lf 14161633475) (lf 14161633475)) (node (lf 12913288357932669026382) (lf 1130534358420930582) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3260711) (lf 675616915825278988) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565637) (lf 100067638165556) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 112158642618444) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720846502) (lf 1130511269750145062) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408215) (lf 7453250299084138692628) (lf 3408215) (lf 3408215)))) (node (node (node (lf 112711552835717) (lf 981886979388424199) (lf 7674593220167616217120) (lf 112711552835717)) (node (lf 1369121227842879504) (lf 9150503894947532996662) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 132506252353737) (lf 136347898544234) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023635) (lf 1130514570432561222) (lf 2023635) (lf 2023635))) (node (node (lf 3825393685) (lf 837755301054070812) (lf 882798991359115306) (lf 3825393685)) (node (lf 136901614297269) (lf 116561655005256) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769431) (lf 1103472078591655956) (lf 66526963769431) (lf 66526963769431)) (node (lf 925793) (lf 6494019600652427411464) (lf 925793) (lf 925793))) (node (node (lf 1319067) (lf 117659287601196) (lf 108858631192646) (lf 1319067)) (node (lf 125908377182403) (lf 9150503904843137646664) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212113) (lf 137999044902938) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326257) (lf 7305649320498383061004) (lf 3326257) (lf 3326257))) (node (node (lf 12416508069) (lf 136351522422836) (lf 12416508069) (lf 12416508069)) (node (lf 936859236700815496) (lf 8855464092651374805076) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282196222757368004680) (lf 1130511270018580522) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506533) (lf 8191237155624174780436) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 7305658333195195957270) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 1008905279691817012) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 9150611998930776129622) (lf 1679437) (lf 1679437)) (node (lf 62129856929839) (lf 138000521166896) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473609) (lf 112158642372619) (lf 7674737335355692335136) (lf 3288473609)) (node (lf 6863008549520194945170) (lf 100064014712886) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 1130507969201946632) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 138002668781648) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573028833030750216) (lf 8043735265026314502172) (lf 855785090176237624) (lf 10330573028833030750216)) (node (lf 12685107381) (lf 123159530176596) (lf 12685107381) (lf 12685107381)) (node (lf 1558295504352788506) (lf 134700107366420) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244301) (lf 8781541966586139164680) (lf 3244301) (lf 3244301))) (node (node (lf 2885984291) (lf 8855392013067104190508) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 1080973869248757832) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 1103503965234642976) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 891789697939456012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 810742494416699403) (lf 882787996242837526) (lf 11074084997)) (node (lf 97318390292645) (lf 102266795671606) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 8855473103149164445786) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856913489) (lf 1130525564609478712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 94568469331996) (lf 8191237164420267802660) (lf 1220629)) (node (lf 9002839869819446395028) (lf 9150485882748046737466) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 1130484879725854732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496543862660726840) (lf 5534689829625983565832) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 120409073868947) (lf 9150611967044938924060) (lf 882809987549134910) (lf 120409073868947)) (node (lf 12819316918) (lf 125358956118106) (lf 12819316918) (lf 12819316918)) (node (lf 15101305037) (lf 1103489670912180246) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 7231790286609372577804) (lf 3277083) (lf 3277083))) (node (node (lf 15369281699) (lf 8486529189186280128556) (lf 15369281699) (lf 15369281699)) (node (lf 1646665) (lf 8412724216084984234060) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 1130514568150859812) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 6789122476433113088020) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13490004101) (lf 954862082686615563) (lf 7674674281662374150170) (lf 13490004101)) (node (lf 8707709976289488437388) (lf 125356540198966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 1117018059967381604) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 1130534361105285182) (lf 974899) (lf 974899))) (node (node (lf 7822230220957683957892) (lf 100066027552796) (lf 8191246172719034187814) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 9150593969139103825978) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 1103496267310956556) (lf 122609976533143) (lf 122609976533143)) (node (lf 1810621) (lf 7010483398720960593928) (lf 1810621) (lf 1810621))) (node (node (lf 103914386186381) (lf 8486322023603420708908) (lf 891820484265033796) (lf 103914386186381)) (node (lf 55530236715075) (lf 15301853284) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101321431) (lf 1130496975293464602) (lf 15101321431) (lf 15101321431)) (node (lf 3195179) (lf 7010456379322219577356) (lf 3195179) (lf 3195179))) (node (node (lf 56628540137507) (lf 7822257255745224917044) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729259970569) (lf 8412679184486756958292) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870067985174806694) (lf 1103496269055787046) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391835) (lf 7010591491709087449108) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112161729912964) (lf 13690830859) (lf 8191120068630932701216) (lf 112161729912964)) (node (lf 1369155862660497424) (lf 8412679167994082541622) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 131956429430988) (lf 1103463281693196296) (lf 131956429430988) (lf 131956429430988)) (node (lf 2056371) (lf 1103503967784779846) (lf 2056371) (lf 2056371))) (node (node (lf 5972959255) (lf 117658213859356) (lf 936842186887659562) (lf 5972959255)) (node (lf 1531963) (lf 125357748158536) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 1130496974890811412) (lf 8120901719) (lf 8120901719)) (node (lf 3227907) (lf 7453313342881852227592) (lf 3227907) (lf 3227907))) (node (node (lf 1269911) (lf 126455380754476) (lf 936859779073704010) (lf 1269911)) (node (lf 125908377215173) (lf 954873080621727816) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709958095008) (lf 1130494776672829472) (lf 123709958095008) (lf 123709958095008)) (node (lf 3473717) (lf 738667311682322444) (lf 3473717) (lf 3473717))) (node (node (lf 12416508041) (lf 8265042163909842763828) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 9150621005030519259220) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 1130517867088445482) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424615) (lf 909808494495481876) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 6272613643467817746454) (lf 286725)) (node (lf 828759099600830600) (lf 8265060178308352278580) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979607107) (lf 1117009264277127252) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177957) (lf 138000118644778) (lf 16175177957) (lf 16175177957))) (node (node (lf 385041) (lf 15301640203) (lf 7010591498306157215776) (lf 385041)) (node (lf 3959857203) (lf 8486484158687564480566) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 1130491476527284232) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 1130534361642156102) (lf 2040053) (lf 2040053))) (node (node (lf 3825475605) (lf 10469851164) (lf 891809489148756016) (lf 3825475605)) (node (lf 105016045559979) (lf 13422805064) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385289) (lf 1130507970007253012) (lf 5973385289) (lf 5973385289)) (node (lf 3326211) (lf 7231979435594699227144) (lf 3326211) (lf 3326211))) (node (node (lf 1827007) (lf 7822320301741961707564) (lf 1071971067906162768) (lf 1827007)) (node (lf 125907840311429) (lf 9150593976835685220424) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 1130504672277626912) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 7453277316283856453644) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3408249) (lf 7305703369191469744150) (lf 1089541)) (node (lf 11544125602) (lf 8855464075059188760628) (lf 11544125602) (lf 11544125602)) (node (lf 1495239061920104516) (lf 1117010363385987158) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61030076833839) (lf 1130534360165761072) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1204243) (lf 119853881704459) (lf 909815091565248544) (lf 1204243)) (node (lf 1387137825643986964) (lf 116560715481146) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522516036) (lf 1103492968507588616) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130775) (lf 134706147213400) (lf 16712130775) (lf 16712130775))) (node (node (lf 10404224881745549475850) (lf 8265105201110486532124) (lf 891813888269008952) (lf 10404224881745549475850)) (node (lf 12684992669) (lf 136353669906516) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 1103469879702585366) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 74773770731528) (lf 3244303) (lf 3244303))) (node (node (lf 15235063971) (lf 8412679162496524402732) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 1117002667207360584) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 125909316706469) (lf 1130494776941264932) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 999876089399148556) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 918828887084204043) (lf 936831191771381782) (lf 11074183301)) (node (lf 95119232770189) (lf 8486340043499488362550) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 1117012562812010586) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129454063665) (lf 1103489673596534846) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626131) (lf 8855211860285916020764) (lf 891802893152731172) (lf 99516339626131)) (node (lf 34638441930775) (lf 8043735281518988918842) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721031) (lf 1130493675819008012) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712106168) (lf 666607517547266056) (lf 16712106168) (lf 16712106168))) (node (node (lf 15944730714125) (lf 1116978477548781596) (lf 8781541996272953114686) (lf 15944730714125)) (node (lf 13356277955) (lf 14630764634) (lf 13356277955) (lf 13356277955)) (node (lf 1826911) (lf 1130517865746268182) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 8191020978444014092300) (lf 3522845) (lf 3522845))) (node (node (lf 11611185285) (lf 9150620983040286703660) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 1026932872340865100) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526567) (lf 137999715991588) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 7010501419716539875348) (lf 3375445) (lf 3375445)))) (node (node (node (lf 614411) (lf 98964502642699) (lf 936833390794637338) (lf 614411)) (node (lf 3154468903) (lf 12214845494) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 1080990361923174502) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023669) (lf 1103496271069052996) (lf 2023669) (lf 2023669))) (node (node (lf 12282159251) (lf 9150404801462079504412) (lf 7453277332776530870314) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 8855473085556978401338) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 134699570495500) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826438225983) (lf 6493992579054663139336) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506572181645) (lf 7527109346167288709164) (lf 107759119564868) (lf 121506572181645)) (node (lf 55531042086981) (lf 16107044970) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018337) (lf 1130511268944838682) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457325) (lf 7305631306099873546252) (lf 3457325) (lf 3457325))) (node (node (lf 10847144912193109417990) (lf 117659824472116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99135754527527676485877828) (lf 9150566961834990714964) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454243913) (lf 137999850209318) (lf 62129454243913) (lf 62129454243913)) (node (lf 3318163) (lf 828743702276407316) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3457387) (lf 7305631311597431685142) (lf 548875)) (node (lf 101166882275464) (lf 8043735278220454035508) (lf 101166882275464) (lf 101166882275464)) (node (lf 99740291233317385788735498) (lf 9150566962934502342742) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 1130507971886301232) (lf 15906676909) (lf 15906676909))) (node (node (lf 647215) (lf 16107044871) (lf 828750299346173984) (lf 647215)) (node (lf 12148170915) (lf 8855464076158700388406) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 1130494775062216712) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 1130525565817438282) (lf 2023543) (lf 2023543))) (node (node (lf 5973155861) (lf 8265042150715703230492) (lf 936845485422542896) (lf 5973155861)) (node (lf 105015911276715) (lf 125358016593996) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967257) (lf 1130512368053829652) (lf 8120967257) (lf 8120967257)) (node (lf 3547567) (lf 7305793433487435923464) (lf 3547567) (lf 3547567))) (node (node (lf 6509830173) (lf 8265060173910305767468) (lf 1071978764487688286) (lf 6509830173)) (node (lf 8412634141899923931268) (lf 8855464086054305038408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023779) (lf 1130511269347491872) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 7231979437793722482700) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 828744800714293270) (lf 4630585349)) (node (lf 1417261) (lf 8855473082258443518004) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 8412724223781565628506) (lf 114912724082885) (lf 114912724082885)) (node (lf 16108085478) (lf 1103490772705525816) (lf 16108085478) (lf 16108085478))) (node (node (lf 10134659219) (lf 1080987063388209163) (lf 765702102512386084) (lf 10134659219)) (node (lf 99517816152213) (lf 125356808634426) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257522401300) (lf 134699301928968) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577650871) (lf 1130534363252768862) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 981870489130188828) (lf 8191291218610912624696) (lf 10537361555)) (node (lf 69823216705591) (lf 125358687682646) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224362949183415074970) (lf 1130496975025029142) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227927) (lf 5903624713299868942348) (lf 3227927) (lf 3227927))) (node (node (lf 8338730055520019054755) (lf 981879283881033772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 9150539935839179931724) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074083391570215076) (lf 1130504672546062372) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490121) (lf 6789077440436839301140) (lf 3490121) (lf 3490121)))) (node (node (node (lf 73735) (lf 981879282806915083) (lf 999881587628425238) (lf 73735)) (node (lf 130304007577741) (lf 837769594705231926) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 1026943868799320160) (lf 7449747535) (lf 7449747535)) (node (lf 132507057660081) (lf 1103496270666399806) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117108525670533) (lf 98966515908636) (lf 7010591501604692099110) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 8265105217603160948794) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 1130504670935449612) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056413) (lf 7305586267904576503816) (lf 2056413) (lf 2056413))) (node (node (lf 1279038238836817932) (lf 1116978477951549468) (lf 936853183077679166) (lf 1279038238836817932)) (node (lf 13624729795) (lf 131956428636256) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701903) (lf 1130525562327777302) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 6051207673089068548108) (lf 3162407) (lf 3162407))) (node (node (lf 15369281669) (lf 9150666019036560490540) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964745) (lf 8855473095452583051340) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 1130504672680280102) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 8191093040436098662420) (lf 3490133) (lf 3490133)))) (node (node (node (lf 81000833945388945089052676) (lf 900822184887795723) (lf 7674584212968361459744) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 8043699250522946633782) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556937) (lf 1117019159881777254) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007219) (lf 134703328591940) (lf 2007219) (lf 2007219))) (node (node (lf 117659959222418) (lf 7527109337371195686940) (lf 828755796904312874) (lf 117659959222418)) (node (lf 8120639543) (lf 1080966173606936634) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882133) (lf 1130488178797658132) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040481) (lf 7305658325498614562824) (lf 1040481) (lf 1040481))) (node (node (lf 8117414157133615939724) (lf 109962706092076) (lf 936857580050448454) (lf 8117414157133615939724)) (node (lf 125907571876035) (lf 16107159664) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510288977) (lf 137999044771866) (lf 6510288977) (lf 6510288977)) (node (lf 3211569) (lf 6272631652368769122316) (lf 3211569) (lf 3211569))) (node (node (lf 15503646887) (lf 126455917625396) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614601) (lf 9150593983432754987092) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500738633) (lf 1130504672948715562) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391845) (lf 7453367392674450538516) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 6272631657866327261206) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 9150539922645040398388) (lf 58827831877675) (lf 58827831877675)) (node (lf 14631403723) (lf 9150593984532266614870) (lf 14631403723) (lf 14631403723)) (node (lf 62129856929895) (lf 1130514568956166192) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473613) (lf 1026932871938015243) (lf 855771897110446112) (lf 3288473613)) (node (lf 12282388627) (lf 8855473083357955145782) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 1130500272620437512) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 138002668650576) (lf 8121147447) (lf 8121147447))) (node (node (lf 5973155849) (lf 8855355975473992138780) (lf 7231979461982978293816) (lf 5973155849)) (node (lf 9224227824150619963546) (lf 13691240524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558297154224275530) (lf 134700107235348) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293449) (lf 7674737322161552801800) (lf 3293449) (lf 3293449))) (node (node (lf 15033704604) (lf 7896161321232462676012) (lf 15033704604) (lf 15033704604)) (node (lf 1630279) (lf 8855473093253559795784) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 1130517866417356832) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 882782498684698636) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 855766398478565398) (lf 4630814725)) (node (lf 26941055082509) (lf 9150666023434607001652) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 9150612001129799385178) (lf 121509793849485) (lf 121509793849485)) (node (lf 16108085478) (lf 1130517868027969592) (lf 16108085478) (lf 16108085478))) (node (node (lf 12013723795) (lf 1080990361923141643) (lf 7231979450987862016036) (lf 12013723795)) (node (lf 103915996881045) (lf 136351925076026) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364932) (lf 137997836943368) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121032761) (lf 6051162634893771505672) (lf 8121032761) (lf 8121032761))) (node (node (lf 120409073885339) (lf 1008892086894460956) (lf 7305793463174249873470) (lf 120409073885339)) (node (lf 1432213954964668462) (lf 136353804124246) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 14832853197) (lf 1130504671606538262) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 6493920523659648335884) (lf 3490073) (lf 3490073))) (node (node (lf 10773348923200854310916) (lf 8855446056262632734764) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035945575462789314) (lf 963882478899740748) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 61029942616135) (lf 1103490771363348516) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391821) (lf 7010456383720266088468) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 94566456066059) (lf 7305649328194964455450) (lf 1122313)) (node (lf 8707655931444491223180) (lf 117659958689846) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 8855473108646722584676) (lf 6375989319) (lf 6375989319)) (node (lf 132507124760752) (lf 1103503967247908926) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 954848892909928580) (lf 9150395794262824747036) (lf 855775195645329446) (lf 954848892909928580)) (node (lf 105015777091735) (lf 8486484160886587736122) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215052822) (lf 1103490769752735756) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007229) (lf 6789095448238279049224) (lf 2007229) (lf 2007229))) (node (node (lf 103914654638235) (lf 100067101294636) (lf 999903577860980798) (lf 103914654638235)) (node (lf 15235375299) (lf 15301689444) (lf 15235375299) (lf 15235375299)) (node (lf 12913288357382577635406) (lf 1130491477735243802) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3309863) (lf 675616916899020812) (lf 3309863) (lf 3309863))) (node (node (lf 125906229436549) (lf 8264961099116549947444) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 9150666036628746534988) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071983720075411622) (lf 1103490771497566246) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424599) (lf 765693306419363860) (lf 3424599) (lf 3424599)))) (node (node (node (lf 112711552966797) (lf 1008908577555300363) (lf 747685506053357600) (lf 112711552966797)) (node (lf 1369155862660497452) (lf 918834387998048310) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1080987069898653896) (lf 1117024657439916144) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2023603) (lf 1103496271203270726) (lf 2023603) (lf 2023603))) (node (node (lf 5972877333) (lf 109961632350236) (lf 891806190613872682) (lf 5972877333)) (node (lf 16711622839) (lf 117661166649416) (lf 16711622839) (lf 16711622839)) (node (lf 6510288983) (lf 1130493676355878932) (lf 6510288983) (lf 6510288983)) (node (lf 3187075) (lf 7453250292487068925960) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 119858310889516) (lf 1071965570348023878) (lf 1319063)) (node (lf 117111747322053) (lf 7896161336625625464904) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025113761) (lf 1130534358689366042) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375413) (lf 7453223273088327909388) (lf 3375413) (lf 3375413))) (node (node (lf 11208532105) (lf 12080627764) (lf 11208532105) (lf 11208532105)) (node (lf 110514207752328) (lf 9150611997831264501844) (lf 110514207752328) (lf 110514207752328)) (node (lf 13282196226605860044872) (lf 1103490771766001706) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3539301) (lf 882786897804951572) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335443) (lf 3424627) (lf 747680007421476886) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 9150593965840568942644) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 1026938371241181270) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 1103503966308384816) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435957257) (lf 116555346771979) (lf 891800693055733792) (lf 5435957257)) (node (lf 31339638579221) (lf 1080963974583681078) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 1103489669972656136) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 1130534362313244752) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 8412670146501176623132) (lf 855785091249979448) (lf 1269787)) (node (lf 12685107373) (lf 125358553464916) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 137998642249748) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260685) (lf 909801898499457032) (lf 3260685) (lf 3260685))) (node (node (lf 2886000675) (lf 9150539918246993887276) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 1117002666804592712) (lf 56630687948871) (lf 56630687948871)) (node (lf 1603338648727339076) (lf 1130525562998865952) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178821) (lf 8191246158425383026700) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 837764092583575559) (lf 891795195497594902) (lf 13221568645)) (node (lf 103915728511147) (lf 7379535399074901999670) (lf 103915728511147) (lf 103915728511147)) (node (lf 8117504253868195217548) (lf 1035947769519194202) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913457) (lf 134702523285560) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3557007381) (lf 7379472334386467536924) (lf 7453376408669798318116) (lf 3557007381)) (node (lf 9002857884217955877012) (lf 8043699252721969889338) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653250196) (lf 1130485979237498892) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712122612) (lf 5903624711100845686792) (lf 16712122612) (lf 16712122612))) (node (node (lf 981886983818403986) (lf 1026906485403975708) (lf 7674737351848366751806) (lf 981886983818403986)) (node (lf 1597507) (lf 126458467762266) (lf 1597507) (lf 1597507)) (node (lf 15101304989) (lf 1130511268676403222) (lf 15101304989) (lf 15101304989)) (node (lf 3293467) (lf 7305577262904345001996) (lf 3293467) (lf 3293467))) (node (node (lf 99517413499043) (lf 9150611975841031946284) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 1008918473831350348) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798918) (lf 1103496268921569316) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539277) (lf 7010483405318030360596) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13422895236) (lf 981883680853491723) (lf 828746999737548826) (lf 13422895236)) (node (lf 3288719403) (lf 126456051843126) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 125352782151780) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 1103490773510832196) (lf 811091) (lf 811091))) (node (node (lf 954862087519248516) (lf 7527091322972686172188) (lf 936839987864404006) (lf 954862087519248516)) (node (lf 9076653869361651925158) (lf 1008908579568877626) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 1130517865075179532) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1126034063100707004) (lf 720650713075810312) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 88521223348365) (lf 9150404810258172526636) (lf 8191246189211708604484) (lf 88521223348365)) (node (lf 55530505150531) (lf 15435907174) (lf 55530505150531) (lf 55530505150531)) (node (lf 14967070935) (lf 1130500273828397082) (lf 14967070935) (lf 14967070935)) (node (lf 3244331) (lf 7453178237092054122508) (lf 3244331) (lf 3244331))) (node (node (lf 56628540203047) (lf 8264979113515059462196) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333810761) (lf 8486466160781729382484) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454243941) (lf 1130517866820010022) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440987) (lf 7305739396888977145876) (lf 3440987) (lf 3440987)))) (node (node (node (lf 112161730035853) (lf 14227767307) (lf 7305703374689027883040) (lf 112161730035853)) (node (lf 16174686381) (lf 8486466144289054965814) (lf 16174686381) (lf 16174686381)) (node (lf 131956429430984) (lf 1130484879457419272) (lf 131956429430984) (lf 131956429430984)) (node (lf 1859795) (lf 1130525565549002822) (lf 1859795) (lf 1859795))) (node (node (lf 3825393673) (lf 119857237147676) (lf 1071950177185234986) (lf 3825393673)) (node (lf 34638576050203) (lf 126457259802696) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 1103478675661520916) (lf 53332287332425) (lf 53332287332425)) (node (lf 3252619) (lf 7674674271766769500168) (lf 3252619) (lf 3252619))) (node (node (lf 1564827) (lf 11543593004) (lf 999910174259609674) (lf 1564827)) (node (lf 117111478853765) (lf 8265105225299742343240) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976714698912) (lf 1130496975696117792) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506485) (lf 7231889365801174908940) (lf 3506485) (lf 3506485))) (node (node (lf 12416589989) (lf 8412616116499787612212) (lf 12416589989) (lf 12416589989)) (node (lf 50033081294923) (lf 1117009263874359380) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630363545429098538) (lf 134701583630378) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457383) (lf 909808495569223700) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 6493974572352735019030) (lf 548869)) (node (lf 101166882275492) (lf 8412634130898297126964) (lf 101166882275492) (lf 101166882275492)) (node (lf 99739700883462732043010058) (lf 8412697199984778100822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 1130534359763107882) (lf 16175177933) (lf 16175177933))) (node (node (lf 647185) (lf 15435874315) (lf 7674674284960909033504) (lf 647185)) (node (lf 3959873587) (lf 981884782781349942) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 1103472077786349576) (lf 5839151171) (lf 5839151171)) (node (lf 2007269) (lf 1130517869235929162) (lf 2007269) (lf 2007269))) (node (node (lf 5972959253) (lf 131951865233436) (lf 8191246178216592326704) (lf 5972959253)) (node (lf 105016045559963) (lf 116561923440716) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120901717) (lf 1103489670777962516) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 7305766411889671651336) (lf 3350935) (lf 3350935))) (node (node (lf 999903581619568790) (lf 8412616112101741101100) (lf 1071971067906293840) (lf 999903581619568790)) (node (lf 125908377182341) (lf 1008916276150272072) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 1103486373048336416) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 792710506137124876) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3449251) (lf 792716003695263766) (lf 872488965)) (node (lf 12483657899) (lf 9150611980239078457396) (lf 12483657899) (lf 12483657899)) (node (lf 1495239061920104460) (lf 117656200757334) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438324303) (lf 1103486374658949176) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1543675923) (lf 1080983764853276683) (lf 936836690403262496) (lf 1543675923)) (node (lf 1387139475112755220) (lf 117660227125306) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522515988) (lf 1130514566271811592) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130743) (lf 138004682096728) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404368996933625331722) (lf 963856090620674076) (lf 7674755362948341383224) (lf 10404368996933625331722)) (node (lf 851282596235411612) (lf 14228111444) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 9224371956933029675210) (lf 1130491477466808342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260687) (lf 999873891047030792) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 9150548925446248644652) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 7896161338824648720460) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008066820260036) (lf 1130496975964553252) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3293511) (lf 76972793987084) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 954857684640038923) (lf 999881586957287446) (lf 13221666949)) (node (lf 103915460059277) (lf 837769593363054646) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465227) (lf 8486529217773582450784) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107217) (lf 1130511271360757822) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525670547) (lf 774704906270769180) (lf 909817290588504100) (lf 117108525670547)) (node (lf 31339772698647) (lf 8412670162993851039802) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 1130494775330652172) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056411) (lf 5903633718300100444168) (lf 2056411) (lf 2056411))) (node (node (lf 18143888187405) (lf 85770363551772) (lf 909831585313407038) (lf 18143888187405)) (node (lf 13624713411) (lf 125359358771296) (lf 13624713411) (lf 13624713411)) (node (lf 53332690034775) (lf 134700241453078) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 666609717644263436) (lf 3178785) (lf 3178785))) (node (node (lf 15369347237) (lf 1035922480751755308) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874311) (lf 8855464088253328293964) (lf 57729796874311) (lf 57729796874311)) (node (lf 127008828350631) (lf 1130534359360454692) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391829) (lf 7305649324896429572116) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1155085) (lf 12214255627) (lf 999883785980543002) (lf 1155085)) (node (lf 4228243499) (lf 8265042165009354391606) (lf 4228243499) (lf 4228243499)) (node (lf 101553901283135817486237712) (lf 1117019159479009382) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056437) (lf 134703328460868) (lf 2056437) (lf 2056437))) (node (node (lf 14429642899) (lf 819740902544556060) (lf 792726998811541546) (lf 14429642899)) (node (lf 1515577) (lf 1035930177333149754) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1130534357749841932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884494345342271550) (lf 7305649318299359805448) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6936696433977169445004) (lf 8043618180232095678508) (lf 909835982286176326) (lf 6936696433977169445004)) (node (lf 97926090784102505085681668) (lf 16643981418) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338129) (lf 1130512368456482842) (lf 6510338129) (lf 6510338129)) (node (lf 3506477) (lf 7674566187574735667212) (lf 3506477) (lf 3506477))) (node (node (lf 88859811120685952352403462) (lf 119858847760436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527523827993837576) (lf 8412724220483030745172) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500755017) (lf 1103512761730449446) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342687) (lf 7231979442191768993812) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286739) (lf 3506539) (lf 720658409657204758) (lf 286739)) (node (lf 101166882259080) (lf 8265096207105371308084) (lf 101166882259080) (lf 101166882259080)) (node (lf 120410282221763) (lf 981902374967394390) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906480301) (lf 1103489672657010736) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961593105863934033926) (lf 16107044875) (lf 7674701306558673305632) (lf 9961593105863934033926)) (node (lf 12148170899) (lf 9150611981338590085174) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 1103475376321282056) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 138002266128458) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825475593) (lf 9150485866255372320796) (lf 999895880608448560) (lf 3825475593)) (node (lf 105015911211163) (lf 126457528238156) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 1130514567077117972) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 7674728314962298044424) (lf 3178761) (lf 3178761))) (node (node (lf 53328528777233) (lf 8412634126500250615852) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670170696942895236) (lf 9150611991234194735176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 1130512368859136032) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 7453340366678639755276) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 8191183113528157863958) (lf 1409392645)) (node (lf 26941055131685) (lf 9150620987438333214772) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301387) (lf 8486511200076538052698) (lf 121510062301387) (lf 121510062301387)) (node (lf 16108085478) (lf 1130512370469748792) (lf 16108085478) (lf 16108085478))) (node (node (lf 10403094675) (lf 125351439925259) (lf 765702103586127908) (lf 10403094675)) (node (lf 103916265447589) (lf 126456320278586) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330785941) (lf 137997836812296) (lf 121510330785941) (lf 121510330785941)) (node (lf 1117028512710705334) (lf 134706147213416) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12550643867) (lf 8486511165991677591580) (lf 936849884542795832) (lf 12550643867)) (node (lf 69823216672815) (lf 126458199326806) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956382669815962) (lf 1103478675795738646) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 6051198665889813790732) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 8855419034664868462636) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 954875279644983372) (lf 127008023044291) (lf 127008023044291)) (node (lf 1099008066820014244) (lf 1130507971080994852) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195211) (lf 7010438369321756573716) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 94565113888779) (lf 1071939182069088278) (lf 188423)) (node (lf 130303739076749) (lf 109963377180726) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 1035951068054077536) (lf 5302214727) (lf 5302214727)) (node (lf 132507124990160) (lf 1130517868430622782) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 117110136348821) (lf 7822230220953321111580) (lf 828753596807315494) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 963872583295090746) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151174) (lf 1130507969470382092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056381) (lf 675614716802023432) (lf 2056381) (lf 2056381))) (node (node (lf 1279039888305586188) (lf 98967589650476) (lf 999903577189843006) (lf 1279039888305586188)) (node (lf 14161600707) (lf 136354475212896) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451415) (lf 134700241584150) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 6272568601973985820684) (lf 3211559) (lf 3211559))) (node (node (lf 99517413499013) (lf 1080958477025542188) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 9150621000632472748108) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805189808295) (lf 1130507971215212582) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539285) (lf 6789149498030877360148) (lf 3539285) (lf 3539285)))) (node (node (node (lf 81000834017446539126980612) (lf 918836583665713159) (lf 738678306798600224) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 8265060179407863906358) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579145) (lf 1117024657037197418) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056439) (lf 1103512763743715396) (lf 2056439) (lf 2056439))) (node (node (lf 2214780949) (lf 8043618171436002656284) (lf 7231979454286396899370) (lf 2214780949)) (node (lf 8120639541) (lf 1116994970625966138) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 1103469879568367636) (lf 5973401685) (lf 5973401685)) (node (lf 991345) (lf 747672310840082440) (lf 991345) (lf 991345))) (node (node (lf 8117414155484147122316) (lf 112161729380396) (lf 936857581124190278) (lf 8117414155484147122316)) (node (lf 117111747289283) (lf 16644030584) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 1130525562596212762) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 7010501415318493364236) (lf 3244337) (lf 3244337))) (node (node (lf 126456052375714) (lf 12080463924) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912455598217) (lf 1008922873220038740) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 1130507971483648042) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424613) (lf 7674728321559367811092) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 6493992586751244533782) (lf 1204357)) (node (lf 58827831894059) (lf 954862085505450036) (lf 58827831894059) (lf 58827831894059)) (node (lf 119860459299010) (lf 8486529212276024311894) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826572574827) (lf 1130517867491098672) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957261) (lf 112157300195339) (lf 882793494874718240) (lf 5435957261)) (node (lf 12550824099) (lf 1035927978309894198) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 1103483072902791176) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 1130525566220091472) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573028833030750228) (lf 9150503880653881835548) (lf 7305766438277950718008) (lf 10330573028833030750228)) (node (lf 9224218816401005428890) (lf 117661971955796) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1558297154224275482) (lf 1103503964429336596) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178765) (lf 891787498916200456) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 8265096202707324796972) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 9150620998433449492552) (lf 56629748359235) (lf 56629748359235)) (node (lf 1035953273856082082) (lf 134700912541728) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309887) (lf 8191237151226128269324) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9463472261) (lf 10469212171) (lf 8191210135125922136086) (lf 9463472261)) (node (lf 1351104630041640972) (lf 1080962875072053300) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724033677) (lf 1026940570264436826) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958118) (lf 134702523154488) (lf 1958118) (lf 1958118))) (node (node (lf 14161207443) (lf 131948912394251) (lf 855774095059959844) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 12483280954) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 1103512759717183496) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8120901689) (lf 6272523563778688778248) (lf 8120901689) (lf 8120901689))) (node (node (lf 12550627475) (lf 8486529180390187106332) (lf 7674728344649111994430) (lf 12550627475)) (node (lf 11732696719070832541742) (lf 14362329174) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 14832853149) (lf 1103486372377247766) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 6789068428839538032652) (lf 3162395) (lf 3162395))) (node (node (lf 11611185315) (lf 9150593961442522431532) (lf 11611185315) (lf 11611185315)) (node (lf 126458200129735) (lf 9150566957436944203852) (lf 126458200129735) (lf 126458200129735)) (node (lf 61029942616103) (lf 1130512369127571492) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440973) (lf 693635712381304852) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4899020805) (lf 12080021515) (lf 7453250302382673575962) (lf 4899020805)) (node (lf 8707709976289488486540) (lf 119858981978166) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (node (lf 132506990543024) (lf 1130525565012131902) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 954862087519248530) (lf 810733703289798684) (lf 8781505954281794551846) (lf 954862087519248530)) (node (lf 101717107859607) (lf 981886980462428218) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 1130512367516958732) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1941725) (lf 693629116385280008) (lf 1941725) (lf 1941725))) (node (node (lf 86322065875085) (lf 7896026213243641315372) (lf 1071961172301643838) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 131956697071716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195735) (lf 1130493676758532122) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326247) (lf 6125012663782550487052) (lf 3326247) (lf 3326247))) (node (node (lf 8412526040113556504708) (lf 8486322028001467220020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 1117004866230616140) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108012517094375590) (lf 1130512369261789222) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490135) (lf 6789194534027151147028) (lf 3490135) (lf 3490135)))) (node (node (node (lf 94568470126724) (lf 102261695397895) (lf 7305676353091263610912) (lf 94568470126724)) (node (lf 11216124826914795126800) (lf 9150539923744552026166) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123159329734856) (lf 1103458883646619656) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056419) (lf 1130517868967493702) (lf 2056419) (lf 2056419))) (node (node (lf 2214780937) (lf 112160655638556) (lf 909820589123387434) (lf 2214780937)) (node (lf 16711622837) (lf 119860189937736) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882121) (lf 1103473178103300116) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195139) (lf 7010591485112017682440) (lf 3195139) (lf 3195139))) (node (node (lf 1564833) (lf 123156845821996) (lf 999907975907491910) (lf 1564833)) (node (lf 125907840344261) (lf 8265096218100487585864) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890896033) (lf 1130493677161185312) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391797) (lf 738667310608580620) (lf 3391797) (lf 3391797))) (node (node (lf 12416589991) (lf 7527172400960118521908) (lf 12416589991) (lf 12416589991)) (node (lf 114362699792520) (lf 1026937271729553492) (lf 114362699792520) (lf 114362699792520)) (node (lf 13282196226605860028488) (lf 1130512369530224682) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3359079) (lf 891794095985967124) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597587) (lf 3506547) (lf 8191102048734865047574) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 1008905281033994292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 8855473100950141190230) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574799) (lf 1130525564072607792) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288604689) (lf 1080980466318344203) (lf 8191246169420499304480) (lf 3288604689)) (node (lf 31339638464533) (lf 1116992771602710582) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369429) (lf 1130511267736879112) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798647) (lf 134705073340504) (lf 7986798647) (lf 7986798647))) (node (node (lf 32437539397651) (lf 9150539909450900865052) (lf 882806687940509752) (lf 32437539397651)) (node (lf 12685107357) (lf 126458065109076) (lf 12685107357) (lf 12685107357)) (node (lf 121510733373595) (lf 1103512760522489876) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293453) (lf 936823495189987336) (lf 3293453) (lf 3293453))) (node (node (lf 11208532131) (lf 954857687458938924) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 109959619362888) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603338648727339044) (lf 134700912672800) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162439) (lf 891789699013197836) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 11543085063) (lf 891795196571336726) (lf 10000375941)) (node (lf 97318390292621) (lf 7527109351664846848054) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 1080983764853407834) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210993) (lf 138001058168888) (lf 7584210993) (lf 7584210993))) (node (node (lf 5704491029) (lf 7895981168451274506268) (lf 7674737337554715590692) (lf 5704491029)) (node (lf 9002857885867424645268) (lf 8486421110491804434490) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1130488178260787212) (lf 1761367) (lf 1761367)) (node (lf 136905708437688) (lf 6789068426640514777096) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1286173) (lf 8855473069064303984668) (lf 891817185730150462) (lf 1286173)) (node (lf 4765294659) (lf 14630600794) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 1103490770423824406) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 7453151215494289850380) (lf 3440925) (lf 3440925))) (node (node (lf 125905692565667) (lf 1026915281496997932) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 9150593979034708475980) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118798886) (lf 134701180977188) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178833) (lf 7453205263087864905748) (lf 3178833) (lf 3178833)))) (node (node (node (lf 106507) (lf 1026919677798285323) (lf 855768598575562778) (lf 106507)) (node (lf 3288719399) (lf 12214681654) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 9150666049822886068324) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 1130512371275055172) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 8043600157037493141532) (lf 999890383050309670) (lf 1237015)) (node (lf 9076653869361651925142) (lf 9150611983537613340730) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 134699570364428) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8523735135) (lf 8191075019440519381000) (lf 8523735135) (lf 8523735135))) (node (node (lf 103914654638229) (lf 819749698637578284) (lf 891820485338775620) (lf 103914654638229)) (node (lf 46734412161093) (lf 131956831289446) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160269373654) (lf 1130504671874973722) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309867) (lf 693631315408535564) (lf 3309867) (lf 3309867))) (node (node (lf 10846928735012479320070) (lf 109963242962996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 8855401042256591503444) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755045) (lf 134701315194918) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473755) (lf 7453313349478921994260) (lf 3473755) (lf 3473755)))) (node (node (node (lf 918828892453707908) (lf 15033171975) (lf 7674638256163890004000) (lf 918828892453707908)) (node (lf 16107577516) (lf 9150548930943806783542) (lf 16107577516) (lf 16107577516)) (node (lf 1728595) (lf 1103464381204840456) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 134703462809670) (lf 1859763) (lf 1859763))) (node (node (lf 5972877321) (lf 123155772080156) (lf 828759094365454384) (lf 5972877321)) (node (lf 1414164371814629418) (lf 13422641224) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769429) (lf 1130500273425743892) (lf 66526963769429) (lf 66526963769429)) (node (lf 3285391) (lf 828737104132898824) (lf 3285391) (lf 3285391))) (node (node (lf 1826971) (lf 136350985551916) (lf 111057654448202) (lf 1826971)) (node (lf 125907571875973) (lf 9150548940839411433544) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709957996704) (lf 1103478676466827296) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522869) (lf 7453250294686092181516) (lf 3522869) (lf 3522869))) (node (node (lf 11879620745) (lf 9150485879449511854132) (lf 11879620745) (lf 11879620745)) (node (lf 50032947060803) (lf 116556689129556) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545428901930) (lf 138000118513706) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539303) (lf 999880487445659668) (lf 3539303) (lf 3539303)))))))
set_option maxRecDepth 524288 in
private def p35564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4c19d82d9030a05f493086cf0d9a05b41348063199a08c404a926924ba1164027808f0e421bd43b582770c7a496c71f526ba3ba39f2926c083246e48a492652699b3a35bc0a188baa4cf359c8ee8d68999b333466180f91979495e92b808e8e331c64417876ca4c3382c3648d8106760b6407c8d308107020c0f98083048a1b2c364818102ee0cec0fa81ed0ca2498469892651aa1498693080f901fa3212932c63d24c72db45b2862116bd49866c280f71931497e04f88c0a4bb349c6a6809f08b2002292dcd5101f23682396c72d24b3208439252578e5209e43b8c7030ee11d6600383a08013098c363827311821dac004804f00a61bd46968d410eb2477410d92558bf2350a929c06100c6356a928c0a3013632aa927c15d2431020e0c08177010634a46bb80f901ee36b40fd8c88935b04fc0a08077007e33d2041c1770302020c6c08d3101ee325407c81fb1c15020e1229249249a066c0bb817d030a1b3c3658253045e493c3638083013e028c4d68d95244e3642927c26900c6493c3b586f50e421d6410d883f1302189c047524f84d209ca926c177030234b46be82d301f237b2925c63d1c091cee409873a935b09a403186c708a617e44d6821b0eb61be4391808f013e35542898d9c9b6736cc64483c31b6d492636489a0a48f094c4d0c1a704550916364833b048a0b4c72181771b460b644d0524587d20e32920c19b00c610dc2188e711d2200d41a08014a47316c41d342d38d920b4c19d4407a3ae09ca122cde9048a38949228407247208fc703826500c6014436481851d5a485c04787250dfa1d449205245848a38940bb8da30d92026465c8181067619ec337820305c109161228dc71bd206640be8d7500c24914921809f02ee368a922d217030a3ab2921c25f00a21b2404787250dfa0cec3a882c103bd490690e82c10675091691c8407048a381c031824b1c4a09740c28ead242e06046a9804f02ee368c04f808f0e421bd43b5822d04e548fe07c8e429097212c3a6521f9182485c90f523d905a1d3291cc407246e05dc6d186cf0d9648e412c81811aa603dc0ff8cb8a47720bc39c523999ce101c91b81771b46024c02f822d0d921b1c11d822b1b8e0084018817d1aea050c03587170dea1cdc0c2818108323ab46a98e910156144c09352378d9e1b2c3648257246b096c919c1a10455101e0bb8406a4631914758522f905a1e7a915c82f0e45101e2038e431b4606044d0c0f91aa5101e36481771b46101c712833b05aa354c10180f71971101e9148e07080e08bc6e38da3040232e40c088bf81ee354a3a9c72f10261d4a425c82d0e1d101e45f86c7109648a470386790cde06140c0817d02ee3ab46a98d750156101c74891dd1d0a139c26689a0917f22fc915522d906a2062915c6c70cf219bc0c2818102fa3ab46a98d750a263a448ee8e8509ce13344d452298d92089a913c431082948963818754917f1b3c36686c70cf219bc0c2818102fa05dc7568d751b46153c2a4851324363a448ee841509ce22fc4d1816d086215f2911d1dd09cd20264188808a4431d5404787030e51487e0bc8eaca43b06740ef48c184e6023c3d8c76b105a1c8237fc6c7014609cc3b586f50e42023c22384492429101e6ba8da32436485c03086cf0d9a1b243638513135a259c10b88c1024e05b40b587390e7600fc03d86f90dfe106c39187b1080e023c1a080a11ce210dc74e521b827e05040a18d2119ce486601f8076a42f1b1c22a8451242b3a148ee8e90a42718dc32847878d120dd429f84b48e1b1c343c35205a40a1e22908c6890d811c2e385882aa41f048c0a4477790621dda905c68b2415483634e839b099d482e14482b8a413068c01152078d0a122c06784b68f0320d43c05205906a1dd2901c483094d480607082cc903b207433151ff8e7e1f2641387c8a3fb1a1435f47358e161cd28fdc7c50fb320d43ec51f98d0a1af2384c4cf08021f5428a87090fb91f4641a87d0a3ef1b241898315052e08923bcc8270ef147d600e801f0b2d47ce35084f501c213428f8c6710cd21af28f7c6870b4e1b5c25a51ed89d647ae24084a4a3d3005c00f838aa3cf47548f2c1a10449478e0d082430445478615680b101a5477e1a68410a3bb0d3420c4bcf815a034a5e3cbc723ba17742f48bcea3bb2f542ef8bcc978f2f245e385e31785476e8ed8f1f078e3c5a8edd1d31e420f2c78a51d984ee475e3a6882d0ed50c5e364831d062d47563648316a3a70f741e28f18a3a30ecc35483b0a39f204c39751cd86360a2c15b41a38346069434144df8d520ecc26f51cb8d7a1a8c35283b8a39314ec22051c78ce219f427046c38d461b0a234c44708d147160bc91b6a38702b406a51c18a7611128dfc981063a2ada8dec97f063a2ad2362c6850d8946ee41687bea37306f401144e589ca19cc26f45778aee1b728dbcca70a2632c28dac68b039616ba8d9c4e109be1aa48d851a9868e46a28d8c3e9235f0d141d951ad87da0eca8d5c3ef00b946a62168410a34f0fb41d841c183aa070401151a58c1e19e433591a38a860c9436e51a18a861b728cfc1a70445467641287ed90621fb28cdc6790cd6183c8ccc53b0db9465e200851a906720d44195195891e1244011461b8c32186c0475193834e07ba8c8c547090a14528c7c45f08c62efa1f2c39b07c9) (ReplayFast.packedGroup 6 0x1b3c333867b0cee19bc3658d5725ba0adc52f82dd03da1afc6b985a925b6288c51585df14654b7633386770d9616a452f82f113de4b6e0d98b54a5b305d46aa52d5a5aa4b5e1968b68a5ab0ca40bd867b0cde4b1c966c2df14bd4b1e5b48a5f05ea1ba45b34ced845a4b1c966817d190633b465f82330462355c0ff8d5ca5a7080c1008d5d25a308bc6ab4ced99da060469152cf8142023a676d28b259e33b49278d5501f635b2967c6cf0d9a02ec0bb816aa59b08b46b08c9b02f634e49668ccf25164b240a98d0501de3622966c233046236bc0ff8e0ca58f4b1c6b092cd02e63622966c17b259703dc69c52c98d8e1b24057815702794b1e0be818102ee348c07b8d54a58b10dc03d52c39ab617e46b451b7a36e320a960c6570c654afe0c082e0a55b19dc33792a58bae18da94ad2731b9237dc0f285b91c094a1e138925184c61b2419d81ed0c6d273e91482710d92273c1318177030205f40c286370c66494c31c925103da0cea937c0f71921494636386770cde34ac6e48d7b1bc2175c027825d013e477492b84511bb11be622a84510df137166e292511976050465f5251828e050c6764dc599e235540a28cc298cb027c66149cf9b8a273c0bb81d9245219dc3378c65012a028c04f86371986365494a85d69cc733d40778d289b8b273c0bb92292552319612f81d900a219dc33781850c6e18cc31c817d0bae494c1ca8c6524ae270c2288e0098cb097c02886370c6616c431c91d924d1273e13882628e5b1cb49568cc8938f03dc6a049c38d8e37e48ee8df693831b1c20a92b30836009c03648b590421d42396c2350462369a37ec8210e251be66ec91dd1bad1bd6027808f0e5a038a131c083048a1b1c33b866f0df2060437e86f51bb234ac95291dd0bb6375c95d8dc900c6115c02782630d9619446f2863d0b6a271c92b46f58302020c93792870dfa060412286f901061b2c33b866f0dea080432885d3116a350c65380f702ee364245ac20100a2098c36391dd24a24a8c4e189c1246e489c4e78c6b116a189c92b4789906a1e224e1c6c723ba4a8c95d89c30c7a4a2410a8e049387271c6488d2d01ee319237ad2870dfa1be404182450d9e1b2c33b866f0ca2174c37a8dbb1b8a4aec31e85b704a6369c4e389c08deb19dc33386cb0b5208243678e630dea4aec12989c30c7a1854702822f1381270e4e1822f046a37dc6648e050b7600dc62a807b0b3610cc6f952bb8d921b1c95b46f58332014413192a71d1e4aec0f0863d0e9a1bd43b5817704ee027c6c84e638d8e477474792bb0c7a16dc4e18c55246e166c01b8e63257b0fac02e52bb845a08bc95cd2291bf1494604d809524a2489c63c52b78456008420c52b5858e2a4a959c6c723ba105466b84311ced4aa604f809b19091bf637e82450bf24a1e95986c906760bd4931cb6724871ba45b44bcd96ba498c30e8b688dfb4ad495992a900a2091422980650df2098c5e69229248605dc6be808f0e4a1bf43a880f7192208047028da70b6e06640f05243a452027c632c1771af92f3695992a900a2091422980650df2098c36786cb045a2f3412982011c0a324431e809b24ad2f3691b92a9048a114c03286f901061b2c36486c70cee19bc1158177032e05f4921809f1aaa19442e98da10c7a16dc61d928718ca100403a8bcca56b4aa4122845300ca060437c80830d924ad4696822b02ee065c693809f24854ad62fc86cb0cee19bc32885d31aa218f42db8c64a5670604041926ea563131c60552af827e049a956c22f19894aae01c805c95332a6c54c861d15254aa612280830df21b2c33b866f0ca2174c9328de4a54f37642dd8e72a54b028c04a8ddd244e331a951c5bb0b6e3a02950c6c71ab235a42dd91dd1acd4a7e6eb85b51bc94a76390808ea45b198c91687eaa5371b7c6205299808201da94bc06300a20674934821b0e9e20bc3ad5295806e4a4e1f6805ca4b349643a8525b80a249a24e3c6c924b631924e0c9c1138e185c4e152918286023c036928f8e4220b438b528d812a08d413b528b806e01da944c6c915ce185c57152878d921b1c61d8ae5024624fa942c05d25071b3c3669281806e00e40b7475988a6115c73947078f52023c383872a8e071d343aa86f50e061c3c3d38758a4ff1c94047527d811e1c8439286f50dfa1c3c3d187598eb2016293dc08f07421c9493cc8210f4549de7028dff0d7237b293ac7550fca1e9a939c05100a6375a938c197045549a60ce81e08df3060437c52278d8e489a92dc21515c91be669892690102496c122924d0106372c13686770cde06140be81771c3e35746c080ab0142026470b8c9524de08042e98e230b6e1be2937c6c90cf619bc170833a8df300dc02886cf0d961b246d5819903c21d3c3aa86f90e061bdc3d3926f00420cf4115801504a600d403d84371c2149be3638419235a3854709926d868613341d35269848a49340418dcb04da0144364817d1aba018404787250dfa1d4471185b703c2065c0ce822b1bd549862dd83a0a4b7091492680831b9609b40289237199648a46f5925b033a09b402887250dfa1d440f0925d8b6e388a92dc05f02ee023c0498d80a49b1b1c22984571c2a47747094ccd8bf20d0c289840c939f190431e8e9a9387270c4e789c881070914926808302ee33324e7c621139d333691b92290d92)) (q (ReplayFast.packedGroup 6 0x4b643aa874d0ea21f9441688210e521c543b58793066a1b946ba86330c7200046ae809b04f50006319932b009a192c6b58d73013a112c1f0808f000201629b7ca4126aa2994091854911b6064c52c4a418d8e1b245208a42a6db09b4026809b011e1c84392882d10421dac3a8827b03c218e430a85b117994dae12f86370c6616c431c81e123af475c13d5369845635f29b2c179030a36229b1d36326c94d9e1d983bb00b1206e418881b0cc54d9607f8e52a6c705dc6a4c0df00aa35229b0ce5702ee36729afc6c726be07943aa87e50e52023c20186271d1a3ab48ee92aca6bf16c431086371d593a8607f8ea0a5e30184135804d0d920bf40918e010456089c9808197045a338c0ef8091004e01ac9788754a6bb037c02a81791a914d6e1168218a6b335bc0bc8d549483151406f866f0d9219e4526854f09c22902911c0f71af605e46f080df02ee373c33d866f05ca4cac6ac86c70d92488c6e4822b004210646ec93578a264d5636386c914ae2d141968aa8a44703dc6bd81791bc2037c0bb8dcf26563564363866f0d9219e417e8ab71552144c2a78dd924462a9a9a9c51316894d461169218a69f0bf4198534d8dfa1dba96fc6c9032e067496f534b886e01e29a4c34507614d1e25f85610abd4d0e0139342a68b16c431b5343828601aa9a0c6371c49228636686c70cde19e4031805f00ca35f46648df91386477491384cd09ce15f46fd856911414cfe133825d1c194cf666192c919e14cee2e683b6a673113c2298e7d1d5a4cde2e68636a66b3ab4999c5f91d191be636386f8a66309bc703532f9bde0b146f6532b80aa4caa996ce4b058a38c2995c17302f635226d9c04d00aa1b1c6dd91dd083236dc19e8347099a36cc1cf52398d8e392c8ee84191c92008419e84cd247207ba994c4cd159d4c9e72d8dc7058a07cc721532581ee368a991c3c307414c862b4846aa4e31b2490e81df24e234b298fc6c9243a077c9388d7ca63b03dc6ce531ba4e2380298cc0f119e14c5e22c9216a4b349640f253159b2247746c75313811e0cd439388130f294bae0bd817d1a7205fc6a6930d0d92023c4608721045a20b4914876b1a5a09ec10a863925d62ada988cd4525c6354a987d30119794c36363845108aa350c8ee8d40a61738341648d30a4570054047922b0ded4a5e39482190ebf1f943af42d585aa4a5a984c7930f2e20843f287510e52079c04785b108b218dc90b5307a60e35d26ccc1a11b314c1e17e8e06a60b106470a53038e560e943d4c7990f514c06364823f044d24463748910a51f4a3c04751bb811e11ac8dd8720a5ff37ac17e8e0c9b331b2411d82289a9336646a452fd8dd2318296ec6770cde4b7267ac2fd024932ee013802919ea32ec9778cfea5f70bf410c52f98a8e313297bc06304314bd60b981708f1720c43c54c278dd2309a979c75f25e31f9438f52ef84964a62976c75f002a1f9438052eb82f605fc31992e99a9a1b946a952e7802e00dc0b8813c9b33366469381111901366607f80fb190935266a48d9901ee32ba971c64b0c651c2e38587cca52f1b2419d52878dd62d923edc8310fb528ae6b0817b1a711f1e41887c686030a141514263850a0c02109c6c70d92084c9668263145605ec9438e0d1a72013c0b98d89013e05fc72b92971bde08ac92480211b9e106412f8e4b00ca114492b86390c664b869708e5aa52f027c031825d25c6396c31986370c7216c492b929708aa373c2e68e48a5c7116497152e58832392a971c25d00c6027c92b92e18c7a396296fc22b1bdd4a1e0bd92d70d9e19ec33786cb05ca0b7c92481f304a625f2515c263259a084c943924925be07b44be86cf0cce19bc365825303e6071c35f8d7316aa28ac5ae52df9ac24b5e36492d715614b6602886c9243a077c9388d5aa50f098c96f928725b14b7e6ac8d610cf619bc3648d2305ca0b2496b8a46a50f356402892cd1aba098c6b0826104261b1c33d866f0d92027c558888b167e2da496b88c105ca15440c18d6e84c74b3410986c904c605f46ae92871ab2014412f833b0c6e0b040bb85b10c6635540f28639013e4762966c21325be05f410992df0d920cec10992df02ee355433d866f0302348c97082e104064b32970c1811a4605dc6aa81f925994b7e96992df1ac225f496b827d0cf619bc97181ed05ba4b846b952e38c5e2f346ba52dfa5a619ec337817b25be07dc17292e325af4b5c52f52e3a5be3964970c6770cce07f436585a903ee19bc4be8b5504fa2d942ee92dd16b94b7e0bd92df04fa25f296fc67b0cde0b7c96986670cee1b2c52f8b6516d20cb469c8e29058e373c0f886bf0b5239645b385e916a94b7631985d2a5b720843a8921c8427084c969c6c91561084e109817d25a531c63778c70a5a7084c96981811a46357c0bb80f91aa94b5631b8262a5a7084c116922902ee06040be8d551a46356c96992cd81ee320a676c2850541084e109822d245233b46f752c781ee3622519ce4b08a6396a511c1a10451084e96b8213065219ec33792c7144605ec9664a23845a1b241138d5a84270ca4116821325aa4b5c5118a3325a607cc0fe8c831ab235cc6ae804d0136487411887550e9a32fc3f2882d00821c543b5827b0c8a35ac03d84371aca0f6c01680589467357c333866f0d7e35cc5b386b91ad928ae2ef8b669447) (q (ReplayFast.packedGroup 6 0x60308001261e270431b85b10c66013436386770cde1b2404c85d7072a47749a18197001e067411589c308a2144c04787230e4a1c9c417882110261ce43a887e30256049c0f2832d031a154a9a1c6392622078422584510e9a3a1c416864b0ed609ec70a47b1811e1ec413d4001a61e270431b85b1244605d40c0861b000201345158d8925be395c030809926224c8e363845108aa392c8ee8e48a61f2704319922303021b24987826b04be09946f792a11c194c3e4e08633244606043648dcf04ce09846e48dcb254309f411349c1a44606044e08dd39ba609b41378dce9ba737a41358e5a9383488c0ba89c11b46044475349c1a61e488c0c0861b26561b1c4e08de11cae35bc6e98e0105fa4a84229845724d749ac74652a19ba638040ce932b1ade018402686c7011e1c8c392882f10421d6c3d1821f0bf23a348ee84191cfa0cf41a385bb24c34c8c7354dd3a65635bc030804d0d8e1b241158021032e068420c8dc11d1a00ac2299311011e16c42dd87211cfa20b49a149c1a61e488c0c0804d0d8e116493089c125420184047872510421e8c6e9935f1b9e37649a9c6e526a54d7e9af81810d8e1b240cb92df04561b949a98df8a6bf11640268061011e1c9c40987e30e4220b43b58181262216ec9af85b108b21b247258e491bde3834289822b044e008411683b904ee12fc30e8554a6bf1b9403084590d8e2d149b6935d8a263852950d2230302116499586c91ab235846ae8d5b0dca08ac449819726d9270693084592656018c4e08d591aba06749b6526188b24c3c995804d0d8e49841098d5926ba494c6ad92c3011e17e48ee84190e4a4a846b3833d068e20846b287a326454d76995804d0d9208ac9808021032e32fc02f8027011e4c4439085b10b7620b46b393438e1e4d9a930c459261e488c0ba8181009a1b24030808f0e4a1c9c41088130f461d443f189c11ba649846bd8d891b2235f437285130456155400e931f097e0b04076526188b24c3c0268061011e1c9441087a31382374c39388130fc61c84416871724460604364935d0dca49842898df9044e4c04116934319b14d7603086c91bde089c980822d2686333a930d22302ea154c2b28dff26561b3c36686c7260205b40c6892c8ad71b94289856b0aa5374e02686c70d920fec20c8021067a0d1c1158df31b924d744e149c188b24c3c0268061011e1c9c40987950e4a20843a887a30e4220b438b922302ea0604363935f23ba105420c841b067a49841a3845b244e4d8c6e9936f19ae050c4e04dd380c2374c663802d028601b29b7c04d0b7649a29b1c04d1af6363c6c6935d8b764c8a930c6c7244606040ba8459009a0184047872710261e549af8419067a477439288210f464d746bd8d951b1e0f24930535da4461b1c0c08459009a0184047872710261e549af841508364774390882d0f7e4d747278e490ad20f24232535f8d8e4d7494d8e4aa6bb1b9417e8332a61b1b1c364930d1b114c4e2fc8ad6a61f488c0ba81810c364cac36386c90132026c048809d1aaa36246ce8da31b02330c6ca9301244e35f4986cd9105fa17e42898ad6a447186c000932b009a1b246918d2b1a9a018438f930d244634b411580212626354c136935d2622026c048930f1a614d7633786790b6216ec6a084e107714c4e000932b1a46186c6a686c9244634b46958227261a1c7c030804d0c6e18cc2d892f12622097c13e8d30a62348840f052238002186c6a6930d1a561c7c9958d2300c2013413292231aa618dc31985b103c21d543f28729011e4bc604d809d1a62192c6a25223800234ac132861b1a9a4c349958d230d8e488c6a1929b8a2649c62fc929aa4471c7c02686c723ba10646a0833d068e16ec69e83c307421e9c3f2875503c12906223808e8c3700040c18d2b0e3e4cac6918061030a34e413581791a4e026433d866f05ca0134363861b03c216c452086371a62354c2dd8d4123ba350c229808f0e421c8c416882f0e2e1d6c9118d2d05fa17e410f4a418e3e4cac69180611a4e026469c804d25ae4dac6a9862326d91c7e3648197033a08ac696461b809a00040c181851a724cac6918d2b02f2349c04c8a4100c209ac33d866f05ca1d543a687e5105a1ca43b5871f261609ec96b86390c3618cc6a9471f830600040bc8d2701324cac69180611a56061469c826b009a1d543f28729011e1d4441087930eba1c7c36386770cde488c696819d05fa0ccc10f86271aa618dc319864b0bae35148ee84471a85488e99581831a4601840bc8d2701321b241139301045a4d0c65e4a4180c209ac36386c924e21d543a687510fca20b441087290ed61e4c047833105fa34b41158227004208b420c82731a8634c422984472621000633d866f01be03dc911936306520b9452080009a931d543a887e510421cc43c980e3066a153c9aa40018592000419480df26564d740c3936f1a91487e363845308ae4c526a4c6c91c3e4d549788a3a948303dc91193630592037c33d866f06520b94000826b009a026c8eb8a4126ba3ab4030826b0d8e1b246a48e0105fa290c526935f148d352636386c90456089c010822d083223042298e8c9483013413582c90136475c000806126563524520921f0dca1164989521f8d92487c9839371845a089a8ebc6370c6616c431c91d703c90006135932b26b2) (ReplayFast.packedGroup 6 0x360407b8d3084f3000492480091bd64cac6ae86cf0d9a1b1c36586c905fa09e49268e250c664cdc32b8e231c260f3c22a844f1c3e38540bc8415244e3604237816d1996050c4754279800249240048deb2656357417e86c70d9209e470991dd1c2a4cdc71289638bf21b8457543a784ce0bf400880130256101410f4279a65600049249253001237ac133804d011e1c9441087a30d8e388c1e7827907420cf41a1930484f316c42da9340810713343728ace80134cac000924924a6013436386cb04f2002431b86330b62173431c865708b6020c130921702ea05e44b1808f0e4a20843d18bcd1cbe3aac6a8926d099a3a3c1d3833d0831397e1e78706979b4cac000924924a60984026808f0e4620bc39c8d671cfa37dc6a082fd015604ac92b851304624acc73949638d96195c22d800124924cac36786c70d922f346b38e7d1bee3a0422882fd1ce610549599227235211bc11882571cbe0f6c4b14bcd8d96195c000924926561b3c36386c908aa113c9ac8e011d563a3417e83cf082a489c2378ce304ae2f3290bc08304c2002431986cb0002195c31b85cd0b6209e4995924924a61b3c36386c91aaa35f46d08d8f05fa0f3c383844f1b221054913846f04ae330c5e6c23112c51c1e026927c8107002400086370b9a16c413c932b2492494c0269365010635f46c48da11b1e367412e8181079e1154693808f099a4c0a041c27926ca002400086370b9a16c4995924924a601340ba81771a721be472c8e491cae0f3c26684550e0e0e92004c279265600049249253009a1b1c04186f900124d946c48d611cb637bc72b81751a7202ac94d86188013000492480830df209e49959253009a1b2490b86f5011e00243928d551afa208417e8ab715621e8c2fc8bcc8deb114c37a400982f205d413c80010106492437c92172656494c026808f0e421c9c41688130ed61e5400486e526b238046a682fd06620b1471d81f3243e3702004d32b0002492492980830df20134047872710261e540ba8333001234b417e8d2280134cac000924924a6020c37c804d011e1c9c4098795066a0ccc390882d0ed605d413c92170d9e1b2c16280091bda07cc12982730e5a03c49278cfa80134cac000924924a60bf410982150011485e99580012492494c0268da31c0e4c1c0ba81791aa63ab490b808f0e421c9c41688130ed61e541989327243f08bc1394bcd8dea013436386e50c421bfc0bc8d9123ba10646c7833d068e0e841e18d8c8dff01343638e8d23ba106473e833d068e498237ac6c7243e116422b817924d5187e8ee8e8c8c334c8c047872510421e8c3638e4b247247741608e49099a1bd210dc001249237bc9959253009a1b1c015819b002a086c19e85f925c909e613c80010c66020c3679223179a492437c932b24a6013436386cb0d92187c30c8d751c0e4c1c45e8aa91562095c46086ff08063a749138e908c334cac000924924a6013430c461fa65600049249253009a396c30cc8c10c32187c5b44bcd8c664b84319800124924cac364924b15624b5c98381ed1799492e319800124921b249258ab70c2e381c1178dc703e6043c721524b8c664cac0009249260e08549255223800209e4319808324921b249118b6d15662d9410a8e071bde1b94389530f8306494607b8d2ca447000492482790c66020c37c932b009a494c364925716da2acc5b28627260e396a13cc6cb04f219423acc7591d0a113c748461b9cae060c69c42798c3609e4911822f0002043c92881831b8207cc71d526fa44e392a928c0f7021e34a40f98d34a447000430d92490e270154700818324de34b213cc6cb0002195c31b85cd0c3618e4995924924a60134367922304ae489c13c8e011bee37e40c2844f0df2495a13cc6cb0002195c36792492446095c91386370b9a186c31c932b24a6013412e9251030a09e46b387131ad1494600086370b9a4cac9249253009a39f47468713889e495a13cc25d0d96000432b86cf2492488c12b92270c6e173430d86392656494c02686c70d92270417e925704f22aa4558876f0eda100c410882f1d1e39cc389875b079e08640028058a447000431b861b0d92273c4e0896113020cb40f689549383395c0c192ca917b0bf44b0461b83120004924932b0d9e1b3436386cb0c36112c22c845108aa499c90b89c30c6e173432b8e731d02105491391a9256611bc0b682571cbe050c11883db1179186e31c932b00024924929804d0c361ec437cd33f04c237ba30dd25100034cac026861b244605d44e086330c724c3c0008d591af6378437c80610132023c390882d0ed64d8c13d8dcaa6c7488c0ba80011af602649958d5900c24c3c026861b1bc21be40478721105a1efc4e086330c72192c6f28ddd263715a41f0846a80034c3c4e086370b62488c0ba861b2656013436480011ade3674030809926364d9c70f936b032e06749b153678c6618dc36386770cde192c2eb8e9723ba111c746531b811e1c9441087510d924c44934931aa6c708ac7004001a61e270431b85b1244605d4995804d0d8e1b240008d550132499c98a822b0042065c20c931100ca35a298ad2531ab6067498852678d8e114422a926680034c3c4e086370b6218cc9118175009a1b1c030800126864d7c988845108aa4c529afc09b013a36043258d94a6871b240cb819d26d1)))) (q (q (ReplayFast.packedGroup 6 0x105403c8cd90a26338a6a8c0012492085c24e832f2656494c023803f08ae334a5e6c0012492085c24e8329065e4cac92986c71b4635f46ce8457261a36342b5c34708310cae0f8800080db4cac000924924a60cbc0268217093a023c39388130fc601b445f832b0ad6381a195c21700da22fc99580012492494c197804d093a023c391882f0eb60bf41958219045a2f32195c32b042e4cac000924924a60cbc026849d011e1c84416870f001200144d683cf00b12f36195821700da22fc17e800100122b363ce83cf135b07dc71f810f1b411e7699580012492494c197804d042e12740478723105e1ce4390882d0e1e00240f880590006009c01581251aee26b46624457809a115a195c21700da22fc17e932b00024924929832f009a1274047872510421e8c391882f0f5e1d6c39c817502f20cac3ce8e6b1a9a3ab47468341015617e4092821d081204fc116841b00d201f4671479d809a23cc3728e711d22354c1e18341099a0e7a195c17902ea085c03688bf05fa4cac000924924a60cbc026849d011e1c8c41787390dee0cac01280470092010c39788f30dca3a446a98dc7068602ac0cd80148e5f353468c8ce301560514092432b82f205d410b806d117e0bf499580012492494c197804d093a023c391882f0f5e1d6c39c832b032e087c99a82fd0f3a23cc1a18acc865705e40ba821700da22fc17e872f265600049249253065e013424e808f0e4620bc39c8023014a04ac19588f30a262b363728e908657085c03688bf05fa4cac000924924a60cbc026849d011e1c8c41787390e5e008c0528125027e4d2c3d7875b06563a34671834315991cbe10b806d117e4cac000924924a60cbc026849d011e1c8c41787af0eb61ce41ca86770d9219e400d833d06ae1cbc17e879d06562f340bc8d50979b0bf43648bcd030635464b18e8c979b0bf43648bcd12c6350a5e6c2fd265600049249253009a023c391882f0f5e1d6c39c80ab024a04fc9a580f719863644566c5f9043a01a4204479d85fa0e54363866f0d9219e42a2879d02ea139c47986e51aa63a442668513159523ce33c85450cde0e5427386c70d922b645678513099a350a45fc00124924cac3cfc213258635d23cec3290f3a04fc9a5879f02864c346d1479f99b2339c289840d8bf210323cec2fd0d9e1b343648129024a144c0078e9104321b9411688f3258a05b2397c06d265600049249253065e013410b849d011e1c9c40987e31c0e356c2b5cdf90dfe35f4389856b1c011c4e0009249261d1c1e36386e50a2624b237fc17502f234b470084cd0dca144c2aa449d84ce4cc2036c32f042e4cac000924924a601343638415083210b4913841b00da381c6f9826f08af0d9c047406d867a006c00f832f042e4cac000924924a60134133808f00da0d9c7388d6519a61b9417e802708ae4a440ba8d8c88af15141ca866f0d9219e427393291a790d9e390882d0e1e01341b3406da65600049249253065e0134133808f0e4220b4387806d02f239ac1b3c02d07860162036d32b00024924929832f009a099c0478721105a1e7438b86cf0d9a05b422b8d8d198600b41e1836700da127406a8dc488af099c197932b00024924929804d0dfe060c6b78e6b08ae338a37fc267065e4cac000924924a6013407b8d3d197a348c22bc02d25210cbe10b845708aa0cae7568179030622fc6d14217801218cc325821708aa112474b81790306365407b8d44842f0024319864b0c7218dc2d8800126564924929804d0d8e085c1958e051d36099c1e4808f0f3e1c94233882108361e8c20a83a106863a3a195c217001218cc32586390c6e16c499580012492494c02686c7079e1e7c38386ff06560e941d084cd067a0d0c20c8d4302ea3642195d2530d8e1b243d187a51042204c392872f011e099c6be8d5b1bf605d42338d2d083602ac266841501c637e4197832b0a262b6237fc04d0002492499592530c6e16c410b83cf0f3e0024319864b0c721c4c0bc8e010dfe3a5a389c707009a0004924932b24a618dc2d88217079e1e7c00486330c9618e46be8d950dff099c235808f0ac21cac3d486fe8e0f013400092492656494c31b85b1042e0f3c3cf86330c722b34383846b0ac21bfc3d188210e4a023c13387128dff013436383a5074212fc1a1855f0dfd1c1e1e78217001218cc32586370b624cac000924924a61c1a566c04d0002492499592530c6e16c410b83cf0f3e0024319864b0c724c84383cdfb04ce1c1a3cfc6c70f821f0c41087990f461cac1d0808f067a0d0c13384191bf1085e00486330c9618dc2d88001072a4cac92492530d9a19bc36486790f3e084c6b08d5b1ae635ac0bb8181030a0f3c6aa857d09ce348c6b78569099a1c1c10b8acc8f3f1e7c72c81770302368407b8d508f3f0024319864b0c7218dc2d8932b00024924929804d0d8e0f3c5e68e5f2446362472781751a7202ac26683a50f3e1e84416882f0f7e1ce4233846b0836158420a8e4b0a264abc0ca522380020b4c0bb921f8302485e6c280fd1a4d397e9b29360979b2f342a2818513812f360008bcd1cae0b4c0878e3a979b0f3c00486330c9618e431b85b1009a397c0c080f71799397e3638e4f0ad211ac3e088210f460e8419e834325c92f360c480012656061c475c2d304f3043c69a4009801209e470681770302) (ReplayFast.packedGroup 6 0x1c84391882d105e1efc39c875b04360494001800f0432087c11683671cfa3ab48ee933286cf4cac000924924a6013404787290fca2054390882d0e1e01b400486670cee1b2c364851306561b9413f81f1135a18e402c85a90c56178457043338d8e0ccc98b8e7d2672187a199c633266e192c73e844b1ced0cbe09f8001249201b408f8181042e099c17e932b24a60134363808f0e421c8c393882d105e204c3df875b0f2a086c1978e7d1d5a36748ee814102863a3468c8ce30bf24864116821c865f085c13382fd0a260cac372833286571b1c90a421b80da00240008633266e18e43258e7d1b1e3a0498d8e76842f1b1c7248e5723ba144c725411f9386144c700406da65600049249253009a085c197806d1aea356c2328269011d01b603682170002492436386c90656047c1b38ad708ae06146f78e5b043618a62fc8e4a88af1b1c195811f0d920d9c56b8ad908ae085c1ca932b0cee19bc0c382450c42174456a436788ae01b41b3818525964d921b3c32b08ae0cbc10b932b00024924929804d06ce18a4047436786ce0cae22b806d042e0e5400092490d8e19bc33c818902ee05e472f8def1cb6086c69c84e7099a392c2fc85131815047e08f845700da0cbc10b932b00024924929804d159a23ac047872f072a1b1c337867909ce061c195824491d7115c036932b000249249298723105e1ce409380ab1a7223ac6934acd88ae01b41978217265600049249253009a0d9c04786290e5f061437fcdef04d2396a314c00124924cac0c38619848a09a42aad2511af90d9e03683670a8a06144e0936486cf115c000932b030e0b4c90b80f708ae1b1c6a685131a8610641b383471a79115e036832f042e4cac000924924a6013406f81810c3637bc72d8269011e1c8c41787af04363334725421ba65600049249253065e013403682171cb637bc134808f0d8e10641b383471c8d047e0368217072a4cac000924924a60134363866f0cf2048c08f821b031205d40bb81791cbe34e42738def1cb613341348c0b0bf21862195c2691a5a38042668c0b0c52303a10dc21b030200041698279a42e03dc13c421b827e01b4197821700124cac000924924a601346f78e5b1b1209a40a08143011e3414667872325de48644178daf045a1bdc3ad821a80db0cbc10b8009265600049249253009a127404787230e4a1c9c417882110261ce43ad87a30fc601b4232832b02ea05e42aa84570dfe0494566800f015202ac10c8ceb045a07c49278d29046632f237fc17902ea0004924932b009a1b1c98382fd0dfe37ec6968e011bf20f242668419067a0e7a2aad2530d8e1b242aa8ad9025602ac9744555a60e0bf46968e010dca13342aa4457827e4cac000924924a60cbc0268217093a023c232832b02f205d4036872510421e8c391882f0eb61ce40048123159a115c66281f10e5e334c11682191a12066c6944cd38d9a1b1c365807700fa006c021841908751cbe33c866f072a139c364872f19ce020c65e4cc58cf219bc1ca84e70d92019c0a2872f1a42020c675445780024cac924925300120cbc10b849d009a023c232832b02ea05e4566845700da1c9441087a30e4620bc3ad86cd0d8e1b2c0f88cc51aa2488c6f98d09045a4864669856b0881342699580012492494c10c821d0336371c6e085f91b653316013806d198a0f341e48e94998b4cac000924924a60cbc0268217093a2f360478721105a1c3c02c4acd8cf219bc1ca84e70d92381c69680831c01119610b932b0d8e22fc20c8367068e3592195c06d265600049249253065e013410b849d011e1c9c40987e30656381c6fd8d7d08ca1c4c70086e50ad2154a195c32b265600049249253065e013410b849d011e1c8c417875b0e72002417e8125001e08641168acc88cb01b499580012492494c197804d042e12740478721105a1efc3638dfb1afa0f243898e010a2615a46fc84650f3b106c20a432ba65600049249253065e013410b849d011e1c8c417875b0e7204fc5e6832b1b8a1e7417e84570256003c05482191a1208b465dc04300ed1e766be814119f50cae5e6813f00da4cac000924924a60cbc0268217093a023c391882f0eb61ce40048cbb05fa0cac0958d13001e354410c822d00ee1e741e48cdc997704fc036932b00024924929832f009a085c24e808f0e4220b43df8dfb1afa0f240a18cc9007e01e420d818d08c92f3609f932b00024924929832f009a085c24e808f0e4620bc3ad800904e2048c1958d13179a00140158cbb1b4e33149a88218979b01b43668bcd0afa060c91c806d0d9a2f342be81830ac20004924932b24a6085c24e832f009a023c391882f0eb6048c004832b1a2604fc390882d0f7e354491180f71b2a330c1e48079083611925e6c00124924cac9298217093a0cbc026808f0e4620bc3ad812300120cac689813f179a060c7389239a4724c646935239828203dc6754e71a65600049249253244603dc6618d7d1ce235da911cd2d197a34a4738d2191cd7066c9ad4d13828635f46bb819b046608625e6c217065e4cac000924924a6013424e808f00da048c090813f0e4620bc3ad86f706521b3433386c70d9619e40c38bcd0282050c68980ad1aa237cc8e184b506de10640118441032e486400a822d068608646fc4d138d92344c6908d190ad21b9456e4df38d8e)) (q (ReplayFast.packedGroup 6 0x5d4363866f0cf20bf469c8e5b1c9617e427092b11ca509a60008009013602740368121010600440bc817702ea49243638def1a5a380470386e50436303c2638dfe843700440bc81750cde19e427041218c664cdc709864b1ced020e0048091013a01b4959801102f205dc0ba809b0002492433786c90cf2085c08f826905fa020c19581211d1a1b942708e8b098e2b3a090c01102f20024048809d02ea09a42898ea0810718cc99b821b1ced01b6008817902ee05d4004809d0122000492486c70cde1b2433c839509ce0484036827906660bf456b8acb15b20cdc2fc86e505a6020c6a643379d5a13346a943338cf219bc1ca84e70d8e395c69c8e5b1c9e333c26692270c52302a13cc6790cde0e5427386c71bde34b47008e07099a1b94607406d824219e400881790cde05d41ca84e702ee002404e809101360004924812904d209e417e808305a6144c0368e1e81070ccc0418ce3244e3a5a041c6c901050cce67392271d390b4e7488e8d0dca23ca036c00124920024048809d002205e4094817704f20bf40ba826901560484042932b24a60d0c2898ead0bf201b40f88dc084f3395c7278ccf0a2649ba134c465197a489c6a241299c0233246fd8513244e37e2090c679002205e43378175072a139c0bb8009013a026c00092490d8e1b2431992f1024204a413c864b25fe09a470f42798d8e1b247278e9705fa09a62668aca825300049248009013602743198121002205e40bb80910436393c17e81288437192c6658e1f244e4d72094c01102ea002431992f10cf205e4337839509ce027404880550d8e1b2474b8cdd1d36144c26683cf1d0e2ae420a843307e504866f5864b1bf50046004809900020044169921e8023002404c8091198602746ca92271b2200049248d7d0022368c2fc86c70d92362409082fd06822b5c6c683ff086e2b02090c00901320244661809d1b2a489c6c88001249235f40088da30bf2026c6c080852656494c6c4930d05fa36740c18d27015601b40f88d7680db0134015819b25da087a008c00901324d7c319400980024cac363806d0012359c8ee9337117d00260368009265600049249253009a0484008817502ee05e41348333011e1c8c41787390eb61ebc10d93370d8e086c8ee833702520e9c055812b05fa395c9388e4a8253354c0948e5a843735046fb8e49025302ac17e812a80230484036932b00024924929804d0d8e1b240088185030609a410d827906ce477420481290e7220bc39183fd011d04a6093812901560bf469c4279843600440c18185024201b436386c904f2102c20691dd07fb0ff451982fd15b22b5c3139324881b3a146c78759089a050c959440b84f2086c000806d00220614134818302420024995924924a60134363808f0e4620bc39c875b0f5e115c20591dd074e02ac09582fd258d0e9e69c8d43074e1032205ce4905fa187a13cc4090021086e0008011266e0d9a008c06d0002492410d801104d2060430c401184360004004806d06660484995924924a60134047801105a6060413c40118e4620bc3d7875b0e72494c363840b0252049c008849d05fa392472d91dd081a392a24ec72710261f8c6f78d7d1c02381c37285530aca37fa205c6c7027e0cdc22b849d1c9236248ee81410286392c6828ccf0bf200fc205841b00f1127636386c905fa187c56c8ad723ba1b9499944579b46396c90d82fd045a04ac0078218866f1b1c6f78e01065f381c10ec6e51689086e000800900da0ccc995924924a6013410d84570f8606043cc82690e56023a090c06d00124cac000924924a60134363812102ea05dc0bc821704d2047c199808f0e4e204c3ca821d065e4774195846505fa119c74686e5066e07dc996446785fa1b244b144659a9a144c6a1432b9d5a144c195432fa492047c17e8e851cfa35043728337058a07dc717421da6560004924925300da04840bb8269009a00240bc8333011e1c8441687bf0d8e18cc99b86390c963a0473e8e7707c2144c233879d1ce5048603680010d8e0cbc0c2818304d204841b391dd266e0ff407b821c87fb354c2298d4286cf060c1b3426987fa099c1348e49266e396a1fed2491bde37dc99b849c824304841978183030a01b499580012492494c02686c7011e1c8c41787390eb60ff48ee933708121194092800f0156087c92a8d5288cb0cbc20481850a8a0bf44e08d888813000492487131af90ff66a08df71c9202ac67a4121865e060c20484570242087637a8da282430004924806d0aaa00249959253009a050c090844d08a64acc23241218286023409081230d920cac90d8ce7088e100c1fe822d04963a74560821d1b8e49043ae862b90421bea2aac9c308a6381a204c32f03060614000924908ae102424e86fe88130cbc0c18457024604fc0368009265600049249253009a1b1c0478723105e1ce43ad87af0aaa187c8ee862b1b464d946c883a70bf2102410e841b00d208b403e8cc28c57048c09f818300124cac000924924a605040a180f719d632f497792228c3f04fc6c781410286343466b92ef243239ac6db4555800249242aa432f865e187c98e8d4c8c3f0cbc363851306ce47746c8846581ee350a1b3c06d06cd115e000806d266e0d9e4e38d8e865f0004004806d0666492408f932b24a601343638181042e0bf4133808f065e) (q (ReplayFast.packedGroup 6 0x1c8c4178739024a04fc3d0c27d19a51bfe0bc80010dfe0b241618c81040634d237fc19d00a218dc2d892e30d9a1b1c36586c904f2291c52181e70876100c3aa80430fca1ca404792bd15c51bee0bc80611bf635f46e48d2d088e028402882c90df5186e36786cd0d961b24220816d0dfe0bf413c871b059237746bd861b198d1c6e3648d271a8a186c65e46ff9bf635f46e48cc91a5a107c0a182c911b9047e33d866f04de0b949718121072a000436686cb0cf24d548db811f19ea0bf413c843b07d60d1427083b084df18cc36492a103064b8c0ba8121072a01844e1826f0c564d5c6f0819d00a2060c0ba86370b624b8c9b38d9d15d23a5a315c6cd0afa1b1c3648dfb1afa047c7008569150630cc1968ad08c37050c20f88ec866f1b342be80010d8e1b248db8cb1195632142b48ad084f31b1c3648a471486100451f426f83064b8c36681750afa19ec33780eb05ba080c00091b71962324417e86fe8243018493992ad0eb2374c0908e4b1b9e091472492df068616ec1378d39015609e42fc8def0aaa36646d78031002a1bdc41787230f42023c93680931cbd09e61378d390cf619bc1728dcf255a091472485bb0002326c33b85db198909be6e792ad048a39242dd866f0cee176c36786cd0d8e037c0ba861b1b12144c4d685f91bde1554980814302da24aa090c66f255a19dc2ed867b04de376474892a715264ab474892a70cde19dc2ed86cf0d9a1b1c0ba81831d1a1b940908c3d05fa048c6fc8943260205b2137d2ad1ba619bc33b85db0eb249cc03086cf0d9a19ec364871b05ca0cdc0bc87af04de08446cc9301044e08ac0b6822d032e09e44708dd71a5635ec30c8da5068602ac0a1803101260054315806a91c30b246a08d27197a16ec049931084f309e494f92a304f31b1c3648a45150a048c470426f8cde19dc2ed86c914f209bc6eb8dc91bca0bf42fc82788f5f19bc33b85db0d9e1b3436386c91bd2354c74282c91d6216e45228a85260e048c980816d11c10cde33d866f0e360b9495683368e3719bc95686770bb619ec0c1871b04060b749aa85131bc238ec16187ae95270b946a182c914b909be164826f05fa34b253cc6c915720ff617e83fc87ff000464882fd07fd0e9e365864f0d9a110468983a714e233d4164872f1bba18ec6f24a7194e22a64310861515390e9e6f482c90d8e3a741d3832b083e29b2538c6c7150a2a4c2008a70866f341433786770bb61b1c19b8de91bae37846f285130b6a2a1219bc6790cde139c36387af150a29e495183371d091ebe2898ead2546333238dc66f0cee176c00086c7191a32e465191b70f5e32c2315c62b0e35344e36586cd08821b1c36484651a8a32f420f8abd17720cb45364d0da51e01ba684c7e50e62038a682d35519eb144c23282c91bc133166628a9284df1b241648d411aa62afc13743ff80021b246468c8107fe32e2675c6c71c02047c66bc6e5150d2ae670386770cde37dc2ed8ab9199b1b8454b4cc5858e080c7144c439a560b0c69a48158cf619bc17280010d8e1b246468c81193646dc40a4c3f8286339a607cead0d9a15f46078e9c881b17e42064c3b88ce3ab2607c6c70d920bf43958ad10ad2368a605d2db0f252bae10182dc95d302849884ae79d0e02846c84ae59c9e02846c44ae3800232140508caa95c318ec54a49c39386099c1328dce9387270c6f74ad9858200049aa91b704062b5c2898de1058638ea56bcdd9058638c2095c219001e06740958dd90a26378256ad2dd0c5d2b3e22793371c912afe55f8d52959b38546f585f91c492b2e23986568df34cfc37c8dea9587195c3174ac18ac635b24e3c66f0cee0e542ed8e011572271a55fc5f91a592ae670385bb1b91271e7038dc91a5a1b941648a96938709ac6e449c1a45e1c3a4d6cdcf048a1b1c33b866f0bb639242dd8c3892c748ec3d048f38462259a475c63d188522fe2e98c3c902b0bf41648a428fc71b1c32086e518851ebe37285bb18791e7636592c08e5f1b1c6218c3f0c4230ea395c6c70d920bf43728ad88e271b1c3648e7d1c023ab48ee82fd26263a3237fc6c70d922b64568854b15951bee92c808e8deb050c38346298d8e112c223926a8c3f01340478721105a1c3c02c8005262118666e49301198d155666793011bdd001e04787210e4a20b4410870f0f46001c1cf449d8c96160222bc6c70831113631c86c915d61874205440d88162bac30e8ae888171b249448ae488131b343658067083e11043648ac11586188455f43ff85920ff62fc8a46874f381c9808ce686cf11c432b4007800e01621a0c19726210cce19980091bed0cce1ca844f001237e216cc26104d6372a169c62115d109e62da8ae284df16ec571426984de1ec2122c2451cb5086e4a589470c2a250a090ce910cee19bc36485db254e2b9a041ccd904ae01b611888bc80230b642eb40098cee19bc92492a480034cac004809b012202740008d5d197e35ac91392e3117d0006004809d0122026c00086c70d9200440bb817900da4acc041812104d2086c72b8e8d1d5a0bf4989421b84d2020c0048091013a01b4959801102ee1b1c364827915ae2b6410d86e50c51086e04186c90d8e09e40008009013602740368121002205d46a9821b1596131c753427984d20004004809b013a01b4090808301224acc008817902ee) (ReplayFast.packedGroup 6 0x3604985840d19950ffe16c8deb1b9235f46968051013e0b248eb412b8d9e1b2c12b8001192204ac64a4129823e1b2c1ff82fd0cae04a46f086198a2610221ffcdc902520482195c0a30896023a041cdf91c2a1b3c36586c9010509be17e811f05b2018436786c70d961b2412b832b04de08c404a8967107a25a428984031bc2023c0ce92968657000436386c9236e23cc63c421785fa1b1c0bc80010d9e1b2c3648679192a387c289821b0402094c6d589670466332c01b807b249e01748d5878719fe384470d84a3158904ae00086c900da31e2094c051023e0b6403086c9042e0cac09482fd07fe10242898d9d013e2ac4201808f0e461c9c41788130e721d6c3ca812b269e08bc1618dc1040238ea1ffc0370cce1b1c33b86cb0d92387c289821b2356080470885ad1b56388c2cd8ad2825300dc033845b05b201846f58d7d1c0204a404f935508a2023c1608725104201743a883ed25290cae36786cd0d961b2412b816d06560bf41ff84090a2601b467144098d8e1b2455443ff8d8e1b246c08ccb1c3e050c28988ee86571b1c6648d7d1c0209e60a1851311f9085e00086c70d9232448db82fd1551061e36786cd0d8e1b2c36482570882061c17e826f042e385c74b82310a26259a137c6cf0d96095c36386c91996338c28989670e5a080410dc67b0cde0b749aa42178d8e1b2420f8965157a08c42898e1e830f1b3c36582570d8e19ec33786c91bd633247008dfb0a26107c4c58abd17721cb4196820105ba29b2090c6cd0afa1b1c6be8e011bf6144c2b48b38823f19ec33786c90cf2047c6b08d691ab20194028826b02421e7c6ba8d992602089c2298d57197e08b401881871a1a024c9ac8d550a8a1b940ba82e51a4635b427082c9098e2a020c3c0011906106c210841f1aca35ac1f7827d08f104866ac826b00a235a403286c925c618dc6b585b1088e0484980822b197e065c13741219ad24b8c6b584470c6e16c49568d590002320c33d86770cf2048404b80a1197e355401b832b02ea0ffa090c26b00a24c5208fc0010cee19bc36480610242047c64d8dcf00a24b7c0c38dd3048a28cc10b8def0aaa08ac01085d31cb246b42db826f1c9d085e08f8187048a373c72580011936048433d86770cde17e410b82e51a72174c72c82030b6e4ad47144217848a373c1ca86c70cee19bc0c182170ba639642db8c38830f1b2431992a1023e392c9718e4f088e18dc2d88dcf25be014403089c3030e05e45729310830f270c08f821b0c6e16c49718e4f1b9e392c0008c9b024219ec33b8679030e09e4667803706560ffe0ae805d03fe02e41d581ad00450cae31992e30f4109e622392df00a20184137c0972621086e08f8e4b25c6393c22386330c6e16c403086c902ea2b949508dcf25be01444e19310823f0484000867b0cee19bc364811f0436329c6ec8e9104de0b946a182c904f237e411580210ba63a3c8d685b70dfe2b8474342799d2219dc33786c905fa293452386210ba62912137c11f04363a440008ca70d9e1b340ba81830f26364474686e504de0bf46fc930119b205b4101814315ae236a137c001194e1b24526820315ad086e08f8dd302421b3c366867b0cee19bc364826f05ca0cac0bc82791b324c04115816d0042086c389806100021b1c6468c81197232146448c7900a20b2422980310286024c47192910802237a10dc2790d9e1b341958179260205b46cc82110cf619bc13782e5023e199c33b86cb0882193c2e985a90d7a0e9c538821b0e360b246ee84090c31086e36786cd02da0cb410d812326a90e9e365864f1d3a339c758841f178d09e619581790cf619bc13782e5023e374c09083ff04f20fb41d386f5806e01721d3c67b0cde0b9436786cd0d9205b41d382fd0dea17e455846f58d9237a46d18ce71aa60b24206c14311b10e9e7038dc9199234b46be82c902861b84473427987fe19dc33786cb0d92193c2e983a705fa103433b866f0ba61b2c32786cd0d9237a46a98eb10592291413c8a49087617941f58a3c874f381c6e486fb0b6e3812195c67b0cde09bc172811f02420e5433b86c906560844980822b00420e9c37a87138ba646b237ac0010d8e32346408cb9236e32c41648cd6874f0e5433b866f0ba60e9a195c32b05fa34143d7432b9c0e372469682c919d509be08f8121072a1b240ba818304de18ac1f6928500ba006401b822b0d8e1b2437a82fd06561c4c39588ef187e368a195c6c90a260cac6ce8ce30bf2050c47847af8d8e1b245238a430bf20caa37ace07199235f437a8e008c57000436786cd197246dc6588c850e563244980816d0c371bd463c426f830605d408f8121072a1b3c36686cb0c361e4c3159301088205b456c826e8c5718ac61d85130e56303a3c9c67b0cde2baa30dc6cd0afa00043638cb9236e32c46558c850dca15a4619411f8242018497186370c6616c431c811f1bb23a3c028826b0c36350c16486ff033a079c3a888210f264d3a37fc6c9254237e2314c2c9015609ac02886c70d920bf40ce8a43149a079c2a78d090ea9186e743839502ea060c6c88ae71d1a18a40478721105a1efc99083dd1d15047e31986c92542047a137d35504f2048c46d411f8cf619bc13782e50c6e16c431992e3024201844e1811f02f2186c37d82fd0dfe34ac6ee8d7b009e02ac22380a1011e))))) (q (q (q (ReplayFast.packedGroup 6 0x86c094800903f20cba1a0c4e30abd0cde1d684e2865f49240c34129801200041348009025218dc2d886330c724cdc971924924a61b1c1978df91d0e2b9c7398e8f04ce014c22483c7011e1c84392882d10421efc3d1846b268e0e92197c0090c6e16c499b92e32492494c0fc82d286570cac6ca809719850cae050809319b90b4e0008c9115c632ac6518cb504ce111c0298343078e49ea094c009000204a4134c1f9193504a600480010252086e0fc8ca68253002409481f90c5506460c882171c0106462898191042f0bf420641918d8e0cba094c00924924b8c0fc800119220bf419b4009825205e4004411f8b6e4c42004c129001235640288d6900ca047c6b082d90cf619bc6b781911aea1b9410b821b05ba09a46af421b9aea35740008c830cce19dc365820107fa355c3288d730b52359431e859b18c1085e6ba8d6900ca357410986cb0ca635ac3f180a3065619042008721105a1efc5608468832335bc6ac8d610cf619bc33c821703220b746af821b058629942a78a5504f305d427041919ab235746b792670002320c16c82011aae064404a8cbf006e01741f692ac832306640c842179ade499c6b08d5900a20b646ae800119061b2c6b580a306561c944108751042e08046ab865703324c442d8862e842f35646b08d5f05864b62094c0091ab201446b48065023e358416c8d5d04261b246aa809f02521e7c6ba8453011e1c84416876b118209ec1168615068208a2094c09f1ac2356402882130252100c9aa82c123ad04a603281290c7218ca094c09f00a21ec2004c11f0252392c10b817904f205e4004419180a20642004cdcf00c2395c2288513001238a433785130cce1b1c72986c11cb21ae45a140098002326c33386770d961b2410082d307fa391c2d6840b001208ac1f6862780320172205cdaf1c1a1b3c36386cb1bde094c11789ab0b3639621fec03d23550b4e7068001193608046d7819904be01443658e4f01464c442d88ac2842f04a408f8217048a383433b866f0d9619442e992651cb109e672b8513048a383433b866f0d9619442e98e590c7a1cba10bce0d1b12373c96f809f042d06469a29310825306440bc812884d30b0c532406d8d9237ec0368cdc843b1b2410e832d05a6102a10eca950c422a62094c129023e08747488e8d0dca3a4470a8dd90cee19bc3658278843b0644094811f07fa087413486770cde1b2c32885d324ca3aaa134c6770cde1b2c13443fd8cf619bc756851326aa05d417242798ca2174c747863d0b6e31aa134c6510ba61b1c28986e50e5e310430a8c3c843b389470f85130dca38946e586c70cee19bc92e88be832304a408f82d900c219ec33786c9043a376470a8e911b22014404f81911d1a060c1728d4325ae0b2451d8a6505fa189c30b8df926e2495a10ec11f025219ec33786c9043a060c17283fd044e09a46bd8da304f2349a134c22d0cf619bc172935505b20184134809f25ae100c37d86291a56013c31f92568df737a4314c051118109a633d866f05ca372c712930b04d10ff633d866f05ca0b64364821f0c5235ec6be8da31a4e0b241fe4629a6aa018404f92d708062afc027808f0e4e204c3ca86290bf209e46e446299bd2381c164934e843f1b2456692ff1561087608f8129043a389410f8e1e881b1b1c3648aa91562144c2fc8eac8323364474880610d8e1b2498b86e5011e2d1455b8721024620b43a381910aca3a2a13cc2c904d31b84532421d823e04a413c821d081a09a46f4821f1bc1103636386cb1b46367428986e50ca223ac6d04269806e103404f821f0c524a4c229805100c23a5c32082688c5319dc33785db1cfa16ec3708b62881b027c02882d900c23ab498b8513011e086c9aa8725058220843a8820103be06646e3421d80021b1c65c91b7043a32c213cc6cf0d9a05b413c86cf0d9a05b4206867b0cde368c6ce85130e0e086c9aa8dc505ca00e405682f101a509e613c821f19c6050c370890a84f31b1c756827919cd186e0a188fc881b000465c8c850c3632c21ffc05103c109be36786cb0d9248d4113421f8d8e4d4a10cc6ed1215061e00086c9197232442fc82fd156104a6365811f02521b241158187032e008416c867b0cee19bc33c817502f218dc31982e50b62086432b85d709c2469a10cc17902ea00046468cb1190201440f080ab059235220c3c11f0d9604a4364822b032e006433b866f0c6e18cc0c3840d00023234954821780a24daa0c3c019000219dc33786cb081a3252094c11f0cf619bc31b85b1025237646fc818702ea05e41728d430c523a320c3cdf9033a014470a8d91013e4daa094c6330c6e047c33d86770cde1b2c094817502f20b940c382170df6205210bc17902ea16c416c8dc91c0234b402880ab059235240f24187823e08641378815042e061a10cc6cf0d96095c33d866f05ca00043638c911bd637247008d2d0a260b2410d895904021cb2094c6330c6e047c33d86770cde1b2c094818305ca086410f82fd07fe1bee01b840d8cae4a4c2eb43ff80021b246468c81059228ea10fc18307fd0866367811f0cf619bc31b86330252060c17293550b620b6403086cd0d961b2412b816d07fe0bf4206821900da331a10cc05124d2067402887550ea21f9441087290eba087c10c840304623194047440d8cf619bc17286c91b96) (ReplayFast.packedGroup 6 0x22246a09337157d06460bd8001190232140c880ef18f906460008c91192a1b3c36592c918f2095c118817f13021b8c6584083801204740008083259a07e464d8173010649240008ca7192206442fc8cb8843b007c1c84033806600520c8c06524924cdc971934505a5020e00481730105061e364822a823f061c6214083801205ec094811d042600040418a2b1936392c6e78d8900ca080c0ff8e291b5e3964163819903220844914855504fa024c56a8dd3048a28cc08f419180ca373c4e18def243a17e43aa82450fca4b8c3948e4f15ca2902041c009023a05ec33d866f05ca084c36786cd0cce1b1c33b86c90106099c6e9832f040607fc15b85d3032248a4980822b04fa00740cb813d02fe05c413481290d9a1b2c220832b025637647488ad719b23a3410e805f26120cd2095c12b26a90646333800902f619ec33782e50106080c13386cf03fe0adc0c8821f065e02bc134c6cd0cce19e41fe84b501b1087e197811d042605ec337867900ba0fb427183410d8e2afc134846d0abe0a7c2fc8d2101e6390a0c8c6cf1ba6002408e817b0cf619bc17282130d96087c12c92c903220d067188d4301e6343a0c8c065157e0d0c0c885f9247e368a199c0af00450cbe01c86cf0d9a1b1c36492e6853f271c6fb421d8c2e0872134d355157e100452882c91b9217e46f44267801205ec33d866f05ca020c971820303fe2b5413e9229043f002408e817b0cf619bc17282130d92270c10f8df915ae085a10fc6770cf606b49aa817b0252047410986cd0d96019420184050802064410f818714a2110421d92c9006e099c0ce921d0eaa1f94394870100ba0da401180a5002a09a467880331aed09a696780f91c69099e67c80f31b99087e3648d2b1a6a0b0c10bca3b042a25520c8c6770cce1b2c2d4866f0d7e04a46e48d7d1a5a37ec6d38e05059202840cc931114c6177c52d412b880204ac5288187858a0b246e6412b9a5634d41618a508253013c0288d2a81070474109817b00021b1c6468ca7190a3204028826b00ca0b240368cb908a617e464892291b324c041168c8918f2024c0188d0d080205fc54386e5196101b6032805100021b249718cab15c6111c047872510421d449a281e7032e06741158c908013000436786cb001249240368d611ad2320c6ad879f266e359c22780831aba04a40fa81791aae094c6b7822f0dc62602094cd5d266e359c0298d612492356c13380011906494c6aa809f03ea4b44460408380da002400081f9190501b6004924900021b3c36386cb00da020c64d8e4b1bde04a470681f51b5e094c11789750a2605e472b4129800209a2041c06d0012492436786cb010604a417e812b03ea094c0c88179030d06463648e15032236ea0c3c2fd030e186410b421b845e36b210bc6c91b8206461178960830f186470f412b82520bf403686c70d922aa400091c48253002492480830df201b492980010d9e199c33d866f0d9632446f58df903f607d435f8ded04a6369c15b8129249e33ec14f927713e504a63638cc90e5a02544be8975107e100c4604083801201b404181f905fa00042048179236d020e0049249000207e4648406d80124924929812900da392c6f78083048a17e412292491bde38340008c9b0d9e1b2c0fa86511cb236bc129863d045e2722041ce0d1b12027c92486f9266e2b3c72480530c6618e43d8406d8252002492480010d961b240368ca71bf2020c17e8ab7156204ac74886170ca22aca095c03724921b3c365879d0c66086c090c1f504a501b6367812900124924365812b030e01b4090819107da07d4129840b2492119c10b4191801204a4367812b030e01b409082fd0666492437c86cd0cce1b1c33d866f0d9619e43ac821f03f607d40c882b704a601ec945843702d60cbc23684b506820362197c6cf001204a492486f90256061c0908759043e1b2c0fa82530815087e17e924924a619dc33781f50ba2103419782178d9e1b2c12b86c91c4a1cb445e4121a4921be492986cb1bd6381c6be8453013e1944702863d111a1ec2036c187001204a4367812b24921be43658121042e0bf419981fb03ea094c1d38343043e01b21a1c44708a63a7210fc6cd0d9601ec95e843a80db00249248129030e085c17e86cd0d8e1b2c364844100da21cc43b840110dd01b636786cb00124924094812b03ea094c0c382170df2494c1a1821f08ce48c403643a78cf61b3c33382b70d96094c33786bf0666494c33b87590ba210341d386cf0d9a1b1c33786cb0cf201ec945843b02d64a141ba80d90b020d060568340874f19dc33386cb0b521b3422083a7065f0d0c2fc844c842f1b2c3298deb1c0e37ec32086e116d9048610b8120830f002409486cf0256492437c92530d964cdc0c386330c6e18e419782fd066607b40fa935504a61034234821b06870d0c3148d81012a330a314c09f0126332a10dc21b00f511a620192d2881b1b24434440ba50a4a2a1a1c08f0e4220b438b83431b0236ac6658143006208cc03543438e5a495a199c6cd0d8e1b2c3648039006e4a0c01e8dc5088623bc478840111d90cbe6f58d7d066637dc04f80530f61086e945846f2509061e094879c8257492400086c70d92324409582fd030e4cdc5588aa90f3a18cc6518401154632d4237843715420f0464f41298012000413480090002)) (q (ReplayFast.packedGroup 6 0x1e8630784428f3f1a0c0d180230b1e075a3cec4930a62155c1b4479b868a136c1d84799898e038a3cbc5c30b921a0a3cac5970d051e4e36c864e8f23150436e4785835a46521a8c351069e1a0a3bfc323056d1db629d843a8ed30b8c1c5476589160c523aec6c30eb71f7428a47598c9618d23aac4830a291ce639c81e28ea30a2415b474d808a02b415980d28e97193436e47498b0a16823a3c0d501ba02c415b474589161e1a3a1c04907151ce693a83a48e6f460422c917c8e5f0a1417f472d868a0e2a395c02107191ca634286dc8e4f097c2db863d23b20ffa0b3c4cd01c5059603b807b02c605940b34725868a0ee2391c53f0db91c860d181d684ab1a2c34282f884a3095436c82508e3f02cc3c3471b88de195a0b0c16100ed1c5e00e80b50572075a2d7c5af08d11c4e1a2838c8e0f0d141c742e386960d2434142db85b619d4171470580be3432381c05126211c06029870289bf137c27046ff80c64bea37dc545114109ee130827a8df31a148e546f787be474a02cc04d00b10496030812483bf01440ef406f80be01ba093c061024d0e8e02983a28743014c1d0406b80be01aa1cfc053073d0e9602983a483c701440f141e780a2079a0f2c05103c9038e02780e282431a1409046c3904e2072360c8270ff51afe41387d48d7b209c3c24667904e1fba331c8310f6918fe416929c8c5f1e6c3c8462b8f361dfa314c79b0ed1186e3cd87448c331fa43f045af8fd21f5a2d6c7e90f9916ae3f487ba8b531fa43d645a78fd21d0a2aac8171019154640b87fc8a5f205c3dc452d902e1eaa295c8170fe1119e41a84668a5320d44034527906a1fda25ec799100912ee3cc87e689731e643e144b78fca200a232c82f08c912d6417874888d3207c33144679032198a00ac7050029119637b801488a7010c9a5444d8a82481a223c6a5242110e634286c2881b01148f0440b8d0e16a215dc68b05750af634582bc86271b2418944098d1212da202c6c70a51100e363852a874f1b1c29643698d8e149a1a1c6870b4d0d0634385ae866b1a1c2d5432f8d0e16b2195c68909790c6634484b8862b1a2425a43118d1212ea15cc68b05710afe34582be856f1a2c15b42d98d920c6216ac6c906290b4e3648310858f1b1c297403387f600ca14fc6a323f109ce34591cc84df0d341d84269800232e2133c001195d09160008ca6843f000464c421b8002325210bc0011921084e0008c8483c3000463c41918002326a0b4c0011969059e21c86dc8257205c3b2412982d21b6c0b341218d4a1af208fc0510eba07843ad40938fca1e5a047c26b00a2302c9a74033801205f400486c90676002433d866f257e080c019406d88de10ea019c2c1006600240c280010d8e46dc59f4033806600240c2817700ca01b46cc9301245208b41018001190632148db8c8918f202ac0188143012601ac0938717010720b439b406d801205dc1018001191a324413285f900da32e2019c009030a05dc16a81290d8e34ac6918d270e3e35342328451010600cc59f408380120b540c28d2308ca05dc69386cf0d9a1b1c980816d0c3632f2019c0651a5a2afc13292e30c6e35142d880a12442079a004c0010d9e19ec33786cb0d92002408e817b0106023c16f82130066329c6a1932d1476047c9248df9042a04844aa411f801200cc08f81731b21047e01980831c2a023c6ec867b0cde00240bd82df1a864cb47258a650d9228ec433804f04c24d5408e8213013e047c6fc9229045a497c2a8817f1d19047e90e8215080d00ce004817300ca002408e867b0cde05ec04782df0426020c0c88033145636247148e0d009e047c6e7924903ea1be46f78daf0bf208bc1228acf24bd047e08e8a2b009e019410986c70d920b1c12f8a571476100c92f822d042a48a46f740338012020c047819100ca047433d866f02f60b7c10986cf0d964d542018401006649240fa86f904a6047c10b812b1b0a35dc6be82c5045e2552095c04f0df2047433d866f02f60b7c109826f259204aa10bc6c91c1637ac16282168257013c04f82d311820b1410d932e823f01940bd821f04cd00ce004811d0cf619bc0bd808f05be084c04193550806064403286c90252047c16c812b006605fc1348273053e0cac91982d2865736140798cf085a71b2404f88c1147608540778cfa853f002436686cb259211041fe844284e7387c3718a6484d305ec6938d31013e4baa047c00902e60024041808f0002329c0fd8dd9040236ec0cc8e4b05b205ec6a1804f0592077c3a6882d0ed619ec33782e51c2a047410986c91b22027c51d8273042a08b495c408f832207ec1008173011d0786410882f0e961d443b681b503c2177413b408f82f604a403280331b9e36247068e591b5e097c04f819902fe395c99193110b6216dc31b8244806705ec094867b0cde0b94032811d04260b649aa8403080a100413382691b0235ec6bb82c926864c7c3aa87e50e521c040478095267a029c019426985b205ec094826f259209a404f88c1045a48a414f426f8c5209bc169872d11810b4e6658dab1bd608cc0188d0c853f03bc731822f19f509a60778cfe84cf05ec6938d311a52027c460822d045e48a4696419180ca0474109817b000219ec3378c9b192a32040b98261009e4aa40c89229249208b417288c108064d5210fd24900a6) (q (ReplayFast.packedGroup 6 0x218a41dc8610c0a217c3e6880f0b56019402f860710b210a4304883b00c62044314885b0b3608da42dc60510be21843e6880b0cce161c30388590b3a203c30c86d700c201941ac836510b6217418a4d758ce647e2432c6eb10c9217623f848d0a3621726b9c67f0bad35be34082e08e030a2c18d8312800b00143804d6d86ca271a6b5c4ed0902134a6b3c5390811359634e86930d3231b26b0c10d1d75357e35686ab0769315e2f585e50bde315a5cccb93173218545cf4b938c3a185c5c94cf199e2476a682c2ef13bd1bde6788f210dee3c92678cd0519e12e5e35684db05c12e262ee85eb0bd22e5a520cb8f14822e226aec48d0809356634182e31aaf16540114cf98a7a0c9467c419f833e07ba6aacfd71d7e07fc7e14d5384c2028c32291ba9aa33b1407e8fb09a9b0184055922a9a9313bc27a84fb17d9351629f83109a87120c2524d418e9e0ffa182c30523c534f6339868105c934e60fe840a9a6b0f6c72e4d318a6a1102232c063033a1192695c6ad05c934a62a0881c9a4f19f41884ce38d76338c1f3406f846a01ba0efc19903bd348e3e7862b054d34861e583d71e1934660bb80089a27344c8ad83e322bd344e1ec83db22e5343e6868e7907b23972686c3c3079e0f348b24d0983660a9c56685a29a0b0f341e783c9230533fe132925a99f73c641df8f1299f3182436e4cf59e2e3c441e08f24848b32b41e58ca0806700cc12242b185621b72678ccf107be0f848b94cf1a2da0f8c8b7470b8e161aea675c58d0815339e33e867109c5338e2d4882a8bb31ddc15345d58bb219c42ea4cdd81ee3ec264fc199193d33660d985a28f5b181c2094005802600143d64cd78b1616ba669c6050685333e2c2859c999b183436e4ccb90de23c2663d34d04ed331686f84c9203d330e76381011db132fe07c8eba997b03bc7644cb99972043c07b81031f5932e665c8fbb01fa3eaa65cc0f10212402265ac0f7211532c665890e121b616d48714cb1996245dc2db9178996316e42dd918c995f1ddc1514cab86361b72653c5370db9328e2c685d68b5f1a742d7920c993f097c38147018e020ffa4b4c67d0d0206b23afc22b044a0a4439ec31d06251cee0cc826d07fd1c7606c80d30dff150418a4127803600848ca831880d70d1c208400f81520514093400385fa08c403581250006003c4b4406b8e7a1cec3af871d0dfe00140354c9b863e46824b4c25d12d1038e05580e299330d543414c95808e0fdc1c64c91847e32360d3822499130d542094c85832630fa641c5550fbd32061fd85fa923b320405e80c11239320646980bf14212ba60348ae898fb122c63cc6ad0d0531ae1dc83f498cb123c1c64c438d4e0bd48fe4c4186c62a4e2c3859c8cb71ab427046598cb2196c5494c3f8a7a15f261dc3610bda167261cc6d90dae30ce0b6816b181f00fc03d4c0b8b1a0d0a5e3c5ab0fe52ee635684dc9143161c45085fa971b14a42fd4aeb86da0dfc0114ae9829e47fc255421d802e0872573c04300fd2b962c3859f10df21bc3fa4ae38f8a1f442684ae1817e2ae256cc5e10b392b5e236858095ab11a4569c5ad09492b462d68468959f181436e4acd8a561dea562c283017a0a8a561c28305450cde3548336958314e440e4abf8b0e167a55ec6a124012ae624084ef094d2a6620086009527129c543c2a30c561f3a541c5550f1d050654181411f7a05147b14a8395064142542c493074d2a0e7da81471eb505060a081431e712a0635291fc94f3010c03d4a71835206ac3414a6d80f60c9403c4a498826106429a80dc948f09ac93f44d989b20d3c1dc403b80760172522c6e916c5290e2f685e9172929062f185e70bbe2e3251fc6ef0dd22e8a51eca3316de1bac5b54a338dde28ae3748b6c93930ea401147bf8a7a122c3df49c78b0e168220fc41f083a3cea4e1c7c9101527067a180ff1e5126b681f90410b6e406a4d5c22f25ed25a611889689317011406c496980d64bcc97b495980622562053c0a701563caa4b3c049004525962c986ab0d05256620f823500de1c6413b492b85120c8c15c48f3861e088a3dcc6a705e647f2215c06908561ee40a648f18b0a167a477c48109d2129a476c5270fd523ae29e857a91c714e436e48e18a720c5246fc6a723f90376249840481af037400b80d691bb12343c348d9891a0c5245fc34d076522f633791f891431674333880a91130a9432f85a09007181432b41bf8b2206fc2054393900610a21c4c38900360e4a43bd1f910e719c4205486f8c560a82434c533091a102241fc7c70fda167432e84a4907b123418841d183a20af241ac6ad05bd20c62458318905f0dec195482d82f215e2413c4730b0120862aa8600903f19f4205834300920d241c5481d8916102240cc2890575205e2948760902b0e041974813a40a0c02406c45b0af117fe30b85fe900f1f243c648058a6e1ff2401c5290f651ff609a84048ff70dec8f747f78b22008a3f8c0cd06211fbe2c8858f00451fa624683688fcf0c7436e47e5819e0af23f1c0c302991f8631482368faf072c15b47d5850a0c0a3e6c06500c61f0e2c386008f7f033c20447bb8906146a3dcc52f0e811e9e02887a724f2489493f800b07fd1ed636c86db08751ec629a83a68f5f105420c834723811eb61d089c100b11eae016809b07b601623d1c03700f1) (ReplayFast.packedGroup 6 0x18bc382c9f10dd627d2317c47102e615f22ffca390dd628d2292c7050dd61bbc51c402f805e047429a86c707f604e429286870dba08f412189e90c5e17fa410c7d510421e3a2ffc21116962aac3ea878f0aaa2d342ff8b508c5f195c21683408a4b05f41fd8525042204740bd89a110862d2c3178c4d0dd2312a317c5870c02204431787d515ba1ba456d485b8dde2d3241dc27d04f5149636385350a4a216c34286dd047a20ec351921290b72d343758b509087277450c8a1b0b0e1804408862f06060a0414389d505ca1a9c421485389fa13fc5c748399a4612b2017c02f0ec71bb4593418f964e1ba4592402f827226840d3802f028e05f40bd85250a6a103c363822d0ec620e433291d10dba08f40b9885110b6214c0c786f11211218e3748b5a90b71a9442d8219031f030c7e08fd11ffe3fa47ec8ff7031e014413584551181216e27e84e915e9214637689f49073069c0a3817b0a4a1b1c41d885110a6216c36a883890b71b1c36e80c11a29214e26f809690a31d0441dc685107329c4115476388de1bcc3768b6c8e0b28dc3748a34834f0064115402f8a6a1b1c01786870dba08f441c4147815e036a04bc4fd09fe13a45bf402f907614d422281390d8e106c017823d081e0e3c13d8762805f05f40bd822d0dba1a14382885b045600740d380db02e62144429802f012e051c49086e9123d216e115801d01b605cc06088528e0b1b7411686650cda05f40bd822b003a069c06d82e502e6214c428802f012e051c46b88cb11920cb472685691ca9025e6c98d9b1b0e34946bc80970896013c135870490a7345c688856919dd214666d8ce10ad2330241dc535047e10c4123807310761b1c11686dd0d0a04e4421885117da1ba45f748518d0a21440be822b003a069c0b980db19ee33bc68b8d111a0633f4028826b0142112c4604851818624cc423c6e91269210e50e88418dd2287a41dc23f1073195c3b1c6330ec51dce34386dc8ec71bb4379865316d91d8627e84ff13fd1d064f9871b8dd227d2001c26100051c5e05687168df7014452346198d2635aa037c03100dd119602884648c23343468944b98d1231f2187c5df148509ee303871a84ef037c37d424d813e09ea120c5dd11e1054e03080651ad2018c95d8d5a811722a443a88ab10ba2a0c3e640898c12181c42984150826205c00d807e81031f8441d876308360184032805f00c6210c3b08153049a3e8c7bf8f5d0c3202044288611108e1e3c42e8879061e3e3c37188b88103017c03180651efe1d8c040808b011208b4306824111623e143e68277101e1dcc2d584b90852109c1b0846b0ac63e8230cc153049a017c032860900c63dfc41d861923ca3dd230cc6050c122102126c83b0fc2210c3b0876308361b5c03080650c3209344288611108e1d043c787df10ba21e442d88390ffa205c45384170f760d1c1a98315113d216e030805f029a030c05d889f108b1054209848d068e0c42126c15300c6017c03086d710761d8c20d88430fc2186412687fd1eb204c420a47fd882a104c01083530ffa08a2126c24d10761d8c20d884502a620ec3f088430c321d8c20d885a90c3080c32a485b80be018c0308f590c0a1b5c20a84130a4a008400f834703ae3df47b68f8301a6166c79983111239093641d87e1108618643b1841b04930894010841282a720ec3f0884310c21d841248763083601ec01f803700fa0184032806310b6415c77a8fd302a6040c83c42498ec60204045808900ca017c031822d0c1a18241268249116243e487287cd101e09dc2d587730852109c25c836108d6158c87b486190761f8442187630836186442fc07b108b006c20948178db21b5c3b3c135080a1a048ea46198ec21d8c032805f0c1a182445887cd101e16ac213845b109a22b4032805f0c12183445887cd101e16ac21385670c311d863b186d700ca017c03188b7108a181445781b3046e1d843b387d90b5610a4213835906ca116c44e884d11560c54245848d102d217603080630fa9213636b857890871f8441d87630dae0184032805f00c6151442188b7108a181445781b3046e1d843b387d90b56146421488a506b20d9446c889c90872134421806100ca018c0bf9056908720ec3b187e10a8a1864426885d00be0194030817f1eb92106421884090bb1d8c42dc41b10a701ec427c0190449213641d87e10ec6151430c841b00c2017c0318413082a008400d8523044a01ec7ac484780ca017c031812b0a5e155411b84290c0206bc1ac85830669186636b806100ca017c306860911621f3440785ab0c3210a428c835906ca229c46c889e908b22dc304884e908706cc442481780ca228c8c888a48fc31bac44947638ec6182c43d47638ec6225430388b10dd622ca3b1c05f00c61d8c42188170c0e22dc42887cd03661f8440848179086017c03188450366225c11b88170f99210e304860f11311d8e42187630c1e21ea421c06300be06cc11b87610a521f3444547638ec6210c422884f0f9a202c40787c90c32211c377885290930a4416e4847909a211c090884910ab030455c484d80c201943c3847f091a146c42647638ec61bac42a860f11351d8e2f5806100ca017c03181b3046e1d8c3b087790cce1f64294859f0b461f3432e865f06c6146c15280bb113a21a4452485986b2238241dc83b10ca)))) (q (q (ReplayFast.packedGroup 6 0x2f04681877d0b5a23bc4578bb48fc715b41fd808b1ab635ec061813f10861f8c034875f0f7a0d7c5c888791afb11cc2bc47e38c062f5c5e581b30826008400d8353115e036c0eb8bb51f8e3f342628fca8adb0fec04582471ab635ec061896f0fc61b6c298851f23aa0a0433a856d12f31bb44bb456d93a226fc4dc836510f60a8c3bd877d0a5e16b42b647e38116356c1fd8d7b12de030c09f87e312f20d94421808b0d9225fc394841300360d4c1a380db080a3fcc18386e31fcd1f8e04589808f7b030c21487b70f7a1f2430d84ab0fc611fc08e84049af71ba46bc8b1500d22d6c3afc1b306ca1d7a6bcc6e91301318e8fe8c629aef13b427f8c109ab7356c6b5c8cb082535a62c586210bf5356e6ad8531100d356e04586c9027e180c1fd8741100e1ca44f5858713c20d944a7806908521edc3d986670a5216742fd86130f2601f4239841307120d547c88f97115a16d436f8a309a4b01a42144d1788e6193a689c4051a2319ac36e4bff8dd22ffa5decbbd0dda2f4a686c62b054933c668186ed14de33c44c64d03932629d4678c1b317770a0c1524a1997761bb45e54a0594161bb4502484994521bb450c42498d562122123c08b049108ee0108224834f0074112408b863a069c123823b0826006c03c808a908f1bc44234cef959a0a92670c0c319af227c4844c718fe61fd431585ad18e20a92660c04100f131f631089ec98e319842554a478b5a12b2447c693166d1d7e6b68bc7085108ee11d818f0d0a223c3b1423b834e091c18e86c9148e1a14394888f0a3e08ec317821107f6201c43c87c31016203c3e485ab180e23fc14f80c307f6084443c87c31016199c3bc875f232629645858ac31ada0b9c0d7827d040d1d7e11083390ebd304e1aa8596980f1bb44858b1501860d942b6c4ad0ada1092523c8b30a62223c33581390809203640684249267253437689328477291c909823b1912102a54ec7a304b5291e2c6834311930d1c209488f8a621f9a421c49b02761012410c27d0cad1f8662584e91835180e1a68412886b0fc401e83f6848f14dc09a8820805f00bc18e8247063a2a72123c4350115069e18e86c90a6a291a0a3cb4523222cda098c31702fa0b4a045c27d04ad00be3018131005e022c3f0888e8117069c464802f034e180c42b823d011611c40a3423d8dda224a0d3c6030272210a0a3c535081e051c202919b047a091c0d347e78d921f9a601c0c700452e560c6890086670c54204834706652e4e2a58c06964717a42f58b9c95db0d1c18a47f18a7e0e0c3f84add85d62a3256dc0af01a52ae60b9857a805f00bc301c603256e0c942a186c90dba1a1451e8543064a2a763648a478dba1a14521c8651165286e5a286e91685180e95b8603143528e651c86eb0dd2300251ccc030dde301250dc31d0d921d8c29d8729031d180e18e86c90c0628f434286dd0a76226a379c6f310b71bc442d46f396d61bcc5a74603863a084450d8603146f14ec43246038c5e180c459c8b3143f1bc43748b5091672dbc3768b4e8c070fec0908899090222cc5a88b390a9e14543ef8555053e180c5a448b38dda242c5a280c31165286e36488070a761ca43a0484193e61bc442049dd803e006c06c49d581760a8a4d0c495004524762d687f291970d541a38342919308ac0d581a10815230633e867109b922e61bb8c0a916f20943bb87c70546198425348b3a32247ec47748b1838e0d02457c6a509b922b635185d091571de415348a98c2e18845ca48a789e614245ba48a580460a6424b86828def33c437b47bb89061eec8fd84a49147153c609489f8dd2242a44ec4710f5d00be098802e8e5f1a1451e4131826214d4397487996b61bb45a3472fa34a1012017c535005e1014335872f10f2225659386eb164521e636385350dba08f41b387638ec62c6a428c39b0b791cbe0178843134214d4202867d0ce619ac23f80dd081e1b1c10883fb10f2214444a8633113a08ac0d0832f06b20ddc1d885db045a1b7444f86eb16022acc599872f16be13ac14286e319ad227e59b8b0516c646fc14291ed0b161a7456846038b161884301489d842208b436e889d0dd62acc5998b57050a1a642c386c31016180244ecb5b237e2cdc2c382850c02174c4058b630d3a1b0a44dc89b0dda1bac5a6489b96da1bcc5a848958a6a1b1c44d822b03421b7411e889491371b1c29a89a1081e1b7411e8247034e11bc1d892a50ca1226659b86ed1655214638285350d8e1b7411e8367100f21444f4472f95662c04397880723d921e60178535080a14d4363862f0cd61b7411e836710f1225e5c98b9a912b195c216832e8c5f18bc5a5488b88da15e243dc2e723f9069e222827b034e0e3a421c5351043101433586c70fcd18be3768b6884870bac561402f805e051e08e85350d8e08441fd8843027205ec0d389a10c5e05f40a3863310421b74121887910f61bac55987d50af21e3c21685550c02160c2c3832f16ad21ee08e83fb156e15e43ea842d0f1e155430085830b0e0cbc5ad4879a50e2da2410c6850cda199434382e510f6208437586e910f225240618c009043222c3778c6315de161c410488b95da2a746018c7512960a143ea82eb01861e343bc82a290f721ec37586e918dd21ee6388c7290f3345c68186e51a3d21d6361880a90cb11c42bc48438a6a) (ReplayFast.packedGroup 6 0x2243648817005e1d043d98806902f022420a47e38cca19a42e847b38832227429d84710afa1ca4183c01b02c1022e4b88b1d163e294c0d985df05060bac6654089860e2c8404586090c0e205c18388f90112022c18383fb0f66161c3f181b3109201a43af8361109922b617386c4909b1d8c4a68af29093181c58347e38c1225c23d9c6051639022604586090c0e205c183860501120fec4a88a031426233c50b8a1100d2161c3768a0f129a0e244fc836108523e5c3d986df17191ef610887c2860f022c303860907f6205c3f189050c0e1b5c4f788490f7a0c1c58847bd8c0e181436b8bc518ba01a437687bd18920d7c4a68b8a909318244be47e381161824303881707f6212445688f70fc606cc1b28d6d11a61fcc2d585ad084a116c48086ed109a23fa480c45b0c0e213460389348fc7022c3048607102e18143f1890092f32a1c25647e391ee2124456808b0c0a1b5c1fd80690fc523de04586090c0e205c47b8849115a022c303860512f22c340d988d306c61bb43038af1129a2c2a4bcc6071629234e0618c71138d230e06088af948e1fca456c08b0c12181c40b8849115a22bc3748609053e25fa457c8c3011522b6303860307f622b4457836507f6230c37685870c1225ec4bb8d69129a202c4b6866715b1230e3048980915f181c3048991132635a440586ed0cce26344a68b91130522b630386050c12263c4df88c31376030c6b4880b0f921ba437689bd136625344c3835f23da12ac4d2847f115d212604586090c0e205c46683fb011618243028607102e25e442489eb13fa0d942c3806908521ecc29485fb0c26181c3018741191222b2424c8d3109223341b280690852201c3db87b3129a199c2948a311ad227b2469c8490c0e282c5048d691016199c502894d172227da424c6070c0a281c5148a2111a635a4034880f0b5621224fec60713c125e60458609129d205e36b87fd102d2126214884906be27f44a6c6d71af921960fe865690a30a0c34f84668fef162c3108850848f0d0420583850fed022e04582470a6a21943b1424385060a820a4cacd054d022e123853501160524121894d11df0c7c29a8135080a19f434091e706260cbc21988ab82ee05b2121c2470a6a2194121430985221aac17042438d92022c1238535108605241218687081e0fec40388b30c5e1b7406188ef0dda25e424986a501ba47f418482e70d0616442c6802316920e146b48341101606bc45549798dda2be445988991886120434c84eb14b2129c14187c50f9e119c315897891df22cc40380c302422d444598899188612044778a650f9e16b414186a10c5611a44bcc2a50b0606bc205424386ee11bc1a1867f04851e7e2498bb884871a1c1bb844506860d0433e867100821e7a0a4c2470a6a0524121894d90ca086610c88fe9267211c49942438d920c7c09a8d128293091c29a814910ca18ba0a4c08b048e253429a814904862ef44bc81b310ca030c1fd8bd3178e0a941418bf794ca2f5e3768a5897a714d4521497990ca1b2417d84270e5225e48df4bc78b0e1dec2aa85fb0c2614ac4e38363178e1bb44378af8979721ec1534bc796a21df42d688ef024222625decc431485090e29a8242970f2a1c42a424390ca21e20a4c0c307f61ba43788b5b0b0e05244c081b30486184c2fd8bbd1015090e06182430ef614ac50c864f08e211bc5c34243848629920a4c5870dd21ac429a8981036605245dec7790cce0a9c35a859e82930a441fd873f10161f0c10888b308e215f40c481770292047416c4bb588e215f25d7c68105b128c65188a01172317846204a8988e2193a537cc7d13e928662f68c40929b14d4432880690df11bc327475f88522f1c2d0430786ca01a43de42d588522f1c5494247848e14bc16a88f91ad60b544f183070ebd194e22d86130ca51d9e020807e860f091c297808b0d92063c3b18971160e2c74298841300d206cc394802100360d4c03f81d7080a3de418386e31edd1d7e16a808b048e12944f1852f175e30144cf8bf700d206cc30184130042006c1a9807f03ae22bc7bc8f7317c613147bb44a58d62063a16ac2470a5e0b544828d6b0116091c29782d5119a1d7c45d83fb11ee1294480858703660d946b684130fd6008400d83470a52075c85d86df0bf5129647b8603129a24f40d98365082635b4010801b06a60d1c3f981d7115e42e485d85ad124e120426284a48ebf14bc44f457190de35b22b6c28305d60a82297c537063e1d9a16acd6b01160b544f780c3027e0fec921852f12fa01a43178b550a620d943de452f81162ef44b78bc517a614c4297451d86a6326216acd6b05a9109e4e886ed136d0b566ad80c3048e180c04583fb1af615b421386ed0ae21b6c298851d0a3e0b548ea8329050219d433f8291143201a43af8c4b15121a6c43d82a30ef61dd42aa87811ad20b2c62381d90bad28663768bbf143229bc67885870d361dd42338481115e2ec22b8c08b1ab6109c2b683fb1af6030c09f857100d21d7c3f1c7bd06be21e46be8afa8ae32c34297c1b31086022c3648b130e52104c010801b06a6036c0eb84051f9a0c1c3718fc4884f15b41fd808b048e356c6bd80c30c061f8c36d85310a3a147c8ea82810cea0a445c880690ebe31345da82a30ef61df429785a7084e15c40a74bb585ce318a5c8cbd71796)) (q (ReplayFast.packedGroup 6 0x2b4e1b783109427199c3bc82a7054202ec32f8d91062124760dc81c90045233e35581ed0b260eac2eb4865875a0fc20a3c14711651ff630384448f770d944578d6c8d7f1fb43e38abf0d7e129a317c3fb0f85159e43289c6889b0a0c1748b8685e724746b641478ace21e409082f31b46051c3fe862f16162ce42008c43167211342428b2a8eb72b344e3444d8b0e201c59c8b51165629642a7875a85e73684145831f089a051c6d18b4b05160c7c17987ba8fbb24744e3444d819e2b4a179c1351a05051e3768a130a82363c3fe8b45162a18bc4c0840105e627d40d98147088e0b9c6ca41478dda26044fa81b30c5e161c44c81470fba233c6218a6485e72d1422682f29b1f284c2a0831f0d92363a509c6ed1b461d8c6d28d99168a2c544fa862f13020d942008587036616840908a130fd536666d28da30dda0c7c1458d989b4b1ff46d1c31f0d92150c6c7cd8f1135340e14582f71a0536863528d928eb736843ad47bb96362cac2778b390f762c2a467c2831b4211fc4674da185061a8436146bf817606bc15e42f385160c7c58a8b3716d2366420084850a8e033c0a382b90fba0bcc35f91f314c936762a087649b332c545a28b69164e14043dd4d958eca20741ac80bb1365364e17b91fc9b230d642d04d8f8c0e1ca26c6c5870bf91ff66c686810ff9363609a831f171620123fec135063e1ff26c4c6290fe936160d98ae49b03161c2c58b5297371ddc3994b918a3a1062586cc830bf52b4e17b82b893f312ac48e8a928f7b178447844258802109225dc1b30485005625d80148f7710041b28d430f761f2c08e85550f7a4752432c7d90fd521361b2884c8acf159c45947df90ca1b122b3c62f0ace1b2418f889b172214dc59c8b0d16162e6c3b189f9023a120c20091970fbe155414f8ad316a127e64fc867523f123be01f80d88acf2e6c3b18b0d11de22cc376862f11362d1458a85670802048444c855f09d2151c8be4b758a1613d45ba4b7d8a0a13bc5be47fda3aa2e2c29b87fd080523be18f8135171623ba6bec50b16f135ee1cd917293f318144fc40b7816e03b26b5c1cb0669356e24a86829a270fec1ac843a9a07479c15b41d58196075415e47c98f92350a678c04302dd332e33a91fc86ff0dfc19a4b8781822e1a477c1350a6e23bc2014c9b89262e32624c6a9189132661d683f698fb163419a4c638d56312262ec60519d53166302834098930eb42eb4c47803200841c54bef807a08224fcc9f923ce102a5e9c1cd06812f2e2c881bb065d285628085051709283e2868bee93f705d48d949f98cfe164451447618ec227fc50e84fd14291d864fd87610a1227e24fdc9fb0a06283a453cd051605025e5e98097114e2f2a608c29705a52f4e6238c1117a5311e5ec8bed09ee2dda608c4ed0a062df2603c3b10ba92f161778bc497a72e142758c1497972f842788b78952f1a3c34a8691152d15be27d850f16f915a62b4914b0ade424a2b4c5650ac6423a14cd091229215a48a74297852e0a640114bc78d2a1a4c52a4bc585d2298a567c687159d2ef634386c9052e16443414b9b8a820c7c34386c90dba181444d4b938d5607b42c685d293ab11fc33089d506212e463028728971b0ec42eb4b8b830a47da45cc60b11712c36343860b12012c1e94583f286ab0d541a148ef8a6e14bc3fe860b11dd2b6656c85e90bde2e2a56ccc590bda2e6a508c6090fcd1ece3648a10805f00bc3d98ad908292bb62a48b9295b314fc20c835315d91ece017848d0a661ecc57684128f671ecc14f8607005e14cc34486c90dba2b6446cc53311b12b662168a8695a735a45a44a878c6e1e4a4d2c38106291ece01789a5116614e43d98578948f06cc4674a438d5616543414a318a9e152460a4a29844a4752509c7d9028d284614884b894170f741eb83cb22b1263e2a78c10919f1de433382a5119e1682408c811101e186c2d5898e9413467435d4a078a66123418a8869140b0d1c023838c940716440dd840a93fb181460549f7962a01a44c049bf8d521a0a4d9c149138d269601789a50a66290a4d2c02f091a14cc20284130042006c199498f80d210a40a688cf86b202ec18846c190161b042df48178a66123410cc049008a0c42044c605119500be0178817131e086404486c90c0e233c3b1402f902e181c01749938c0a193a4c8c6051196105a4c7c219031d263614882d8930f09f412d484d909a2a4a4c1c3631882213656987f29093120c2408c0c8acf181442643078de22d1a10cc0890432181c20a421981121b24424868504321ecc40b853b0fce159a10cc8490d0a0c1c40b821912031b2464d48498112212445987b3082a14ec480857c92a32e943768b84929b321466b490188321ebc00d819300ed23de024838e91a70d9441f424983da0922183c849060e022436492630c5e233e2b387b388e210522b3c8f708290c1e044884d102e21243d980c301121b241fd85670dda233c29d8a4308e20c1a467c879116625dc0d98bc7054a2f2c14186a714b1159e40b88490f660224364856708e211bc43c89810366234c1b18b048acf04fc46784190042007c00d81d701b6159c47bc53b060f0c1c2be4567818621e44c081b31f9a3f242b38b50919f22cc29d8578913b01a40a7484d91961062424c089005e1052183c53b0e521064183889c8f67) (q (ReplayFast.packedGroup 6 0x3720dfc60d037d10fe18d8dc8823f097c08f443d887e1b5c21e4f5d84fa070c1074f5b8a721602791c04723d2035278cc32103860ada762c34314062baa758c0c306013ab619086dc9c77120c05f84a723fe483a70dc6370c9d37fe6a88fe11dfe03c481640058c0a001419181cb081619fc0ea8e62800b00142a18dff116533d63088cf49be703a46734d7d81d20ecc27149f38d5607b407482e08ed346248b883cf1e450e16302838517a500163028a030d0e001419281c704fa0d04205825b0cee19fc338858f0086390c3b440058c0a280c002849d0436390a388c6ab03da2e3210dc58f06e60d0a002c005043627f4227877284371c4445989f30c0a484c302807b1d62086a5e5c28510e92f163568e1a950f1ba471849f38ee60012001c095000526461a0840b0b1e0e2a3b9c9f3178a3792388c60517a6010c0238ead1165024657e862115fd00163028a03000a127404889fd06e6390a048c0910c0a484a24ec605070e2f4a048c0050a82181404889fd19d616341b981f10e2222cc24e8b8d0ce610240af85810c96273a24ec541158237dc0af849c8e2318140488ceb03fe07f410f80050a821dca048ce3b044e02443888591037607a414981ac8e231814048821b000a0e1c1b98c030c0a024410d88b314f23ab217ecb630b162da210dc341068607c40fe8d7c82ab0b6c0f8840b026719fc33882de812300142a0860501220d0c33e8314812302440e6800503760dcc60180911166073403d8eac81230014302834108160e1c2c881ef05f2009e02e820a800b181476289fd2426181476283430ce219fc1a081f103fa393c3028ec50686163c4fe8bd3000a009c06c80ad0766339c5c04027800a181476283430cee1a1c40f8bd313fa163c4598e1300f619c410d8b81150e0ecc2ba84dc800b181476283430cee1a1c71d8bcb17a627f41a0858f1166384c03d81fd03e207fc114802701b204cc4c883b30009009e19d813f1be6055488f8eff226243ac7c5911b1fc24174048802707b6016417e80a9024a48ec3884df3825205ec10b4b819be61ba45c04ef58b961a0a76cc48309553b1653c88b31d6347a46188ead8326086e29e821a9d57060c2bd444f8c0a33ac2c681ed1d4207343964005a262448c8758f8b1dfe44a4867844f079e16e4048826500093a9e0bf83a69d431aac2eb4e3b8d0e181471d4d7d8cfe19c47274c31808e0362518ca311afa30c274ec6770db93a6e0bb81289c2f16447464d5b8d5a356a6b2cd651c2d32f61158258843715ec0bf812881bb155c06e421799723b6465e8ebe83c3086c10b81e09d2f10540044e958d920c7c7094e91873630aa747c373091e0c42746c60508153a2e0bf81850625326e3638c9a9d0f3a1c8738f87046642c2743ce87045e08d47c04e879eee08c48564c9b9cb2301a63cc6731935301e2498c78939f37dc60340898112104a10bd229139e08c410b4dc985160ae26a8cd51021203cc7674c0d981a37246124e8582da05c473b80af02fa011c0048e81868e008a66ece811f8233747624e819cfa3b3c081900e9cfb03bc0788edc9cef00840be845788ae0022577c353082114de57789d0826714dc24d81331bb138ee364831f1c7538be7178fe89ce71aac72c86829ce32adc10a8b688adf14342b74aef98e608545774e6b878e0f8477c4e63881619fc2c78591057a397e06280229cb70a3414780229cb30a4c72c49b180864b1227ec989136e13f44ce49a9937226c42a389a89cb30a540114e578a0e14345bb4e53956a0cb45314d7d8a96303250aca151afa2fb2727d2bf05b9393652f862114b929be53789ee9c97033c15f4e059c0e3812724c6ad092e0a543414e438a82465401180c7081134ae0c2855f030634aa71dc6dd0a7a22ca71ac68105b938c65b782ef13e938be81a80f11e152dd62808b749c4b011c1c580d905120b8a552caa5065a294a711c18305b5387e29e8728816302c4059868294ff1a3c53f47a18a861e8270dc55b01d6139a70bc691184538564e9832d13b1384e29e86dc9703384c2828b809c272f8c27c8b7a9c23384c2828e109c272c5c27c8af29c0b38145924e078a0e381a708c4ef15e92e062778b809c1b2c1427b8b369c17310c51e4e0789f62c5a6f9cdf30a0a13bc5bf4c29980213bc6144e0589de2cd26ffc471032616026fdca5305d6278a4c2c5070a1e26124cac50709f626526fbc6a90ba537ce5f084f916f1269e4ce84ef134d37be271818309b937b652f80e1166137ae2c38c3a945b177c2f48a2c9bd31bbc5b24de585da274a300c2110c0104be0a38193028e14f4097857a9bc319cc18a4ddd9aea359a2b3c567232d376620983a68c030fec3004dd7868a0ed24f9cbc513e5374e2c385fa9b9f083401d82069b9b17846344dcba32a359a6e4c4011765371e41286ba9b8b03848164dc1875a36ee23983f09b6f247415b4da786ca369a6d9c365162536be5d286eb17411f763ee8d4297170bd4540412f863e04bc5c54a7f8d321a6c53f4dad8c0e11c46d5c7af2391222e29e888b02f22b5a6d3c36316e536962a084089907320c8cb4da389e62f6a3adc75b054133be0d98cef138d36862fd8c830a3136661d785d09b2b19f46c8c48f1719363e35486831aaf164c6ab406d8c0e0dd40364d6d8b2a07ac2eb4d03826a0c4a4d1c54f1345) (ReplayFast.packedGroup 6 0x17ca053cf2f1dc60e82049c1771e7205d4135817902e63ca47a282c9014e079c39880930ee248940ef8f2f034207fc79a81e5066216c417d8635044618e4116827483cf1e647a14085813e3cb404281e507fe066479782011e6e0b0c0bb8f3881c7079c3a980e2873f212c02c42c584c218fa0b3c2e312cd00368f6844900a6059c00681751e5205e40bb8f451e72158c6a98f350406040479b4167a3da11240b3839f099205d47944167a3da11243d29279239e1f040b38f350a3e11aa0b3c20302f205dc79b81751e8a3ce40b98f29014e0b140b3446b81461914235451f8ac605e47a2430d8b720ffa182c63108261054010851f045628441124197885a2322005c63d0b6e002c0c28f4508b2097c0288703193e495c0cb819d1e5e08b4799830511e6088c1868a28a3db0f147a151e39026098a8dbc1850af1395e72b8f110792458272bc3bd07863c7a50aca150a1e395a80bc05b07f1403e15b920b008a03527fcc9e105de2c4a7d5cb27156e2d1471d890a97f7141c5fd4edd8c1209f48db4aad94b60cb4556496192aa258419689809987330c76e908901fa403a661ccc301fe04548044f519ca62dba7a6ca59065a2aaa4dcc0ff021604447d54427884e1ba437889b882630c7409849a7934e08cc1178f50934f3d34118901691ab23545924997932e269a79fc0eb0cb5145624285148847150c21d441f883e3fba20ec41d1ff210847a0441d8846107479f51e19d5e39fc2dd8de2a3b701241c851d9807e036a741c04701b5379e26484c51a9537566ea85b70b723a0a6eacde70b6a37528bcc04322f128b651683c707c2328265fc347071d235e06080bf11ad32e648e82ba842f32e410b8cbf1d7a03cc76351d787a645b28e9c61308b6264a8e6c48b137d472e03480c3029d129e24084ed094d2c360e58c5c905f14e4417451588022c3428a486f8c0e21ba8d1c60f234510e617b84389e3719d433f85d09dcb421407b902a9d7312144284eb78b723c6a75aceb71dca3ad41178eb89dcb08c41198ee49ae719d46b94ef3897a1d5a771cf2f0b363cea75bceb71dc608d477942478c16091a7c3c6710cea3e1a8e2c60b0685189e0f6827d04121bd4128862704551ca630487289a4f14fc1c08d27102946fe0be91d4a37701e412c51b78642070c12951ab86ca2a4a500c6e9140128b66598a2d1d31362611c8d890b41469e34286890d1628d40608c00a34b155c2bc51a18da2195a516c3c91cfd28865168a210bc628928cec177106944a63748b3683c706640f14a1d8cbe0a822ffd19d01821a1434585010a0e44a450e91170bfd46763448685031d466e2878b7b8dd22dea8cbd22d0b39235606080bf11a946460cc918d84be0ffa6fdc58510a1214e6fd8b248ec31b4432844fd8d161a1434487610d0e13f40d98bf510a6312a88fc279223d460634386891cca32a473a917d807a1c1a8bcc6870d121c1a8a5c55b0af144a6342868b0a0a27fa13cc6650cd605e413c511f8da63f1a4a4c5070d0e1a244a4911717d2177c5fdc50d17cd2fa62868be897f31a144594bf397ea30042ee8bfa92931a1c34489490bc617a45f849498d0e1a245f985df17f125064a085dd1291445e36990f988e620b44134da188023682181c285042a0c0a290c689064a1e421a9c3530a421062873c17f06d143965388224862f088418b4ee99dd20f3485f472b80321caa871c03f00fd30460e3860d0815269629f89a495df124c5774aaf92f62d7410a8aae9287008400c831f182124be4a186ed125d24de2f48936a1c31a2436385330db9437e2a08f7ca19f00dc03d50cd88ae0d1c00450bb958214e4858c047062942b6196828705fd101e11a8095080d424e3058340981f10c4607508f8a820c423a8c2f10ea11db6238876ca0f30b0c83c508ba22e16e486650818d160ae43678682984330842778bfaa0f309ac0f24e358ce638d2828c6a91ada3e14011504196c62abc1968a5ca05f065c112501f83da081a803c53f06553fce1b0859c9faf3f5c7f980fb01f23bfa7f9cfd71d92044c7674fd78222043c07b902c9fa700740694fd18a7215ea3a5c74b08f13f361f493489f93005c7e44cbf820a32fa7e5c771049932fe0c48cb9197e085a232c26508c93f2600f838c8537008400f829b05c53f1e2ad857a8ad30ff42c042998ad20a627e2c03901b11e9e076801700b917c61a683b8874316dc39d8757097a17c2009c7a70742003400987029a832d440c6890a88cb11946a042058dea08127e1c6d90cad3f0605680ec995f03046574fbd81862b0a7ddc09b198e01627dac28305d62e1a7d1c18309c53e5e02481d690e70bdc0e58ccb056e1b644394f8f86360af27c3c2b70db2102a7c2c593075e175a7bfc0cf1255322633e8c89074d26de340867509c1269e4ce8501136d265e2868507132d26564ca89a69efb465418a4f798db61022439c87323f93dde24b84e29ec7161c29585551ec6167a5e6c04d17993576840907d099a401a53cc5331ab916fe1ba8a7883bb07742df4cb5a05e32d47804f75863e0c4a7b9c37b19a5119e142846682370274050811a9edf0a042334f6d898a40727b1cd8d035e08441294dc980f2096a605c60506f6302a3d0c0750f412b5e29d8ad680db14fc03641d586460752458c60d11612056305881480df025403740dd8a62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238279cc3bb00b13cde192812119ad3cd624591b311c12ae636d8ab89e671b6c7868f2e9e6311cc51e4f2f824222ca796cc510a023002795c2d109c5233646682ef12113ca62ab8a369e2b07ec1724d619ac22d2a556caad16b53c3606e855715713bd609e83a69dcb12142a784ce953f29fc3508a9e8e1312142a78708988b28c4622409388aa024a771c689239931e633e8c78938319a44e045cf8c1e173a2c9c6a90b250e7e190839e95a714fc56941e1a46e07823b6c6070ed93b7e3548f849acb1ac46b247e98a661fa2768c15d14813b2624590ba9cc714e41954e25a3d238926a6c3231cc525663048cbc809f013c6a64095812a256263cc49918f13a163678e848e2f005c38b4e7d81ea39f2603c6c7180d35963478d649bcb0bbc6f24a438526290a762c3e908ed3afe02292089d670fb49554ead8a76160274dc0450046034c4c581d706e6437a219c043068e10cc1c64e578a4610626b7c6731add1ae635c8e57079a0f141df8f0e8d731ae474d83d907a23c5274dd15907be3c3235cc6b922b537fe29c8578938319c433f86771381373606680c71aad371629d860b08da0ddc21d4d99868a49126b0c18d1209354e30485209aa324040a34c038c160e0410d8cd30cfa164484787f118052406307890099970fe439283f699070c943944c75850e2af23f3c60f0fcd31ce27d8dc493f727ec470444f889e27f2471c68911c52ed629d8bb498d316142f085bc95d30d9424080bf15d11ae635c916c8c2f185c634862118dd185e30b861d18cd31566368c750c2a31ca5f1cee51ded2f6659380c312152df612d8251063a08aa5bbc50717c52dd65ba8b7d16ee13e45ec4a0d8a7e0c524d3cc55134e3d3a26fc48d0aae1e741a3819709be05d42bf49fb8af227ec2bd446581c20b3a120c0e1141905260a48240833b067423244af99960ada158c6850ce619e425782b123f917ee2008c830bf535262c28800999b122c40e8315008e0e341a28dee99870a1c40d4cb983661fb43bb8a1d943a167a65ac67f052a0a4c5758cd291f302f406088f8993f1e642cb91f50032034a62bc3772125272632d8bb901d2272209ed0e70279315603389a7202a08d48104c2f86a20ec2604c019003a0352123c01d0042311c123838e97d3032c0628d5697a70acc4c54bc1818620e25cdc32d1609268605989a097131a04247849119712a0e2fe8a8305fd2a168738a84948300fc03c4a0d817a0ba408b8b9b158527061a883b4934b1bc45e04987830a13824b3ca3118a5077e0ef8c5712ce17b42f38c5492cf315c62f859918ae373248dc60723311e9606587a491e718240e2898691a3032c0d0485f8916123c388484b9d8a280c3f78aeb17a520061b2859c8ff70e0c6a2437f8b1a0dfa3f2c32502d5164e2c98d988f8307b472747a98642070c3a847a5839e06823ccc01f0036034a3c8c791123602f45064791817e030446847539a921d4c283850d17b11d5e2838be884d709ac7c48f7b045e3e0a3a9cd49182a35242808be08e7730242a58c2e84eb37fc13a873b1f5a042c764473b81fe03d475f4731996a1cc480880fd1dbd1cc608780f91da11c0e3438ccc8d8335a42c586c08d73395c1ea8f168c3f3f5c66145f3891626920e8c321051e03140e845cf8d8e14d42e3c68b1d59158e1ba90068a3f183419744bd8ce219cc3fd446b86461f921d2c21521590e8e08e87d4873f073c06882bc867f0c7c36486890f210c3e30681c719d509d66a88101022a3582135c26b21d208cc859426b846a08c4857426582fa3a6a0f2c64b04fd078e218885e83bf29041878b89174106861458f8e8227078c015839e81c71064209853508090276115873d044900962e385cf0d05004e2e28ef4801b1cf464682d88017038c759800b077600347a0805d007a3cec1e98f4680173d0c0068f410016112c7a281831e5205e407d8f2c8017002c79681a11e72060479480fb1e85002e0068f41004a004c13a8f31001605cc0bb8eb31e563ce4030826b0c3d009604e80a104c9004e2d882751e623d1c2db86371e9100360098f3501c63acc1018f4301c63acc0068f2d02263cda009cf4701c63acc0068f2d04ea3cc412f809f004a0eec1f683ef1e863cf479d85b9067e004c0f284550eae3d143d4818307461324794402584ea3cc412f8f4701c63acc1fe805d00763b8c00c801b004a3cbc0cc83a507fe1d3c25a81b5045a08bc0ef43a58b6216e48d68f3c8743192c23e41e5811a09d479885b908aa07947a28183030a3ca41648f38866305ec524427584ea3cb4006817513823aca161c6d70cad09d60718eb303f63cdc0898f4284db10b423b42659e5a003475941e7845a08920efc2251e6506867a180e31d66003479680fb02263ca479b817b03f6080c7958f311e8e3cd40308051013e0b143b586430499038e7a189c1022205d479640a78a720c42049c4cd074902162e683b8801b05d4794800b03f63cdc0808f4280173d0c0058f3101263ccc132819d02ea05e40bb81731e523d1479c8f2b098e0b249a280e28017002c7a1803d1e8e01741fe83eb1e82003479e400b9e8e3cc47a485b704da3cec0d08f4307ae029c0ff82011e6a3cdc35c85f5100248f483c83ff010a002c79c41a19e763d1c79885b70c7a3cd410181ff1e6e3cbc771873b0eae12f47a183d70d72) (ReplayFast.packedGroup 6 0x1a2434186cd081100ce01981e097cf368c5f3510d886a355a199d0b10665441e30381d28ae71b5c2b9864ea15b034485650e98a8219f46e684089513181c54450b1a162102285dca3702f23ab216ec2dd17b142ce36b86509a473b241c68f3a97df01245f742dd85ba07b41d68d731a4634ae2ad855d1a55348e631867d075a2ee216ec2dd17b31ba485d42dd8d62435c3a082dd05ce28cc50f8df72166233c3748b27166e2d6c4c0890b17b206cc6918934a16728cc50f8df7032631bc3748b27166e42cc0978ab69bef09f46fb4b7789f62dda873c53d0326209a467c4731bfe05e463742dd946607b450f8473119e1aac35882dd21ce082c0bb81af18de06147028bb5187e43a216eca33143e11cc46786ab03da1ac416e82db1cb2016c0ba8183041631bc5da8c3f035e3814874c6e91c75439e02d8e59257d435e0f686ab05120bc472750bb960a17b45ad4817891a205a859c28505de2e1a857c5f107e51e7e2ab879ea15b032401150938cfa174a848c6ef25f9205e34486c7102e1c8249ec6e91279318e0f68c62937f26844df50798dae0c5281bc4951b1d247648e84089a070c7c68181850a5d40ce6d78b0286cf181c1b349fb891614e44fd4ead88e23ab26d7c6e9160928fe51f8dae9737293c5cd8aa0a04340d478580f7212140565388228801b0a440c1817f001a0b92803cd53028d3ad6067891d1acd09060c684f50481269e4d380ff1d693ffe2458d8e9f1f08543e140b981721fec01141cf86420c447c78491091e073c8dc4fe9a5ea05ba0dec1bd23293f66067892a98cb15040678fb71646359c0248c6496f30c945bc4fd79d82082a42fc67d10bd16a633e86810b513f5660482bc9f8f20243fc4cf18d1633c26e3ccf9025d270e4e184aa95ab120434e858515a92be60d7881891a7234c6e3495192a21bc457c4161923614ec23886070b0236ac0b08653003610626d3c04302c12de6307807504b128ee18f8ca68f4b2de46d38b8e8a5f1e942974a1786ca2bca402ca3b142d14be29788050442314a38fc60723810576768815d01a61c7c06b4e5f8196397a7c7cf8f05793ede067846b0d0210227d9c507017e20027d7c6811acd20f6299883c9f5714442084f8f8d020c427c4d15721ae16e48a24f85819e2c8a536c16b14da04a27bdc32504a532ee65d90369e9f0d6446c4f49864a01d47a2c60f04b5340e1458d029e8702ec25345c78c12171a7a0c4cd20953cf665d90349d7f16142ee859c99e30c6c48d4c6f8a72209a5dec04719e12c8e2a0832a926b02fc25348a58d0e1b245de88a492531a2405884b11d7d249649489250a9e24d231dc63b0c8a444a56ccad918b62c8c63740038286000a799c6d30af12bbe577826e918f1ba44634f3180d2002a760c03d00b93aee1e091d69ca745948b983bd2305028605180a120f938ee5938b1516b62da448580bf0f7537de3048aca9b4346541884d5b88e622ca663c4c9098e441a65dccbb099a131c89f4cbba28213248a74c698c12194262ac6c70d06314e24d849900453136416858081e7313477b80f31d81313607880fd1fb52f0e7d7902b02123b2a5d5d1c71bed2dc65b88bab06c62f0a617c09b198e1eaa4c7c98f18991c8e34487228fd300bc3f44391807a0e42602c00b1faa08c47ec4ab9a30a18f488649cd980a140462949c5938a27342ee89bc947712fc2b784f51709185e30b8c5483a714ec2388652837f18340e981bf15d524ae178892a923b1a042478491123a11aa400c365115e200250bc56f16fe142c60a49b7898a131c81949218cea19fc2e94653888232ec21d45fb890a048c2fd45db8bc216147f945a9985e176a293c5e107361a7436c87eb0fe6149c2d48c690ca60f92229c27d08a51c660c685011c75114e19286d9038e114a131c12104c622ca037c06f0e324a323e4c78d06c61f22401c1c704fa114e62c81bf1006114c5be48d78ab63cfa3eacec101fe3eba371c0fb1d75074e0e983428a33048451e451791ae248405e8a1684c7098c4db86cf0daa0c8419286e302422b047648d5b0ee5098e367831d0dc62ae44db8a3b0daa1b6c19083251e66048456080bb1d9208b415187750f123cf428b890904c62d0a28bc2a30efa169c3ba87890fb21ba44858b45241e048c0c487d50af616042a285190a2e19745b485f91b4228f42388b1494770a041418285097228ea131cb6f0246098c7298d5b9c92034a4dbc9b70dc5339e1d98ce6936f2b04764832506422f3c338848b136d2ae619081210e8126de2ad84e08dc704840c786e30ab61b6c2bd85791e660c9419086d50d9e08b47a280d7157205d40bb84e5136e471c7a181211e623d0409180bf1e8e1ab46ad82e503da0eca7a3c77305f23eca0e9c7ef03a60d027a2c6db0af204845a185031e622bda7a1c507024246f27a0c9090a0623d279ed1bd0dd22ada79bca650dd2298a3c8c79111d13cd613e8a3c8f231e444854e83a3d23a0a3c8c32d11b51b8e19283210dc62b043c886db1d92034c056914b13b705e479a47918db63f1a371c55b06420c9479e8f371e660c7455c80d70dc63edc05e80bf13c51b8e36d857b02ea13940bb80d713b6048c3c88fe90dc63ffa4edc9db1e822aa24edc0bd017e276a7a0cfff0a2647747fd4f3d9e660c9418e86db0ab615e42bd818902ea3cd47d54f3b8916)) (q (ReplayFast.packedGroup 6 0x4dc7258bc70d6236bc4319263162a161c5048c3a9c97143c6d7496f8d16122c5608ec90192363a0b0ca1f14660584725493d927a25ba725ceb51c9528261768a089c972f1c09b86b1119e36bc28786e910c6498c227858705da1aec41287ed10123fcc6408b14905b11cc4168c6e82c314e434586a909161efc7868a29067637bc8ee83af001205846914dcb8646392a48ec0cf123935ae1d7886499330a3485687fb1cb531ce2c08752983f0cb463a4c19891e36da55cc37d06d642b46e5463b8c762ae20d6c1eb035924fe0ba893e97bf27c47da8b3295d719fc146828f15d635aa49fc2ed18e512460768fc10922359a49ccc190bbe307a46ec8d911ba3bf41b58412926f24e42f18936835b08840d644fb91b646521bfc1cd06fd0e4627d850717bd0d2664c86a9075a0d241c84939927e177c49c4a9581ca2a342ef8a9491630dec4584e7198d6123c4704d6d8ce635b48ca48db8442236a71dd02b01fe3bda09bc6b1026e28f26e0c6c9200d31a61bd8c5895db09f463448218c1220824c7caed131d35de67c88b286930d246f74d4d9bee22ca54ecef7210a040c7ed48f3864a01c4479443584fa18241908edd2326070c54e4137826e10d4605cdf7143d2f9e09c83a69783491c1044a7d9aee2f9a348c69114f9228e2398e1a8e771cec2a488a28eaf1d5c2ef8bfa886b10d450f813708e6386c583c6d718992b462f88b069547297417589ec841b083c0cf820c886b04dc21a8a9ba1ce287a53ac37d06d6396a514c6a9075a25a62458dee8d6b39c44c044e58d6a07240dc84e491b707ac4b448658d0237ba35ac3230efe0afc0658e5a89cb0c8c72f8e5b057111160c2818109c910d62228b0d08691ace17688da886b1ac466b8a1f088a04dc35886b30d92251c67888cf086a381437489f7162a2d6c18d828b164e38ec05f8365035e12b447387cf1452186c7ff46b38d6604dc50f822701ca1ad43748ab716b629944c08b69050e161c10a88651a9a01f44fb8f8090cb03945328695164e43ac21a8b37126a1204568443588e60eb464c8865086a42ec0fd821d20a1251e1458919863609cc48c817d23cd24f655183a516212466145831b04e6479416948e7851a3f5203bc01b00ed111638d8137088a31740d789fd06b2302c358912105d61acc5e0818e888b111409b88c78d6220e646788b28ae314e46264445894a1c6c41c8445118e0394473893d05060bac37489190ae2251a463c839127a06cc46348e78dd2239a41cca7505d6111454d86b301861ba441c8b5b06ca2c5254dc0c305d63ef43be85ad094e04dc359828305d61ba44bc83590b360c1c6e08c1c94eb11148d680e50d66030c3748a9115361eec53a51ad81ca1ba44af81b31521111609b8d4d0d62063c3588cd722421ac43a082eb05063ef4061877d0b5a129c22283590d6625e2222c13708de111494583f3075a44a2890c0e5089f1ba4532444588de181c21e84450a6a113a6a6c46f06ea01b446e844e83ab072c6a68e8d0cfe0752798c3210c123b740e1827d232624a6494825a94fb1a4c34a8a7c9d1f1814238838106ce47049778c58900718244014b7186be2dc2522c07d1e6104de6d781370bce29120e0c541019e3a3c7db8409092207027ffc11d02993bf66d18868826f04dc6d74e6b8c1e1c8a09bc1371465326e2c68c9a95bb0dcc14690ac826f04dc1878adc9b9f171c76e92bb00112f663448ffe92531bd410448a59cd63bf41e79120826f2f6456e8c5d143e47940e58605043627f41c380e50d62001462e88a5235a24a414b86c90a721a245018bb1232a004c17c81371b9e0b640f291b692530cec193845711c522964fe83870c0a086c62e858d0d52122c5608929114a0cec86651c58ab627ea5ecca330d62063c5ec8b0d0d661ac45ec800518ba06bc4fe83590d6a2f063a08bc119ad46b632881f10c9e3f342ea50a98a623bd2660c31d0c121b24098825304ae19b467c8cc094cf1bb45334add8bda218a512cadd144941e66ab85d2953b2a74104437186e24712833c0b101a9328e2c68ca3068a2e3265ac4971af9326e1c091c497d70dec4708335091e12445d84b938c662e4a515c1cb0ea1039637780e48f3f1e74301879e81cb03945154bc58a0e14345f54bb1839a06ec011444fa3ba0fc219ac335068219f483c42dd8b1e164485640e585ba181450f844f159632d407284730c0a386a072c60510961aac62e81ed03fa0392388c9f7113d113e16e8a1f089e181410d91ad0b1a1c443a1c48b11ad113e35882dd000a1814401844e81cb0394170444f943e0b743588005235a1aac4fe858d03da113c1b88743171900ce01980088e8731743028bb10cae4bbc4fe80490b1a1a1c3a18c9b0f5e074a5d8c58d0c0a11c440f8743075e2f1227fc3b907e513b627f84ed17613e967d29067028642a26bec6ad1af91d0e3028cd30e86102a8dec6ad091607828dcceff1fc2040c84451ad8dd246b28d9c58f19cd46b65b185e71609320654486071902074a8ccc27d0c12484a6e3c6c91b8d456627d850717b50b7616e886297bb141c27d8bdca2af1b2467842dd8bbe0b74522514f8c6e2a228a5c86f00da32063098c80a01f0a248078e49a3ea39228a2c36b1c85450629886dc985b122c273498f931e30b26d1c48d0a660e7e77a80af074d06f61cf81bc83c3) (q (ReplayFast.packedGroup 6 0x14bc05d9203167d046e028801514be27bc6f281370d2a0a0c35d8601104902960e58c5680af027416c4051889e0bb43748b37026e2f1c35d88250f8e014400a86b1014a28f40c7848123d60d640d38daf1306218a028c44f05da04dc35880510126015a028c6e9166e04dc5e386bb104620943e386ef002a1ac4028818f0902129c05d818b16be162c49a8cc31566046c0d0812503962d5a0c5c8250f8e47ac1ac818b034f18148da418b9b02208c3e880e10c320e5441287c7126a129c05d91eb06b2120440d8cc30502046c09282b9057a0c1c100847307e5046e191831b11d1014637781370d620be40c78bdf1f6a21048cc847301c240c4076817b0302060c7e080b5034e0b647f28c8511f2253a01ac80303a206fa00ac6b124c60054176844e802b1bbc37883ab0d2204dc35886bb105214b42a88015006a297452a8a5914c2162c302821b066a0ed452781dd07360d6489291b505f100d600a813707561a4435d88290aa214b441287770de21ac401a8a3d0c0a280c10d83b500a20d641c0811b0382072c7988ae71d1a160c33b818b11c60c6c11481db03620774587897b12062abc0348f82836325cc58488fb03622a9a0eec39b07ca474c2de41db92da2bc447a8aa1036301a410a8f82831725445958d7b1691046e09b80a58d62015e17c913080a31ac434886ef0d7620943bb8035147a18143788051236a14e441287770d620be402b89f1158a2d7a02bcc5919a606bc4e0856d224a277c4f6839b13c90146379895116562d24669839b138245ca01ac6f10d620dec19a86f30c0a31a48da81af0ada27a200ac44f026e0eac34886bb104a1fb4052818b00ae36bc4318a9306b204dc1d586910d76208c3e888290aa2209440487ed0dd21bbc3788abf152637ac1ad8035002a2d7c551862e802b1f342c3805116662234311839b002a1702028c7cd0b0e2a8c028897316121db48ab83fb1f1e2a9a028c62307361704028801583b6038426984d50912121400a855280af04dc34886bb10561cd441188290aa214b441287ed03620d645498afb165a2d4c442888313d60e6c1f280e10b16077431188510b820f9c08d8489090e076c02b922a836304dc34886bb031614e44128777086a161c0d8862506ba27b4174890286bb20a42a889d506ba277a21acb53158a27aa0d8c1370d221aec0c58539104a1ddc3588587036240cc21a89ed097625ea21ac8290aa227544f2835d873629bc2de41b1826e1fb455f81af0b0e20242c48c3a8317208c3e888250fda1bc43588951060e2cac5a48a931bd603841cd83591616134c23f8a0c814b1a4435d88250fda02940c583591526218a0c5c8e1091e28cc1dc8dba814b20a42a8882510121ddc3f686f10d221ac437983071656220443f8b49157e161c54980e10c46077401a914b06b22c2c1ae89d9108e06541748841086a25dc0d8806900fa3dac7aa818b01da029491549d98a823e144ea89e8929f27bc4a789d901c2085481881a721d92b162c589d4866b0dec7388335040244c2312c9e505d223ea21ad14b0869188e2c58623073a16f20eec58b0c4a0772102c25304b6464c10249d5904a1ddc41189d510a10b7640a82dd1a4d069e0d380ec8c5f2c3c8ab876d155e18ba551c6890a72284419d8dce953f2e545a3434f876a0d3c18a4a858d023262524cc031d1d28ee2c691b2801b0ce400649bf8d9228ea349c693153d258e34c8ee485d30ba4562471f88e21c7a480c5411f6d236e3668e8486e3163c1b84259891e2b4a0c3c6cf0d96061c12c400780a6001a203c25f080d23463528ccc8d831884360411f8332047a123c019048d0b162498a84813f027c162487597ba3082391caa316c118066578b208b132de430087a086b70d6c2c4859c8d7f1ba438843ab81260c3e35882f91bca04dc89841ad808e1d1a0b0c507233504962c38124827f1bc45a5412589023dbc35f40ab8c12238a049c1610d1621d4049890102c2024c30781c310ea068414586c906421a2c09b86b10156239c519827d1236096c0ca8073024a1d4c85586e91a81049636480d5137e02b474591c681570584049860f10ea1b241908722812705840e1887503420a2c17d87a906421a2c2d881370d62292456b813f11a203145f488db1f820c3c1dd81ad1cbe0eac6818a330c1237dc13e825b0abe1d4c0ab9189209245cc83480930156258c09248db8d9226fc46d8d8e95af05840e1887503420c84519860904fa290412d430f94920c3c0b04a4982c21ac479a887502c2070c0d080d1019e0c8451986091b910c3e1878a489573104c6d1487582c221d43588d4d146521d643a816094931ea478648758642070c519860904fa2f0437a825a82c30584426c6b10396317451e4161a1ae0582273cad702f228da1a4cab911c105865198a1f02c2139c3648cf1109a287c51984e70d9233c40b0813706923bf46d744e782c228cc50f84e7109a2a243098bc70d621ba40c7886324c6113c59b86b5156e12042c38d8d050e21d2426c1370d62381c374818f10c6498c59b8b1509022132273c6a906923c3423886070ab62ed4642817502e6074c06e8a4923ba12542734f0d9b5e04dc77ec6b10dd2063c431844f162a140c34a82ed11a50d261d6847307e20d2475ac53b189905865198a1f02c21b241458cf112de233c2278c3b8dd2) (ReplayFast.packedGroup 6 0x2f0a49ad0ef216a08cc7c64823904618ea494c79d0aae13941a684dc923b16142de88ed0b3d13465fe84d1159121ce2db85b521a11f5e43987d7226a0f4c89e4873a28621cc8a6435786ae1392415cb3714aa0cb4553473b8e7620aa482c6a5116523e62e38f9487a3179c2f68bf0851f0f44505828f22c60f148af43d19ca63aec8b083c722b50a3e1e883bf22dd07560ea828f17e923a64318b58918b00545ac45c799ae25fc0348b128adb1bac5ab44df8d8a28f2244caa5164d10fe89c843f21e111860ea87bd138e319a21fc5c703aa137c147c35f06c62f220eac36106c62eb20d6d18f08c10456462811505163c6413981c9051e10fa08ac115021e1b140ea8a3d021e231408a81ad03960454462810f147a06b40e4833b0912005487c8f510dae04040ff8aca835b11cc0d690170ad9040647c81011c750b1e07182c691a710e44594717831a2d3a244c4890e2e014407648c5822a23140dc81c9021e0d268ca8348918b0adc1468681022a0d2415b86751b2622ca08ac823022921ce1de913a8faf0f1c1e09136895f17e456c428f81aa02bc8f34115822a08361458f19128d050629c857c822b04540e18f5d095d045608a82b90cea47f408a82bf0572072472d867b021e1a2c106891b04ea0afc3b3833b02f605d400a8f51153a0504359420d84ea0a3c076827f118a083208ac115067616243eb887303960adc0d68c590d0219d463e83b3002a18b46f78f510c2e2e048a947d7822a162430c86c50676045481980151ea21f5c282818e8faf44e478583db22a114b63639140895f12bc51e4115821e04547d782b8822b043c29c80c901a223a418a852d0fae0e344638345068e234c0ba81150d8a23ee00a833b20663d4447c84f90202303488c48f9a06a3c2c07e911a822b05d454089db0dee40ca080c101022a3b2a47ad1491e160f2489f48d3821e234c248861e8faf2b743eb48e98d023062469d1c5021d14b61b7852c918f281c6d148c58cea35aa087c6c5116503e65f188c5021e03e476548c5a01603f476d48a9a082178455648a582f6060418946b38d66242238cc8c512d6266c4da8719135d225e97c8c36911b247c5f28ac9175a17ec5f048859396251462d8c2517fa2ba45e8488382220454846487f850e08543108a8290cb2c4c37489a48e771cec61e8547184520ae39d8c4e905328c44b38c450a8e30aa411c03b00ba00e415f481586a2138a402d03709c91f3600f8cb48e973cec1a28d228e5b05d427146258e961602308c5131e3915be37b872d0aa31f3431283e307ae0f74787441f99ea1844690855087ab107c2b783c307aa44f220fd1371e0a0f2489a441d883a107c7f647cd8c4a1f341ec83d11e411f3678983df22c51d1e4c2850513391cd600f838e8e170c5436b832e8d2b1a5448e83888c4b189438583d307aa3c92385cf1f07b6460a230cba116e611845c246958a82150c1c446918fde3a322b7cf07077a3c222a9c1791bfd142e2a98a6a89ab142c402448789aa121a285c56f0a1519061db91728c7707bc10546018c023bb42da8ef08c5f42ac79280f7209118968b2916107c23c42311ceeb21920f248604619808e0e3a300c5b71d6d10be21784128b8f2ff41af8bd08b13007c00d80d48adb1d1c15f45538dd629a226acb9909a915463088cfa8a5f123c18a44f3914a13ca285c50b09f23052296ca851b6d101e0cc84072319143631d918b222219048c144f39e0644bc1e4912489bf2b1c10a899889ab22a45d144d1842a2672253c45d17a9122615b82b9008a470a0d6c1ad057d121e44b8b9e887b1fbc72c84b8886b11c462643e78fda20245498d131ba5077624681dd068e0e9a1f2c9651aae39ca1d5c60904fa07b449443a98a1a141c58d435d8e8a0d6e26f8f3a866b0d8450b430f94220c1e19d800885db1b1c65342bd975213cc5d342058152067203bc077087907762468dd8802b077400a850f1466231c6d741dd802a076e28384a483ab37dc51e41d199f228f20dfc39b19c506c60c689768237349c40a8091819a031c3f7407f8d8e14c42e34015889e490c5198091061e00540e58c5906b2024c01a807f026e046c374889f229e27dc5738fa682371a54358818f108e02fc176870b095901fe04980350396127416e807f026e1ba43888fa6806b00d479840918d6228f400a860503aa0c3a00aca3310c6024400a811b026e1a5417685870d76234c4128809143e32040c5409190c6046c00a830f05da04bc0498695026e1aec46988250fda1e2c4048a19152636bc1ac80910c0e11bc21183fb1ba61f0c35a8621155d024649e8b14802b218c00a826302361a5409b830f0126070c519827d0c12302c10282e70d76209441487ed1ec62864048418b8dd22c5208dc4a505da005443181370d2a1aec41287ed0235049679d88b282372a4c1ac8f3b143d02460488b0480a319d443283a91cb500560288a5f00a2309c08d8125026e024c348805105da1aec41187d1104a1f1c00a8bff0396024c6f68b5d0c3224d41cd890515fe0c8c5758f430579049608d80930d2201441768015024a2ffc09b82ed0d7620943e38b5d16622d542c2893509022414661812f1561049608d81c301261a440288015026e1aec41187d1104a1f1c3488b211bda2d745988b550b0a24d424089051986134455885450342)))) (q (q (ReplayFast.packedGroup 6 0xcd623888b2864305f40c2840485ff3de490542f781920344345802305c60ada15ac57b01d64672156c017016603a46be89c9030a20d2155c1e91c9d0aa65c48da1210247d4155428d98260e7a143c1230a35070e54685e3151501fe021828c806b0bc4009c01300fe0ad458680348027014417b8013056a01fc0e58e8d0b062c3400a8f5112fe2d845b38a6316de21fc55a407f80a2004c03f82f7017d01fe1908013056a014417b801516b2298c55a828703863b7403f8aa31bee08445a18b2520660bfc28287c88387014417b801516b225fc5318013156a0a1c5b7869b06420cec15a82e70d162d9c1548587042a1e343c78a830d7a1b0c2aa86130c4231d4165847f0f862d8459a81d907f624842ea86a900122a244b783ad202a2c4c1c4833521dd068679d818e82133d345a8401380a20bdc0098109056a1a2c3648d768213004c0e181a106360ad4304827d04b600fc190915700f1004e15a8013028e1a2c6e34013802618dc08441d38bc22c0a084c2b503a6014417b883900a20bdc0e982b5021206840fe8d5b0ca9042602882b30211074e02881d306360a2c19082ad03720e42156c2b500260a2c18d86c90722239c15688e3041219342b842ada326043a0e9c20125560682097c7171211004e02886c9056a0bdc34580131aee04bc009c2b500a20bdc0098d4d00260ad4145831b00a20bdc08791e5107204220c8c473160d0426145831b11ce0e42009c2b505161b2434581090322070c13e8609055a2df40d086f5007e08242e580130b8a13ec833419186360a2c15a8109021e1b240c891e5044a0064473832111c6192402e820882130ad457682b505160c6c364868b03221754190915703a6238c4b7860502120b4e29c88e121621c4a0e9c28b063606442ea835703a60b4a1c8c225021d0d5e145831b032222947458baa8643014417b88b285a706842c483b0856b014417b8a3c855b08841458130855300545b38a6312fe0e9455a41d3a3ca043a0d2c1a5022203ec76541a59db603fc8054191991a043a08ac379202d043e8df82d2821b0e4461441098ce616a2065c409103a19cc6ca40bf802a3d42028c4df00a2043c36281a509be042408a80cb021a014419083230db222cc23880bf251600f465f91c8817f137c0848115019622cc238805106360c8405f81a52066074c086833b0db61b647568da7032247220d2c6c5021a137c084811501960e0c12c80bf00a21b3c34588b315821abc5c48e5b0d060aec0d28596822b072c746867f0575032e26f81150d8a032a08ac10d017e3b0408a8389188e072c31d41158d8a043402886d909be02fc08a8ec10e5618ec34586cf1f920aa40b3810911662b0435741158396127408a42ab8d16059c15d410d8d8a137c08680cb81960142086c4df034e1b141558109017e137c028831b067640cc45981d3021a11c43b688bf0fad043681981d306760ad415691151fce043489c42b5867645447f5810d22390ab60ea83d10bce2dc20e9c8a909122ab41b181d28557042402886db0655042602884df0212043e36280ca82131b14028832302121b6405f82b5008e045408780510db2137c05f82b50212011c08a88b305561b6c36782ad086a1caa156c0c9008e1a2c8e286af05c6008a0e9d0411ea22ab46678a970a1e282422741159406017431d410f8b121862084c05109be1b6c08790f92556014415a83230212302405f863a8213014415a84df017e1b6c068810f21f20ab479d903300ba18ec01083b5083d02fe26f80510db602fc87c88d281971b6c87c88b2817f014421c84df06360cec19083230db61b6400a8f51019622cc05f81151d82042208ac1cb03920e241c7834703a5042621c8ceb20660e240c881d2817f014418d83230642137c21c80cb116600547a8833b034e40cc1ab810925161c7c00a8f51067607547f39115031e02fc3594109834e0c8421c83230db6042403e8471022a1ed2084c71f03aa3c1488a81091fcd0d5e0d38321063610e419182b5181208a490c871f03aa24d44bf40cb80a210e418d80151ea20cec46980cb06ae3b0456084910201032e469805108720c6c00a8f5106761b6c0658f3b01a23f0402e810086af014418d843906461b3c15582b5008e03247eb805d03d6008c7408bd906de368c7e088fa857f0ff462642b988260e7a15bc0d11ef90ac658086eb16090ab636c82b111c106460cb819104de2e0447a4191832e46942b5411587aa47748d2826e81972e2418840c595be08544de40518d160454087853d09be0144508894680a3043c26f90bb09be043c0c8810f022a01440e581c3018a288c362833b002a3d4463280ca818b043c26f80c50323439c08a40c5821e1a2c26f801515023d4419d80c50c0e246c238852d0012064437a87ae818b043c5408051039640cc08a80151ea21efc0e18a23039206bc19d838903aa43bc26882ad057202ec06282b703aa231423087f30b5a141425642b79c8e1a2c40242ad8392070c29e82ad051b01ec7f44051822a043c29e868b09be0adc6e586810cf619d467c8e1312362b3c8fe901500a2005419d8f51019611cc0c9853d0afa05fc61c40cb871240cc5c0843e80a30454087853d09be0adc33d8acf0cea1a2c48d8681057e032c494841500a20adc340828d0cfe372c1c4882306ae0ebc27240f381e6) (ReplayFast.packedGroup 6 0x113e51d8e8c887f1ac4420884705ee063a048c67d0122423a21ec38706e610f21d2c6e90d620e921eacc5d172600521d2c6ef0a4a28e417b894a873f0b8c41e43578d0e3a74205434995823b2424587991afa034a17fc6050d0e384c33b8e8c85ef030c32c88b70d750b8e3cc8ab885c320ac5cd839b20810b7e36d825a85ab140c6a142c58a62101215fcbad00d2267215dc2e305190ae63f78c54856f1e1434142b58c0a2b2a156cbc9186a100462d42a996262d9c2008b42851b068c3ca428b86b2465a139c06904d710043af407f80fe2efa106c7e117e901fe2748bb280a32fb41b28bbe806b01fc7f44013806a014400982890d561f020ecc043197901460098c43147a01440e5d14f116507267488ba48373212425540c99d820822049c7d309a5014601a805105163c6413980c903720c8c1c84051806a014446f809282fb05f44554093806a01443d480c906461d4451181b9035e24ac05d8a2b1fb20a24049868b0392076445981af0a7a1e7c51e81cb08e60d642bc83f107f207d45cb41d991661a2c049803500a21ea414480c9064628ac7ec892b01761d440d781b91446072429e8a3d08e6209c0ba8ccb03ea46dc16d41c989f607240e5843f1165072e16a8b5883930e245c084fb21e6134406288af08c1069e62188b281ab237c51e40c9806a083401a80c918860142064c0d5019214c445940c983b2035401a805105121a2c064826b0372072c0e481a68193076406a86730572162406481d901aa19cc15c801b00420d22135c0c9006a0144135875083b3035401a805105121a2c90588190db606e40e48a3d073e0a340ec82e0851b00d4028920b1032035451e839f0db619cc146835705b50a3601a8051103203540e481b924161b6c1d241a798a60a3462a40c9806a014462180d5006a014406481a705520ab4144868b1812113c16242ad8d1601441448c07092628ac36d8c89064205ec41a42a98d1601441448c0709261b1c90588190db606e40e58e4918263bd20d3c03500a21ab406a86c705121a2c2568035034e01420ecc17b19123152068c39b12390326049803500a21ea40648b8101a20e2427d81d921c623e20ecc0c9006a01443d4809301a213ec1c48b8110321d9c47c40d181920354363803500a20a240e58a2b05761b64791832f0ce21252064c0d505fe231c06880c901aa00d402881cb14562ae41b984de83a721147e490a881ab00d40288c43006a014406a81d303b2113c14482b51165076628781d9006a014406a8289039628ac36c840b1406212c2c782ac83b3035401a8a8101260aa40e9838909f600d402887a903b200d406a8a81006a01443d4881903a60aa40498500855300d402880d50d5a074c0e58289057628ac367849483a7035401a844703a5069e144920b10321b3c36d81b90396072415440d5806a01443dc851b006a01443d4809303a6069c0e581c916b203540ec8db3031d076687184e50b12105a06ac21d01a9069e04981d3006a01443d4851b01761d440d381d904d7143451e41d996b207640c782b71092270a0d3c03500a21d4436d86d901261ea428d8289034e212c8da80ad1f0e0b7c0bb81850c6e09ac1ea879310520fbc398426b8de609fc15f820e834f00d402887510db2074c28d8a3d04d6069a0e9c51b01a2074c0dc82f706930d2445942f78126074c0e58b59006a01443d481af03b20b5623087eb0a520ade5b0926314362c4c2008d690a6e1f0a0e9c03500a21d4451e850d006a014428d81d30ea21b6c16a81e9056d0b5628d80d1006a009a0eccb5916260d8458141d3806a01443a886cf01261ea428d80c901a228f4348872b0db60a2417b868d06b2009c0ec8b5905aa074c5b042d599ae2d849318a1b1626100416a80690d82274228dc03500a21ee4287c03500a21ea440c81cb2416024c51e82ff0a0214361ea88b28a031d9c1c484fb082a139227dc1d50f4913969318a1b162610042e38f9285ff00d417f805089bf1b643f7832e818b031462d445f88c6117c48944ad957214746d1449594561b643458e252369122624a881488c316844e3858518cd0bc61b2856685bb2fd42808c4a84531cac17185968127024c3d48012814b008c4d080ad09c1024e049884d0126004c51586d9236a024c11481cb00260bc440c804705ba0294144877f01aa02b45198ec1229e065430f4229812608a40d38a3284d7011c4c842298126072c00982f11032011c144877f21c628ac36d86d904e6039435884610b123c8c60480d5045202cc05682b91f0e0b7c0bb863704d6386c1f7861e84d709fc107826b057e0fbc4cb850d0e31118604981cb00260bc440c804701921fbc3588e8d14790bf625986dc8127024c01a80130512246417e444f8d161b3436d900e85ff2e2417f42fd94660bf48a78a1e88731d0c45944358dd2383217ec013006a10d47bf80e514661ac445988630dd2498c3888539105a1ad417e8b1513022c147f983610fea0b5431483fb07a208dc6d18af8886b004c21c892b0176076c0728434887f301c609879c8873004c07286b119ae218c374818f05fa3ecc58a44358d62218c374818f05fa200458a43d58db2228a1cfc6d90c6e0e7a15ac55b05690b166038c1305890f4635886e91436498c2008b14874b314c1904287890a0a1a1cfc1f10ca10d5e0bd81830809)) (q (ReplayFast.packedGroup 6 0x1b63448a0d0cf21a04246885f172201b2274cf010a263b521f3c3e7131e3072273c0fb01fe3b8224ac0270ee5107e1d9841e88db009c391445f83661d221f3c98f112d0ea68878377998e40a4262902486af33744dc83571cfa041c763435793721b8c75e41a5834a408218cc9b7197503d65cd8e2f0faa042c07a8eca8613005c39a42ad9aea0c62091ce1119b9009e0098026818b24ec56f8c35055a0314091905681230dec048834285ff0d5c46a42ab8a921252093c90d08be24c206ac799024d009e06a8e0b04fa0aac01381c710063d240b040278556009c43142ab9c1603540d383e7038e114c17f880281ab0ea406a41dd88da3ad20aac1851c45035617383e702aa035418481dc81ab0f9c0d380d50c0a228c1f380d502aa069c62180050692453c26f415587ce035430281a70556310c17384e7159611cc1bb8193187e06140c1815486ef0ddc26f44e787ce035415581a71886001485d84df9ff225fc46680d711aa2912155c3e7034e0b9c5f588df01aa0b1430282ab166a2fac52488a716c20e6c4bf88a709f23fe400288cd00fa01a47cd40d585ce03521f3c02718862d621bbc8b908da3714305837715a24702190c60514060e141b88022861307340f68edf1cb227cc5d842f39f8e17f2162c6ab13fa07b465142ab9382375c1a1429d9d02110210ac18f24c6085458942499186333a103c68105260a54858840909be034a0e9c0dd09bd043e2a080cd177a423a06ec0cd06fa423a013c0270d4e21ea013c10f014e004c0138b25116638c451e8b6701ba2d8431081d31686120c10388a71bee25fc3a081b3018208542738ff8842b0bcc17b4207890638c434b85870bc20d8c4fc9197053a1d020e9c79d04fe0fec45385e106c6228206ec0a700262d9c4598027164a043c51e81ed1dbe03745a181d3114e11cc63183ad1be644320e9c01305ce0d8c3a085050fba06bc0d9820704fa25fa06ec0dd0f3a155c20981731769043e0538013021e2d8451e8b35004e2c944598e3116ce074c4538df712fe2c945b387410366381406087bb229e3fe20e9c69d0bc2310447687f6821f029c0098a3d16ce07b40138b25166a120445982e71c621a640878b430a9e074c55a830901be1d047028ae310a9074e0098e310a9e1a642c3848107ce3fe41b38a8904fa184c4bf82150e822f2c6c6410f83da14c408781811ade0c82087ce350589009e4598743004d034618f810e804f009c0538013166a22cc29c86891c621a641248b61147a28444bf8b670c421d040d980d1119e229a068c5e101a1009e45980a7004e004c59a8b610b0a2ad47188a3d03a62d0c2a784850e82233c14288a709f216ba0e9c01316ce28f471886210d3a161455a85390d121664363848d03a608546c6874109da202a013c2e70d560aac0f680a700262ad459a88b30b3238c434c8b670b0e28f42748b430a9e12141f38ff9119e0d9c42f802704fa075c02287fa87cf10043ae82850e81074e4bf8df719f2182445381d30bc21fdc23883e689db0a1452344e983da14e42468321058b0b6c0bd818305890f9e1f387f884930b9c12481ed03020c22272ca350bba28ba254c27d06cd129e2d684a8857b09bc9a48442835b06b462884a71741088653891ba83930724636420b89da0af2053c013075101c6347888e804f3f5c10580270072029a02dc2211285012e03881c500b60df4066804a85570a4c15544dfa28a437a211d0af084513462838a0e897b450c2dd90d4895b09c41b344958a96248a16ac36305a9124e3958f96837f05840df8862887f290465e44358a9e14520dfc6e9037e1ac40098e3085ef0d9425541bf8316004c00a81bf01ca1ac437482f70d121c6c51e88b3113e14e45088981086a342466c80bb0fe616ac4348d251436100493144358d620d842308dae85ef005407286e905ee10d20dfc0150e36124c07286b10dd22adc5b482851b0a260451e88b30c1237dc21f8daf0c4e0d24000836116c62cdc6b28e0d037d124e07286e9156e242c5938b6923562b347584461907228f221fc6e90d6228f445988e31bee09f413186271b5e383459b8b6306c2149c2ed42f78d622c9c51e88b305ee37dc2818dae886b27d44c08b270a2e0d9468442eb93ca0bac52a442980261c6a0e1c0e503850f560d980691ee10f4620490b1062a3f2406943a5897e1a4a12cc4bd23f102e612c80b8873f004c390415d807e05721abc6e90a2d0b8e0fb82e483a714e424688dd05c6074c1cf428786ca168a13fc4730a6246920eecc5d04fe407a0b0c3d50d6222cc3588a3d02c21ac430288a3000905865198a1f02c2004c29c81dd0c0a200c193835683bb07740b08c59050e14e43438a1106e6104c03e86b707a21afc7d041dd8d6228f435888b303ba0584634801500260d2421a4287870e10fc34841dd8d6222cc37483a502c204dc0ee8c591aca1aec41287db0d6210a41e88a1b113e2cdc1438ab688530dcc55c886883bb1ba462c8b1502c214e43438a11026e0e946b286bb104a198c1ac81dd07a21afc21441dd82c20e1c29c81dd0d2110fe29981dd827607721d2c16118d2005400986b1069222ca0b0c013026e05841d283a98d622a1a1d2c1db0749058600986b1150e05840098137075210fa0b0c0130d622a1c3028013026e228c0b082f78d621d040c782f7113d) (q (ReplayFast.packedGroup 6 0x73414b832102760032001c41d0a6a000c3438e8d070a19fc3388591044a0ae409d800d1085048e30386528007048c29a8003035204e45d78be6835314d40c281390805000e09186c70a6a181c0d5802f0a46000c08ac02f0cea00360c282d8800714d430381230d8e06ac017852303961b744df840f083a06a40bc8559030a157400682d90a02005433f8003058e04541bc803d171a0ec40fb91fd07e20b8a08ac5590aba0b1c0c185350ffa4a2c90c81150cfe2e340fb8216858f11bc1d883a11e35000e7e1827b086247e41f884d505f2000a0e5c6d50cda47520d4d1f90395048e24a85350c0e06a409141ab8d1632aa0d4c6c70616148c36e868b005d048e3038495081e14d41638559083a125429a8607081e0b1c1a9822503521b1c0918e1b1d161b540d58a70824710740a384950a6a181c20782c706a608940d486c708de10b474586d514e2048c0d5c6a31165048e11281ab0352007400c8c8d0c6e048c32842c78d8e0b1c017866b1955048e3638e8b06a605e40c281830aba1b5418d868302460c5406d4123907a0b6c362820302450b6e35782db04060d5a24ac41d0c0e14d436384950dba0c2c3d8848d0932126c698844308de213c1c7449b8a6a10743038495137e1b1c36e830b08061ec424d848d06364a2c8ec817909bf060c1ab44958a6a19ac5f3441d883a0c7430385350d8e1b7418e866d1d15107620e85350d8e0c743038d1106d110762e7802e87f31bb453243f7915a0fc6009849483af1bd40b6416f8a860c9403a816f16f10086010801b03ad0f5651084e487472d847a8908b22390e467a8908486bf15d423b409f849a027c3b543198a2246a217bc01301a50366056803901b10bbe753855e858704dc5b040b381ae034c0598314857f2f1479640d980260362140cd1d1a361b720b7c16f04220e8a138c6771821073e2a080cf039d053e74b86dc8123024400240f5804e0a9a062c0130187053c0618a370af214f407a81bf0dae031432b82710af214f46ff8d0501ae07f47f0427181ea37fc0ed414f8af21b5c062853d146e03d40df82711bfe053c024856e829f28dc2bc86d70a7a03d40df82710aa1030e6ff8579018a03d45008b7b0a7a030c48840f581ea053c2bc86d70fbd09c60ff8656829f03d40d780c50af214c429e8dff146e053c2cc84fb0e8209c448b8bb7175a120c06184ab0f9e18ac7fc82a684e31d046ff8a37018a053c2cc84fb01ea06bc2bc853d058609c414082f70cba31c42d0428185021fd431582a7054a009c1418a768503271c5fe42718f961f3c295862b1111053e3a08dff01ea06bc06285790a6214f451b8271057e053c0c780c3122e0d7c487414f81ea06bc2bc853d1bfe28dc2bf8189029e28dc2bc80c501ea06bc29e857f03120a045b9890f05de0a9c3be85a72396071c4c44281946e37fc2bc8531018a0afc18c80f50a7a15fc14087cf0a0a480a18ccbe5176e0d7c5c142bf8af214c45a18dff01ea15e429e8a370afe0afc161cce1031d0afe0d7853d03120a043e78ed9029f247c14782a70efa169c0a781c7057d0a3e0138852850306bc0c4861b0c560a9c15280270506071c286427189f624ec61a8bf50906030c25587cf0c560a9c152802705062a3a0dcc3191e7903d606285790a6214f436d86d71bfe28dc30980f510ee31644c8840b19d6385c40191af04e103d606285790a7a1b6c6ff8a370afe0e2414081b9188647e4362817501ae19d4101855102e605dc18980f4837315e429e8a37050209f403e80c51bfe0e2429884fb0372477c06b88d51fea3fc47f7841d07ba2dca140c2c30af109c601e85830cfe230437b839116fe2dcc4878b83173a17ec55d41b9851e31644ff8b8f16e6243c4c484fb07a903162bc853d146e16a40df85310dae37fc2bf80d7018a2b2c6fb83f107f201f40b9817523be07e410181770d8a0b6c46a84df1e8e10747ef8fe30a262eda062c5790a7a37fc06b8a370b5206fc1dd86d70afe2b2c6fb827102ea05dc06283f700aa07e410186c509be23547ee8d551f9e3f847f18fe51fb63eb42648455033216e41648738818b15fc2bc853d0dae2b2c0bb817502e637dc51b853100d60d646ff80d70b5206fc36d86cd03123ccc309834507d61be426f88d504ea0be40fb8d3d0cb6332c62e8797148608948fb8885018a0a042c3888d03721f3c31582a30e8116a62bc853d1bfe15fc2d480d703fe07f40ba82748b5315e436b8aca85d7009c1758b348b130eec1db457d8c123dea272c4e5144d15ae00987408acf00647e945558d62039417c4537804e289462f45278a22157a177c2ef160514962a088d08a3b12142a7875c8a37131426690488a2b188c77483df078a3b9a287c56d18c1000e87f911b21d63e2c844800320b913ce26a8f730ea50b8e2798b02826719c433f82e302651436472895d113a29ca283c4d11399140614b82d880ff01fc5d6437786ee4412276d0d9098e406a1aac413032e0d520b6c17102da02bc7e24375920606345a441d9920e06345a6406d826e0054355806c82fb01240ec40358a8200d4591406d8a8201b418a80150d6220e442f406d802a01b40be8a9b10bd05f62cc8689002a43a40f68ea102fa1504858417d868a0e3473983eb02d101b600a90e90a821a24036837507060dbc42f8e730d9e05a486686f502f9) (ReplayFast.packedGroup 6 0xa54011834505ba28f2103c48b11ae226c149829104c6182413e822b04ad01ce149829100e50746149829103a201ce10382630916183c03987fb008a32f2103c263091642c436b854102fa20c4206843e83a30a5414982890cf6098c3448e6b00460bcc5608f3b0a72081c3cc843d11a20742179c2930cf6098c73582f30c1218340ca81610a4a28f217cc60914790bce33d852103290b5e356848b05ad0b8e0bf8bb885bb1ab42458f2b088d0b6e1b5883085af03ac27142c781d20a5424586890d5a3ddc18a865b0d9a0b5c3e68025058d0b5e24583150d9a03a434483371c910b461f58f76834f069c24b88d6858f061417242758c5e139c13a405b80b6051a162ca7f074a30aa083c4bf124a152c08342b982ea3aaa05ac0b7016a1a0a15ad00d02223b3213aced30222404a12ec27504b90abe1c4838f00863d1213ac799076509764b480d684371bdc6eb8550842f476c63541c381c20e6c27c8589207a3f047fb4135801a28f2094c5710329041e2a3892c81df02ec0ef801307aa02f4060813501de0abc2a081070de6085c731837d14da05ec2b48356820f004c1ea80bd01de0abc0c986f281df004c1ea80c1026a02f405d89370a82207408280ef020e2a542f481c2820f150440e8107025224e42f18c168253039409d893e820f004c2f48555127e24e2082c1070bd2041454a4107820e070c0708c16820f177c2f181c3020b038449c40ef8176077c00983d5018204d407280bd126e04a40778013014e155480440ef80260f540608135017a077c05d8189020e03bc0828103043624dc0728129205a039409d41298a822074094421b83be2d84157821b04b904a60bd80b702521f942df908e84bb150440e8da5164602dc12e421b96c2077c0c4821b04ea2c8c12ececf205a07ec12e427583be15040c4856304ea05ec09487e5219d0abe4a0893a84eb2d8477f82d7025e3bbc6d285b9091e122c1dc8f16843714e440e8d671cc60df48ca821b01ca07a45b0825d030615fc392863507fa180212ececf203a0fac2dc903c843714e424885691d9d085e0ef8563026b04d400a8bf283a717a45b041b1836222ea0aac1551aba08c483b907b099a40120e6c9ef026e2afa0cdc25d033626aa059c0450165031656584730d8a0a7c1018cca816702cc19540038006104a05ac0b50189072e5fd82dc83770eec3a341ab804e28920d4cafb0352310c51f800d188625420d4c50b14d62bec0068a668123181404841618916074a0a7c5dd16c105066598e7f078639b209ac0e517e5000e0018418822b14ec3f340c386f614e44178045016500360618531001a209c0618605026a050408a85310ab20da208ac605119604520a0c48d103d045609a8412818b0b4407640c38186053c0908141018a04d400681151bba47a48fc86a701da0d5a08ac115001a004c2bd853d0a72035a0aacf691eca13347a5414f818618148f883428187030c00681150afd030e08a800d11d604d406182a90c0a04d41aa80c30026050408a800d029e3f4406b88d51d85053e302813506aa030c0098115001a053c7e880d711aa3efa0a7c135022a004c3028355001a040c0888fd101ae3fea061c13502c2071c06280050c0a04d40b091e5028204dc0b48013002a053c02280d701a6238c05780c2829f03140028137001a0454725857b0a72053c8004141818a045409a800d0c0a00ec2058c590b1e00f41fe81410715031608a84730c0a03120a7c01305fd045600686051406045468b82b51bee089431b8c5d13fa0a7c1bf81f103fe07f41b6817f030a060c0aa8501002a3d4407c41158c0a053c08a8004829f04d420a86050ab60614004817f1406004c0068687100608940dd814f0c6e06a432885730c4a34e4193867f05b106a63628605140604d4401822500260034343817f030a18dc00486510ae6189419382d90cfe3a340d48342829f181450181351006089400986870a72127410d817f030a06ac0a741bb8ab604d44018605140608940098415001a31744fe829f058a07340bf8185001204ec0d4821b11c606ae280832683533a0c1fb803b170246e209dc01305f104d6756800d82f218140628a3706aa04d40bb800c826b18143438d190aed0316062864e801b00340e381350db615e4239813b00260c9a09dc123000904d600686db0af211cc01d81350c0a1a1c74a8a1123ca05cc0ba82d9081a09d209ac6db0af211cc091800d0c0a0abc17c8a0308a60014112832702e62632099c4c722ed048e3028115853e47c43628d39242500363028877001902762c582f30b7900be2c7832e801b1814343802f001a004c17c827d1d1a280c1128677013a11cc2bb8173000a030e0d48326813b004c4c981790185003600683f1005e3174302847102c2102c62c867f0b2246c40bb817502e6027409982d903de0e8a006c00d132500be3028651001b317431b4003883a181c001800d0a6a1b1c09a831f0dba19b48f3400d805e048c1a98003083a1b1c29a8607035600340108e5723ca072c08a839f008201248fc813a83530ce44c6413b8e3e22ca091c02f083a003400186c70a6a181c0d58021220e048c09d848d102e2414177402f8006107436385350c0e06ac0068021005e1fa4091813b8c0e11bc47b92990885003629a800d10860c82006c41d000606ec11283710006))))) (q (q (q (ReplayFast.packedGroup 6 0x112c116854522f645b41a6833108aa112c8b6845122f60d3422c91852256021c13785f1030202141dd85b10b92170c8a490dd1d2600040bd80b520ca0b04047811321f64794864404181ba408c118822f1ea64064020807a810705d4852400f80ce3a1c11890f311b21eac3878083001e30140568bd2801f1444007817b20b103a645f846f0c5903768f28c8d0411030e1169167220a030c7cd8235046243048f290f4818708b40f140b38c7216c4058c1370be9022615f8757029e072a040c8e906c60a3a032d1591835018e05d816e80c3018c1598567008a035c8ca874d0f320e042d2820100ca19bc363806104ce105c27989870011019615980d7096616942b38063008a034c05786890e9a1e6405880650de60dec1c0820109aa16648ca813b032a0b046af8275011203941d381a91052157c3b4406586f61aa43e6813a80c70acc06b80c3010202cc032806281670acc06b85390165018e15980d7001a030c10083810102018c15980d7001a030c51f40818566035c00680c3193611e4159857101ad01860f9806080cb0acc06b83490275018e23c821a80c319bc33b81690c6604dc2e9861704d1017e02f86e91125017e009885700c6224402f873f0ef20ba4621886680bf004c42b805f00c602f4030814c80c720dc448806300c901ee218807a80cb08f4440406380ca0c94031801301d1018e0a98e770d9205cc115815302f6018c696827702fe3802032c06500be018c0408153245233246fc8173244e05fc61f40818026020407580dd0a7a387c87c81930af605fc29e857b063e0a7c0878163219e137a087c88700c2017c0318f59233e18c47ab8f610b6e3d7a075c88b01bb215c074831f01d6048418f83f710fa0374087887109f221b2087c0dd053e0c7c436887100c2017c44383b707363e6c0ad906081bb037405d8ddc81d7215c1fb80c101ba21aa074c0811c3d0376409885c80f312442c4903c80d714e403c8263002217cc79d801906b601ac039870280f300941ae860f1e76006403c8433085a36aa03cc011004a098c73580738d920c1a012c025003204942598a05116628f400882630d120c3c055403b80762b04797403b8076098c00c80790916043c02e812100220fc409d801506763d4488d8ef7020204440ba80728077122c37f80c704c601e4087803b068a37bc33a84451ee901e62a08d2902ae054406e8d9d11b601e206ecd2901ba0544066817b0032017430f40dd802204ea03cc2631cd6006438188d08033048400c82631e5e02ac51e407386760e4201dc023052e0c5a00cc0110d921d1436386cd0eca01ac183401189161ab403981c70032004401d804900f219dc0f08013036e05840e84079802201cc0e3801900761ab4245868903460aec19b80e902cd00ee3b288311b3a1b3402284b901d6122c11083368023004400c81c7171601cc356802709161a2401d81fd02fa0aec36580dd00f105f65c5812481bb484c0ef403b81ba00640e3848b0a82086434486ad00e600ec0d180110576437a06ec0110032071c5c580730d5a122c34480dd051a0aec00980d481bb009c0098349032a00ec100821300f20394097403b804e00ec10f40799c7e08040b440118032071400882631cd601e434480111716098c17c86dc80f3122c0398689002225940e3838d0a8201e416382f680f3122c0398689002225940e3838d10610046013801909161b3410c80790022007c06e821f03e601e476f801081bb07d482840118cee1ab422b8185002230b203cc3af08ae061424580190d9a086433b80730d5a07840db80a4803300640be8d9d06d6122c06e8079018e008c0f4848b1e7e01cc695417d803201e4245817d216209c20bec01900f2071c03986cd097228a4075c013193d01e63a281c700e61ab4131848b0d12207416d8831237a369436b86cd06fa069c5ec8078803300645c58263075628f2012cac11165006613180251cd6006424580250ff6071c5c582630d92081c075402580322b045c5848b02fa0c44366895108ee00920bec1870c1200640e38b8b00e6098c39582290d9203ac0be820684531ab434482290971061e00c8ac1038e2e2c03986ad09161a240ef847501d612e40128229090e423c3169187037e06b2075c48b0d9a05a47608310804b00640e380730d5a098c2458689097208a48478311004a1b5c1a88078804b01cc25c8019038e1ab4131848b0d12423c18886b90dae017400d8078803300645c582f88033071c03986ad04c6122c34480eb04ae006400d803f197a061c3d9859705ae009419c82e484af0a440398257097203ac131805d0512071c149859707563cec5c5847d0aa22542149c0eb00e6095c25c82910b2a339a148c07304ae03ac35686890911095e07582890916095a144c0730d5a122c271865b068a0ecc144818508ad0a262458689034e0f92138c01303a1095e3668314840f081c0ef422181d20bda0e3c60d04e2071c11080e9087a0d02110c07304e212e44588a3a83a3069c06940798b2e0a3400c822080e72e2c0e88079019a0a4c03990de840f182413e805d1781074603c8289052a0a4c148826301a6103401f8959147901e641880738cf6098c34482570c120bf40398293052a008c1a281d104c6122c17180790a8205aa03cc07305260a54103802306de01e212bc0730526) (ReplayFast.packedGroup 6 0x32ca098c0db003605840ab868516c20edc0a640db8cd219942e987e301531b440ab816100361b4c34386850d1207e40f88cb71966321c09b80a9057a0e2427d8c9c815304dc00d815702c209bc65286870d0a45e46488c9d191e166c2fc8c5a803705840ab86690cca059c1db801b015207dc2e940a982c2022c05483d902d1006e0b0808b01520f6c0b381570da209bc369817f057a45e41d8801f0cd6076c3d0866d047e04c409e824b036e1a2400d868b01b60cf41db85b10daa17346f182811ae2081470140a982ce05840ab86d104de1b4c0bf82bd22f20ec400f866b03b61e84336823f026204f412581b70d12006c34580db067a0edc2d881a31be2341c6b185cd015206746e841db82ce05840ab86d104de1b4c0bf82bd22f210ec03381e08347059c0b086d302ae1b440bf82bd22f209bc730843b00ce1a1c3428e6f0346324473681e11be209f425741a382ce05840ab83b70cd219942e9417f8d0e1a240b0838903b505a634283f11c6d059e0b0808b02ce39fc1e68ea282cf058404583e3079e39e20a0c1610116055c34386690cca1a24345822d02ce00840ff88f703e22e341da814082cf08b40ab816702d205fc0d18fcd03c232740b0808b03cb32cc0f1c3d7195906ae2f781aa83c305840ab81a31f9a076e04581c7838e07461f183d91cd9071e73381c587b63a8a0dbc02d005636c20d1c17f02c2022c0d189b1028305040d4c1a91a6a32820d4c3c1079e32720d1cce519aa0f3c63b417f83f2068c33286690bae0584343868502fe077c3258dd5058505fe0b0808b19ca39fc4d8817e834707e40b081570cd219941db81e50ba505a60b3822d02c2055c36986d102d206dc0d481f90406433c71981a31bb63a6433486650d0a1a2c73a85d70b7211b20d4c1b702ce05a40b0808b035232a473a83cd1d2506de0b38169045a05840458187145a06a60b0808b22f215420c3c16102ae1b4c36890cf030e068e13791790875061e10181f902c2022c34386690cca1a1434585d7030e39fc716846d0bc223a20c3c16101160f1c1e28ea282df0e6c236416982c2022c0ab86d30d0e1a243688cdb02d233441c482bd088233541a383c9071e00f463b416982c2022c1e98ce482cf08b40b3816f02d2068a0bec08b0da61a1c34486d11cea0f4c1f08e5d02fa32820b4c1610116061c0b48e5d07ae39e20d1c16f1cfe061e0b0815704760ec20b7c161011605bc0b4817f9cda0efc751417d87120c24123803d053905be0b0808b07960f04733816982c21a24123822482cf019c0b0808b02ae1b4c34386690cca1a1434486d102ce0e2418482bd02d205f41e7824702de07e401e85d71d02077c09b844116c2192c6ea416f991e08cc643416780ce058404581570da61b440b3817f057a05bc0b4417f82c21a1c342868909f604dc0becdc30466380a0b7c3bf1bfa08cc6df41699b6a08cc6fa41679b6208cc6f8416594fa08320b1c68b0aa905865fc91170e5d056e3428a1f1051055e342911f1165054e342897e829f011c383414d991632842dd8cb6824b3d4419d813b1c4e38a467c41138d320cb4900408b81160a7c819408b95fa40cc04581230561022e0098afb13be2c143758b01022616148198c430242293c1fb8af5048611343bd8775011614ac75c85a11e9e2bda089cb050dd62c044ef8afb0b6206cc8cc896c80e3140c038410f8042085a03fc20b00fd041e8bf91890a2641a2075c8f7055d03a62628f40816b06e459780b51f11037608389250556249a061c6eb16c502d643984bc813f022c44a408fa2aa159484a408b8ec6022c047919881170fdc0068b1d12e2004c4f181b301162c940478b1f0b0a310c529812109762c5c3bd87751d7214ac58c87bd0a6243e4579408b80262c740478b1f0bbe1ac44b889e3051e32e404588250021023e14f818e811b0dcc01740718a122c6a008c6e90de22d4451980e5004e00443748b3700e21aec0478b76802328cc374808d03b600345ad80e5004e00445608f3b130202ec1ac8d09002627d2046c74301ca009c37486bb0d620234593408f89ee233c6d7408d80261d04060865880bf017c04f400780be001a043c05f1799021602f86fa8107017c31f400f801e38da03dc6eb168901565a280418dda2ce201fc28319dd003e2ff8d00800308b403d804100aa0794228800f221600047fd81030105000611680851f423a24000803f02c9021611682350462431c8f290f6801f115422880c3010a3a8c70c8e37045a47740f1819719be08d400791e51b7d021622a84510186151404385cd0109021e0748602810b0d34042868102f6038a042c6030b8617248ee80010d0631e4237863280ab116403d80410a8a114439b822d03c6015487e8fa9046608c4865911303fa44ca02ac54508b21154228873700aa45d41a691dd09b210bc0bd840480ab08b40428ea500a90216339817b0476038a02ac22d191a424c0008a7103cd010622c904b08a2410c22a903d00f6015411680850eb20104813408580f6021c046822d0a8a16c42e485cd010a00a4824901d011e037402c870f247a02d206ec3bb07b62bbc216903a816b33fc1ff902f2045023e6a3800109c209bc1dd80590e1e48f467f90e5204502161168fb1181e3d4c0429027046208d481191e52031021611681e480f7112c822845108aa)) (q (ReplayFast.packedGroup 6 0x33f411a800a808f0174014800f0002006c36986d50d0a1a2434582010dea075c46a804703f6032402c405d8052003c00086d30daa1a14344868b04024aac02e86f5007a016446a817325010166368801b0daa096c36986870d0a0a046798cfd1a0e002c2cd8235137900a6007800100361b4c36a86890da21a2c10086e902c600a495586f504b633947108dc3050208d402c40298dd200a403f8ea30d121b4c2bc84d080ff1a2400086650cd60fb475184dd16ed00a60bc802880b3267c060895280531a2436986d50d1600a402c80bb0dd2145c0b5817b009901c612f806e80b300a4000800f0da61b5434486d1009a095407280d90501013600780010cca19b40c28f1504a900a60148a1e808f1a2434580d680531b4c2bd400f87ee00a40238e371c7a000400d86870cca1a14344868b0cd61d4c0078fc5015a138c19b83ed23420222023ce3d011601340458051008e38aa028c0010d0e1a248be40299c7a38dc014801b1c121a14344911f0c860432026ce2d079638da023c3d71c6d00a634386850d12054c2398471011638f41c48e2b026e0752003c01b0ec100060ab80010e5e11cc5fc4001808e00a4000808b000e0f341ef872f009a11c473a40478002022c00383e30e5e011c0a9402980021a243428a14800f00040ab800702ce31fa003c08b01be001c0f28c9c800f055c000872f0d0e199434286890cd60e2423880970bfe138c0a78c7a800332b400086870d12001c0148e67068a1e6c30c8d4701e23452014c1c50115001e04586870d12001c014404d81161a1c34480298712343a003c08b1a1e39e404583c900021cbc36986650cd63a4c238842d1f460bba000c72f0da61a1c33286890cd6055c0b480010116001c01484dd1a1e0e24216847106d2056a014c001011605a40ab872f0d0e1a2401484710712071a014c001011605a40e3800102d2055c00d86870daa1a241a28fcd0c3223dc075802900e2345408182791b2d00a66df85ff19e5001e74f8001011605a41f18ea880031cbc0ab866b0cca000426e816100a200040ab872f08de0eec0b4804d0c72006c34386890d163a7c70c8e511cf2026c130845501061c3c1fa821d00b2001c02f8029099a365c618814c80a305a40c081770102000439781570cd6199426e8160800305a40ab872f07d2000402880b302ee19ac33284e100fe02066a380f71b2d01fe344847308de1a1c342816500fe0d940c740518cca19ac00084e102ae0fa4397846f08e605a434386850d1201440408d371c8a021c72840818002055c1f48169010202ce69d80ff1ccd02060b4800101023a8c07f8d4e81031cbc0ab816900020144332866b09c211bc239801b0d0e1a1434480811a5e3864043c4c702ca01fc1b28a1f17c102060b4802d0e5e055c00080510cca19ac270846f08e60eec31c86d30d0e1a24345809b04c21eac61780870e2a08b422884b70166043c2f88db906d2166c1f340519a9603fc74f40018e5e006c0ab83e902d218e40c080011c3a39a47548e550f561c543b8824d02ea366a000c72f0c72055c0b480fd000205d46c340018e5e18e40ab81690102006c07e80df07760b9c088802d00a2386404d82611f760004043405180a205d46cf405182d21cbc00d815708de11cc1dd805102ea35fa028c02d0c72026c13087ab010e1c5425b80b30d0e1a1434485070eae153402885f682230fa40ba8d8a81fb0fa407e81111ccd03f600d81111c323a8c3d581810e2a3f2c728408182d20fdc0408d83022238da040c1750cca19ac27080fd1d3e03f471c816902ae1cbc0b78e7b1f9a0204734416f9bce05f207ec16902ae1cbc342868b01fa34cc0b7817f1a7e379c175417f9a663f3469d808187b2022c237808082df351c07ec16902de131c07e8e3682df05a407f816e82fb1a1434582ea82df1a1434582eb1c6d05a60ab872f0cca19ac0b48cad09c205820b4c157195a059e00d8c930e5e1b5434286890da21a2c2ff8c7b015a23bc4c58c7704b6321c11a8997037611cc04541618d0a1a243a984731701055e3978153803646820a6c17519d102a62ee81d280e3022c344807109f9011e36986d50da2022c0e880a9008e17fc14041419baa4782098c5b916c1036e68585b919ed02a6343868907d21c1a040c6870d0a1a2434588e9051e0d947fc401b82c2055c00d80a901160204098934903c63272054c0a925c6080c0b081ff0262055c9a4826f072a020400d808b0da61a1c34286890da21a2c21d8141230236f4719859b09f6036c0d5414182c2055c09893490102022c1ee83d31ccd04c60a080810152006c0b086870cd2199434285d703be09f43258131194239d40ff818702f904c605481610d0e1a1404081df0c96006c04583c7026232a41018e3282830204054801b02c2022c0ab933b03f20912040c081003607e46594081803605840ab8081076e32cc73f82031c7a04c60b0808b02ae1a14345816f05d5020600d81610116055c34386690cca1a14344868b0bae2e346598345040639b40408e3c81b7009c0a0827d002a054a054c0db003605840458689026207c40fc81f7015232cc64b81a9004e091c31d413181b605840ab83b701b605040b0808b0d0e1a1409881df1baa09f45b085ed137504c6098820301b61a143458e7f1d5e378c71e85bb08d904c6098801b026e) (q (ReplayFast.packedGroup 6 0x9f4304831d014a001c00688e90d9202ac03f800b19820844931865708b611cc08190b30c26363440785ab084a0392092c2510afa1e8a031c7770f16018a000c001024904be00082a8822b00041624113800204ba088c00116c1043e00081c8821b000410a4105800206b2081c00109f503ee0008ab481e300045b540e580022c4a053c00112fd026e0008b6e80db0004525404b8bc2022a000ca1f146600340004015a0be45542899146802312340034009883e022a000c863014e00540728011104a1fb40828001037e06bc2cf865f0eee004c15081cc8003005400888250fda039404d80fb064a150407880010b460d640e781cd0bb202ec036824f1fd100060d7810d002a004441288090fda026c004848d000e1a0433e86790ce6040c07d85871bd62a640458211009646540f48000821b03ec07886091bd103c607d80090cf2148404d406d80121a0404d846b002a004441287ed01ca2afc2d181cd06b2176405d8e63027d002600a809b020a03c40df80fb064a039400888250fda0434304806d04fa354c870841525aa0022086c09b1bd2216c42c8a9281e306bc0098137002a004441287ed0eee03c204dc01514661ac40c780e5002220943f6809b035e0a1c081c1050315026e00888250f8e040c045809b021a001a04dc0fb020a06fc192809a820b1ac40828a3c821b0b54252410581f609f41b38a1e8207302c07d40ff86d2001a07eca79000d03ee07d8429036635e207dc013002a004441287770fda039401380f081ef001c4d48549134503c650e81cc81df13ac04540358646033c7c289011b4a00d434a8a750379026e304809a81d7129c3be40df9f32440c11a90be81b706cc15340d9a17208d47c840b38dae0b7a01bc3f7166e035c0598b331886295400989e501b2181c06d8b2d0dda2cac06284a9011625cc0d984bb0ef614ac3de803681b3226458480d901662ccc06f897323320a7c06b40df81ae0a7c06d8b2d01ae2cbc2c28c4314aa12ec3bd87750a56214422f847f06b20d9406f4081800e1b1c04040df91c2027a06dc0d7024602cc599406399da0c040d7806281b3004c4f240d7a2522cd2064c609117a1482059c6eb166d000600082b6814b0004296409b80020bb204bc0011b8d02260008cf8810f0004182408380020a6a040c001234501fe0008a1080f70004521407980023562032c0010db901360268d750f0d017619d80b510560424820854719610166350846480ab00046a8404d83ba22ca020c535000d003e0008219073d001e03d8b410002013452b801313ce0a0c5a2800f07ee01045948007013e1bb46578b390f06371c0898aa88083048450d4007809a295c59480e1000e022c27c8a1b00820a7c03c839b167901466e08474809b310c50d40079436048450d804d000e2d12026ca1b0d8a286c02a8b29053e003c29e8b3b168a0bd452b82b901c243e459e8b410c3a1774316904e808f17940454037853e2cba014c361119e022a00dc3630115003e5a28a1b001e2cec003c123000d003e47e801313ce02f400d8975001e022c02a8a1b053e2cf41fb81b302920a9c5a0877d024216b45948ae1119e027a00dc00f011601545a28df7000d003e50d88fd001e02f414f8b3d0242310c59481c314ad003e00989e68017000408a40078dd62d02000c66b0da21a2434286d50cca1b4c000800b000e011c0ab83ed0fc6003c023800102ae002c1f687e300361b4432883f7000e1a14344810d10ea05040fd8e411c1218f471e400f89c617fc06c8d1f1a160a044a4800e800f002c00d86d10ca2001c00580010d0e19a433286850d123a8c1fb80d91c6e34540fd85d301dd001e005800100361a1c33486650d0a1a2c7528e190052001c75181df0c7a17442e9805103ea07ec7338dbf1c6e166c29b40078016001a014c00b00361b443288d4700163a9434386650d0a19ac75180291cf2138c3f185b5020a2d82014c0011d461a1c1f583ed1cce0fdc71b82011b7e01342cd9090801f16d45b0400b8002003c100800b0bfe3a8c014800f0002016402e81fb006d01762ff800a80b3002c023802900020fb41f5804d00ba006c36886570d0a1a242518059180236a43228dbc80bb006c36886570052383c7328645234d016634386850d12128c2cd8bf4809b006c36886570d0e1a1470c804d1b7d002e0238029001e000400d86870d0a1b4400581fb1c3236fc751803707da0fac32b804d9d26399c322859b18bd00de6ef8ea30cd219943428e790bae04c2005c0010da61b5434286890d1600dc00580d702da01340c98752809b000436986d50d161a2406b827902d9002e368801b0daa00dc12d80470052003c00086d30d0e19a434286890502002c4cb899503f62b2c62489c4806f1a140148047001e000400d86870cd21a2436881fb00b2017403f803719e6166c5fa81cb09de2b2c0328c490c6900de0008037008e1b4c33286850d121a2c4ee815d1f8a036400e804d014a15ec3a9407f8002011c36986d50d121b44345828102ba03646cf80fb1a9d016600080470da6199436a86850d121b4434583fd00b20a040ae8fc501b20b44639405d8002011c344868b1a0e057406c8d8b01f634ea02cc001001e07ec023802900361b4c34386690cca1a1434486d10d160ff41f586570bae02245b0858102ba036a005c01b19e6) (ReplayFast.packedGroup 6 0x161c00985391f9a35b400b800f08b60d646b380bb00f204f4036812a80f30034474807f014e039466b807302d610aa039c587014e04dc072827319ad01b608a874100da035c0728485084a16ac2344071866a010e6ad84768073036407f40178152356c42f8017066a07b435580391f9a328c2ea8d731f924ab403c403983da3b7c1c68c5d034e2ec200bc1ed10be0e0c1c3801f05a63b12007c0a9001e0e0c00b81ed01963f347648ec4802f003c4798043019a150400b831f028e064c0b8401f8baa192c5f740179ab6003c1c1801f002e01c2019c13b041d007e7648476801f02a400781ed03d600cc33786750d52390c00f8039044a0344038c0bf067601c41fe80ed027603e2038c193116500ce054800f03d607b40388d5b002601cc01d89b107fa00cc1c6802308e2039c063814704ca04ec05f80f2806700cc2c940738152003c0f581ed00263f34721803306961742019c647032e0cfc0398082801f356c054800f0ce619f42458d90801f01c42a08d5b0152032c1a28fcd23a2366401d842d08e210dc1fe8033001e08241d089cf124241e42ca8dcd01ce04b405c40cb8a82356c05485d50c8e4ab403280a91ae6150487480cb1d423b8c063815f07fa03b409d861e82df498c2c388411266109c4328069036609aa0b5c11d025502a60b580a9116505ae054835902fa05ac6ba86c502fe06140c386ed05ce47e43378b490026201c0c588ff1aa636940b7897683170a0c2c282c1017a0ba406d877512ee1e0475c8abd01b201fc084418781522d440c2817f02d61b1417391f90cde35d40be835916c6004c4fa82411216354c6d2816f13010616090803682ff05ac09180a910f105f662180a917ed05be05d80da82d702a444d415b8176030e00880d9081102a68d8815b07de0dec0b580a9018605bc00989ea82df1774078c01313d9030e239801313e102a623980a90242030c2878ddd01761b141738b5302de0484375878105060b046ee86c51f820b9c60e80f10b660162061c17d0bba030a0becddd01760b043628fc105ce2d7c01b858501e205be3ba8ac281e3038414187811d7201640b785b9056a40f2054c8e9015203c206dc0db159a117a0b5c15b08e60dec705847314ba05ac2b68a9082d71774530415ba36205ac6ee92ab024247e43538fc10cde35d4009853902fa003423883d11f921cac6418e9b001a056c0bf8141030a275c545895b012e06cc19d9041216d06160258a5a82ff2cbc0258a7a82b7056c01b417d82d604846ee91f90d4e3f0495591b102fa2cbc52e815b8282038481e815b1d9d05f6023804b08f20e04287416f8aea05b60b980fc82d70554006838108f10556088804b11d105161fb83fd02d6051477f815b22463f340b6861f09b63f420a2c3f707fa05ac29c814502aa3be47e6848b02da187c26d819701fe3bec0bd84e882db15d44fd416b87ee05ac1fe8f032262057444191250aea27ec7e6416b87ee44bc7608f03029244c2058c3bb0161022e1cb808a82d30e640454167877a022a0b2c3c70115058e1e2808a82c30f24045415d879a022a0adc3cf0115055e1ee808a82ab0f2c04541538782022a0a7c50501150536231808a82930f7c045414587c6022a0a0c4f9011504fe1cd808a827313c404541338bd6022a003c405000d04ae1d38006821b04e400340f7881e001a06ec559000d03662998006815f14c400340918d8e001a03ec6990a3900d60e0803480e3048c0484039811222ca00ec01d04061b1200ec3fd097e310c009812323f21b1415688d90ce619d410081fb1d6600e47e0871d141a0c5447086ff00fa007400f80af08221b6c2af819500e20ca418982230f2204244b0818d02a901c60ca84bf0abe01c406c810d0e760dd47d284c92021036625f855f000e0ddc09580dd01b203dc85e90c30a26415207bc195046a166c54f8f6481bb06542af81b101ee427a038c4bf0abe18e406e83a9125e04348b490c321b645747ce842100e104be8a884c92071043608685b90a36413426491888257450c8b9903f030a04ca086ccc5099a3db2074c0e9025604344d6412b8b6a146a074c0e9135a131c8ba410d89da131c2db917282070d8404540f5803223a2052c21b011501b6142828300d90026635800880d7201c8f18aaa80cf06cc4d980db06b21dec38f812b00ce12b411c4019947a029445980190116166407a9263138e1fcc2d5810d000e04fc072812f084a116c081818f1e7601ac560874b014e4aac692851519ae1efc249410381ea02944e387f30b56109422d85870ebe16b43f587d911661d5476c81030a8a05144a6413fa4c6043400380f5014a22cc00c808b1d5a36b409f818f0a0a1f7209fc06b249e2b02086c8b31e5222cc3ce83fb0aae14c407a80a524c6271c3f985ab101a039207ac8b30032022c1ac8363034102ae2d087cf0cbe3432052ca3d24c606bc4598019011604dc053860904c60294003827d04a6096c108806701560d9c07240199166004c51e827f000e04fc3a081492176043400c8f3b0282029c1ac811108be1fd431582a50cc203d2086c18f090604320a4c0bb158203040c7414198de122c1d686a90e5903d62c2845f0fd61fd4428862b01ea3cda09fca3d1a9a029c09bc1b30ad504c622e808a8207120c178400b801622ca055c58708022a641b083928017)))) (q (q (ReplayFast.packedGroup 6 0x67c1dc80978676025a04dc0ab013605240b18f0681573c2489e815d2291029e70a89f481373c2c0b0913e812f02d4820882b01d232c2046c1270262053448a40898a8e153c5a84083801200141dc87250a5d02063758a6080030324000407d8246000203dc2ad000101d66ee800080e7096400040718e520002036cd75000101a68fc800080cf1a9c00040638d4a0002030c6a30001017e00081211995015601882350e9e22d425a876f036a04cc946405380020364008831506d61be2028c005003e001a024c009000a375c1a74045853e0002020c0010322031201fcc43000100ee58b803982420002019c28505062932017cef3016100a602a8050804f0c7418f81b0804b0104095401d82a2065200cc009002f3f0405b8408801314e444d80010d8a001436b80090cae005c1018006802f000436b80090cae1b1410180188013150429c8195000a0364293800909660ff400f8319004900260008013002e47e43518541000a0354004801d006d009613a817b00da00f40858106803300048fc86a3000a332a00bc0010a7247e435191991135003636280008017000412c812308e9001e00091f90d460292000c097147a004c1f8800711d2003400280370136005c0728001001600940818cd701f61d0414280bd05461dec3ba852b0f02307c79b802f0031009651e88b31bee001a000c00d116600044678a3c8003003400388b3002e039404d8005006e00040a08a3d0d320224048870924c5001e459802500e2005c07288e907e2004c3a080270206001a013ca3d119e0032012c013002e23a407288b3014e1d040068a3d005200940138f3724c6005c474800d00e6056c01f4025801a23a451e80290366005c931807302b626ca00bc8b3147a12a40098016803304440aa8cce802f029c93183f1002e23a466b8741017a019c51e40178ad601c4006804d0002001401b809b01f60fc400b80630fa605044b18080802f0fc403880fb050a026c0068005006e013429f800111d2029c0d982a102821dec3ba852b0f021e243e88c1f12c63cdc04880110fe2001c1ac8d45018e005c03d802324c603dc0b58302802f0064474400781f6029c0d98016800322cc2b58033050a001c012807107e200344748005147a035c6a9800124c602442c3803901ca00a4200807d1bee00bc08740398ad6001c0128a3d07e200340388001000a035c019828511d2013403a871f027e0d6401781108067001c03880fa804b001c03880fb001a11842b5828511d2029c0d983f124c61d6c0a98ae4803304440aa88f0802f0a14041400787e2004c00c8a3d0c12002c01288e9001a00143a080370136039407d8285116600a413e8df7027e0444017865124c602fc19d86130b0e10d43ad8a830022001c0bd81af0422049400b402f8c4e06bc0414019947a029c66b802501ca23a40068019005222ca00cc02f00320624034863900a623a400680051166035c09b8c6f02d2498c2c3805f1b110066034802511d200344598137006614e4008801907f604ac08e814b0e7e199c4e39262805f00bc04d403391d200344598029006500be51e802511d2003400280a71166035c66b813701ca00a4017803380e6498a017c0690d3200344598029005e006493189c70fd61fd441986290065006600688b3005234943db80190ad500be0068011116614e42a286df01fa003c08e83fb1022374c9314025805e00944748a3d1166029c09b92630b0e2afc3f58529190100be012800d009a054c51e88e911662a24883861307f6498c6e985871016029c33381370b41009645984a91479006606c80111425003e0088038801b28f40128013013e026c3a0801901f6003c06b88b309021a6400688e9005e1f14233858724c500be00780d709de47aa00cc09f0016006401b8481014e004c3a0802511660034474807103660bfc63880ab0955009604f88b3001a23a41b290bb01c9001e05780dd000d002e0058a3c803328f4007c019009222ca002c12101ea048401280cb004a20c40128ac1019a048405c80050276003a012c0cd024202e4245802f004a1464002800d062a0184007c3f7032a044c8469089001e055c01d40258a320094066844e80770fc409d81950226421a012c121004a01c401280ad02f60604380856701a60e1c02b867f065e147c36c91f6804b00bc245803b0db2098c04680250702046c0bd81832432038c221402580761b6404680450026098c066812102f6060c1fb91c501fa3eac0128005064d011605c8121027500ee0228381005e0e1c0ba817b00262f3c01d8c32808b1d94017c0cd09161b5c2a084b3008a1c2c01786710b221634856825c808b034405684b30dae01143f7834281a3033451d80d1024214e437940d18966334a066c12108c1032e56086f28173310c21c4097826a22ca041c75b24c501c603888b280f3030406d4071812e28f2012c475020a0094893406d9ffa400c2898fb880930034474404381de006c56a403d9e4e184476b40338dce17e411b4025a25a144c82d401f801e0a7c0544017817e04ec080400f947a02a4036800f1f9a007c0128017007a01246ad803303ee0512012c06d0706010a007c01300da0e1c4748383001e0d64764802502de122c06c90b080db356c19a806d238a11da036c071001a23a40548d5b066a1cac7e48e8124c6) (ReplayFast.packedGroup 6 0x15418640118002055c0b2909c8017000c00480970dea00141db8007001e1b2401b8375027e002c00690c51f3e418c8848235028606c40138e6b016601c4046400d808e012c0ec807d153d002e0028037027e003c36480df22de06c40138047016601c40ec40098006017c44d86370019001e0078dc11135000e00580050026000c036800f001242c420480a50a4e001c0148ada800f002c00480490016000c0368005062a029402880070079002e0028ccb000200240368409000a01a40338fc100f60c52003c42d00162812001c06d01b20014003812b0be2000c00888c907e9004600284770149000e00780f70006226a003c10d001d0006022806d000a002418a84090002375c003400f807e003c012800f000a05e40ba8011008a0cec1db81b9003100460108017000a20ac27a800f008a1584392817900020074170808922e1003e00b8561000a01740268009001e149c00880c3062a0dac011803500c242b2011c01700ba002400780050ac2149c008831506b2008c0398aad008a41043768585018602ec05380c900662584055877b0a56167475f801f10422db2011c019000a017400b8561001e149c0618fc10676014c004801100460c5200cc005006d003e00b833b005e006402e8009009a011403980170ac2001441585470122004406180fd001e0c5405d833306b2018401a8159019201944b086091135018606180130acd006602e80170676001400c80610532017c0d24061800a006400b882b09ea411c07083f8805f0a640048069005e19cc00f831480bf00241f7805e80bb001400480690ce60184204805d2556029202ec06900c201240048673062a005c2b0833b000a017400f802f10560b8409c9172805f023c8a84017802e04240178f5b00d6001403a92ab1f8201a433988e100f7007c13a406b802e04240178f5b000a01a403a86731f82238400f83ef04e900be00b81090a7200bc000805f80da0c52017c045002e0424024806900ea19cc00388e0802f001400b8036804b0004010401786760014012802f0012005c029c00900d219cc18a83e9003e014a017c025067600ba02ec26d05dd00be002800900d219cc03083150812012400f802e80a704bc8a1402fa2863f040974025804a154c012833b008a05d40298001009200ba029c009008a001418a80110a4e020c0dc4025867600147ad80250012014c03480210ce610247e081b907d60692029c045000a012400c81b8804b226c19d80050a4e004406c804501860c5404180bb002601ac08e812b068e1eb4012802f9d82026a012c0450cae02b402f4023834a13d404b80ad015e0fac011402180d200246f04015802a16c401f8e4c802b004c00a862113dd005600a85bb0b6e00bc2c2828305821a5c2d880210dca0b24012881b0fa6135c02d4025818e001401b8053090a0edc054903e804300542dd85b705060b0434b85b1004a1e0c0108039006e017426180530c81017601780150b6e16ec0128697050600e401b87d30b0a37ec3ba80c50176465c1ac86df099e128c03d809e804b00542db805d005e187430986970506161440d847f0eee031405d8025013e359c376897715da2d32012c77705061a5c2c2881b018a128424f883e802b00bc1418025002a027c021805a802b00bc012804b0b0a0a0c34b85b1000a00dc09f85c10ff21ffc40d870d002a130c3204025805e161414182c10c42187434b8613004a2d9401c886f00a637ec3f580cb013e01a433980b88197352458840b980120a2c18a4053806e1214240809f0186014c7e080b922e6130c81f40b98996130482440a99f82030a012c02f0b0a0a0c3108697017200943c1881b08fe02a4063c09f0902016a054c5b100120c5437680a9000216045a540b9805e01742c282830582188430e86970b62184c96b8b650172027c00480690ce60c54054879300e225f205cc039006e120440d878300b1017601782830d2e02e40d9877b0eea14ac3c088f10b6e1b84012402f8c4200bc5aa405b807200da017c61d0c4201f45b24023a1a645248a890b7220244fc2dc91910c8a00ba000c001001201b4204400186d6001402283b906d600140ba837d008a00041f780af007e05cc0658129018e05e46ff802302ee016c31b805c8193410455680c9014d032e0bc80fc81930fdc06d406b87ee01aa03cc3f700f101661fb8058818b0fdc56140bf87ee25e205ec3f7157902e61fb84ba816f0fdc65740b587ee2e1a006c861001902c61fb8116815f07ec00640ad84060032055c3f70545025e100800c80af0fdc08c402587ee0b2a010c3f7059900561fb82ce800300040bc816c8003001c1b5804d1f560034003804d06d601cc002800103ee05cc0ba8045192a05e403487590cea019c04b817700261cf416c8f750ace0892000c007009a0dac7688073000a05d40228c95003e05e40b9810700d2019c0128473032a37040bb80cf000218dc00a89610042089c4d34025809a01a4033867502f2001423d8013008a18b40b981750326159c0bb81ef00ae025a003c00700fa0e049558005008a11e40524007800a011495580a5000e4aac258842d003e05e40b9803d0049001e95580130962002450283d102a204ac003835f003e00f6083803d02ba02aa003c0052556001a00ec0c3003a03f2055d16b22ee144c83140218042)) (q (ReplayFast.packedGroup 4 0x13fc2f88076803300fc005801900f20d945284019802200160028017800600fc4aa8df717ad005601f8a508023002c00d804b0491003e00d80be80170044007803f13a627d434d800d13d600e401b800b0b0a012c00a813f0b3a23b42de4011900e00e40208002801f0004403800d13d6027c1b289e12176000a006c07d0005002e02280f0800f000404f84ef006d000e00180130e09000e01f800700060202004c001013d001e0018005807e2992001c2830002027c05a805a80030114000800300d2019c00280751f823d6c03688e1003e0ff413a40038012000c00580ad000d002e03692ab07fa351423b40078006002404b86f5000a0edc003800f001600dc1ba869d001a04fc8628f9f221208d40d880b304a201fc6b0821103b2185404e400b8016000c00480970dea00141db800100220064836907f21363d9c05780168033000c00480970dea00141db8001001e0bec0b28f6520d641f40508031046a19140579071023e097c0cc819b00de025439390770836426404390a28023000c0048005076e000485390a102ce3b0484b400b8006002404b86f5000a0edc000800b007e02bc3d38011214e4284841906f1ed6414c83a90130892028c018825f0332101c045804e8023025c37a8001002241b483f909b1ece005e839825f0332) (q (ReplayFast.packedGroup 3 0x1e01c8037000e13bc00440078072000c0058009002200da002c0010006003400580050072001c5968b1d0023030434f82830902038405b87330f061f4c02b80b1017a01642698099073a021437e8f39005600b40758bba800b00040068005029e050401c8bda800b00040068b1d0016000c02d869f05061204070813f016e024a001c03f001a296c00485b100060d6400d8365003a0052001c0110006005c1168821000a11cc0a74005800201a4031800516e9005e008806900c6002c03c803f09de255a008c003007e16c40058011003220ec00e835900f2005c4af401d800609ec056846f0c0e20ec01c842307e6) (ReplayFast.packedGroup 1 0x4c000809f0006002c022803f14ba113402d40038016000c1418005000e00340218008801b0034000803a801b00140038003001603040a78283001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35564 : (runProg 6 (evenMask 217) (s35564,get4 s35564 0) p35564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h32 h64 h79 h84 h96 h108 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u76 := (R u12 Z546 12)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s35564 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R (R Z7168 u108 108) u116 116),(R u1 Z4 1)⟩,⟨(R u84 Z1010 84),(R Z5362 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,Z5786,Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),Z6484,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4443 u32 32) u96 96),Z7441,(R u7 Z302 7)⟩,⟨Z1235,(R Z5480 u127 127),Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z5964,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),(R Z6648 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z4985 u32 32) u96 96),(R Z7701 u108 108),(R u12 Z556 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5595 u32 32) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2255 12),Z6130,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3325,Z6845,Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R (R Z5246 u32 32) u96 96) u127 127),(R Z7839 u108 108),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1755,(R Z5679 u127 127),Z1755,Z1755⟩,⟨(R (R Z2506 u108 108) u128 128),Z6308,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3572,(R Z6978 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,Z7227,(R u65 Z33 65)⟩,⟨Z1054,Z5403,Z1054,Z1054⟩,⟨Z1931,Z5809,Z1931,Z1931⟩,⟨Z2836,(R Z6526 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z343 7),Z4595,(R Z7472 u116 116),(R u7 Z343 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5509 u32 32) u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2145,Z6002,Z2145,Z2145⟩,⟨(R u57 Z3034 57),(R Z6692 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z606,(R Z5020 u127 127),Z7749,Z606⟩,⟨(R u126 Z1544 126),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2332,Z6168,Z2332,Z2332⟩,⟨Z3382,(R Z6876 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),Z5277,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z5705,Z1788,Z1788⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6344 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3644,(R Z7023 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4203 u32 32) u96 96),Z7277,(R u65 Z67 65)⟩,⟨Z1106,Z5422,Z1106,Z1106⟩,⟨Z1974,(R (R Z5834 u117 117) u127 127),Z1974,Z1974⟩,⟨Z2888,Z6566,Z2888,Z2888⟩⟩,⟨⟨(R u12 Z456 12),Z4929,(R Z7548 u108 108),(R u12 Z456 12)⟩,⟨Z1341,(R Z5538 u117 117),Z1341,Z1341⟩,⟨Z2191,Z6042,Z2191,Z2191⟩,⟨(R (R Z3120 u108 108) u128 128),Z6739,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z653,Z5049,Z7779,Z653⟩,⟨(R u1 Z1666 1),(R (R Z5629 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2393 126),Z6208,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3455,Z6896,Z3455,Z3455⟩⟩,⟨⟨Z899,(R Z5303 u117 117),Z899,Z899⟩,⟨Z1821,(R Z5737 u127 127),Z1821,Z1821⟩,⟨Z2637,Z6392,Z2637,Z2637⟩,⟨Z3691,(R Z7078 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4299 u117 117),(R Z7379 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5440 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,(R Z5861 u127 127),Z2044,Z2044⟩,⟨(R u57 Z2947 57),Z6606,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4961,(R Z7630 u116 116),(R u12 Z503 12)⟩,⟨Z1391,(R Z5576 u127 127),Z1391,Z1391⟩,⟨(R Z2238 u108 108),Z6090,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 Z3220 64),(R Z6791 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z692,(R (R Z5222 u32 32) u96 96),(R Z7808 u108 108),Z692⟩,⟨Z1724,(R (R Z5645 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2454,Z6260,Z2454,Z2454⟩,⟨Z3527,Z6931,Z3527,Z3527⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5341 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,Z5759,Z1837,Z1837⟩,⟨Z2669,Z6440,Z2669,Z2669⟩,⟨Z3739,(R Z7133 u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3803,Z7192,(R u1 Z10 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5368,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1894,Z5791,Z1894,Z1894⟩,⟨(R u126 Z2813 126),Z6494,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4453 u32 32) u96 96) u117 117),(R Z7449 u108 108),(R u7 Z309 7)⟩,⟨(R u121 Z1265 121),Z5488,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2099 57),Z5976,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6658 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z4989 u32 32) u96 96),(R Z7716 u116 116),(R u12 Z560 12)⟩,⟨Z1479,(R (R Z5599 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2259,Z6140,Z2259,Z2259⟩,⟨Z3333,Z6851,Z3333,Z3333⟩⟩,⟨⟨Z758,Z5256,(R (R Z7849 u108 108) u116 116),Z758⟩,⟨Z1759,Z5693,Z1759,Z1759⟩,⟨(R u57 Z2515 57),Z6316,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3589,(R Z6990 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,Z7245,(R u1 Z37 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5407 u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5814,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2840,Z6536,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z392 1),Z4651,(R Z7483 u108 108),(R u1 Z392 1)⟩,⟨Z1319,(R (R Z5513 u32 32) u96 96),Z1319,Z1319⟩,⟨(R Z2160 u58 58),Z6010,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3058 121),(R Z6702 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z623 u15 15),Z5029,(R Z7755 u108 108),(R Z623 u15 15)⟩,⟨Z1553,(R (R Z5617 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2344,Z6180,Z2344,Z2344⟩,⟨Z3388,Z6884,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z854 65),(R Z5284 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1793,Z5710,Z1793,Z1793⟩,⟨(R Z2608 u116 116),Z6358,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3651,(R Z7033 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4219,(R (R Z7288 u108 108) u116 116),(R u65 Z71 65)⟩,⟨Z1112,Z5428,Z1112,Z1112⟩,⟨(R u7 Z1984 7),(R Z5839 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2908,Z6576,Z2908,Z2908⟩⟩,⟨⟨Z476,Z4937,(R Z7557 u108 108),Z476⟩,⟨Z1358,Z5549,Z1358,Z1358⟩,⟨Z2198,Z6056,Z2198,Z2198⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6754,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5054,(R Z7787 u108 108),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z5633 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2404,(R Z6220 u108 108),Z2404,Z2404⟩,⟨Z3489,Z6900,Z3489,Z3489⟩⟩,⟨⟨(R u84 Z904 84),(R Z5307 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1825,Z5741,Z1825,Z1825⟩,⟨Z2656,Z6404,Z2656,Z2656⟩,⟨Z3710,Z7090,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4369 u32 32) u96 96),(R (R Z7393 u108 108) u116 116),Z267⟩,⟨(R u7 Z1145 7),Z5451,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2054,Z5866,Z2054,Z2054⟩,⟨(R u121 Z2951 121),Z6618,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z535,(R (R Z4966 u32 32) u96 96),(R Z7641 u116 116),Z535⟩,⟨(R u12 Z1397 12),(R Z5581 u117 117),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2243,Z6102,Z2243,Z2243⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6801,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z700,(R Z5231 u117 117),Z7820,Z700⟩,⟨Z1739,(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),Z1739,Z1739⟩,⟨Z2463,Z6272,Z2463,Z2463⟩,⟨Z3534,Z6943,Z3534,Z3534⟩⟩,⟨⟨(R u84 Z945 84),(R (R Z5345 u32 32) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1845,Z5769,Z1845,Z1845⟩,⟨Z2677,Z6448,Z2677,Z2677⟩,⟨Z3763,(R Z7141 u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,Z7199,(R u1 Z16 1)⟩,⟨Z1023,Z5376,Z1023,Z1023⟩,⟨(R (R Z1919 u69 69) u103 103),Z5796,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R Z2821 u117 117),Z6504,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4463 u32 32) u96 96),(R Z7457 u108 108),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R Z5498 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z5984,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6672,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z564 12),(R Z5001 u127 127),(R (R Z7728 u108 108) u116 116),(R u12 Z564 12)⟩,⟨Z1495,(R (R (R Z5604 u32 32) u96 96) u117 117),Z1495,Z1495⟩,⟨Z2295,Z6150,Z2295,Z2295⟩,⟨Z3352,(R Z6859 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5263,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1763,(R Z5697 u127 127),Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z6328,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,Z7009,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R Z7255 u116 116),(R u1 Z41 1)⟩,⟨Z1079,(R Z5411 u127 127),Z1079,Z1079⟩,⟨Z1954,Z5821,Z1954,Z1954⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6548,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4683,(R Z7518 u108 108),(R u65 Z421 65)⟩,⟨Z1326,(R (R (R Z5517 u32 32) u96 96) u117 117),Z1326,Z1326⟩,⟨Z2171,Z6020,Z2171,Z2171⟩,⟨Z3071,(R Z6712 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z629 79),Z5039,(R (R Z7764 u108 108) u116 116),(R u79 Z629 79)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z5621 u32 32) u96 96) u117 117),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u126 Z2377 126),Z6192,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,Z6888,Z3428,Z3428⟩⟩,⟨⟨Z871,(R Z5291 u127 127),Z871,Z871⟩,⟨(R (R Z1813 u67 67) u103 103),Z5718,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2613,Z6370,Z2613,Z2613⟩,⟨Z3666,(R Z7049 u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4243,Z7298,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1123,(R (R Z5432 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u7 Z1992 7),Z5850,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6586 u108 108),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z486,Z4944,Z7598,Z486⟩,⟨Z1370,Z5559,Z1370,Z1370⟩,⟨Z2212,Z6070,Z2212,Z2212⟩,⟨(R u126 Z3204 126),Z6761,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z679,Z5198,(R (R Z7792 u108 108) u116 116),Z679⟩,⟨(R u65 Z1701 65),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2415,(R Z6228 u116 116),Z2415,Z2415⟩,⟨Z3501,Z6906,Z3501,Z3501⟩⟩,⟨⟨Z908,(R Z5312 u127 127),Z908,Z908⟩,⟨Z1829,(R Z5748 u117 117),Z1829,Z1829⟩,⟨(R Z2660 u116 116),Z6418,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3716,(R Z7103 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z290,Z4387,Z7416,Z290⟩,⟨Z1182,Z5459,Z1182,Z1182⟩,⟨Z2070,(R (R Z5870 u117 117) u127 127),Z2070,Z2070⟩,⟨(R u121 Z2955 121),Z6628,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4975 u117 117),(R Z7656 u108 108),(R u12 Z548 12)⟩,⟨(R u84 Z1422 84),(R (R Z5587 u32 32) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2247,Z6112,Z2247,Z2247⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6817,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z704,(R (R Z5237 u32 32) u96 96),(R Z7827 u108 108),Z704⟩,⟨Z1744,Z5658,Z1744,Z1744⟩,⟨(R u64 Z2474 64),(R Z6286 u116 116),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3550,Z6951,Z3550,Z3550⟩⟩,⟨⟨(R u84 Z997 84),(R (R Z5349 u32 32) u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5774,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2689 u20 20),Z6462,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3780,(R Z7148 u108 108),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R Z7211 u108 108),(R u65 Z22 65)⟩,⟨Z1044,Z5397,Z1044,Z1044⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5804,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2828,(R Z6518 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z339 7),Z4543,Z7468,(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R Z5503 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z5992,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),(R Z6682 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z570 12),(R Z5011 u127 127),Z7735,(R u12 Z570 12)⟩,⟨Z1499,(R (R Z5609 u32 32) u96 96),Z1499,Z1499⟩,⟨(R (R Z2319 u46 46) u61 61),Z6160,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3373,(R Z6867 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),Z5271,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R Z5701 u127 127),Z1770,Z1770⟩,⟨Z2560,(R Z6336 u108 108),Z2560,Z2560⟩,⟨Z3613,Z7017,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4111,(R Z7263 u116 116),(R u65 Z63 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5417 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1966,(R Z5828 u117 117),Z1966,Z1966⟩,⟨Z2878,Z6558,Z2878,Z2878⟩⟩,⟨⟨Z436,(R Z4727 u127 127),Z7539,Z436⟩,⟨Z1337,Z5523,Z1337,Z1337⟩,⟨(R Z2186 u108 108),Z6028,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3091,Z6720,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z641 79),Z5044,(R Z7772 u108 108),(R u79 Z641 79)⟩,⟨(R u79 Z1591 79),(R (R Z5625 u32 32) u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u126 Z2386 126),Z6200,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,Z6892,Z3443,Z3443⟩⟩,⟨⟨(R u84 Z892 84),(R Z5297 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5731 u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2623,Z6378,Z2623,Z2623⟩,⟨Z3675,(R Z7066 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4271,(R Z7339 u108 108),(R Z164 u20 20)⟩,⟨Z1127,(R (R Z5436 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u7 Z1997 7),(R Z5857 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R Z6596 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z490 u76 76),Z4952,(R Z7614 u108 108),(R Z490 u76 76)⟩,⟨Z1384,(R Z5565 u127 127),Z1384,Z1384⟩,⟨Z2230,Z6080,Z2230,Z2230⟩,⟨(R u126 Z3208 126),Z6783,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z684,Z5214,Z7798,Z684⟩,⟨Z1712,(R (R Z5641 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u79 Z2431 79),Z6244,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3517,Z6920,Z3517,Z3517⟩⟩,⟨⟨Z917,(R (R Z5327 u32 32) u96 96),Z917,Z917⟩,⟨Z1833,Z5754,Z1833,Z1833⟩,⟨(R Z2664 u116 116),Z6428,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3733,(R Z7124 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4411,Z7428,(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1206 u32 32),Z5473,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5956,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u121 Z2959 121),(R Z6638 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z552 12),(R (R Z4981 u32 32) u96 96),Z7675,(R u12 Z552 12)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5591 u32 32) u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u12 Z2251 12),Z6120,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3320,Z6841,Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5241 u32 32) u96 96),Z7831,(R u79 (R u71 Z740 71) 79)⟩,⟨Z1751,Z5670,Z1751,Z1751⟩,⟨(R (R Z2501 u108 108) u128 128),Z6298,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3566,Z6956,Z3566,Z3566⟩⟩,⟨⟨(R u84 Z1002 84),Z5353,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5780,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2735,Z6472,Z2735,Z2735⟩,⟨Z3786,Z7158,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R Z7170 u116 116),(R u1 Z5 1)⟩,⟨(R u84 Z1013 84),Z5363,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1885,(R Z5787 u127 127),Z1885,Z1885⟩,⟨(R Z2745 u61 61),(R Z6486 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4445 u32 32) u96 96),(R Z7442 u116 116),(R u7 Z303 7)⟩,⟨(R u57 Z1239 57),Z5481,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z5968,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2964 121),Z6650,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4986 u32 32) u96 96),Z7713,(R u12 Z557 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5596 u32 32) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2256,Z6134,Z2256,Z2256⟩,⟨Z3326,(R Z6846 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5247,(R (R Z7844 u108 108) u116 116),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1756,Z5685,Z1756,Z1756⟩,⟨Z2507,Z6310,Z2507,Z2507⟩,⟨Z3574,(R Z6980 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3858,(R Z7234 u108 108),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5404 u117 117),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1937,(R Z5810 u127 127),Z1937,Z1937⟩,⟨Z2837,(R Z6528 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z344 7),(R Z4607 u117 117),Z7473,(R u7 Z344 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5510 u32 32) u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2151,Z6004,Z2151,Z2151⟩,⟨(R u121 Z3046 121),(R (R Z6694 u108 108) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z609,Z5021,(R Z7750 u108 108),Z609⟩,⟨(R u126 Z1545 126),(R (R Z5614 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2336,Z6172,Z2336,Z2336⟩,⟨Z3384,(R Z6878 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),Z5278,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R Z5706 u127 127),Z1789,Z1789⟩,⟨(R (R Z2586 u54 54) u58 58),Z6348,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3645,Z7024,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4207,(R Z7279 u108 108),(R u65 Z68 65)⟩,⟨Z1107,Z5423,Z1107,Z1107⟩,⟨Z1975,(R Z5836 u127 127),Z1975,Z1975⟩,⟨(R u64 Z2896 64),Z6568,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z459,Z4931,Z7549,Z459⟩,⟨Z1346,(R Z5541 u127 127),Z1346,Z1346⟩,⟨Z2193,Z6044,Z2193,Z2193⟩,⟨(R (R Z3121 u108 108) u116 116),Z6742,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z654,(R Z5050 u127 127),(R Z7780 u116 116),Z654⟩,⟨(R u1 Z1672 1),(R (R Z5630 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2394 126),Z6212,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,(R Z6897 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u84 Z901 84),Z5304,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1822,Z5738,Z1822,Z1822⟩,⟨Z2651,(R Z6394 u116 116),Z2651,Z2651⟩,⟨Z3696,Z7085,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4303,(R Z7381 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5441 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,(R Z5862 u127 127),Z2047,Z2047⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6608,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4962 u117 117),Z7631,(R Z519 u15 15)⟩,⟨Z1392,(R Z5577 u117 117),Z1392,Z1392⟩,⟨(R Z2239 u108 108),Z6092,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 Z3221 64),Z6794,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z695,Z5223,(R Z7810 u116 116),Z695⟩,⟨Z1726,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1726,Z1726⟩,⟨Z2459,Z6262,Z2459,Z2459⟩,⟨Z3530,Z6937,Z3530,Z3530⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5342 u32 32) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1838,(R Z5760 u127 127),Z1838,Z1838⟩,⟨Z2671,(R Z6442 u116 116),Z2671,Z2671⟩,⟨Z3754,Z7134,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,Z7193,(R u1 Z13 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5372 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1895,(R Z5792 u117 117),Z1895,Z1895⟩,⟨(R u126 Z2815 126),Z6496,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4455 u32 32) u96 96) u117 117),Z7450,(R u7 Z310 7)⟩,⟨(R u121 Z1268 121),Z5494,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2112 121),Z5978,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6660 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z561 12),(R (R (R Z4990 u32 32) u96 96) u127 127),(R Z7719 u108 108),(R u12 Z561 12)⟩,⟨Z1481,(R (R Z5601 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u12 Z2260 12),Z6142,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3337,(R Z6852 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z769 12),Z5260,(R (R Z7851 u108 108) u116 116),(R u12 Z769 12)⟩,⟨Z1760,(R Z5694 u117 117),Z1760,Z1760⟩,⟨(R u57 Z2518 57),Z6318,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,(R Z6997 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,Z7248,(R u1 Z38 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5408 u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5816 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2850,Z6538,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z398 1),(R Z4659 u117 117),(R (R Z7484 u108 108) u116 116),(R u1 Z398 1)⟩,⟨Z1320,(R (R Z5514 u32 32) u96 96),Z1320,Z1320⟩,⟨(R (R Z2161 u46 46) u58 58),Z6012,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),(R Z6704 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z625 u15 15),Z5031,(R Z7759 u108 108),(R Z625 u15 15)⟩,⟨Z1564,(R (R Z5618 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2345,Z6184,Z2345,Z2345⟩,⟨Z3390,Z6885,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z856 65),Z5286,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,Z5712,Z1794,Z1794⟩,⟨(R Z2610 u116 116),Z6360,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3656,Z7038,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z87,Z4221,(R Z7289 u108 108),Z87⟩,⟨Z1114,Z5429,Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z5841,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,Z6580,Z2914,Z2914⟩⟩,⟨⟨Z483,Z4938,(R Z7563 u108 108),Z483⟩,⟨Z1363,Z5551,Z1363,Z1363⟩,⟨Z2204,Z6060,Z2204,Z2204⟩,⟨(R u126 Z3197 126),Z6755,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5055 u127 127),Z7788,(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2407,Z6222,Z2407,Z2407⟩,⟨Z3491,Z6902,Z3491,Z3491⟩⟩,⟨⟨(R u84 Z905 84),(R Z5308 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1826,(R Z5742 u127 127),Z1826,Z1826⟩,⟨Z2657,Z6408,Z2657,Z2657⟩,⟨Z3712,(R Z7091 u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4371 u32 32) u96 96),Z7404,Z268⟩,⟨(R u7 Z1146 7),(R Z5453 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2055,(R Z5867 u127 127),Z2055,Z2055⟩,⟨(R u121 Z2952 121),Z6620,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4967,(R Z7648 u108 108),(R u79 Z538 79)⟩,⟨Z1398,(R (R Z5583 u117 117) u127 127),Z1398,Z1398⟩,⟨Z2244,Z6104,Z2244,Z2244⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6802 u108 108),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z701,Z5232,(R Z7821 u116 116),Z701⟩,⟨Z1740,(R (R Z5650 u32 32) u96 96),Z1740,Z1740⟩,⟨(R u64 Z2464 64),Z6276,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3545,(R Z6944 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u84 Z947 84),(R (R Z5346 u32 32) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1848,Z5771,Z1848,Z1848⟩,⟨Z2678,Z6452,Z2678,Z2678⟩,⟨Z3775,(R Z7143 u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R Z7200 u116 116),(R u1 Z17 1)⟩,⟨Z1025,(R Z5378 u117 117),Z1025,Z1025⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5797,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z2825,Z6508,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4467 u32 32) u96 96) u127 127),Z7458,(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z5499 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),Z5986,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),(R Z6674 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z565 12),Z5005,(R Z7729 u108 108),(R u12 Z565 12)⟩,⟨Z1496,(R (R Z5606 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2310,Z6152,Z2310,Z2310⟩,⟨Z3353,(R Z6861 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z788 79),(R Z5267 u127 127),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1764,(R Z5698 u117 117),Z1764,Z1764⟩,⟨(R u121 Z2547 121),Z6330,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,Z7010,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,Z7258,(R u1 Z43 1)⟩,⟨Z1082,(R Z5413 u117 117),Z1082,Z1082⟩,⟨Z1957,(R Z5822 u127 127),Z1957,Z1957⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6550,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4691 u127 127),(R Z7520 u116 116),(R u65 Z422 65)⟩,⟨Z1328,(R (R Z5518 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2180,(R Z6022 u116 116),Z2180,Z2180⟩,⟨(R u64 Z3088 64),Z6713,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z632,Z5040,(R Z7765 u108 108),Z632⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5622 u32 32) u96 96),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u126 Z2380 126),Z6194,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3433,Z6889,Z3433,Z3433⟩⟩,⟨⟨Z882,Z5292,Z882,Z882⟩,⟨(R (R Z1814 u67 67) u103 103),Z5723,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2617,Z6372,Z2617,Z2617⟩,⟨Z3671,Z7058,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4247,(R Z7305 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1124,(R (R Z5433 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u7 Z1993 7),(R Z5852 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2928 u128 128),(R Z6588 u108 108),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z487 u76 76),Z4946,(R Z7601 u108 108),(R Z487 u76 76)⟩,⟨Z1372,Z5560,Z1372,Z1372⟩,⟨Z2213,Z6072,Z2213,Z2213⟩,⟨(R u126 Z3205 126),(R Z6762 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z680,(R Z5207 u127 127),(R Z7793 u108 108),Z680⟩,⟨(R u65 Z1703 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2425 u15 15),Z6232,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3503,(R Z6913 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z909,(R (R Z5314 u32 32) u96 96),Z909,Z909⟩,⟨Z1830,(R (R Z5749 u117 117) u127 127),Z1830,Z1830⟩,⟨(R Z2661 u116 116),Z6420,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3718,Z7112,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z292,Z4389,Z7418,Z292⟩,⟨(R (R Z1203 u20 20) u32 32),Z5462,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2073,(R (R Z5871 u117 117) u127 127),Z2073,Z2073⟩,⟨(R u121 Z2956 121),Z6632,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4978 u127 127),(R Z7663 u108 108),(R u12 Z549 12)⟩,⟨Z1424,(R (R Z5588 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2248,Z6114,Z2248,Z2248⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6818,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5238 u32 32) u96 96),(R (R Z7828 u108 108) u116 116),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1746,Z5661,Z1746,Z1746⟩,⟨Z2482,(R Z6288 u116 116),Z2482,Z2482⟩,⟨Z3551,Z6952,Z3551,Z3551⟩⟩,⟨⟨(R u84 Z998 84),(R (R Z5350 u32 32) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1867 u116 116),Z5776,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2690 u20 20),Z6464,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3782,Z7149,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,Z7220,(R u65 Z23 65)⟩,⟨Z1046,(R Z5399 u117 117),Z1046,Z1046⟩,⟨Z1924,Z5805,Z1924,Z1924⟩,⟨Z2829,(R Z6520 u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z340 7),(R Z4551 u127 127),Z7469,(R u7 Z340 7)⟩,⟨Z1282,(R (R Z5505 u117 117) u127 127),Z1282,Z1282⟩,⟨(R u121 Z2128 121),Z5996,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),(R Z6684 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z571 12),Z5013,(R Z7737 u108 108),(R u12 Z571 12)⟩,⟨(R u126 Z1533 126),(R (R Z5610 u32 32) u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6162 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3375,Z6868,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z817 1),Z5274,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,(R Z5702 u117 117),Z1773,Z1773⟩,⟨Z2576,Z6338,Z2576,Z2576⟩,⟨Z3620,(R Z7018 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4191,(R Z7268 u108 108),(R u65 Z64 65)⟩,⟨Z1103,(R (R Z5418 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1971,Z5829,Z1971,Z1971⟩,⟨Z2884,Z6560,Z2884,Z2884⟩⟩,⟨⟨Z440,(R (R Z4924 u32 32) u96 96),Z7543,Z440⟩,⟨Z1338,Z5530,Z1338,Z1338⟩,⟨Z2187,Z6032,Z2187,Z2187⟩,⟨(R Z3095 u58 58),Z6731,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z644,Z5045,(R Z7774 u116 116),Z644⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R Z5626 u32 32) u96 96),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u126 Z2388 126),Z6202,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,Z6893,Z3446,Z3446⟩⟩,⟨⟨(R u84 Z894 84),Z5298,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1818,Z5732,Z1818,Z1818⟩,⟨Z2632,Z6380,Z2632,Z2632⟩,⟨Z3677,Z7072,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4275,Z7357,(R u84 Z183 84)⟩,⟨Z1128,(R (R Z5437 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2030,(R Z5858 u117 117),Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z6600,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z491,(R (R Z4953 u32 32) u96 96),Z7615,Z491⟩,⟨Z1388,Z5570,Z1388,Z1388⟩,⟨Z2233,Z6082,Z2233,Z2233⟩,⟨(R u126 Z3209 126),Z6784,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z686,Z5217,(R Z7799 u108 108),Z686⟩,⟨Z1715,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1715,Z1715⟩,⟨(R u79 Z2434 79),Z6248,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3519,Z6923,Z3519,Z3519⟩⟩,⟨⟨Z932,Z5330,Z932,Z932⟩,⟨Z1834,Z5755,Z1834,Z1834⟩,⟨Z2665,Z6430,Z2665,Z2665⟩,⟨Z3735,Z7128,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4427 u32 32) u96 96),Z7431,(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5475,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5958,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u121 Z2960 121),Z6642,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4982 u32 32) u96 96),(R Z7678 u108 108),(R u12 Z553 12)⟩,⟨Z1447,(R (R Z5592 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u12 Z2252 12),Z6124,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3321,Z6842,Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5242 u32 32) u96 96),(R Z7833 u108 108),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1752,(R Z5671 u127 127),Z1752,Z1752⟩,⟨(R (R Z2503 u108 108) u128 128),Z6300,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3568,(R Z6957 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u84 Z1004 84),Z5356,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z6476,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3787,(R Z7159 u108 108),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,Z7190,(R u1 Z6 1)⟩,⟨(R u84 Z1017 84),Z5366,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1888,(R Z5788 u127 127),Z1888,Z1888⟩,⟨(R u126 Z2809 126),(R Z6488 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4447 u32 32) u96 96),Z7444,(R u7 Z305 7)⟩,⟨(R u57 Z1242 57),Z5483,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z5972,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6652,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z558 12),(R (R (R Z4987 u32 32) u96 96) u117 117),(R Z7714 u108 108),(R u12 Z558 12)⟩,⟨Z1475,(R (R (R Z5597 u32 32) u96 96) u127 127),Z1475,Z1475⟩,⟨(R u12 Z2257 12),Z6136,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3327,Z6848,Z3327,Z3327⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5248,(R Z7845 u108 108),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1757,Z5691,Z1757,Z1757⟩,⟨(R u57 Z2509 57),Z6312,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,Z6986,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z7241,Z35⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5405,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5812 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2838,Z6532,Z2838,Z2838⟩⟩,⟨⟨Z387,(R Z4635 u117 117),(R Z7475 u108 108),Z387⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5511 u32 32) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6006,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z6698 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z620 u15 15),Z5022,(R Z7752 u116 116),(R Z620 u15 15)⟩,⟨(R u126 Z1546 126),(R (R Z5615 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2339,Z6174,Z2339,Z2339⟩,⟨Z3385,(R (R Z6879 u108 108) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z847 65),Z5279,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R Z5707 u127 127),Z1790,Z1790⟩,⟨Z2596,Z6352,Z2596,Z2596⟩,⟨Z3647,(R Z7031 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4211,(R Z7283 u108 108),(R u65 Z69 65)⟩,⟨Z1108,Z5426,Z1108,Z1108⟩,⟨Z1976,(R Z5837 u127 127),Z1976,Z1976⟩,⟨Z2897,Z6570,Z2897,Z2897⟩⟩,⟨⟨Z472,Z4934,(R Z7550 u116 116),Z472⟩,⟨Z1347,Z5543,Z1347,Z1347⟩,⟨Z2194,Z6048,Z2194,Z2194⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6744 u108 108),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z657,(R Z5052 u117 117),Z7781,Z657⟩,⟨(R u65 Z1689 65),(R (R (R Z5631 u32 32) u96 96) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2401,Z6216,Z2401,Z2401⟩,⟨Z3458,Z6898,Z3458,Z3458⟩⟩,⟨⟨(R u84 Z902 84),Z5305,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1823,(R Z5739 u117 117),Z1823,Z1823⟩,⟨Z2652,(R Z6396 u116 116),Z2652,Z2652⟩,⟨Z3707,Z7086,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4311 u127 127),(R Z7388 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R Z5863 u117 117),Z2052,Z2052⟩,⟨(R u121 Z2949 121),Z6610,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4964,Z7637,(R u79 Z531 79)⟩,⟨Z1393,Z5578,Z1393,Z1393⟩,⟨(R Z2240 u108 108),(R Z6094 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3231,Z6795,Z3231,Z3231⟩⟩,⟨⟨Z696,Z5224,(R (R Z7813 u108 108) u116 116),Z696⟩,⟨Z1729,(R (R (R Z5647 u32 32) u96 96) u117 117),Z1729,Z1729⟩,⟨Z2461,Z6264,Z2461,Z2461⟩,⟨Z3531,Z6939,Z3531,Z3531⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z5343 u32 32) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1839,Z5766,Z1839,Z1839⟩,⟨Z2672,(R Z6444 u116 116),Z2672,Z2672⟩,⟨Z3756,(R Z7135 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,Z7195,(R u1 Z14 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5374,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1897,Z5794,Z1897,Z1897⟩,⟨(R u126 Z2816 126),Z6500,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4457 u32 32) u96 96),(R Z7451 u116 116),(R u7 Z316 7)⟩,⟨(R u121 Z1270 121),Z5496,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),Z5980,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z562 12),Z4995,(R Z7723 u108 108),(R u12 Z562 12)⟩,⟨Z1484,(R (R Z5602 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u12 Z2261 12),Z6144,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3339,Z6856,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z771 12),Z5261,(R Z7852 u116 116),(R u12 Z771 12)⟩,⟨Z1761,Z5695,Z1761,Z1761⟩,⟨(R u121 Z2535 121),Z6320,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,Z7001,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R Z7253 u108 108),(R u1 Z39 1)⟩,⟨Z1076,Z5409,Z1076,Z1076⟩,⟨Z1951,Z5817,Z1951,Z1951⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6542,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4663,(R Z7508 u108 108),(R u65 Z415 65)⟩,⟨Z1322,(R (R Z5515 u32 32) u96 96),Z1322,Z1322⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6014 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z6708,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u79 Z626 79),(R Z5035 u127 127),Z7760,(R u79 Z626 79)⟩,⟨Z1566,(R (R Z5619 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2346,Z6188,Z2346,Z2346⟩,⟨Z3425,Z6886,Z3425,Z3425⟩⟩,⟨⟨Z859,(R Z5288 u117 117),Z859,Z859⟩,⟨Z1799,Z5715,Z1799,Z1799⟩,⟨Z2611,Z6364,Z2611,Z2611⟩,⟨Z3658,Z7043,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4223,(R Z7290 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z5430 u127 127),Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R Z5842 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2920,Z6582,Z2920,Z2920⟩⟩,⟨⟨Z484,(R (R Z4939 u32 32) u96 96),Z7588,Z484⟩,⟨Z1364,Z5552,Z1364,Z1364⟩,⟨Z2207,Z6064,Z2207,Z2207⟩,⟨(R u126 Z3198 126),Z6757,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5056 u127 127),(R Z7789 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z5635 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2409,Z6224,Z2409,Z2409⟩,⟨Z3498,Z6903,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z906 84),Z5310,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1827,Z5744,Z1827,Z1827⟩,⟨Z2658,Z6412,Z2658,Z2658⟩,⟨Z3713,Z7092,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z269,Z4375,Z7406,Z269⟩,⟨(R u7 Z1148 7),Z5456,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2067,(R Z5868 u127 127),Z2067,Z2067⟩,⟨(R u121 Z2953 121),(R Z6622 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4968,(R Z7650 u116 116),(R (R Z543 u67 67) u76 76)⟩,⟨(R u12 Z1404 12),(R Z5585 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2245,Z6108,Z2245,Z2245⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6811,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z702,(R (R Z5235 u32 32) u96 96),(R Z7823 u108 108),Z702⟩,⟨Z1741,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1741,Z1741⟩,⟨(R u64 Z2471 64),(R Z6280 u108 108),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3546,Z6947,Z3546,Z3546⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5347 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1851,Z5772,Z1851,Z1851⟩,⟨Z2680,Z6456,Z2680,Z2680⟩,⟨Z3776,Z7146,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,Z7203,(R u1 Z18 1)⟩,⟨Z1032,Z5380,Z1032,Z1032⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5800,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z2826,Z6512,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z337 7),Z4531,(R Z7459 u116 116),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z5500,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),Z5988,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),(R Z6676 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z566 12),Z5009,Z7733,(R u12 Z566 12)⟩,⟨Z1497,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1497,Z1497⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6154 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3357,Z6864,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z5268,(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1765,Z5699,Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z6332,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,(R Z7012 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R Z7261 u108 108),(R u1 Z45 1)⟩,⟨Z1088,Z5415,Z1088,Z1088⟩,⟨Z1959,Z5826,Z1959,Z1959⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6552,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4699,Z7531,(R u65 Z427 65)⟩,⟨Z1331,(R (R Z5519 u32 32) u96 96),Z1331,Z1331⟩,⟨(R Z2183 u108 108),(R Z6024 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u64 Z3089 64),Z6717,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z635,(R Z5041 u127 127),Z7769,Z635⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5623 u32 32) u96 96),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u126 Z2382 126),Z6196,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3437,Z6890,Z3437,Z3437⟩⟩,⟨⟨(R Z887 u20 20),Z5295,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1815 u67 67),(R Z5724 u127 127),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2619,Z6374,Z2619,Z2619⟩,⟨Z3672,Z7059,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,(R Z4251 u127 127),Z7313,Z141⟩,⟨Z1125,(R (R Z5434 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u7 Z1995 7),Z5854,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6590,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z4950,(R Z7603 u116 116),(R Z488 u76 76)⟩,⟨Z1373,Z5561,Z1373,Z1373⟩,⟨Z2214,Z6074,Z2214,Z2214⟩,⟨(R u126 Z3206 126),Z6769,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z681,(R (R Z5209 u32 32) u96 96),(R Z7794 u116 116),Z681⟩,⟨(R u65 Z1704 65),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2427 u15 15),Z6236,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3505,(R Z6915 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z910,Z5320,Z910,Z910⟩,⟨Z1831,Z5750,Z1831,Z1831⟩,⟨(R Z2662 u116 116),Z6422,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3719,(R Z7114 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z293,Z4395,(R Z7421 u116 116),Z293⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5463 u127 127),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R Z2077 u103 103),(R Z5872 u127 127),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2957 121),Z6634,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4979 u32 32) u96 96),(R Z7669 u108 108),(R u12 Z550 12)⟩,⟨(R u84 Z1429 84),(R (R Z5589 u32 32) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u12 Z2249 12),Z6116,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3318,Z6823,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5239 u32 32) u96 96),(R Z7829 u108 108),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1749,Z5663,Z1749,Z1749⟩,⟨Z2489,Z6292,Z2489,Z2489⟩,⟨Z3563,Z6953,Z3563,Z3563⟩⟩,⟨⟨(R u84 Z999 84),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5777,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2691 u20 20),Z6466,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3783,(R Z7150 u116 116),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3837,(R Z7223 u108 108),(R u65 Z31 65)⟩,⟨Z1047,Z5401,Z1047,Z1047⟩,⟨Z1925,(R Z5806 u127 127),Z1925,Z1925⟩,⟨Z2830,Z6522,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z341 7),(R Z4575 u117 117),(R Z7470 u108 108),(R u7 Z341 7)⟩,⟨Z1291,(R Z5507 u127 127),Z1291,Z1291⟩,⟨Z2136,Z5998,Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z6688,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,Z5015,(R Z7739 u116 116),Z599⟩,⟨(R u126 Z1535 126),(R (R Z5611 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2326,(R Z6164 u116 116),Z2326,Z2326⟩,⟨Z3376,(R Z6872 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z823 1),Z5275,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,(R Z5703 u117 117),Z1782,Z1782⟩,⟨(R (R Z2581 u54 54) u58 58),Z6340,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3632,Z7019,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4197,(R Z7274 u108 108),(R u65 Z65 65)⟩,⟨Z1104,Z5419,Z1104,Z1104⟩,⟨Z1972,(R Z5831 u127 127),Z1972,Z1972⟩,⟨Z2885,(R Z6562 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u12 Z452 12),Z4925,Z7546,(R u12 Z452 12)⟩,⟨Z1339,Z5534,Z1339,Z1339⟩,⟨(R Z2188 u108 108),Z6036,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6733,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z650 u69 69),(R Z5046 u127 127),Z7777,(R Z650 u69 69)⟩,⟨Z1659,(R (R Z5627 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u126 Z2390 126),Z6204,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3447,Z6894,Z3447,Z3447⟩⟩,⟨⟨Z895,Z5301,Z895,Z895⟩,⟨Z1819,(R Z5734 u117 117),Z1819,Z1819⟩,⟨Z2634,Z6382,Z2634,Z2634⟩,⟨Z3679,Z7073,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z4283,(R Z7358 u108 108),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u7 Z1132 7),(R (R Z5438 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,(R (R Z5859 u117 117) u127 127),Z2041,Z2041⟩,⟨(R u57 Z2945 57),Z6602,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4955,(R Z7623 u108 108),(R Z492 u76 76)⟩,⟨Z1389,(R Z5571 u127 127),Z1389,Z1389⟩,⟨(R Z2236 u108 108),Z6084,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6789 u108 108),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z689,Z5220,Z7800,Z689⟩,⟨Z1718,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1718,Z1718⟩,⟨(R u79 Z2440 79),Z6252,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3521,Z6926,Z3521,Z3521⟩⟩,⟨⟨Z935,Z5333,Z935,Z935⟩,⟨Z1835,Z5756,Z1835,Z1835⟩,⟨Z2667,Z6432,Z2667,Z2667⟩,⟨Z3737,Z7130,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4431 u32 32) u96 96),Z7437,(R (R Z297 u69 69) u72 72)⟩,⟨(R u84 Z1221 84),Z5476,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5960,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u121 Z2961 121),Z6644,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z4983 u32 32) u96 96),(R Z7684 u108 108),(R u12 Z554 12)⟩,⟨Z1461,(R (R Z5593 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2253,Z6126,Z2253,Z2253⟩,⟨Z3322,Z6843,Z3322,Z3322⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R (R Z5243 u32 32) u96 96) u117 117),(R Z7837 u108 108),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1753,Z5673,Z1753,Z1753⟩,⟨(R Z2504 u128 128),Z6304,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3569,Z6974,Z3569,Z3569⟩⟩,⟨⟨(R u84 Z1007 84),Z5357,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1873,(R Z5784 u117 117),Z1873,Z1873⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6478 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3789,(R Z7161 u116 116),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,Z7191,(R u1 Z7 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5367,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1893,Z5790,Z1893,Z1893⟩,⟨(R u126 Z2812 126),Z6492,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4451 u32 32) u96 96),Z7448,(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R Z5487 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),Z5974,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6656,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4988 u32 32) u96 96),Z7715,(R u12 Z559 12)⟩,⟨Z1476,(R (R Z5598 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u12 Z2258 12),Z6138,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3328,Z6849,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z754 79),Z5252,(R Z7848 u116 116),(R u79 Z754 79)⟩,⟨Z1758,(R Z5692 u127 127),Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z6314,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,(R Z6988 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7244 u108 108),(R u1 Z36 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5406,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5813 u117 117) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2839,Z6534,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z389 1),Z4639,(R Z7481 u116 116),(R u1 Z389 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5512 u32 32) u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6008,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),(R Z6700 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z621 u15 15),(R Z5028 u127 127),Z7754,(R Z621 u15 15)⟩,⟨(R Z1547 u96 96),(R (R (R Z5616 u32 32) u96 96) u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2342,Z6176,Z2342,Z2342⟩,⟨Z3386,(R Z6881 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),Z5283,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,Z5708,Z1791,Z1791⟩,⟨(R Z2607 u116 116),Z6356,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3649,(R (R Z7032 u108 108) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4215,(R Z7287 u108 108),(R u65 Z70 65)⟩,⟨Z1110,(R Z5427 u117 117),Z1110,Z1110⟩,⟨(R u7 Z1981 7),Z5838,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2907,Z6572,Z2907,Z2907⟩⟩,⟨⟨Z473,(R Z4936 u127 127),(R Z7553 u108 108),Z473⟩,⟨Z1349,Z5545,Z1349,Z1349⟩,⟨Z2196,Z6052,Z2196,Z2196⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6749,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z663,(R (R Z5053 u117 117) u127 127),(R Z7785 u116 116),Z663⟩,⟨(R u65 Z1692 65),(R (R Z5632 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2402,(R Z6218 u108 108),Z2402,Z2402⟩,⟨Z3469,(R Z6899 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u84 Z903 84),(R Z5306 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1824,Z5740,Z1824,Z1824⟩,⟨Z2655,Z6400,Z2655,Z2655⟩,⟨Z3708,Z7088,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4319 u32 32) u96 96),(R Z7392 u108 108),Z247⟩,⟨(R u7 Z1143 7),Z5447,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2053,(R Z5864 u117 117),Z2053,Z2053⟩,⟨(R u121 Z2950 121),(R Z6614 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4965 u127 127),(R Z7639 u108 108),(R u79 Z532 79)⟩,⟨Z1394,(R Z5580 u127 127),Z1394,Z1394⟩,⟨Z2241,Z6100,Z2241,Z2241⟩,⟨(R Z3237 u61 61),Z6799,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z699,Z5227,(R Z7819 u108 108),Z699⟩,⟨Z1734,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1734,Z1734⟩,⟨(R u64 Z2462 64),Z6268,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3533,Z6941,Z3533,Z3533⟩⟩,⟨⟨Z943,(R (R Z5344 u32 32) u96 96),Z943,Z943⟩,⟨Z1842,Z5768,Z1842,Z1842⟩,⟨Z2674,Z6446,Z2674,Z2674⟩,⟨Z3757,Z7137,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,(R Z7198 u108 108),(R u1 Z15 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5375,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1902,(R Z5795 u127 127),Z1902,Z1902⟩,⟨(R u126 Z2818 126),Z6502,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4459 u32 32) u96 96),Z7456,(R (R u7 Z317 7) u15 15)⟩,⟨(R u121 Z1271 121),Z5497,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z5982,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),(R Z6668 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z563 12),Z5000,(R Z7727 u108 108),(R u12 Z563 12)⟩,⟨Z1487,(R (R Z5603 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u12 Z2262 12),Z6148,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3351,Z6858,Z3351,Z3351⟩⟩,⟨⟨Z773,Z5262,Z773,Z773⟩,⟨Z1762,Z5696,Z1762,Z1762⟩,⟨(R u121 Z2541 121),Z6324,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,Z7003,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7254,(R u1 Z40 1)⟩,⟨Z1077,Z5410,Z1077,Z1077⟩,⟨Z1952,Z5818,Z1952,Z1952⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6544,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4679 u117 117),(R Z7510 u116 116),(R u65 Z418 65)⟩,⟨Z1325,(R (R Z5516 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2169,(R Z6016 u108 108),Z2169,Z2169⟩,⟨(R Z3069 u127 127),(R Z6710 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u79 Z628 79),Z5037,(R Z7761 u116 116),(R u79 Z628 79)⟩,⟨Z1571,(R (R Z5620 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2347,Z6190,Z2347,Z2347⟩,⟨Z3427,Z6887,Z3427,Z3427⟩⟩,⟨⟨Z864,Z5289,Z864,Z864⟩,⟨Z1805,(R Z5716 u127 127),Z1805,Z1805⟩,⟨(R Z2612 u116 116),Z6368,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3663,Z7044,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4239 u117 117),(R Z7292 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R (R Z5431 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R Z5846 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6584,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z485,Z4942,(R Z7593 u108 108),Z485⟩,⟨Z1365,(R Z5558 u127 127),Z1365,Z1365⟩,⟨Z2210,Z6068,Z2210,Z2210⟩,⟨(R u126 Z3199 126),(R Z6760 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5195 u32 32) u96 96),(R Z7791 u108 108),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5636 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2413,(R Z6226 u116 116),Z2413,Z2413⟩,⟨Z3500,Z6905,Z3500,Z3500⟩⟩,⟨⟨Z907,(R Z5311 u127 127),Z907,Z907⟩,⟨Z1828,Z5745,Z1828,Z1828⟩,⟨Z2659,Z6416,Z2659,Z2659⟩,⟨Z3715,Z7097,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z270,Z4377,(R Z7409 u116 116),Z270⟩,⟨(R u7 Z1149 7),Z5457,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2068,(R Z5869 u117 117),Z2068,Z2068⟩,⟨(R u121 Z2954 121),Z6626,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4971,Z7652,(R u12 Z547 12)⟩,⟨(R u12 Z1410 12),(R Z5586 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2246 12),Z6110,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6814 u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z703,(R (R Z5236 u32 32) u96 96),(R Z7825 u116 116),Z703⟩,⟨Z1743,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1743,Z1743⟩,⟨Z2472,Z6284,Z2472,Z2472⟩,⟨Z3547,Z6950,Z3547,Z3547⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R (R Z5348 u32 32) u96 96) u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1857,(R Z5773 u127 127),Z1857,Z1857⟩,⟨Z2683,Z6460,Z2683,Z2683⟩,⟨Z3778,Z7147,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7204,(R u65 Z21 65)⟩,⟨Z1038,(R Z5381 u127 127),Z1038,Z1038⟩,⟨(R (R Z1922 u69 69) u117 117),Z5802,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2827,Z6516,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z338 7),(R Z4539 u117 117),(R Z7466 u116 116),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R Z5502 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z5990,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),Z6680,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z569 12),Z5010,Z7734,(R u12 Z569 12)⟩,⟨Z1498,(R (R Z5608 u32 32) u96 96),Z1498,Z1498⟩,⟨(R (R Z2318 u46 46) u61 61),Z6158,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3372,(R Z6865 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z811,Z5270,Z811,Z811⟩,⟨Z1768,Z5700,Z1768,Z1768⟩,⟨(R Z2556 u117 117),(R Z6334 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3611,Z7013,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4071 u32 32) u96 96),Z7262,(R u65 Z62 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5416 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1963,(R Z5827 u127 127),Z1963,Z1963⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z6554 u108 108),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4711 u117 117),(R Z7535 u108 108),(R u65 Z428 65)⟩,⟨Z1336,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1336,Z1336⟩,⟨(R Z2185 u108 108),Z6026,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u64 Z3090 64),Z6719,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u79 Z637 79),Z5042,Z7771,(R u79 Z637 79)⟩,⟨(R Z1579 u15 15),(R (R (R Z5624 u32 32) u96 96) u127 127),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u126 Z2384 126),Z6198,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,Z6891,Z3441,Z3441⟩⟩,⟨⟨(R u84 Z891 84),Z5296,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5730,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2620,Z6376,Z2620,Z2620⟩,⟨Z3674,(R Z7064 u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4263 u32 32) u96 96),Z7337,(R u12 Z156 12)⟩,⟨Z1126,(R (R Z5435 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u7 Z1996 7),Z5855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6592,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4951 u127 127),Z7604,(R Z489 u76 76)⟩,⟨Z1375,(R Z5562 u117 117),Z1375,Z1375⟩,⟨Z2215,Z6076,Z2215,Z2215⟩,⟨(R u126 Z3207 126),(R Z6777 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z683,Z5213,(R Z7796 u116 116),Z683⟩,⟨Z1706,(R (R Z5640 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2428,Z6240,Z2428,Z2428⟩,⟨Z3506,Z6919,Z3506,Z3506⟩⟩,⟨⟨Z915,Z5322,Z915,Z915⟩,⟨Z1832,(R Z5752 u127 127),Z1832,Z1832⟩,⟨(R Z2663 u116 116),Z6424,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3722,Z7118,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4405 u117 117),Z7427,(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1205 u20 20),Z5471,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5954,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u121 Z2958 121),Z6636,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4980 u32 32) u96 96),(R Z7674 u108 108),(R u12 Z551 12)⟩,⟨(R u84 Z1435 84),(R (R Z5590 u32 32) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2250,Z6118,Z2250,Z2250⟩,⟨Z3319,Z6839,Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5240 u32 32) u96 96),(R Z7830 u116 116),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1750,Z5665,Z1750,Z1750⟩,⟨Z2495,Z6296,Z2495,Z2495⟩,⟨Z3564,(R Z6955 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u84 Z1001 84),Z5352,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5778 u127 127),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2692 u20 20),Z6468,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3784,(R Z7154 u108 108),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3840,Z7224,(R u65 Z32 65)⟩,⟨Z1049,(R Z5402 u127 127),Z1049,Z1049⟩,⟨Z1928,Z5808,Z1928,Z1928⟩,⟨Z2833,Z6524,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z342 7),Z4579,Z7471,(R u7 Z342 7)⟩,⟨Z1302,(R Z5508 u127 127),Z1302,Z1302⟩,⟨Z2140,Z6000,Z2140,Z2140⟩,⟨(R u57 Z3033 57),(R Z6690 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z605,Z5019,(R Z7744 u108 108),Z605⟩,⟨(R u126 Z1536 126),(R (R Z5612 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2330,Z6166,Z2330,Z2330⟩,⟨Z3378,(R Z6874 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z840 65),(R Z5276 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R (R Z5704 u117 117) u127 127),Z1787,Z1787⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6342 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3642,(R Z7020 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4201 u32 32) u96 96),(R Z7276 u116 116),(R u65 Z66 65)⟩,⟨Z1105,Z5420,Z1105,Z1105⟩,⟨Z1973,(R Z5832 u117 117),Z1973,Z1973⟩,⟨(R u64 Z2887 64),(R Z6564 u116 116),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u12 Z453 12),Z4928,Z7547,(R u12 Z453 12)⟩,⟨Z1340,Z5537,Z1340,Z1340⟩,⟨Z2189,Z6040,Z2189,Z2189⟩,⟨(R (R Z3119 u116 116) u128 128),Z6738,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z652,Z5048,(R Z7778 u108 108),Z652⟩,⟨(R u1 Z1663 1),(R (R (R Z5628 u32 32) u96 96) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2391 126),Z6206,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3454,Z6895,Z3454,Z3454⟩⟩,⟨⟨Z897,(R Z5302 u127 127),Z897,Z897⟩,⟨Z1820,Z5736,Z1820,Z1820⟩,⟨Z2635,(R Z6386 u108 108),Z2635,Z2635⟩,⟨Z3689,Z7076,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4291,(R Z7368 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,Z5860,Z2042,Z2042⟩,⟨(R u57 Z2946 57),Z6604,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,Z4958,(R Z7627 u108 108),Z493⟩,⟨Z1390,Z5575,Z1390,Z1390⟩,⟨(R Z2237 u108 108),(R Z6086 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 Z3219 64),Z6790,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z690,(R Z5221 u127 127),(R Z7801 u116 116),Z690⟩,⟨Z1723,(R (R Z5644 u32 32) u96 96),Z1723,Z1723⟩,⟨(R (R Z2448 u103 103) u127 127),Z6256,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3524,(R Z6930 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5340 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1836,Z5758,Z1836,Z1836⟩,⟨Z2668,(R Z6434 u108 108),Z2668,Z2668⟩,⟨Z3738,Z7131,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4441 u32 32) u96 96),Z7439,(R Z298 u69 69)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5479,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2083,Z5962,Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z6646 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4984 u32 32) u96 96),(R Z7693 u108 108),(R u12 Z555 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5594 u32 32) u96 96) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2254,Z6128,Z2254,Z2254⟩,⟨Z3324,(R Z6844 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5245 u32 32) u96 96),(R (R Z7838 u108 108) u116 116),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1754,Z5678,Z1754,Z1754⟩,⟨(R (R Z2505 u108 108) u128 128),Z6306,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3570,Z6976,Z3570,Z3570⟩⟩,⟨⟨(R u84 Z1008 84),Z5361,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1876,(R (R Z5785 u117 117) u127 127),Z1876,Z1876⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6480 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3792,(R Z7167 u108 108),Z3792,Z3792⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35564 ok35564)
