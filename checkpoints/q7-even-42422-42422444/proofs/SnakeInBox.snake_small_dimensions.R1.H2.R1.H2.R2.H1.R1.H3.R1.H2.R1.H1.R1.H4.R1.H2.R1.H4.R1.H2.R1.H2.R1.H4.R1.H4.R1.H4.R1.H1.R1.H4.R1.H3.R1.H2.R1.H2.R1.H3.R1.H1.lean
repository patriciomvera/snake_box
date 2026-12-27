import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s31153 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 9150548916650155622428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839556) (lf 8559955857719852957704) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108608643239) (lf 7453376409769309945894) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 9740205143286557491204) (lf 3383707) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 58826892337187) (lf 954862084565925940) (lf 58826892337187) (lf 58826892337187)) (node (lf 130305886871749) (lf 6493920523659648335884) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 8560226107782356140102) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1187977) (lf 9060614216) (lf 1187977) (lf 1187977)) (node (lf 3691421747) (lf 1035930175722487866) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 6493992585651732906004) (lf 14295916691) (lf 14295916691)) (lf 16712130793)) (node (node (lf 1261038683667218452) (lf 1026919677798285336) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 34638576050203) (lf 117655261151318) (lf 34638576050203) (lf 34638576050203)) (node (lf 995415378645057692) (lf 7674755344256643710998) (lf 995415378645057692) (lf 995415378645057692)) (lf 3162395))) (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 837764095133827116) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575865442438) (lf 7305649318299359805448) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076843046387410583718) (lf 8560172049193664806954) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000834017446539126980612) (lf 126452897726488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 9150639001836842729524) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 7453160222693544607756) (lf 1695823) (lf 1695823)) (lf 62129856913489)) (node (node (lf 10403111059) (lf 117656804655190) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 1053958868151468104) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295802005) (lf 7674674278363839266836) (lf 14295802005) (lf 14295802005)) (lf 991345)) (node (node (lf 8043618171440365453450) (lf 136347495497752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685058221) (lf 1117018059967332448) (lf 12685058221) (lf 12685058221)) (node (lf 1859683) (lf 8560117997202043240474) (lf 1859683) (lf 1859683)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 981879283209945132) (lf 12282355879) (lf 12282355879)) (node (lf 50033081294923) (lf 7231916385199915925512) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196222757368004680) (lf 1044936275599540280) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 385041) (lf 98965106982964) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 954863184077553718) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 7231871351402665394188) (lf 14966972619) (lf 14966972619)) (lf 2007219)) (node (node (lf 117108525670547) (lf 136348502524000) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 125351842578504) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650839) (lf 6493992586751244533782) (lf 16577650839) (lf 16577650839)) (lf 3383707)) (node (node (lf 14832345229) (lf 7516979224) (lf 14832345229) (lf 14832345229)) (node (lf 5033746499) (lf 1103489670912180246) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264581) (lf 8560054952304818077732) (lf 57731139264581) (lf 57731139264581)) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 9150404814656219037748) (lf 11879620745) (lf 11879620745)) (node (lf 8634058123378647646346) (lf 7453367386077380771848) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130307900137643) (lf 891820483057057854) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695879) (lf 100064618741814) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 918836583665827898) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192721) (lf 7674674273965792755724) (lf 62128917192721) (lf 62128917192721)) (lf 7986798679)) (node (node (lf 47832447000599) (lf 85768349646872) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524279136281) (lf 963886874932985940) (lf 66524279136281) (lf 66524279136281)) (node (lf 1558297154224275482) (lf 7674674279463350894614) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260687)) (node (node (lf 1286289) (lf 9150395794262824747036) (lf 1286289) (lf 1286289)) (node (lf 55531042086981) (lf 7231754255613330292744) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 7305703377987562766374) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227973)))) (node (node (node (node (lf 155655) (lf 3244369) (lf 155655) (lf 155655)) (node (lf 10773132750418740527108) (lf 85769423945756) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687899719) (lf 6789077433839769534472) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288199) (lf 8560226090190170095654) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 106507) (lf 112159246352395) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 9150548929844295155764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301381) (lf 7305577262904345001996) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076833839) (lf 8560289163674697580624) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1712273) (lf 112159514951756) (lf 1712273) (lf 1712273)) (node (lf 3691405347) (lf 1116994970223247418) (lf 3691405347) (lf 3691405347)) (node (lf 14698569923) (lf 6789149498030877360148) (lf 14698569923) (lf 14698569923)) (lf 2007277)) (node (node (lf 85231410240267290920763402) (lf 100062001020952) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103366643826858) (lf 1026940568519573594) (lf 103366643826858) (lf 103366643826858)) (node (lf 105784551419033653416149022) (lf 6272631660065350516762) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293467))) (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 981879282807144492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 6789149491433807593480) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243941) (lf 8560226092389193351210) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95118293082253) (lf 1035913685262712860) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 9150422830154240180278) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 6272586616372495335436) (lf 7449747535) (lf 7449747535)) (lf 62129856716849)) (node (node (lf 14161240211) (lf 117656804786262) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 117655261069384) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641470487) (lf 7453367392674450538516) (lf 52232641470487) (lf 52232641470487)) (lf 3187075)) (node (node (lf 156132597514260) (lf 112157702848536) (lf 156132597514260) (lf 156132597514260)) (node (lf 11732412989545260630046) (lf 1117021358502264928) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913024067) (lf 7674737332057157451802) (lf 6913024067) (lf 6913024067)) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1035922479141093420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 8560081958509419560968) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016103) (lf 8560172056890246201400) (lf 16712016103) (lf 16712016103))) (node (node (lf 647199) (lf 98965375549492) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 981884780768084022) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 765688906628022284) (lf 16040845519) (lf 16040845519)) (lf 1859795)) (node (node (lf 117110136348821) (lf 1117018060974129252) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 1117019159478976584) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 6789149499130388987926) (lf 135804116066455) (lf 135804116066455)) (lf 3260681)) (node (node (lf 4228112411) (lf 126451354222616) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 1103509465208782916) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 7674638258362913259556) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3227961))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (node (lf 15637717129) (lf 918833285130944564) (lf 15637717129) (lf 15637717129)) (node (lf 44535388921869) (lf 8560181037701221892104) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207851638955) (lf 1044943972181000254) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7600842271574581133446) (lf 102263910432826) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 1026922976333332538) (lf 1450033) (lf 1450033)) (node (lf 14027440332) (lf 7674737324360576057356) (lf 14027440332) (lf 14027440332)) (lf 16712130791)) (node (node (lf 84023517546408279848181766) (lf 810742494416699416) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1405189058262908952) (lf 9150566961834990714964) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 122610245066907) (lf 891795194289569814) (lf 122610245066907) (lf 122610245066907)) (lf 3227925)) (node (node (lf 2885984291) (lf 9150404801462079504412) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115943860034904068) (lf 8559919828922833928200) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 7453313359374526644262) (lf 1892455) (lf 1892455)) (lf 3227975)))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 7527082324569524437036) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768159698950) (lf 7674521149379438624776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 7453277332776530870314) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155211) (lf 85770966892568) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 1026919677798645812) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 8559955859918876213260) (lf 121509793800333) (lf 121509793800333)) (lf 13503516619794991923246)) (node (node (lf 1812111379) (lf 112159515082828) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 1026932871938015304) (lf 12148170899) (lf 12148170899)) (node (lf 186922681647172) (lf 6789167512429386874900) (lf 186922681647172) (lf 186922681647172)) (lf 1810621)) (node (node (lf 120407194837147) (lf 102261024309272) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816283967642) (lf 1026940569324912730) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245099679) (lf 6272640667264605274138) (lf 122610245099679) (lf 122610245099679)) (lf 3490077))) (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 918828888426643500) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 7674593206973476683784) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243913) (lf 7305793455477668479024) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112711552835717) (lf 94567328907308) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 100063074910262) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 7674539165976971395084) (lf 6375989319) (lf 6375989319)) (lf 974931)) (node (node (lf 29139004497941) (lf 119856096477274) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 119854284357704) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248573974) (lf 8560181044298291658772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3252619)) (node (node (lf 10537361557) (lf 1117009263874179096) (lf 10537361557) (lf 10537361557)) (node (lf 11732412989545260630046) (lf 1117018059967430756) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 6789149506826970382372) (lf 15369789603) (lf 15369789603)) (lf 3178801))) (node (node (node (lf 10000343173) (lf 3359083) (lf 10000343173) (lf 10000343173)) (node (lf 15637733541) (lf 1026915280557473836) (lf 15637733541) (lf 15637733541)) (node (lf 129206375243971) (lf 7453313342881852227592) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076604459) (lf 8781541992974418231352) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 1116991672963498036) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 1053942375477149750) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434569) (lf 7674611223571009454092) (lf 62127843434569) (lf 62127843434569)) (lf 2040053)) (node (node (lf 954862087519248530) (lf 1117019160485757030) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1107986675685277862) (lf 9150548943038434689100) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1753300) (lf 8560036930209727168534) (lf 1753300) (lf 1753300)) (lf 3195149)) (node (node (lf 6375858207) (lf 6641602571436743295004) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 5460866824533992112136) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425509) (lf 7674728330355460833316) (lf 128108474425509) (lf 128108474425509)) (lf 3473723))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 15637880969) (lf 1026919677798449204) (lf 15637880969) (lf 15637880969)) (node (lf 1495239061920104460) (lf 8191291192222633558024) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1062978719843958954) (lf 7674755369545411149892) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5435957261) (lf 116557561364552) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 1116994970222919738) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027423888) (lf 7305586274501646270484) (lf 14027423888) (lf 14027423888)) (lf 2023639)) (node (node (lf 963857191810515078) (lf 94564442800152) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16711622839) (lf 116555749523540) (lf 16711622839) (lf 16711622839)) (node (lf 990912328639266970) (lf 7305793441184017317910) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211543)) (node (node (lf 11476967587) (lf 954848888547246108) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 6124985639985762959368) (lf 125908377247941) (lf 125908377247941)) (node (lf 56631493189671) (lf 8781478932684030279718) (lf 56631493189671) (lf 56631493189671)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 9150395803058917769260) (lf 12148121765) (lf 12148121765)) (node (lf 127008023109831) (lf 6272631650169745866760) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 8191183124523274141738) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 117656804573208) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1116991671688233012) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 6493929530858903093260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040943791)) (node (node (lf 10134659219) (lf 1026937272601968724) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1117004865827602504) (lf 12550824099) (lf 12550824099)) (node (lf 14295916741) (lf 7674638249566820237332) (lf 14295916741) (lf 14295916741)) (lf 2015470)) (node (node (lf 120409073868947) (lf 6443040792) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107357) (lf 1117012562409291866) (lf 12685107357) (lf 12685107357)) (node (lf 14967038111) (lf 6494019610548032061466) (lf 14967038111) (lf 14967038111)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 954857686519414828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532530700077023300) (lf 6789167505832317108232) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500738633) (lf 7674755358550294872112) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046280383705464964) (lf 1116987274916986924) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 918834387058524214) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448519) (lf 738667308863750156) (lf 14027448519) (lf 14027448519)) (lf 679987)) (node (node (lf 83417800140907063963435012) (lf 126450683084811) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424645268) (lf 128649974775880) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038151) (lf 7305604289999667413014) (lf 14967038151) (lf 14967038151)) (lf 3318163)) (node (node (lf 10537312397) (lf 119854284357656) (lf 10537312397) (lf 10537312397)) (node (lf 12617973936) (lf 1103483072902791176) (lf 12617973936) (lf 12617973936)) (node (lf 15772442819) (lf 765702100767555620) (lf 15772442819) (lf 15772442819)) (lf 3309873))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 819754094670823476) (lf 12416508041) (lf 12416508041)) (node (lf 129207314768067) (lf 891787497708175368) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630361895557480490) (lf 8560226100085774745656) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433739) (lf 100064618610742) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 9150611981338590085174) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 792710504392294412) (lf 62128917192781) (lf 62128917192781)) (lf 2023543)) (node (node (lf 1237015) (lf 136348502524016) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 112157703012428) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2031828) (lf 7453250300183650320406) (lf 2031828) (lf 2031828)) (lf 3326221)) (node (node (lf 10671579287) (lf 9150359765465805717532) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 6272523563778688778248) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307766132901) (lf 6494019617145101828134) (lf 130307766132901) (lf 130307766132901)) (lf 3309887))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936279761125512) (lf 918833287546896436) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 121510062301387) (lf 5682263784414951669772) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906726061) (lf 8781695121958818873412) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731940489) (lf 9328918600) (lf 9731940489) (lf 9731940489)) (node (lf 1450157) (lf 954865383100809274) (lf 1450157) (lf 1450157)) (node (lf 6107619411) (lf 6789095454835348815892) (lf 6107619411) (lf 6107619411)) (lf 16577650871)) (node (node (lf 13745439023113) (lf 1116987273641295896) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 1117009263874408532) (lf 16711622837) (lf 16711622837)) (node (lf 14832853149) (lf 7453376400973216923670) (lf 14832853149) (lf 14832853149)) (lf 3326231)) (node (node (lf 12013854883) (lf 1116978477548503068) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839618) (lf 666607515802435592) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 108203214782563847118798886) (lf 1044926379994890278) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 981870487116922908) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 6051207670890045292552) (lf 1630279) (lf 1630279)) (node (lf 135805726957799) (lf 7674737338654227218470) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 9740205143287027277830) (lf 9059893259) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 58827831877675) (lf 9150539922645040398388) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 6789068428839538032652) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 8781587036667273412678) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 9329049672) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 102262098362426) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 6789140490831622602772) (lf 14698602707) (lf 14698602707)) (lf 16712130745)) (node (node (lf 1261038683667202056) (lf 98963563118616) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1414164371814629418) (lf 1117010363385905238) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 8191264178321450680342) (lf 1826911) (lf 1826911)) (lf 3195163))) (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 9150422824656682041388) (lf 15369281669) (lf 15369281669)) (node (lf 8486466157489704943750) (lf 7453223270889304653832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 7674737340853250474026) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017453136196747268) (lf 9060614168) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1351106279510458404) (lf 1116991671688364084) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 7674521151578461880332) (lf 5436465227) (lf 5436465227)) (lf 62129856913457)) (node (node (lf 12013723795) (lf 117657073090646) (lf 12013723795) (lf 12013723795)) (node (lf 1387139475112869924) (lf 116555749425224) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121510330671253) (lf 891794094777942036) (lf 121510330671253) (lf 121510330671253)) (lf 991329)) (node (node (lf 8043618172539877081226) (lf 954875276826345496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685058205) (lf 126451354222688) (lf 12685058205) (lf 12685058205)) (node (lf 6913040483) (lf 936833390257618970) (lf 6913040483) (lf 6913040483)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 981879284283686956) (lf 15503581351) (lf 15503581351)) (node (lf 50032947060803) (lf 7305703361494888349704) (lf 50032947060803) (lf 50032947060803)) (node (lf 13282196226605860044872) (lf 7305793459875714990136) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 647185) (lf 98965375418420) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 9150539923744552026166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 7305658327697637818380) (lf 16040714443) (lf 16040714443)) (lf 2023651)) (node (node (lf 117110136283283) (lf 136348770959456) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 1117018059967332424) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631495) (lf 6789140491931134230550) (lf 122609976631495) (lf 122609976631495)) (lf 3178761)) (node (node (lf 8117414155484147122316) (lf 136347495694360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 1103483074916057126) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 8781415881189735350308) (lf 57731139018789) (lf 57731139018789)) (lf 3506485))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 15637815461) (lf 837768493180338228) (lf 15637815461) (lf 15637815461)) (node (lf 8634058124478159274122) (lf 7674728314962298044424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962059) (lf 936856480001851454) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433759) (lf 100064887177270) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 954865381221662778) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 8560117989505461846028) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7986798647)) (node (node (lf 47832446984211) (lf 1026906483658555416) (lf 47832446984211) (lf 47832446984211)) (node (lf 66524279119897) (lf 9150548947436481200212) (lf 66524279119897) (lf 66524279119897)) (node (lf 1558297154224209946) (lf 8191183113528157863958) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293455)) (node (node (lf 10604478608) (lf 819740900531290140) (lf 10604478608) (lf 10604478608)) (node (lf 55531042021381) (lf 7305541231908302716936) (lf 55531042021381) (lf 55531042021381)) (node (lf 9003056068993060733092) (lf 828753595062485030) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342661)))) (node (node (node (node (lf 548871) (lf 3293521) (lf 548871) (lf 548871)) (node (lf 10773348923200854310916) (lf 1116978477548699676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98530627489893313900199942) (lf 675614715057192968) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 6789194546121779052586) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 221195) (lf 117656804573195) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 981883681256456244) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 7453151215494289850380) (lf 130306155323589) (lf 130306155323589)) (lf 13503521126143666995278)) (node (node (lf 14027202705) (lf 1026932874287022156) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 954875276826345544) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 7305658332095684329492) (lf 14698569875) (lf 14698569875)) (lf 2007229)) (node (node (lf 85232590831888008332066826) (lf 1026920777309929496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103366643826842) (lf 1035947767908532314) (lf 103366643826842) (lf 103366643826842)) (node (lf 12913148743045081579550) (lf 6493992588950267789338) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3326235))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 94564443029548) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 7231871349203642138632) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 7674674293757002055728) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552868493) (lf 1116978478823964700) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577771) (lf 918834384642572342) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214727) (lf 6493947545257412608012) (lf 5302214727) (lf 5302214727)) (lf 7584161873)) (node (node (lf 7748434236364146507923) (lf 117657073221718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112755220) (lf 119853210615880) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232641372183) (lf 7674728321559367811092) (lf 52232641372183) (lf 52232641372183)) (lf 3195139)) (node (node (lf 156132597514252) (lf 116554675683352) (lf 156132597514252) (lf 156132597514252)) (node (lf 1432179320012849198) (lf 136347495825504) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15504023779) (lf 8560199061995336056858) (lf 15504023779) (lf 15504023779)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 1053936877919010860) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385855918090) (lf 828737102388068360) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712016101) (lf 7674737348549831868472) (lf 16712016101) (lf 16712016101))) (node (node (lf 81605370723245044590002182) (lf 1116991671687872519) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 981884781841825846) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 7231889365801174908940) (lf 1712209) (lf 1712209)) (lf 1859763)) (node (node (lf 117110136283269) (lf 1117018061242564708) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669479) (lf 128650377510984) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 7231871356900223533078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449)) (node (node (lf 6375596059) (lf 128650377510936) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1103496271203270726) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727093284) (lf 7674674287159932289060) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3277113))) (node (node (node (lf 581639) (lf 3473779) (lf 581639) (lf 581639)) (node (lf 12416589961) (lf 954862082686779444) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 8781541966586139164680) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458690250) (lf 1044949469739221054) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187857) (lf 1116994971498381370) (lf 1187857) (lf 1187857)) (node (lf 1369121227842879504) (lf 1035930175722291258) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 114912791199888) (lf 7674755338759085572108) (lf 114912791199888) (lf 114912791199888)) (lf 16712130775)) (node (node (lf 84023517546408279781031942) (lf 94562832187416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1405189058262892568) (lf 1026937269984690260) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 122610245001371) (lf 936831191234363414) (lf 122610245001371) (lf 122610245001371)) (lf 3277077)) (node (node (lf 2886000675) (lf 837755299040804892) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 5534689829625983565832) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 7674674288259443916838) (lf 61029942616135) (lf 61029942616135)) (lf 3260743)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 7822230229749414133804) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393151171) (lf 8559964864919107715080) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805726941383) (lf 8560081977201117233194) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1269899) (lf 100064618266648) (lf 1269899) (lf 1269899)) (node (lf 8633913991695816810634) (lf 1035926877187604532) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130305886822541) (lf 8781316788803793485836) (lf 130305886822541) (lf 130305886822541)) (lf 16040943847)) (node (node (lf 1812127763) (lf 1117004867103031372) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 1035940071326974024) (lf 12550856883) (lf 12550856883)) (node (lf 186922681647124) (lf 8560054943508725055508) (lf 186922681647124) (lf 186922681647124)) (lf 134156258083004)) (node (node (lf 102814874558611) (lf 102262098051096) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548475) (lf 1035947768579670106) (lf 1548475) (lf 1548475)) (node (lf 14967070927) (lf 6789149501329412243482) (lf 14967070927) (lf 14967070927)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 918828889500385324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 8560036922513145774088) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755017) (lf 7674728336952530599984) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552966797) (lf 1026915282369413164) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 1116992771199664182) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 8559982881516640485388) (lf 7449731143) (lf 7449731143)) (lf 974899)) (node (node (lf 46731190542357) (lf 1117012563684425818) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 1117012562409111624) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038163) (lf 7674755343157132083220) (lf 14967038163) (lf 14967038163)) (lf 3260675)) (node (node (lf 10537361549) (lf 117654187327512) (lf 10537361549) (lf 10537361549)) (node (lf 1548473) (lf 1117019159479058534) (lf 1548473) (lf 1548473)) (node (lf 15772475619) (lf 7305658340891777351716) (lf 15772475619) (lf 15772475619)) (lf 3211569))) (node (node (node (lf 11074084997) (lf 3441003) (lf 11074084997) (lf 11074084997)) (node (lf 12416589991) (lf 9150611975841031946284) (lf 12416589991) (lf 12416589991)) (node (lf 129207314784459) (lf 7674674271766769500168) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545429098570) (lf 7674755362948341383224) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433745) (lf 100064618414134) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 100063075106870) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 8560054939110678544396) (lf 62128917192783) (lf 62128917192783)) (lf 2007269)) (node (node (lf 954862087049461892) (lf 1117019160754192486) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107986675685277846) (lf 981896875395989580) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16644751572) (lf 6494019608349008805910) (lf 16644751572) (lf 16644751572)) (lf 3244301)) (node (node (lf 1302683) (lf 7527046286976412385308) (lf 1302683) (lf 1302683)) (node (lf 15235375299) (lf 5534653800828964536328) (lf 15235375299) (lf 15235375299)) (node (lf 130307497681093) (lf 7674737337554715590692) (lf 130307497681093) (lf 130307497681093)) (lf 3162431))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 828759099600830600) (lf 98963563282484) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495237412451287052) (lf 8560226073697495678984) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071985919098699946) (lf 8560199085085080240196) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473609) (lf 117656804573256) (lf 3288473609) (lf 3288473609)) (node (lf 1369155862660497424) (lf 918836586081779770) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1728595) (lf 7674521155976508391444) (lf 1728595) (lf 1728595)) (lf 2023607)) (node (node (lf 963870385950048390) (lf 1026915279751708696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711622839) (lf 1117009263874277460) (lf 16711622839) (lf 16711622839)) (node (lf 999919527894007962) (lf 7453367393773962166294) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227927)) (node (node (lf 12013838499) (lf 85768350007324) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 6272559592575707807752) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 891803990382592038) (lf 61029808136231) (lf 61029808136231)) (lf 3490121)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 819749696624312364) (lf 11611185285) (lf 11611185285)) (node (lf 963883583311200390) (lf 6493992579054663139336) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266394310) (lf 8560118005998136262698) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 42334217805837) (lf 117657073008664) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 1026919678603984948) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 6789077436038792790028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040911055)) (node (node (lf 10403094675) (lf 1035944471588290644) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 981901273039798344) (lf 12550824083) (lf 12550824083)) (node (lf 14295916693) (lf 8560081965106489327636) (lf 14295916693) (lf 14295916693)) (lf 2015454)) (node (node (lf 6862900449933387776138) (lf 125351037042712) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548469) (lf 1035953265466703968) (lf 1548469) (lf 1548469)) (node (lf 1004422578034032798) (lf 765696603209416730) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3211559))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 963864884700430380) (lf 11745419427) (lf 11745419427)) (node (lf 12101532526851584983048) (lf 7674611221371986198536) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66528037642313) (lf 8560226095687728234544) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046286980976582794) (lf 98965106786356) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6936768500368374268044) (lf 9150503894947532996662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966989007) (lf 7674584201973245181964) (lf 14966989007) (lf 14966989007)) (lf 1666396739890462770)) (node (node (lf 83418980732527781374738436) (lf 128652189450336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 7516979272) (lf 1499191) (lf 1499191)) (node (lf 14967038103) (lf 7674539171474529533974) (lf 14967038103) (lf 14967038103)) (lf 3350935)) (node (node (lf 12684861589) (lf 125351037239320) (lf 12684861589) (lf 12684861589)) (node (lf 1597507) (lf 1103463281961631756) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 7305676355290286866468) (lf 15772442787) (lf 15772442787)) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3260783) (lf 13221601413) (lf 13221601413)) (node (lf 15637880999) (lf 8412535051706494795828) (lf 15637880999) (lf 15637880999)) (node (lf 8043708269824413548682) (lf 936823494652968968) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407546245347) (lf 8781587028970692018232) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1695883) (lf 100064887046198) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 1035927977370370102) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 7674638245168773726220) (lf 62128917192777) (lf 62128917192777)) (lf 8121147495)) (node (node (lf 30238247673875) (lf 136348770959472) (lf 30238247673875) (lf 30238247673875)) (node (lf 1515577) (lf 1117004865827766348) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 7305703369191469744150) (lf 1794139) (lf 1794139)) (lf 3162383)) (node (node (lf 14966579355) (lf 810733701276532764) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 6493884492663606050824) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474179749) (lf 6789167522324991524902) (lf 128108474179749) (lf 128108474179749)) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432230536) (lf 9150503893848021368884) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 130306155323595) (lf 6051198665889813790732) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676941) (lf 7674755370644922777670) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187981) (lf 125353386082376) (lf 1187981) (lf 1187981)) (node (lf 11879686289) (lf 963872581281824826) (lf 11879686289) (lf 11879686289)) (node (lf 14430150867) (lf 7305604288900155785236) (lf 14430150867) (lf 14430150867)) (lf 2039929)) (node (node (lf 31337759301653) (lf 98960878764056) (lf 31337759301653) (lf 31337759301653)) (node (lf 2039993) (lf 981902372954128470) (lf 2039993) (lf 2039993)) (node (lf 14832804045) (lf 7674737329858134196246) (lf 14832804045) (lf 14832804045)) (lf 3408153)) (node (node (lf 15235080355) (lf 8412670146501176623132) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 7231790284410349322248) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214755541699262988326) (lf 7305793449980110340134) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 981870488190664732) (lf 55528894275619) (lf 55528894275619)) (node (lf 56629748359235) (lf 6124994647185017716744) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407277777095) (lf 8560181054193896308774) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 79174032212100) (lf 100064618266635) (lf 79174032212100) (lf 79174032212100)) (node (lf 90067113590792198824411146) (lf 963869282746941492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849485) (lf 666609714825691148) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856929895) (lf 8191291228506517274698) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940553) (lf 136348770959432) (lf 14026940553) (lf 14026940553)) (node (lf 3557187619) (lf 1116994970223116346) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 7305649324896429572116) (lf 14430134467) (lf 14430134467)) (lf 16712016057)) (node (node (lf 1269787) (lf 1116991671687872536) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 1026938370301657174) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 8560199059796312801302) (lf 53332690034775) (lf 53332690034775)) (lf 3244315))) (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 918828887084433452) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 7674584199774221926408) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 8560181056392919564330) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95117487743109) (lf 9329049624) (lf 95117487743109) (lf 95117487743109)) (node (lf 1351104630041640972) (lf 837769592691966006) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 8559964867118130970636) (lf 5436465223) (lf 5436465223)) (lf 7584211025)) (node (node (lf 14161207443) (lf 1026938371845161046) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112869908) (lf 1117009263874179144) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9003002017000365523092) (lf 936830091722735636) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 925793)) (node (node (lf 1286173) (lf 112156629106712) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1117019159478976608) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 7305793443383040573466) (lf 7181475939) (lf 7181475939)) (lf 3162411))) (node (node (node (lf 2483134469) (lf 3359079) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 9150566939844758159404) (lf 15503646887) (lf 15503646887)) (node (lf 58829979623499) (lf 7453277314084833198088) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835916005) (lf 7453367412465659838520) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 385035) (lf 1026919680415924276) (lf 385035) (lf 385035)) (node (lf 8707709976289488437388) (lf 963870382258569270) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 6494019602851450667020) (lf 14966972615) (lf 14966972615)) (lf 2023635)) (node (node (lf 99516339626117) (lf 125353386180708) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307581975) (lf 1053968763756265544) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 7305649325995941199894) (lf 122609976631447) (lf 122609976631447)) (lf 3211529)) (node (node (lf 1302559) (lf 125351842578456) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 1103496270263746616) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339076) (lf 6789194542823244169252) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3522869))) (node (node (node (lf 73735) (lf 3359091) (lf 73735) (lf 73735)) (node (lf 12416491657) (lf 837768494254080052) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 8560172030501967134728) (lf 1679437) (lf 1679437)) (node (lf 131407411962027) (lf 1044942872669356094) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695903) (lf 102263641669690) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 981886979388538938) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 936825693676224524) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7986667575)) (node (node (lf 84022336846697872777953286) (lf 85769423388696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405154423445291032) (lf 981901273442500692) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1558295504352788506) (lf 8560117995003019984918) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326223)) (node (node (lf 1335331) (lf 8486322014807327686684) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 7453115184498247565320) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 7231952430489609371686) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 10773348927598900822020) (lf 1026906484464451612) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217785703672605851654) (lf 7231799291609604079624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 792726997066711082) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 352267) (lf 9060614155) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 981883682330198068) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724033677) (lf 7674512144379207122956) (lf 114912724033677) (lf 114912724033677)) (lf 13503521126143666798638)) (node (node (lf 1204243) (lf 1026932874555457612) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 981896874993221704) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 7674593213570546450452) (lf 1744981) (lf 1744981)) (lf 1941725)) (node (node (lf 85232590957989897410068490) (lf 100063074762776) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103366643761306) (lf 119854284406874) (lf 103366643761306) (lf 103366643761306)) (node (lf 122610245099727) (lf 6789140494130157486106) (lf 122610245099727) (lf 122610245099727)) (lf 3375389))) (node (node (node (lf 1335435) (lf 3277151) (lf 1335435) (lf 1335435)) (node (lf 56628540137507) (lf 1026915279751938092) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453641) (lf 7305658325498614562824) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498697) (lf 8560118009296671146032) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293049477) (lf 837764098019508268) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 100062001168438) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 6789095450437302304780) (lf 6375989323) (lf 6375989323)) (lf 62129454063665)) (node (node (lf 1220629) (lf 1117010364392734806) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 1026940568519524424) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248672326) (lf 7453376399873705295892) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3219847)) (node (node (lf 1279038238836817932) (lf 1026937269984591896) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1432179320012783646) (lf 1035953266137808996) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15772459235) (lf 8560226083593100328986) (lf 15772459235) (lf 15772459235)) (lf 3457325))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 94565516967980) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385788735498) (lf 7231952413996934955016) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080093924) (lf 8191246182614638837816) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187979) (lf 1116991672695062580) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 1026920777310273590) (lf 4228259887) (lf 4228259887)) (node (lf 44535523156041) (lf 7305676342096147333132) (lf 44535523156041) (lf 44535523156041)) (lf 1728691)) (node (node (lf 810733704834072708) (lf 126452897808486) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 1117021358502264904) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711868629) (lf 7305658333195195957270) (lf 16711868629) (lf 16711868629)) (lf 3326217)) (node (node (lf 4228112407) (lf 1117021358502264856) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1103509465611436106) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132963) (lf 8560118002699601379364) (lf 130307766132963) (lf 130307766132963)) (lf 3359035))) (node (node (node (lf 1122439) (lf 3506547) (lf 1122439) (lf 1122439)) (node (lf 15637881009) (lf 981883680853655604) (lf 15637881009) (lf 15637881009)) (node (lf 44535388872717) (lf 7674755336560062316552) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458690218) (lf 7674737355146901635140) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1140957193) (lf 112159246352456) (lf 1140957193) (lf 1140957193)) (node (lf 1369155862660497452) (lf 1053944574500208698) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 114912791199888) (lf 8560226075896518934540) (lf 114912791199888) (lf 114912791199888)) (lf 16712130743)) (node (node (lf 118209782145171) (lf 918828887084204056) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 1035944469373648980) (lf 12416639157) (lf 12416639157)) (node (lf 999920078253867210) (lf 999881586957074454) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293461)) (node (node (lf 3422904355) (lf 837755300114546716) (lf 3422904355) (lf 3422904355)) (node (lf 125907840311491) (lf 5682263782215928414216) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 8191183122324250886182) (lf 61029942616103) (lf 61029942616103)) (lf 3293511)))) (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 810742497369554988) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486173379) (lf 7305604282303086018568) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941351) (lf 8781442906086034505770) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1400971) (lf 9060286488) (lf 1400971) (lf 1400971)) (node (lf 8633913990596238000266) (lf 1053941275965521972) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132676) (lf 6051207673089068548108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 131407411994831)) (node (node (lf 3422740499) (lf 116557293027412) (lf 3422740499) (lf 3422740499)) (node (lf 12282388643) (lf 1053954470104891464) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 6789194534027151147028) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16577847519)) (node (node (lf 120407060603027) (lf 112155286896664) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107381) (lf 1053962167089184858) (lf 12685107381) (lf 12685107381)) (node (lf 14967070879) (lf 7674593216869081333786) (lf 14967070879) (lf 14967070879)) (lf 3227941))) (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (node (lf 10847144912192639614982) (lf 9150503889449974857772) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 8781397851398063046664) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 7674737344151785357360) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 6346382602072256233604) (lf 94567329038380) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 918834385984782390) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 6272631652368769122316) (lf 7449862223) (lf 7449862223)) (lf 811091)) (node (node (lf 46732801155093) (lf 125353386082400) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 125351037239368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134471) (lf 8560226080294565445652) (lf 14430134471) (lf 14430134471)) (lf 3285391)) (node (node (lf 14832345243) (lf 117655261069336) (lf 14832345243) (lf 14832345243)) (node (lf 1548465) (lf 1117021358502314090) (lf 1548465) (lf 1548465)) (node (lf 15504007363) (lf 6494019616045590200356) (lf 15504007363) (lf 15504007363)) (lf 3244337))) (node (node (node (lf 13221568645) (lf 3457387) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 1035922479812231212) (lf 11879637129) (lf 11879637129)) (node (lf 120410416439491) (lf 8560117987306438590472) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545429098538) (lf 8560199078488010473528) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695889) (lf 100060390408203) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 1116992771199860790) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 8781415867995595816972) (lf 53331750395977) (lf 53331750395977)) (lf 2007253)) (node (node (lf 7822230220957683957892) (lf 128652189499498) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 981896876469731404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16644751572) (lf 6789167513528898502678) (lf 16644751572) (lf 16644751572)) (lf 3260685)) (node (node (lf 1302679) (lf 7822194192156302082076) (lf 1302679) (lf 1302679)) (node (lf 8338874188302428700867) (lf 6051162634893771505672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909316706469) (lf 8560181053094384680996) (lf 125909316706469) (lf 125909316706469)) (lf 3244351))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 1044936280432230564) (lf 1116991671688036404) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1495239061920055308) (lf 8781695088973470040072) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906726117) (lf 8560226106682844512324) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957257) (lf 119855827861576) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 9150503897146556252218) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 8559964871516177481748) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 963870386419851398) (lf 1035922479140667416) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1515701) (lf 1026937270790029396) (lf 1515701) (lf 1515701)) (node (lf 14832853205) (lf 7674728322658879438870) (lf 14832853205) (lf 14832853205)) (lf 3277079)) (node (node (lf 15235063971) (lf 1026906483658915868) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 6493920521460625080328) (lf 125907840311429) (lf 125907840311429)) (node (lf 65427854647335) (lf 936839987327385638) (lf 65427854647335) (lf 65427854647335)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 819749697698054188) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177349128326) (lf 6789140484234552836104) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 909820588183765034) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 80999653353768227677749252) (lf 9060483096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1035926877858742324) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 7231799293808627335180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040911023)) (node (node (lf 12013707411) (lf 116557293158484) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 116554675683400) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832804037) (lf 828743699457835028) (lf 14832804037) (lf 14832804037)) (lf 1949918)) (node (node (lf 8043492070650799079562) (lf 128649974579224) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548461) (lf 1053967664244621408) (lf 1548461) (lf 1548461)) (node (lf 6510338129) (lf 7674674281662374150170) (lf 6510338129) (lf 6510338129)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (node (lf 12282290339) (lf 963864885774172204) (lf 12282290339) (lf 12282290339)) (node (lf 12101532530700077006856) (lf 8781415865796572561416) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13282196226605860044900) (lf 891813885987242040) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7527046286980775231620) (lf 918833289358835764) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488486564) (lf 954863183003811894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730831) (lf 6272640659568023879692) (lf 16040730831) (lf 16040730831)) (lf 2007267)) (node (node (lf 83418980840614172431630340) (lf 9060614240) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 136347495694408) (lf 34638441930791) (lf 34638441930791)) (node (lf 16577650887) (lf 8191048005539336503318) (lf 16577650887) (lf 16577650887)) (lf 3416479)) (node (node (lf 14832345237) (lf 126450683084824) (lf 14832345237) (lf 14832345237)) (node (lf 4765294659) (lf 1103509461450686476) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 7453250307880231714852) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 15637733513) (lf 8486322028001467220020) (lf 15637733513) (lf 15637733513)) (node (lf 8634004080183119200394) (lf 1044909887320473608) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407546245323) (lf 8560289150480558047288) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1302663) (lf 1026920779659116598) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 9150639002936354357302) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 7231952416195958210572) (lf 53331750363153) (lf 53331750363153)) (lf 8121147479)) (node (node (lf 30238650343447) (lf 774704900767711256) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 9150639015030982262860) (lf 31339772813337) (lf 31339772813337)) (node (lf 52232909840411) (lf 7674638250666331865110) (lf 52232909840411) (lf 52232909840411)) (lf 3211535)) (node (node (lf 14966579351) (lf 8412526031313100505116) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 6789032397843495747592) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497435301) (lf 7453250308979743342630) (lf 130307497435301) (lf 130307497435301)) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1044936280432214152) (lf 954862083492184116) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912724082829) (lf 6124985642184786214924) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 8191264204709729747014) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 126452897726536) (lf 11879456909) (lf 11879456909)) (node (lf 1450129) (lf 963872582355566650) (lf 1450129) (lf 1450129)) (node (lf 14698586323) (lf 7674539170375017906196) (lf 14698586323) (lf 14698586323)) (lf 8121147497)) (node (node (lf 31337759301641) (lf 918833285130780696) (lf 31337759301641) (lf 31337759301641)) (node (lf 1531963) (lf 981902374027870294) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 8191246163922941165590) (lf 14832803997) (lf 14832803997)) (lf 3424537)) (node (node (lf 12013887651) (lf 954848890426392604) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878448541828) (lf 7305577260705321746440) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777123) (lf 7674728331454972461094) (lf 131407277777123) (lf 131407277777123)) (lf 3342667))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 1026906483659112476) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 6493929528659879837704) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777063) (lf 7674755353052736733222) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1138699) (lf 9060286475) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 963869283820683316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 7231790286609372577804) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856897071) (lf 8560226109981379395658) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1450129) (lf 963882479503720524) (lf 1450129) (lf 1450129)) (node (lf 3959873587) (lf 1035930176393625658) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 7674584206371291693076) (lf 14430134419) (lf 14430134419)) (lf 1121531563521933496)) (node (node (lf 50031738724379) (lf 100060390408216) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 1117010363386036310) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690001951) (lf 8560226081394077073430) (lf 53332690001951) (lf 53332690001951)) (lf 3277083))) (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 954857684640268332) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 8560027915313891016712) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 8560199070791429079082) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787525) (lf 136348502523928) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292645) (lf 837769593765707830) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 6051225687487578062860) (lf 6376005711) (lf 6376005711)) (lf 7584210993)) (node (node (lf 12013756563) (lf 1035945571099918422) (lf 12013756563) (lf 12013756563)) (node (lf 11363446580124630417428) (lf 117654187327560) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1761367) (lf 7305793440084505690132) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 15944730714125) (lf 1026932871938015256) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148527) (lf 128650377511008) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181492323) (lf 8560172040397571784730) (lf 7181492323) (lf 7181492323)) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3408231) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 1026915279752134700) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 7674638242969750470664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257893) (lf 7674728341350577111096) (lf 15638257893) (lf 15638257893))) (node (node (lf 385055) (lf 1035926879402246196) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 963870383332311094) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 6789167508031340363788) (lf 16040714439) (lf 16040714439)) (lf 2023603)) (node (node (lf 117108525670533) (lf 125353654616164) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 126451354222664) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 7674584207470803320854) (lf 122609976533143) (lf 122609976533143)) (lf 3227913)) (node (node (lf 2080595991) (lf 1117018059967332376) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1103490773510832196) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339044) (lf 792723698531827748) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178809))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (node (lf 15637880997) (lf 9150422829054728552500) (lf 15637880997) (lf 15637880997)) (node (lf 44535388921925) (lf 7674737322161552801800) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411765419) (lf 936857579513495614) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695919) (lf 102263910301754) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 102261024423994) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 7674728317161321299980) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2040055)) (node (node (lf 84023517438318590189256710) (lf 1116978477548142616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405189058262908980) (lf 981901274516242516) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 122610245066955) (lf 882787994900611094) (lf 122610245066955) (lf 122610245066955)) (lf 3195157)) (node (node (lf 2617548835) (lf 819740901605031964) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 7674476113383164837896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 7305739406784581795878) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211591)))) (node (node (node (node (lf 286731) (lf 3375445) (lf 286731) (lf 286731)) (node (lf 12148056227) (lf 1116978477548830748) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768226848774) (lf 7305586267904576503816) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 7305703380186586021930) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 614411) (lf 136348502523915) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 9150566944242804670516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 8191020978444014092300) (lf 130306155323533) (lf 130306155323533)) (lf 13503521126143398363182)) (node (node (lf 1543675923) (lf 112157702848519) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 112156629106760) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 6494019607249497178132) (lf 46734814781461) (lf 46734814781461)) (lf 1941693)) (node (node (lf 102815008792731) (lf 1116992771199516696) (lf 102815008792731) (lf 102815008792731)) (node (lf 846779546229620890) (lf 1117012562409160794) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070935) (lf 7674584209669826576410) (lf 14967070935) (lf 14967070935)) (lf 3440925))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 94565516771372) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 7453232278088559411208) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642343) (lf 891809487940730928) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112710479093893) (lf 94567060275244) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125925) (lf 1026920777310076982) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 7453178237092054122508) (lf 7449731147) (lf 7449731147)) (lf 974947)) (node (node (lf 29139004465171) (lf 119856096346202) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447573) (lf 1035947767908483144) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672278) (lf 7674737328758622568468) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227907)) (node (node (lf 156132597465100) (lf 116555749425176) (lf 156132597465100) (lf 156132597465100)) (node (lf 1432179319744348190) (lf 9150621013826612281444) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15369789635) (lf 6272640672762163413028) (lf 15369789635) (lf 15369789635)) (lf 3522861))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 1116987273641721900) (lf 11208532105) (lf 11208532105)) (node (lf 113813212455107) (lf 7305739390291907379208) (lf 113813212455107) (lf 113813212455107)) (node (lf 1925227) (lf 8560181064089500958776) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 1116991671687872523) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 1035927976699232310) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412361) (lf 7453250294686092181516) (lf 53331750412361) (lf 53331750412361)) (lf 1108019663920054450)) (node (node (lf 954848892909928580) (lf 126451354222603) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 828762948696850582) (lf 136347495825480) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16644751572) (lf 7674593214670058078230) (lf 16644751572) (lf 16644751572)) (lf 3178765)) (node (node (lf 6375596055) (lf 136347495825432) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 1103509466014089296) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425541) (lf 891802890870964260) (lf 128108474425541) (lf 128108474425541)) (lf 3440955))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 15637815433) (lf 98962489540660) (lf 15637815433) (lf 15637815433)) (node (lf 1495239061920104516) (lf 8560199052099731406856) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071986469458493610) (lf 8560181070686570725444) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288473613) (lf 116557292929096) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 102262098165818) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027440272) (lf 6124994653782087483412) (lf 14027440272) (lf 14027440272)) (lf 2023655)) (node (node (lf 819742003734659206) (lf 954857684640038936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1515703) (lf 1053958868151566420) (lf 1515703) (lf 1515703)) (node (lf 999920078253867162) (lf 1044917583901868054) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162391)) (node (node (lf 11208532131) (lf 918820090991411228) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 6051198663690790535176) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 8560118003799113007142) (lf 57731273252903) (lf 57731273252903)) (lf 3342663)))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 810742498443296812) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 7674539163777948139528) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 7674674290458467172394) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1663115) (lf 112159246352408) (lf 1663115) (lf 1663115)) (node (lf 8633913991695749628042) (lf 98963563479092) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8117504253868195217548) (lf 6272568601973985820684) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040943823)) (node (node (lf 5570224147) (lf 116557561462868) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 112157702848584) (lf 12282388627) (lf 12282388627)) (node (lf 186922681532436) (lf 7305703368091958116372) (lf 186922681532436) (lf 186922681532436)) (lf 16510730462)) (node (node (lf 120409073885339) (lf 119852807815192) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 9150639022727563657306) (lf 12685107373) (lf 12685107373)) (node (lf 14967038159) (lf 8191102050933888303130) (lf 14967038159) (lf 14967038159)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 954857685445673004) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874249) (lf 6494019600652427411464) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 8560181059691454447664) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7526974222789667537028) (lf 1116987274648551468) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 8412634131997808754742) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 6789140486433576091660) (lf 14027448523) (lf 14027448523)) (lf 811059)) (node (node (lf 46732801187861) (lf 126452897726560) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 126450683084872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134423) (lf 6272586621870053474326) (lf 14430134423) (lf 14430134423)) (lf 3293443)) (node (node (lf 86322065875085) (lf 119853210615832) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515697) (lf 1103464381204840456) (lf 1515697) (lf 1515697)) (node (lf 15504007331) (lf 6789167521225479897124) (lf 15504007331) (lf 15504007331)) (lf 3260721))) (node (node (node (lf 10000375941) (lf 3506539) (lf 10000375941) (lf 10000375941)) (node (lf 15637815463) (lf 1116987273641852972) (lf 15637815463) (lf 15637815463)) (node (lf 129207314800843) (lf 882780298319216648) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545428901930) (lf 8191291218610912624696) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302667) (lf 954863185621057590) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 1026920778115612726) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 6789194529629104635916) (lf 62127843418185) (lf 62127843418185)) (lf 2007221)) (node (node (lf 954862087519248516) (lf 1117021359777448042) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1107986675685179542) (lf 1026932871938179148) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 2031830) (lf 7305676347593705472022) (lf 2031830) (lf 2031830)) (lf 3293453)) (node (node (lf 1826975) (lf 774704904257503260) (lf 1826975) (lf 1826975)) (node (lf 1613893) (lf 6124949611188743929864) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 8560226089090658467876) (lf 130307766132933) (lf 130307766132933)) (lf 3277119))) (node (node (node (lf 40133852209157) (lf 3473785) (lf 40133852209157) (lf 40133852209157)) (node (lf 1044931881714614408) (lf 918833286473154612) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724082885) (lf 5534689831825006821388) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 8560289157077627813956) (lf 15906726093) (lf 15906726093))) (node (node (lf 5436219409) (lf 9060483144) (lf 5436219409) (lf 5436219409)) (node (lf 1450159) (lf 954865382027067450) (lf 1450159) (lf 1450159)) (node (lf 6107603027) (lf 8781325800401094754324) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 7896026205551422750854) (lf 94565516541976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622837) (lf 1053958868554301524) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 8560172038198548529174) (lf 14832853197) (lf 14832853197)) (lf 3293463)) (node (node (lf 11476983971) (lf 85769423749148) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 6789068426640514777096) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798918) (lf 999890383050096678) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 9150404810258172526636) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575395639430) (lf 7231862342004387381256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8781695141208057757862) (lf 7674728333653995716650) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000833945388945089052676) (lf 125353654517784) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 1053941276368257076) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 7305586270103599759372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1076488969238724782)) (node (node (lf 14161191059) (lf 116557561593940) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 1026937269984591944) (lf 1482805) (lf 1482805)) (node (lf 14832803989) (lf 7305739396888977145876) (lf 14832803989) (lf 14832803989)) (lf 16510730462)) (node (node (lf 8043618172539944263818) (lf 7516782616) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548445) (lf 125351842578528) (lf 1548445) (lf 1548445)) (node (lf 193520556818512) (lf 8191183115727181119514) (lf 193520556818512) (lf 193520556818512)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 9150548925446248644652) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 6789194527430081380360) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 999900278654746680) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 253969) (lf 963869285632622644) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 8486457137089800208438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 6789149493632830849036) (lf 13893198023) (lf 13893198023)) (lf 2007251)) (node (node (lf 99516339626131) (lf 9329049696) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638441930775) (lf 1035953265466703944) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430036119) (lf 6272631657866327261206) (lf 14430036119) (lf 14430036119)) (lf 3514795)) (node (node (lf 12684861581) (lf 128649974775832) (lf 12684861581) (lf 12684861581)) (node (lf 5033730115) (lf 1103489670777962516) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 7674611236765148987428) (lf 1876069) (lf 1876069)) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 819754095744565300) (lf 12416589989) (lf 12416589989)) (node (lf 8634058124478226456714) (lf 7305793433487435923464) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407546245291) (lf 8781695115361749106744) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1433735) (lf 1035927978913873974) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 1116992771199991862) (lf 11879702695) (lf 11879702695)) (node (lf 62127843385361) (lf 7453313345080875483148) (lf 62127843385361) (lf 62127843385361)) (lf 8121147447)) (node (node (lf 47830836387863) (lf 85766739034136) (lf 47830836387863) (lf 47830836387863)) (node (lf 66524279136309) (lf 1117004865827897420) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224275530) (lf 7305739397988488773654) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244303)) (node (node (lf 1302685) (lf 810733702350274588) (lf 1302685) (lf 1302685)) (node (lf 55531042054213) (lf 630578718783406088) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 6789194543922755797030) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195205))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 8412670159695316156468) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 6272559594774731063308) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906480301) (lf 8191291226307494019142) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 128651921014856) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 1026922976333529146) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 6272631656766815633428) (lf 14295916739) (lf 14295916739)) (lf 1693419988264484920)) (node (node (lf 31337759285257) (lf 98962489376792) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576115739) (lf 1053959967663194198) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832738461) (lf 8560181045397803286550) (lf 14832738461) (lf 14832738461)) (lf 3522841)) (node (node (lf 15235113123) (lf 9150539909450900865052) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276495052932) (lf 7674512142180183867400) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608643271) (lf 8560172046994641551398) (lf 128108608643271) (lf 128108608643271)) (lf 3375437))))))
set_option maxRecDepth 524288 in
private def p31153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e963d2828690ff21fc1d8442380e6108a7ecc10909dd1ece3d982ea9f03042427647d9905e1f6278dc2d700d23c6a3d0cf810f413cae1a08f2a9e3707241c08f1b0f3b0ec43ce886f0fa93f5e362871a8ffb1f6c3fe478190f61e0239bc0190e6e1e827eac09303b63f3a190c10f06413f4e0ea80e89ed73dac1444e9b812a3a6a3b0c0551d4908ce034823281971d840654fd1821612e40744fcf82163f3625d80e88e5f006439787529f973cd40504fc985ee03a23b5c85d0ed53f1e0328f169f8b10b47e1c6a909c93eb60398fac9f8302347b04fbf8fca1d0a7dec065011e1ce47d04fbb88ca13b2423c5f710ce211a2cec59d09cd1d7606587f70eb93e561e08f949e733ce40654fb985a23c6a7dbc7e70fef21f43fb4fb5812a0b74074445f812e117a7d6c53f02e11d6e03280cb0eb621ec3a1807f000a3c7279dc10703c51fa60658f3b02cd1d7e065875b0ebe21ec43787430fd23eb42054463812e118a7d9c07105be03a27d8c43309c53ea60e4808b1f513ebe0328fad800e01fa7d5c3451e553ea608983451ec13e9e01d80a09f4b03cc2558f909f43128c03283c11f413e8e0328fa1885a10323a3c74710de3e7e3da82f29f3b20142724f9b81ca034427747658eca032a397c86f0e5d3e66065875b10f61d0c03f4f978a4215627cac65108993e4e7b188089f2310bc398c0650e613e3e14d82ea9f0f1d6c0654f1d9e3a08ca43fcf870195219e43f88670d753e2e0328f8a9f1b3d8c3da408380ca020a7c5c03f00f53e260328041086a01f2795c0651e8e20bc3d08231002600147954f4780ca1d2c3bb8f469e733ce411b4f878ec21f5e42e87d69f0b3cf43c2472d8032032c396872a8f5720bc3d54f8380de077429d81708fc321bc3f047ef8fb61fba7c0c82f0f113dfe7868f6e9e6b3cd40654f7d8eba032a39ac38101961cd40c44f7b80ca03b404e807d1ef33d8c3a9428587020a127bbc4f90b0a15827bac08d05093dce40687db0eb13d5604880fd05663d5239bc82f0e6d1d8e3b180ca902321fc4084edd86060c923d2c7a51dba0baa7b8c24b06a13dbe18183229e2b03ec78a47678ece21f43a24f6d897a03a23ccc0f90f313dae065872d0f4d3da643d87a49ecf07ac2f982389ecb21bc3ce4f6390de1d1a7acc0691eb13d8603380cb1e7605aa7afc7b105e51f3644087cc9ebb1e9c7a182ee9eb7014475b4f59807a01ea3a8c87d0ea13d5e2e38f238d763c8c41c4f5580b202d27a9c87d0f4d3ce679c879c9e9701a47a54f358eb621ec3a747998122013c05a473b809e01440e147398fde032c39d87648e531e643d087290e721d0c3f68f349ea31d7c065473181961d6c3af87290e621d0c3f48f359e6a01fa7a7c86f0fd13d363d0882f0fd93d2e0f582329e930f0429584108ee7019c079817d01961d6c3af87290e621d0c3b98f4780f6000c0b242f185e2032a7a2c09d05d61d447a1c87d0f653d0604b8f3f896e03a279bcf3701953cf643787729e771dcc79cc86f0ebd3cde3b08ecd02c90bc63b182f10f731ce43dc4f35800e103278ac09103723c52190c067064205ec1b281650f8f1f1c3b7c87b0edd3c5e03d80cb1e2e1d0a3c3c85d0f0d3c9e79387989e67071c0b24f3190f61e623c1c87d0f051f9643d87e49e5f032c39ac7830e5b21f43ae400b83161e0c3c3872d0e6a1d743fd80cb0016111a790c0cb1e421d8a0cfc093033d3cb608c816e8eeb1dd442e879e9e57059403d8f298ede3c9e43d87429e4b21f43b34f2391022192761c0971d853c861188f1f8e721e8278ec7a101961ce43b14f1b83d608c278cc2eb01961ec478bc87b0eb53c5602b80b49e27088476f41a38126068a788c1f903f61b3a787c18703513c3643987bd90fe1ef2785c453093514b637084090a5921a60fa80369067204443f8832904b13dc289482390d21aea40ec78f102721d4409473d8dce1c62297c561104a1cf440e852e8e831d04411855e9e1322044114f078ac23c1635d882710ea21a2781c80f1037220440d4f0187160e3418c82908e7f0c943e1873f102e144a77fc3251dfb1e3c3dfc8750f7d3bee27c85609df300c401985bc9def07fc17282909deb1b940b0852e9de70e7c3894ef185c60a42777c57b0cf60fc424a44f18cee15dc229849489d313a406a84f09ddb13d42884eeb803e00cc1fd4ee983e607c41c74ee78a8e150c0954ee58e220ee2771c32d023a0532757c3cb1d5d3b8604b84bf0796118a76fc6d706ea0e6c1994edd90f61ec276dc397071d3b6626281dd0a8e166a76bc7b10fa721ec3e94ed5873a1c4a769c0d501ca078a768c073083a1bd420d4ecf8fd63b3642e87749d9710742ffc5ff0c121b3a764c395061a0cca763c0db01c200da0fac1f303ea1b3a762c073097e106a761c4c108c53b0638285589d7f12ec75ec1d70b353aee3788b829d7304040ea81e29d6f040475ac06d01093ace08c814e9d6312ec2774eaf812e12fc22d4ead83ae078a751c097078a3a8a755c4b91d5301cc1e1841c9d4f12e42774ea580da04140424ea388ee12dc22d4ea18972106a10bc227042e00da74fc57f074a1c4a74ec57f0e253a6e17282929d3307dc1474657888a195a41dc87f10753a5e30b8e909d2b04a40ce4e9389fe140401b4e9183ee0b8c1244e8f89aa3a2a746c4d709b62d6a745c4090871) (ReplayFast.packedGroup 6 0x1c1a860c4f70ac942fe03487ed1e9e3c7c7a8800f046542f604784af106d42ee04880fb01d142e63878711092942de2bb8570a16b0f0c20d50b380b602da858c7510fcd42be07a80ed01e6336a856c3c1085e42ae20690a99f7e01fa7e6c1d702123f32767c0670a5621ac767816aa14f1dbc3a750a5808203cc21a807ea14716cc33550a1808210a42068fbf00f9427e02780b6a13b04847ef458d8b1a426e281856ca1330764090819a8ad315a474a50978b3642563788718a1270cfc0b25091839a0d140b2508f8236074c0d8819a9fdb03c4023846d01413f9e33a8fe69ebb0a6c0f48f5c9e43022c03482d703923c82742c5bb1fd939f673e84a7096239ea73ece85094a39f2309c60d0c261b3a846c5e90841422e2be8712879b0f3c1e686cea11302341698f6b0eca005c843c7ef08151cd604682d30e6942161d183329ed7023416983811ed5420e7938232a1031234274507f9f960fea1dac3b50e2541f625c841ca0f70144752507983ce3e2c83bcf27046141d6263841ca0e70c2c1995071898a108a837c02b02dd41b6392895aa0d70f0c29f8ea0a0d300ec219846d00fa419e7bc809ea0cb07740b750638cee19c2830c6970e2d417e2d685dea0bb007475a4fd380de3f4a82dc2f90f314166076803b00f5415e16a8f50a0ab0e040e481888207040c75a5053829e055c08e8332a0a316cc338504f877a102a826c52702e1412e17c8f14a09314fc0b880330835411e00f8eb4a08b0cec11b5043878614e4820c4c50835403e8078fb8a07f1f2c3cf503d88da027a00cc1671d9a006281dc4b909d540e607d84eea06f10dc35687478e8e01fa81ac3c307f540ce01a83fca0631b44389502f8a5605aa7cec8371f3940b60188228a05720bc34650298a7605d2813c76b003140961e184229fe303cc164808d1fe1408e1be8188a04315ec389501f83ea08a280ecf6300fd406e2638ea8a033176c13d50178e661eea80ac6a905e5404e1de840ca0231bc438b500f8f3e1f2c1b242bf898e03a215dc2bf0e1e0aea7aec2c91eba0a1a3d2c08d0f490ade02c80fb056e06fc05a500d8bb60ffa410c8210d75402e7b1807aa013176c803c3c307fd40163a590038f720baa800c67905813fee046829b1ff53ffe08481e29e533ca403d4ffd81de0a740468ffb83d21e927e8cfc50e253f2e1e483c70d9d3f1602c82b9092602e27dec07b1e523cca7d8c4930e253d1616580ef008a0a847a24fa980a63ad27d3c6f906a13e9629f841a86af3d94118434f869e1b1c1ab4fa3846e3d342064f958fae0eba005c08f00151e9616487a49e8b02247a24f8781123f2a78ec0691e393ce60348f389d9701cc7654f7b80a23ad27b3c0f71f893d260478fa4910312ac7de472980d61ca2142c08d050921f607a8fb090f70b341794875811e3e522c5c4b50b1521be16b8fa890db01ac7b3486b895a3d22431c0891ef521860398fd090bf12947d1485d81123e9a03fc06500fd01ee032807a81030194040407d80ca01f20c4c08b031108c603482308143022405040a38112028a143c08d050d062e045818a831b022c0c6440d80d6103204ec089013911260478448881701ac205441180d61042207c06b081d08d60348234847301a411c423780d208da0b5c06702d5059e033816682d3019c0b4416580ce0592223c08f088d112e047844a813f022404f485989b211ba144c08d05111136047844c904721d4411484990ea212240fc875103d1df643a877c907b21d441e47c990de1f223cac86f0f291da64378768906f21ec7c3472790f61c9a3fac87b10b11f7643d87f48f8b1f743e247af8fba1eba3bfc7dd0efd20ae41b882a904320dc4104817906e205a401c83710051fce41b87f28f2320dc3c8485590c62152425c8631095200643188008fe3218c3f8483f90c620fa399c8810e6521464408850908b220442247db8fb62182427c7db109d20c63ed8830901b1f6c40647e38fb61f8a417c82f10bd2136417884c8f2f20bc3cb482d90ba20b23e5c85d0f951cae43e872a8fbf21f43ef479390fa1e4a35dc86d0d75219643586ba8e67219435d40198e660062395c72b00311c9e39380189ff30e040e482d307513ee60348fb89e67044c0338f329def025477b4ef1812a3bc2771c05d1dc53a860398ea09fef04147534ff582123ac222dc09708b502f604880bc8173024405c45e18da6178219bc6d7066d3a5e0388e9688bb025c22e4461812e1182124c07104910a5e04a8296851f02541474291812a0a42149c09505253a6604a8e98852b025414a441d80e610720b7c06f02dd05d6037817482ef01bc0bb40b7812202da05ac091016902ee04880ba82e701bc0b9417180de05c22efc6d30bbd179e36985e68bc71b4c2f145e58da61792292c6d50a490cd636b833486731b5c19c43338dae0cca383c6d10e0d3a560498e94833b024c0ce419b8126066a0d0c0930341107e039841e884301cc210441b80e6106a764c6d71d913b161e58ec49fe7015475b4e9180e23a427f8c29d0f493fbe0ea8f2d80de3cb27f6c5b9006d3fae33b87128f5b218c3d64fe983920eb27acc0f31eb13f9e2d686709fcb1c4c33d837504513f8e0d281e29fc319ec3894fdf80de07540b74f43874219fc15e47a79e861e9a7eec0531d6d3f6e33f8494810b013c03680f90109)) (q (ReplayFast.packedGroup 6 0x366e37787169b3313ec6cbc6f90d9d0c9e1ef8517102a206441f87c50b921adc1934d9187be1cfe2d285c48d671ac4359873e9b1b1bcc38d4d8b8a0615b487c854a9b13114c24e4d6d8c5a168c2e28d3d88de34de401884088031694200865299b30c440a1833699ab1a142d3865299a7016c05e4ccd812e02548284cc1985237942148de6925f376c6f486511be1248e2d285c7123f43cc42149178122025417c890984320aea471d08300fd22fe70d8ce3053a38b22e6c5cd11ce1c94474489b8b661a4c33945cda2a61734836483387360cca2e6c8e3010e41bc06d80cd012200bc00e8ccd0b9a24ac6c4889b117e456465c84eb07f620cc48b88f9125e242427b83db0a2233044078f090abe11a46678dfd0682391a419c08720de238c66685cd1256362444d8725123e021c45f906f11c633342e6892b1b12226c65c91590e4a240c3928931122213dc26a83db0a2220cc2cf48bf8b9a248a44dc39f01b6035c0488095012638742be854d0386166c0a48cd3113622fc1ae8e1907023352660cc9d19ba0d04660492b8dce457a491c9230e4a24aa667cccf1946119c64e4ccf88d211ac6ba45cd9b120e7c293808701b6035c373870719b2166c38b85cd0cb7149c2a845cd8da2025c048802b005a024c2be81c30e26333c28d85210292125c18e86cf0cb617343404cb98afe32e266cce1d0aa1333606c802d04923334374870699ab38fc6b683411bed334e6cf8d3d0682365a667c0db019a13ba666c0d9005a19241244cb981b6033404b8091005e007465c8cc981b6033404b80910cf6454265cc4ef07fe125a471c8db0e4a238a656ccad053e3632464c6bb1163205c288408786f641b40438cb9119222c24a3c6830e31232617c839d06b6024404a82c1057619e433e82030e42251c4aa85a506ea23247b787c1107e171c31c8902998b171c65ec83f0f8132e61bd8caba29641b249dc30102620c921d3c3010649021e1bd906d22960dec836906f0122025404983751b120edc655914d1a6e0dd41db8cab01b2025c0488087012a00b449d8cb9074e33141508c97068a32f2662cd53068a37621d3c25b049209641d34cb98122025470682a119910e9e2f481c9074e33646678c97198a334c5ec80671e9203cc666861719aa1a8c65c4cd98bd20a840228d53186e384c708806701da42b470786171c2a42f465c87430c7601fa65cc4af0d1e32d6417876292770dd41db8cab01b2025c0488095005a24ec6dc8daf1a7e32d46de8db503920e9c12d824904b2019c0778dc10bd230647a48dbb0c2e370c35190bd1ebd24ee3918097012a0a6400e802d04523f9c369824d073e0244015809319723f940e1890902a6387449d4cb98afe15e449d890899570a6404b8091003a0254016828319560e0466c8d91197132ae1418299012e007404a802d1956362c6c8cdc70451362606b80cd03c534de6548d371b32366c1a282a11b2209346c45169840e329a66cc29f053633628aac7bd1edd371e7f3915499570244049829f053632aa65cccb9053a371a6acc5a50b8d24ee04b809511b624bc6ac893a9b5f36e469f83451b5d459e2d282830ca94586222855e9c3b025c049857522c1377678185129ab30a0c2228e1d1ab20d146ee516589ee04d439f51638f8a20626c5c091012a024c6538d89053a362a8b0c4fd0ae141be06b906ea2bf160c38d45fd8bfa1b3a8aec8550fa141b68368942a2b720fc2e250ad895642b28acc0970126455e281858f0ae54556391893a91631c8c45851538e461c8449f50e38dae438a8a8c4ef0935453e01d807d1ef221728a6c72311b5452e39188e6a293016c05c514783fa07fc3675145811a0b243b1514380d2079c3935141895e0f042f98410a27f1174231857721f544f616b81d11ea108260f38208a27703f415480b8a273041c89bc1d701d144d62638420a26707c41474e2f876e38ba898c6390c6a2d1a897c62f0c6618ac5a050d98a064362896c5a50b91242e89688ed07be242a896c3e107b623ea895c46908ce321a894c4c70e2d183608480fb1919103e252842d2152103a1e7c539079e1c5c306841ca24f19447ae5125807611a404f51238aba111a7c2c1791f0944863a7809ca23f185c124511d9f261392805d00b0ea5446e7bc809ca233194434651178cee19b288ac10f022631e23b3c7670275444e09381a28fd3019c3f44f85821e069c0e381891f0a059a888c061006d443e37b86ce81570bec1ce867f01560b027bac2c905d61e9c7ba510d859207a414d8286a21712cc2f5840ca21314e4883c4c5084143e625f90f8856b0ad4882c0fd0171440e0de8712a2030c4c1c450ff8b46171a87ec4f50a253d5e2d18f56a1f7140c2b741578236066a0a8c157003e054287cc3cb083910062e2883d10a50fe61fc8023080143de02d8483078a0fea87ac6c30bc143ce3e28322a1e30c341c750ef902220ec2e286b50a2143b627e8524a1d70fc429250e98df2152a873c6f906a543961cd82210671438e1cd8712a1c30e6c19a50df87e2179286ec5ad0cd5436e2bb84530ad943660cb856ea1af16c401b48078fbe201a86ac1470a49434e2d885af006d434627e856c929f0e5c3894939929e24e2867c22106654336146866c929f1c944a750cb83e20a42864c3750671431e17c83b8a18b169432c50c386f6) (ReplayFast.packedGroup 6 0x247626d815b11f9242e0f3914c92030f0422348cd916e2334103894891ff081c2e548fd8e462562444c06d0112023c4448bdd0906314247dc8830fd123ce4578c4e91df359c46c48ed80e601b4627842b18a92396039806d180210ac5fe48e1802e0014855489580e601bc0368c130856303a1a1c04100fa0f9c3ef874482b70d0c0ad889491a7168c2e248bb89ea14b478190fc915f10b42198e42912b45e444a415ba2fa1c148b5815a910f01bc0368c4d02f63032269c07309a6138621684331a4d134e039806d045f2ff42128bfa82b745f4382834300e601bc0ad822f09a610b421984e102fe05f467885211ae11386039806f1abe390c0bc85211a3d134e117815b0a9a45f438283430da2038406e806f11ee234c47981610c9623ec2698d630b3613f42ba872d073e1c4c270888711da13644804887917601bc46e867f1a86081c45744e18e261cb40a484e08e5b037406781e289c3037c03780290036009c292833506720ff418682190cee2394457829111fe0a0c6aa44d391a623dc07080df01ba033c037817f06ba192445d88fd12021364476857b21c619dc34f88ff0d0a33dc0a481e2845f056c8be870506860374067807300e201bc036822f185a30a4602817b17e214840f18c2b0292109445d835d11a508be0ad854d22fa1c14037806d045e234c4798161128a3022117c15b0a9a45f41a1822f09b624a447081610e0a01bc0368c09067a302a117c07300de01b446c892102c2303c2048649126d056e8be870500de01b4014801b19de192c48583ff02b6236447b8915231624d20adc02900360d0c32583ff0e0a01bc03680630c92247444388d311de23ec47e822f045a240427084d3128a3024626815d02b61cb24a2c06f00da0cf41a08c0a923b136c037806d123a23844a2918b87be31341a08c0c9acf136c470472d87c60f64396490b868645f4677864b0e0a00a400d83ff121623dc39289009a9705740ad872c921701cc21684331c8600a400d890b02fa01cc0378d71085a234c19e8d6699df45f438283430da201c40378029004a006c2a88527231a46448c9817f02fa33bc6a58153029e0fec8c588d6a32701c4014801b121637928c8c0f501ba033c039807100de10cc02091911a92379c0bc84a5077a342420581e303721f9c0d28cbf0ea240f28c8c041086603d4039807100de05f46a6807f094a0ef48c7c7430fca102a8c6c07100da01cc0378025003630b46148c05094a05ec5f88153029e06e40d281bd17ae438c078918b185610941de804708da102c858d0b1013d462e014801b0bae0ffa8c4c80d09c6461e39284e4a30b1bb41b88706a3070ddc8c0c6e70e0d45fe33e8712a2fb1b9c861517b826a145a8bcc89d09b6228a850c3bd2141405e80b8322923f247c87f4f8d9f1a0bba5fcc0250036053c1d1815297e701bc0368beb00e22fc406f80dd004a009c1ce8393073e0a3c0cd8bf917e62fb41a28f1a918f08e43ba816a9153231c46b88a8a2ef19d422e517182fe05e46b04e9d81ba033c6fac39f03c523d6376870691bf237438943438dce0d0c38290c291bb006c013867b0cfe08a246bc3a31d3922862bc871289e3458c76e43438686235c2a686e70e0e0384067807300e201bc32484ef09e222847018d7b06820d3c44944f181c2033c27780dd00e601bc03681e322d645c42788d7b02fa319a278c06f00da13c420488df02c20d7460888c702fe052467948d786861534373870701c2033c039806f00da19242778d611c96314c45081791a421484723842922d623cc0b088d29143228444a840911310d0e373870701c2033c038806f00da00a400d86490c9613bc1ff917522d60d0c47a8c111862318c1a088d311ae0f7c46e48f580e601bc0be8d7b1aea10a4278cdf511a50d0e07080cf09de01cc038806f00da35847258deb18a6391c278842911de23dc46988fd11ea167c37183430be213dc4118834a2eb228c392889ca2e701cc0388e5b8b561882485c64b07fd13c60368c5300e6392c07080df1c8e10a447786490c9623f448585f309e21a7c72d517192521c9449048218dc220842964df580e245c419f83411be945c6038806f1a9e0cf46b5516f81c245b606784eea2d701c4037834ea2b304d487e464183ce1f9c3f687931e3e2134106823506be19028a8c7490fd610b4205800700f945361658f1c9e5705f479547298e5208ca8a5c31322030e5c1c550f383b23eb2841c1e720df0b64119505189c6407680e88089ebf3b1c20e46958d2a16cc30d4e3f890638661e2845a9c2b04440d3818a9c271bcc38c4e1187323a72707c55d031938360e882db076137de0e3811302d5376603381cf0ec5371e2828dc387a61b3a6e0c2d1047136f60e6816a9b730fdc02e85e493f7130c33183d308b924fe32b885790aa20a2415c8510f751ac636d86dd0dbe1b6435886af0e461c844fd8857105624fc49e8ba315a62e046c685830b1e16642cb8719171a1a742b080e9030a07845048187160636d61898a7f87260e2a4fdc93f127a2e8c5698b811b1a163c2cc85970e322e34341869d0d2603a45d386530caa111413f8b59015629341418b0313bb0e4c88045c18f761f1439988790b821bfa4d6c9dd135a258c09a89fa935b04c409b89ac93bb26044ee813314fd36be0378171005603a26cfc3930e25))) (q (q (ReplayFast.packedGroup 6 0x226607080df019e01cc01384ed04ce19fc33b82911b7522364518433045a2262243c8a3086a10cc08a8073231a1c14133826d090d10162ac84050aad121e4518433022a01cc8b78dd31c6a228c219806f022a01cc8b78d7b0082167c2c180e1005203cc16588b70bd208cc3cd8f1f0ea222346ec84ad096a39f4741865d08ba11942438ce9111f0a84050488d911a1c8444748b781c2037c06780730052006c013864d0cf619d433e84ed08ba1a7c14880b91cf63a0c71188b719d1228e08a822d0b3e01cc7218d2722de228a45bc6511fe1228e0398e6d086e39bc38284a701ea155c293807300e237ec0378d7101ba033c0f181b119dd222e43b91a6822b04542168429045a226444590eb22de466c6e8832f23420cc446f489980e63c0a445d16f1a5520d62c488310ef1137e4538721114504562168429045a167c07080cf00de137c08a88990a5620d208ac22d085210b407080cf00de045441ac4ed1ae917c619d8f38822b01e426f85f1106a1c1421684290b3e12c41168071039e14ac445826704da22dc6fe8dd11c66079c08a4835885a08b407080cf00e613b46d244df885a10a411684df01c2033c2768d2a89bf167c2c185f1085a10a4116807300de22dc72387050ab2101628d84de822b0454202914c8be310bc2168429045a038406784ed1ce908b607080cf0052006c5fe822d07f614842f88835085a10bc2758d34906b01b4014801b07f6148428e919511ca2ffc6d98bf30e2517c65fb87050052006c11683fb0a42167c5fe80e1019e01bc2f88835085a13b4679852b125a1c8449448358be2006c014822d00da0fec2908bfd0b3e01bc5f5852b120e0384067806d09da24a426b8bfe8be3006c014822d07f614642cf858300e601bc26fc6f10a9508b62f884df17fa167c037822d0a5645bc679422d89be167c5fe84b117ee01c40378835085e23f4382916f19e634340e7893d191a120c69983c104da34640478115859603cc217806317963d4403b8f4f022a1044009822d1ec124f68b7846522d603b401d80711a1a018c2038d0691fb03840678bbe906b01b48b78bfe89bf2ff45fb806d085a10ac60084df07e23b0226fcbfd085a2fdc215806d180220d4382859f00de2fac29581cf00e22fc425888fd127a137c32685e904ce42fc5f7841103ce004478e48fd97ee2ff4215806d085a300438288fc97fb2fdc2cf807300da45bc5fa8d2f17fa10dc698870519f623f626d88fc99f701cc0368bfd086e34c468b870500de33c40e784a701ea01c4685806319f6468c7a88f651a4619342f482670466079c6824d238bb634140f38231068a348a67dc55b00e601b45fe84371a62345c382806f19e2073c25380f500c633ec3b288310b12149c2ab4d2d83ce08c267dc0cf00e6006c044808f011632246968cfb0366120c05b4d1780e201cc68582cb04da345a8d1c0e100e602240478c891c7e34b25fac52117e9347e40c87c506552fde8b7807300da468c2908bf71a3e10b469051a3a3462fd469051a3a34a01b421691a2a34b01cc8d251a78d621bfa8d2cbf51a3d468e5fa8bf6a343037406781bd03c52f2e07982cb106e1fa43a1800300f52f1e5e58433178d467e0f58f1ca33b081c1958fab997a172a7a5c2d11e9536ce07080cf091613b2661c0f300e601c46d98cc3007e0a84805885c9f0f07347d5432f804a006c19781bb0299101e16581e705423e1c05084070ea63d9411951998d261c628cac02900361b5436983fe8be314842f885211a9543ae012801b0dae1b540a950ab98da11ac5f34d4b8052006c1ff867b07f52fd6014801b07fe0fec33d85f08b3f167c0ad894592821c8449e48d789a224f245bc0e1019e13b241ac06d00e22fc4165826d17e91df68b78c668beb109c631459f916e24740ad859f106a1df40c189448be3009400d8153022f053c36b88d6822b0b2c0318f7d0ec645343958f1f0bea17c408a811704621ccc6a588710dfe229a45bc91d215622dc8759195233210a40ad8f972339466e06e80cf00e237f40f183b72335467607080dd019e01c42778dfd04da078c8cdc1b91c6606947a28ce6a333038406e80cf00e601c42778e0304da078c0dc8e35034a465e7a28ce8a32b42ac875891d232a10a413380e1019e01cc2778dd2a32b22dc0ad8f97123a4654855826721d5465607080cf09de37428c9c7f70f35464616b8faaa1d722dc48e90eb232210d40ad80731f2e45bc736519180e646368b78e80a1d72474214842f21d645bc73a50eb916e056c7cb48cd9d3a1c4a45bc91d01c2033c45b88cd085e2efe2778d34919b2474311c0e1019e01cc466461f8c461b0c30f48b7923a03840678073116e23362778d2e916f42ac48e8029003610a45df916f1a5643ac28e88b707fa2334683c2671a0d23360ad918b0e460dd4466518b8cfe3b5245bc0711a1a056c2df83f10bb6341c01f81e7116e0a6410587950f6a09b468c80f305960baa45bc0cf003602e464688b7054245ae1368d18916f1c8c45b50eb82b615625dfc02900361b5436983ff177d42ae48e80e1019e42ac2778d20a15724740ad80730ab21484781500da01a10d42148e4ea01b390c2178e489e0745bc6d2ce4b1acf10a47234d638052006c8064cf780221042677ce6110de3692605c5d70e252fee27d89498af643aa4a2c723114d) (ReplayFast.packedGroup 6 0x12045ee8c5101e2027c1e0872e8413006c014813d022a05e447685db07fa11946b1851d00da0a9c5ee80f1025e129415680711852043c06f8027099e19fc33b8481052231441318c39065e0f041048c3f053a1eca267c06d027a04540bc8bb90036009c76a90e304510ade036813d022a05e45dc88cc854f01b409e811502f22ee406782a6855b01b409e811502f22ee40678043009601245ee8c4d183a0a9e15682b71fa104f6097811500de01b409e8c09021e45bc62984a511da1cb40e7852b0eda30fc153877d0b5201b409e811500de3024087916f18a604bc2528425189a1cb40e7852b0eda30fc26787711e4a23b40388c291772018c3cb8d4b1ac630740f3872b0782314423f83b48f2f01b40378c09021e0374067850d1fc604ea3bec06d027a04540378c09021e45bc629812f094a1094626872d039e14ac3b68c3f11da2ee4014801b07f60ff428e85d7076916a626787711e4a04f4036812f22de314c2128c4d022a01bc604810f011200044448bdd08ca16a23b6c06d00de30240388c29059603dc47d472d827a01b48b78c5300e201bc48e872d069e2362396c06d00de30240388c29068a312a267c13d00da04540378c09021e01c4614909118950a9e024826318390826044807100da30a406f8063004e1fdc3a8872b0efa11240f38c390c9e30741488299054e02840778c3e827b04bc07080cf00e610b4217813d01da08248068e5919c612342754209827a03cc076812f085a133c715820919ad133e07080cf09de01cc097842d1b4a04f40768ce1055a04540378d61021e01c46f58bc5007a098c6e581e7099e124c1da44cf819e00a400d83fd017216a42df82990eda1e5c10542ad8052006c2488898827b045401e807b025e10bc2168115007a038406f80cf00e601c40378063004e1d0c3a287dd0ea204f48068def1aca396408784eb08ca11dc2468e5519c612ac1e0844901421df432782990522386a09ec7450e5a45bc09e8115025e10b40378d61021e46547928751007a037401480250036133c1fd83fd0b52143428e85d719c204ec46f81a50559133e06e802508ca120423f848319c2027c0d281a7055b133c6ce413d822a04bc216806f1ac2043c0388deb0e8a3c943a1803d00c600a400d8e53011e0f048a1877d1b96385c6b185db0a1a14741fe813b027a069418f82ad11ba126a3c4c1cf0a56059a396c12f085210b48b78e46899f367c0cd412f899e04bc039811500de357c0bc916f1c9603d4087872d1c9a073c253806f00e6357c0388de700c60d3c71e82d7068a221479b472d899e04540378073025e357c0bc916f1c96160c48e889c8b53033c014801b016e0fec0d288d68413038481c412f91fa045426783b700e601bc8b7890704ce04bc0bc80791af6356c6a28d690412327c39685a90366044469c420980de01cc03881791a9a00f4067806301120a847a281a502623ab41048d7d0f2a129c89e45a980de01cc0388d4d059645bc6bd80cf00c6006c39681b30b5234e43c48787011607243dc80cb09a2128c1778d790532120c05c47f189263b522d4c06f00e601c46a682cb01c2037c0318027034a06cc69c808b039241540c581891aae156c1be8e3f051e35e414c84a31e31133624983fc825f133c08a83b700e623f48b789070e0a00f403787f101ea01ec3a1876f099a04bc6ad810f212238ba266c07322de241c13383b7007a01c46f0806f00e601c46a680f51106018c03d87431be60b340e68837099a128c44b8cc309063802097c0f5114e220c313803d00e601bc1658f590e861d143a5876f1e621e4c3dc826711261b7c37f8877109624b40f38233025e35a408791430b5240542fb412f9e620b2c0f38233110601cc0378345202a17dc2d485a32286082c1068111054204bc69c8c9f03662242496c07300de35146e7810f2121224e1b788928fe30454267807311fa45bc4838705114e189c1eb83b700e2380c71a8439059603cc3f8887704ce1bfc6e986df20f1241e1db890702f2241c0398071125a38147408e371cd20b2c07a8f86925b01cc03884371c0638d473382cb01e63e1a483c07300de35ec21b8d7e91fb133c03988fd22de239247ec115025a037406787051d82078c116c5570afa08b2472c8e5086610d474048e59cda10dc73748d78a1a04ea44cc51d07f5133e039806d022a313c44c84ce855b033c00d82ad01691df604681eb0e55133e039806d00de303c087877d00da01cc0378c0f18b207340388c2d076e310c16583450e5a03dc2678f6110de022460a81b317c5133e26788d691bf010c0d3813a916f0ecc38948a38d92149244cc06d00e6313c293859f86f6155a202c5590aae0cc62bd822d89f6149208ac0e1019e13bc08a822d00e601b41988c4f189a10946294331845a045419888990e0a167c2c1807300de101244cc07300da223462f8c67086231a2446c48718ca1094639462380e601c437a8620865f0b2c19745f580de01b460684d3884a3042243c42b0be90cc603684d317fd0cbe1688c36822b01cc0388115114610cc197916f1c050cbe070916d0662228c21a8433022a08b40398e4b1a5e2f1c7408705090e0cbc38944878a3e1562198c8a3086a10cc08a8073111a188c24381eb03ce0cc444c82671ba50cc606f80730036009c7128dd5055e0cc414886750451)) (q (ReplayFast.packedGroup 6 0xd6c31387069ba3016405e4dc387a2370a6e7c6272185371e1928d7d0f85370618083289b770c4c1c54db38dee22626d2c059016d366665e83289b13087415e4d7d902e145a6bcc6c714fd35b637a861a9ad30f2c25f845c91af235c38d4d638de21b3a6adc4b709dd353e75a82769a0f0e746834d4b828200da6a3c463096e127a477c097006e05344774d458af60fcc86a4d3186de0d3a693c39d2061348e429883d0e7d347e68f87250e422dca68fcb710e462de268bc0e502dd3436019802302a5342e09683249a0f0be41624d0587a6118a67dc6f30e3d33be40b884099871bbc3124ca387a60f142ef4c9f86a631460ec81210339312e43987bd10220c9435c85129893371c2314c4585f208741624c3f90a61efc1954c3b806e0c6c61cc5070d9d30be07b8f9c984f1efc4134c23881217da60ec82310a6196260aca0f026e2de2605c7bf064930264118852980f074c0744c03826a04dc4b04bfd8e422e9a5fbcd1f0a2d2fce31b8d9097df07dc171829697cf1c7438d86ef11192f8e373871a923f18a448f4bdf81ea41421e7c53d079d1cd60e4873497bb07247b54bd781ea45425e9c3dd1ad92f2e07b9014978f01a489e440f81ea103a5e2c1cf1d9d237e2548f66910303d444047b389961eca0aec1d302b9223e08888de808b01144474487885e121a5e0c1cb1c1d2efe2bb8d8897731b546cc4bb78c5644c25d7c0f120792cfe0e6909294e303c4834428585a60a1243ac4ab10e9162e0e8858a90db0b54436486b80d621aa431c03b10c522de2ba88b689bf128c26f420983b608224a8c1d502e1253609090f2927b18a487f492d85ce447a494c57921b1249e1ba90e490bb03b442e4895861a2252492c67521b915a60ed8568923b199477b491b85c63a62483ce231c3e10a461d48fd80b208a247dc45f08ba13f4477c3c50a4923b62f9872891c3132446ec2e501d1235e3638388919b081c15248b7832e188a454c64b22f922661898350912f192437490c2912b0e541c448938d961882448c5ad0cea178205dc0ff0175223626182e50cce1a7a394c8e10e5122260f58dc0910f163c87d488580ba0552441c6f90dee107a43bc6370c6218ec5d747b3885a23923cbca71163e04dc4fa477d8c5218dc31a8b488edb2d0c8978b3e88ff00ec23f472f8eea05a2396c1e705ae08c2381c0f9213d188e27e856e8beb16dc01b45a987863a8226fc3bf08ce111a267c60520e913360fb8ef088ff03b488d807a865f013421885c307cd0ade33b85b908a219aa0aec1b503c504f60f78248825f015475a40dd8be641ba031c06f00da018c09e812f01ba033c038802900363a740ae8bb7180a45bc0f1811518220edc0d28895180e3b04133851d18061c4c7a285d7099a2f4a0aec06f01c2033c014801b085210b4217815d056e13ac08a8d8707f60ff428e8c0a856f038406784ef08520adc197847e856f037406782b688ff038406784ef085e10b403780dd019e01c46a78d871946099c0f1826d1a8e06947a28d5c865f05747d8811482bb01bc8ca8bc0822b01bc2fa8429085a35d2031c13d025e0574214842d085e018c8b78e750e0a0cbc08a44078af614920aec115025e04f4031815c86af06cc05b415d82ba155c1ab815d0ab10d5e09680dd019e13ec292857d03c50576036870522de2232031c13d02ba1c1408a8063065f05e426f4063827a0574031919522de099c0368c2500e230c438280dd019e00a400d85591d3a078c28e871304da06942eb8c471e8a0ff42498be6855b13dc288415d80c604f4097811522ea05e4156832f02ba0d5c038806d22de30c42f789510c7625321abc179065e0574087806d0bd2101c6d9835718da12ac1e0807100da30c42ab85270822316c3f581cd068a3b340b54407a32a05e4197851d116d0cbe8ca802900360ffc1fd8d4b065e16ac8b986230e061552197c07100da0ab419785ef22de30c2197c91b026a04cc454415d8e0615340ad852b02ba2494156863712510ab6036916f18e5057607080cf00e201b41f8917309d6249c63985ef1861018e097842b094a10b409e8063232a0374067806d0052006c0f18e9d02ba0fec1fe851d0e26175c33e80b917d105761db919500e201b42bf87130926120433d8bd717d22f6c5ef8be50e0a193407b82cb039a0d1404785e91e71018e0978115027a010c156847f0a3a03c4252842d232a0374067807100da018c014801b004e078c74e83b7034a1c4c8bc84cf07fa119433f809f1fca1d4c7a7832f0e0a19342ab85e90a4e0dbc20888ef078205746178c45080e308a197c0f1085610b4038806d00c630cc624832f184d133e078842b085a01c403680630bae17746198c6f1892309c234832e88ff0d5c156851d232a23321abc0e10052006c240917707f90cbe0f382cb111e101c3a9815d06ad0ab68ca8d4b00520264156801b07f611fc46642ad8052006c1fd84cb01ba033c15682b78afe078a156c02900360fec6a5849a854f156c2cd42098ad6067209ec115027a01b4097806f04123024216916f22e1082608a813d02f208240368115027a04bc443842522de314a104c07100da04f408a8179185245bc6298209183a079c47682ad0052006c15383fb07fa14742eb82b6854f04f408a817908ca2224087812f01ba033c036806303c606942bf82b70926) (ReplayFast.packedGroup 6 0x26aa8dcca8b159226dc5958bf716c90c9e09a83269b2329f453784f70c6e36428dbc30106ba04d419251b586021b9441151b38fe621028cac399061a0ddc8ca81b1066946c61eb85c8a35f169432a51ad8c6e0c041ae91ab840e248a8d4c3df22851dee3de877aa34b1cf42648be2857f01cc15f516586020d748b25143a286446a700c2071c012fde1ef813506ba2fda21ec8410fe610f28d1cfcb07f92fde1038bf6a34313e440fc585103e3dda8cdc3e11d054656186838a81bf22a406f830d1e25309e09a835d060213dc2b08c270649463609a8dc6a2f322548b88290a2ef1a0c2c18de0a2e3039c1729170a2eb063c8b9c4c90b3545c684a859b0e3945be2828d62a2db16144da516b8982117a867c379219d45467848560a29b1c1c3758550a287209c40982aca21f443c02d81c2a27b1a0c6f051318d8e1c1a06fc39901be065c6c1512f89821172776c3db1dd9037e06f912f207340e454c512f81be409e3918f008a8b1a0c38b43098612409c09c40df81be064e0c98b8f0a231c945cc41938e461c845c640df81be3fc428881930e4a2ed468f8b5f09ee11142a288271026273c605c1351049064e0c980df16e62d6c8758ba915aa111418085451386209c1ae8135181514463918721174e3fc428884f716b211142a288271026144c88fc1351381064e1cc8192916f16ac2f145658d8e1c622a2c55f116e1592288c0df1a3d11be27b83db09aa1114288846f100220520c9cdbb031e064c2a2511b89ee1582887c1c321af03ec05c5051804200d41fd454593ba133418986f321ae363470990510b2e151417290ef0d3d43ce2a286cea1df1b4c2d5910e9253163c4944abf8dbe1b6c55f50eb971e13dc5b950dd98120e22849c171069d41be26c84db14d1037e06f83990dce41bc70e819721b941be06f854d07323aee373871b0e7a13242cd80d71d75403626084c31bc1037e1cc80df061a0524110833681bf037c806872320731c94551500d95323c063908a96916f061481c46578b4e1a1432a45d394de18ec54b40df8afa195c06f84fd116e065c2c990930ae1037e32b83f707de0e642be86d3201a1b9c38985d70ba6146436785210a9a41bc18d86d91d8e3c0475e80df1bc143563928b4ea13f0e2c1c68095181140e62c18d78a01b195c1f783f7073215f436987130bae174c2ab84fb0de2358c84a871b0992037c6048fd7812602541c640df81be45cc34f4fb189f6358a780c399181200dc0c9838a9dc30e646dd8193073236ec86b818f02e1352e06a859a98130c6418d80368db3024c04881c28caf0e6436c857d0cae13ec29286f1073206c41c6809521b9195e32b85830aae1b9c0ad8c0920de3af42be8525028e050406d84c1098a3b1c6a583d498130e6460486569b070e341c580951e01195e5f186571af1345e770845f1a2e152a6bccd790e35195e32b8b818de21c6a32bc57d1fae14940a08b81031e05bc7f886570e461c945f38b99139e2ed45af8adf170e16140b084451b05351e6a3849c99ab40e424e4b8187321b4c18986f31b760e240c78b81052216c48a38d8d1ed63ec25c0c3130712435c07382e519f614ec2cd46578732195c36cce1d21a9195e1cc857d0db2149432b835b077206c453f838d06321ad616e82908caf2e0432b857d0db21494096839902823e0c86b8ff10b0640345c78ba917562b545ad844506020c943e087bb10aa3c2466a855f174a1ad437789470ca5403639e854d09923af275dc1db20191b6632b83991811195e5c083990da63f5c84f8ff10e362f8c46b871d0db21bbc75d8b8f17522b545ad827f0d06195c5d250e5937e0d745684b818732454c5c090d5832e29fc780cf01071a1b1c86c4b81873215f439086b1174e3fc45ac8b810b062e342228c090a4a04b40a08f831382435c1b18ad306020c943e087bb10aa3c242af85630d6a061432c827f0719302627d90d497030e6445b871b1b1a235c38e8b8d0de21bbc569827f0d062e045d186578602195c27c85a718114376780838d21b30b9438c46dd8dba1b7c56250d786261bcc7ce8358a1ab1b34362838b03b6166c26487189f63140436686c5073236ec1c481db099a3ec284fc31319f61bcc48ec389123a1b3a849c3f121230f1422e507986be0d8c4c4506f8da60c642d886cea0d3136426a8b309a1713cc35c8d0b0a4941461898fb09a9715f436485b10b5e352c292503d8c42187480ac4c7083540360718f009fe31b4c33d8e108eff277437c836f0efd3bd63259180903f209c40f8ef49fcb0f142304be787262f9c46b4fd182de152a7d8c17106b13e7626683889f0f0fcc24f498b86be0d8c4c54f6b86262ee277fc6cb071106b6180813106ba3bfc0d64f6780be0ff27acc5b104221782781c6f50d9d3bde19e8853109217e2778c57509fa3b3e030805d0a493a7618983909d3313dc6c84e8391621cfa6c8c3df1b2222c645888409cfb1b8c7824e55905e1fb258ac3e107be2c52726c3e121dd36ce1228db29c7b04b41954e3780620a42717c0fb016938962958c8e9c4721343f64e1f862627743768371099a0d426becd7d1081383e376837106a1381618086e30e65297636d8a5c87eb179c2f083f521ad380618083229be732f419548198dee0d523bfc4cd1131060e40c877f0305378637387169bab1efc41e83230b8e)))) (q (q (q (ReplayFast.packedGroup 6 0x91481e517581f202e28b2c5af07de177a8a8cee10ae116362bc858c96d31b2c36183528c2b1854367451589ee14522c6cb690ae216340ed80e8a287074c0d1512d80be054a88dc50507a9089e53e82ad151504fe113813e85470a0c15150eb9b9a338c14f8e1aa1cb20ac32a48798f8a21e437f4e0b87e2127a6dbc3ef09fe149261cc6f518710e3e0498095071d331e7058db70542331a770c0971dc1365e6068d9696c306545b050d985ba0a4a6cbc5031b2d405e16e828e9f5707640b84baf808e2eba7bbc1f105293c1e18683349dc30f1401b4ebb821e059a719c4c70a95299e5338a1887a30f4422d4a458d9a1b2c5224e1f89ee232209fc3a3027d3756262841c9b23311c71984291c69085e8978570832306442b7413f842e33bc09f4d758dee3034367413f827e0cd2691c355154304943674a6794ce0a0c5504d17885610dc6274cef861e0c4401b4c0d862a3032613c5410a6e1b3a611c50316d1303618b8036981712ec2754bfd82920ce25eec6f90a0e0c5c3674b9789ae3a2a5c9c31d0d9d2dfe3768b6e823f047408f86ce96eb19e43894b6f862e0d425b4c5790ad92d96181830115492d8e0f58bdc96c3142c2b74add94f213545394ac389b641a458649438056250a547c47b0e252a267d5832294b735d4606842d1ae128761038a1c94970a8423f4a4587aa302251dc3c3083d194e2d28652939b09ec7d48274931718b45d94981860246aa4a1c01d02a61b624a0c6851845233e34090e29053295c1038aa2904733bc15646dd8c5a225c5c943998732063c1c5430987c20f7c5864163a1b20e2206fc16301be0c2441486dd17410c664c58a5b06c22602184c72302c620a406f830882c720a418c89cd1282058c2be831910460c4c17f86cd12861c8446790790a4a0f5c51c8207149928e689683229287250418c8823061a3c024a0c823073220a418c830d1532293c103831315aa25044a186c705fe28ec6c1871b147242540c78597138607845d5835d01d2247c34e8ba486331c8c18c88290e4a2ed2467c3990362360a42bc725142d158e8b58d1686331c8c2d288230d8e20a41cc8163119e28ec3928d830e36425404981850b061a0c5cc83190ca6215c2b143198d8e1c6c21f844516be0c6c18c86cb0d9a35144ac803707d614e41ea4a3b9252233a51cc3991b061c6c8ba8718939b2ff45d4482382c61b541cc8823119f20a42ab48cb8dea1b3c2fac5b50be9229e2db823f0c4122561f585248a8b160c2a24871907a1efc1958323025a1adc8d88524904713ec378891d2129207e78485628eff1bc42ab46bb841e087c01b4511905646ba0b1c0df02c6144435d86dd8e422e7a35dc7230a23058c41480df07b32e84184c7251761058e1cc81630de224a4288830907b2360c38d81850b061aec3bf8bfd0b4a1c845c686b1152e2b4c27b83011e0d0c260b189290a221bc441483991752250c5278b8f21d6360c38d9095061206142c1859715321dfc2b0820715aa209c18087bf06460d6c1ae86dc8a231c8c0b183d90d7620a42888a191252291437883991b061c6c0c285832236209c4098c0b12f114461ec81630a2213dc41486bb0de20e646c1871b0efe425404981850b06165c2b088270f7e204c3928aa3040e302c36e835b06460c0456f46dd87720b8445391388a2320a449485108d7724a41cc830d1b06063c52546af8fba1d3a2e0c6af0b8d14be2cb871687c7348c8d743d99052347a184c30d0dae360c38d81850e3222542c18683123a09fc27991af10ae15820b1c3991b06065c770816306120f6436e8b6307c62dfc51d8a85158a2dec2d2820706020d7c27b901687c7058c1ec8721174e058c18483d90e422d8c54b84f51dc21b742d28ad306020d7c39988c90b8221c419185c30dfd0f6618483991b06065c0b18ee110522ea45c190eb15aa16943728b6315320c0435d881722b2270a184c3991b06065c0b18ee110522dbc5b98a3716c22d9455e85a50dba13e45b18a7d040e0c041af901682c73b841cc8d83032e061441481a50e461c941848b6302c62e1c1cc8d83032e06141ec8b9715ba45944e643d989ea16945cc8f77104e46d456f43098e4628e4561416395122a3c46788cb1542298427a85851eee1694372881f228614bc41383d907c6058c4098823061243f25b1c3991b06063c0cb830d149722548bc81f11dbd28e65b18b69234226c2414cebb0a9a3aec06f91950dd620a470f83991b061c6c49481850b0628e45668b6b13762a446138b8894731c945ba8ad7138a2a6c8b28b90905346a475d91950dd628e470f83991052292c5b78a9515a243946c1871b1252081c8dc84f706020c8c0c2858317e745443dd48299c3e28e475d91950732169449491bd0dd6360c38d81850e7a160c3418d91235a13dc2b08827105220f442a91af04fe0e2417f8dd5040e29345f98a2aa35b28dc5b891ad157936466c88a96a37b46e45204a39947246a62a68eba97ef07840744a398732360c75d8e1f0dd61c6c2c181851252465439291a917ee28e488d9143104e0f7c4098c0b133d28e65bb8a39158226bc103830106ba0c8c3e0883f1b9e35625fbcb67159626e45218bf7166146a65408a8d235229ca75dc3991b06065c75d51bba3762102896ccbd225946ee40b82ac99df33bc89647418e8220e28d6cb1d235a) (ReplayFast.packedGroup 6 0x189c61b836f21e2254a93ac69f1c252396313842f11c93b6e06d80d71c3a15342cd4c6b86260e3a4a9c953186d306e2f78c6a92a7189c8c2895312b618c44824bdb812a024c1898eda97b32f645eacc1b17aa0a6c5ed4c1b853a0a7c60d527381b21a7a61bc955186d224e3638892a0bb033482e527198f6170c6434e9d812a024c74e526f8c4e4612936c52107fd43c637b8620986f306489e85cc9833025404988e88c43091431086cb06a1255604a809306de021c474c39307190e5604a8093072a43c245ac8b512aa0a0c4744bd997b230641508c36a4571bbc2d9922aa4d7140c2b943f58cf60fd224dd0f920fa126a934c03500660c72933c67b0bbd33661cd8cd8914715ec1f888a321bd499604a80971fcd0b0e16180fd016d08562d8821521bd472e36991caa4c7163c80852618e461c84569525f8e4a270a92ec4c71fa5496e261856c82cf043c0e781669c6738cc38b52598ad63af269bc1e7046911d623a8d370b95495e35b8322a4ab488c4de525381023efc4605251851a2772791c5a31e461712927c72113052c9659187211649493624690b2a16303c446084692161492e3a8809ea493073475d42fb81ea0bea923c46917bd49163928b3c93ff27fc09a89e0a48705bc0188248a4830b5c1a2879d046d48fe37b8358a47b41d42a5523b86060a0c1c252399b1a46d470952378af63e6291acdef1aca0d147204d7983ae074c6bc51b9a34a2f8c39e8393237148ce1c38569123948c61bd90c6a447270444b9222a1171b541d2908aa45f14e4762522da28e0a42738c64f088a1184738522b8d26186a819c021206548a602b80bca44f087433e85e0a44b04040f152238e42270a8dac4c92369488637885990e35487e37786930c3925063188940a43b0194033806b181d3e5e3828f96a43740147c551758e1a1c44160404f809e45d23a0c4f70b4a0f842e284450e81458627c9160841319e4146838d07121b2c09382090ce1486633d85e6a42f15f42925215867a4842909c09505ca470a908c2d7046d483e1cf83b89f4717bc16b8fa29e9b3d347a550738dea229c839803691db12cc476520d81da01fa905c69f09921c6a904c2e5052d481e25c8420a40b091413a520387ba1712468c94b1172081c4685201806205328ffc02f07f947f60898166a3f7047c0a651f98226062a8fbd147051d47d614e82c905d547ce2ed8f3ea3e30f04255840ca3df00ec03e5091896e42428f6c42d19e1478e00f91e2a3d70d7c4c151e983ba05d28f3c061006e0fbc79f4ca9811a022c6544f7583d20a6c7ba51e5990231ec7fd8c7ea3c700cc1fe51e1806a00cc18e8fca93d3279c39089e8a3bf0234164829b1e3147763f187588c8b16ac32285e09f5704847d551db897e0f2c21151d98bda420c3d1884f0c7d19062f786410819475e85f840d23ab00448e9c0171e3940fe81f85710ade178c8e8c3c5225d19b633a866c9de716ac7795183896a1a4289ec39d218d44c60428272a16f114c85b50ff823205ca87ac137074d221e2ba8886946728cc51a4f8d81e63e3403f4a338e4228ca867c4a309c93cfe030822886670de4110913106661c3c79f50738b6a105c310503f8d9215bc2b883d3225d060e0c18516a05f1bc438b858f1f87130422d4f998cee40c21b3d03f06cd3cfe87a8706980b0e6c6024ef38c8e17826a6c89706f6192c8c28e9104e930161b6907297f303dc2538f1897eb01847704bf18b1e308a4a2c5f30bda393a49bc1d30126042479f493583a6066a490c0f71f8524560328f9891ef182c75448f588ce0cba46cc09505c603a2460c4ab0782102a0ffc293051e07fc335489d839e40ba336c5ad0cd9188e2ba862290cb03cc03f45299dfa06a21b9c66708b904562148e7480c715f477940298a0600a200dc01b128900a62c7854a803704540ad858300e601c4037806d004a006c47b806306b600a41b989210dd615342a5891509e61b3444e817b02fa2fc4289815317f2053c40a9085219e430c44b883f040624d431390ff126d00a608a807300e201bc0368c051a9a10bc0148d5086e723dc031811502b601cc038806d0a5630b40be889c822b056c2c1807300e201bc08a88c111b21bb41b9918506aa189c324864b0d9a0bfc49b893511ee43a42d189210dc210242948865109644f42fb48c1822a0d048e84115913a0384067807300de01b446088f709de018c0148d7b181e10cc0bf8d7117ea33c2014c0e1019e13bc47b8649126e192c014801b022a10241ff854d1241230647a9183118123d647a91d180c623da47ac35b06ba23d446c50cda19a0a3477f50cd8cf2433239bc1e70e6e1cb2622c39d18892f5e2528bd697970b3c5e550df8cf6437a022c0ef00892efe33b8bbe96c315e45b04f07872a3c1a881c11912a142260e490889e6f019c79b4499873e440a24bc4990e1a125a8e7c33d0e5921ee16687630f7221ea8e6c5f322823d3411b42fb8866010403e42f585f60bd407451cb8cfa253a8e4c05f1dd6053a8e3c3a104320cca8e2c6ef0d3a1c628e1c1091ed947067878efd1db946fe38c82e502c60e34093819c903b13dc0998513103a3c3a8dec7190e3646e61dc91b585c244e28d8c2c505860bd414b51ad8cda246c31251a98122025c24e51a1a1f241f424a519586a609341ac51798d8a1b1c095503d8dee)) (q (ReplayFast.packedGroup 6 0x9841378c9124e2321c1ad81591f4632240b48eb70a4e008c12a8ec51d420d3c24b8d33156d3e8e1378c911fe6321c25883bd084e3e8c957416984c231ec0b4877704aa3c7c3968c7ca5930f3420e52bb886a3d1e20e83c3190d23d60e682cd11ea2f44079817d24263d1a47ac1cd02023fcc7d48eb5190e31ec01188f50faa48f247acf3d1eca1f840b4872d0a4e31f47628ea104ba322c6468c91077e23d20b4c073039a019c6fb81691b7a31e40be800d0006004c5e88ff303a604047d48c7b25761f543ec87951eca1cb463e825d04aa32446409271059a082c14d8c7f11b2128425c876301ee323295dc17d17a2073491e8c8104aa31f416b83aea47b0b341d74e25898e0404036809505ca32140748fd305ae07140e98c7718f20d14712877724271f641d74e259bee149c75b80232029180e1348c7b04e2320c8e78f650f6a1e7c3eb8ecd04de320419e82d70c06324c91e8c7f012a0b9490980e503a6075471292bb18f1484e1728095020201b49098c8d255203a291ec26918f60a6c17580bf075d3e9664986a9095203dc2f482c701ce149c7d28c7700ce073411c8c7d05c631fc91e9144847307340338345118e3d447b08f65002608e2463c00d001e231a7d2c4171f494b1e16382df18fa32140f58345258b08e43ba8df6985f1aa461752c38a72323a550c12315414b060f482d104653c9e793807ea57f05bc63b41778a4e14ac0bb52bd82fa05a295dcdf718ed0bbe35482eea573320c1268c7aa56f193c14b4fbf885e10347df8082a55b02341698f50a2233ee463f4fcb8186032425284a3094e12a46448c8b191e324c04b91db236a4a346404e239f96444246ac40d0bde4aba39ccff3190e4adc64481011d62323421284a5077a01ac75b8fa9003e31ec7c1804d18ee3244301826f04e209746498c81190631f471180f7255a0d046428d31081623540e68738a56f442429c88970aad4ad60ee8170a55b0b2c79052a983ce0b2c07b84c90986323c645808f094a01ac95392a90fda3d3c78f8f510462073c0e5833b18ee427463c52a987824ab420685ef192149fe9538c8101ee00fc03f87430fca12849418c930992130c6478c8b011e2304293852b18ee3eac63c8c85039249fa952c1010c1a2f44953803f25651d1e01f90ac82ef05dc63b460384de32043018ea50e8e3232301c101025e321c952805318f63c8430185f30fda3c7c84152a58a4e4a9495a8c76a54b14ac9528c8f04de12ec64092a919194ad60ea8171003e3a94646874704de3202956c3c1095623042068e23192617cc790c25d18f9388e2938e23254a31dc0ea8f20a54b149c080852b191e3fcc7568ebd0aa215f48764f21820205c47d581751b5e007c63c833b05c20b941738ea51902321463f8c7d191a03dc0f58f209c47149c07284c9191e14ac63b8171100f007c75b404d877a4a9c2528953255a19042e18c8101ee1ab471185ef18fa0b9c026840b1c4a130c64590cf100e23d2712c10100da3f4c0748c7703ae3892026c5c3009a0ef43f387df11ea322c3f7874d0fda213495392b317a24ab432084c319021ab4952863ea56703d403f52a58bd6324c2f78c7d05ce01c43f7874d1e9e254c252806b01ee42949528bd1020203a40e28f5125630b346424e239c461032320cff3190e0ef495384a504c231ec938804d04d6320c32092af84aa31f2956cff3190e0ef464992850d423204130929ea55703dc35684e6a5534a143a38c90a54f10b42128bd11f3f3fcc64347479f3e1d1a952c5e9011e322c0468c7f250a223464952a385360bba950c24f097212dc25e8c891916324c12a8c812542097464852a187821a8c3b0929f8bd6321c93884272216388e711863ea53b0f0443a87f91e9e442c213842f190e1d845e8529b9d8a32228cfc08d233d4a660298ea4a52f4a146489293252b09a45e8529381ee0b64948c42d11d9424623b9090a51f07440e48c8f0ad631e2471c001001e238a946c5e903ae131403986170c0a31f464882cb12a61a747e680e9191a04045e8843725124a2e9178c8aa513023c251875aa50f31e40e48c848e8f1d1c5e85285979617ac16786a9094a1ec43fa868ea507320416786a9094a03dc216874719224a0c7d7c7ed0e963ebc88552838bd648f6417868e8e8f0b3c07b842d11da31f4354825118f600fc3a34f9f859e1aa407b825d04d231f463d85f321063d947cf4d41838a3f7c090817518f232660e5853b191d325606e8c888c0717cc1de84b3082117f630185fc97ab13ec91e4a138a7a14d436749d593aa0a7c14d8c9893ab325414e8d4093a327446878c7f054233fa4e8cd0117aa320407991e492df15243674969981a439a4aec95d12d2275409a89d092d304c40998a1292bb25bc4ae813712d106462bc8190a50344ac6954d33a50234cc2358c8ca50311b42338c8aa4ff0b3448a501d81ea4074867514f81da453a93ec05f02a9433e23390ce9ee73dcc272511985aa446293dc015081549e652c8a1b040e2b3293bc127033546a6871839f02a13196216842518c93c0e27d8f029ebf05241d1857d0db1345633d857b07e246a2622c67d1889340e6908d031a2a344407b8f7492a7454c8368953005e00ac00e802d112e3d7a680c29f053a34021c7c393071d3a7e33f8e9e986f1b1c365861a922f0e5448b85cc92a7) (ReplayFast.packedGroup 6 0x3e5609e8f8f921e31f2755c0411229213e755884e9e4310948274eab9f363234252813d18fa05640e981d717a231e46478c8501ea14ac4374e9780463ad255bc4b1191212d42568c9319160f2c2674aaf84da320a487c2d7190923d68a382968f4f321c3a3c47709d905a60eb8c8e827b071409e804d03aa074c0eb8bd118ee31e46478c850e8e05f40458c931906096c129824d1922320463d80f3059a00fc0b48c8d0f4e245425884ad1912322c30b90f88f4f10d42178c871912185c7554169886e1e9a09ecf950ede04f46408253190632140ea8169155d04f609e864181e6389209ec84f027a320c12c8c85059a2f4455b874b0f72075c647890f049a31ec7ca876f0c82324c0e9911505d61e2414d8c891d2e31fa09ec13d0f6a3d8c790413d86b60ba4487804d027a322447a8c7b04fa182c7488c7f05923e3a47ac1ef04a224b4648868b192504f60268bd1156e3d8c032890f038a038c64282cd05d623d4128813d192217a40eb8c8f09623d440088fbe91eb0a641668bd106b60ba47ca87f50fa6243c0e280e318f609f447a829b067e31fc63b81f71d220a440ee85e90c0e193c647918319253e563a18f21956e38960268bd08d170b3c3454ab7956e324412b8251190231ec0798f8a956f2adc640824b18f600fc7908081085e07546448c770c2e19046494ab7921e039407180f3214a020c7c58c87085e31ec644813d0c2e42d4649853f0c8231da487c245009a2f44487824b04a2320464880f3156e1d0c8528083190e10dc2178e2519192ade487824b19020cec0e287d3247a3212487c04d17a2091463d803f121e320412b8c911e422adc3a14f2180f6020407a8435085e32346438e259d56322255bc33b0ede2abe0ea81d318ee3ccc63c490f809a2f4401f833b038a03cc03d87430fa6321447ac0f3059a486c1d48299053631fc1be891a91ab1bec2ab47a7894e24523c9c1db0e351d1e3ff8747192201940ea81d303ae31dc63c8c8f190a05f43208c8318fa1e4c13687a705b6022c0e280e50eca21bc3ed85270a561a3c8468c888e8f071407280d111aa31f416c85ed03aa31dc0e98c79190a022c1a287471e712356320884f83aa31da3ffc4b3096a12bc644928b191d1e4e07280d104da320435487388c830134320808b03a631e2320cbd1190a0b6c0e2864102fa320c129825b049a075c6408c9118f6323c07986a3007e12d46ec8915105e10bc21a84370d1e32246438c8d0bd23aaa320cbd1190a0b6c0e981d718f2323c25a8793007e31ec12586410f4f03cc640479383ae323c25a82db00ce071407280d11e2e1d1e07a873989de3232355c33f04a6320a345c6a305e51906089808b038a3cdc7e3833f007e4ae231fc0f51229180e26384228b3b254c06082c702163ecc43084bd096e32246498c8b0bd609545e8824b0e8e31ea239c1071fa50b56252803f086e4acc3a6880d0e9621343a187f50fca03d42ce8c930d4217ac88584e50c7e3e841de84730ffe2144345868f05aa43122cec4a5007e10dc959874d101a03d42648c8f0d5616721d5c4cb04ba095c128860717a2320463d803f04c2322421692b30e861d2c7b487d30f7249fc5e890af19020b9c34f864f221a31fc748833b190a0b341d582eb06fa0a6448d4261807e181c26584c71d520984643864f08664acc3a18f690fba443463f888d191634cc176c4a3077e1122142c2571901098617384c70d3d08d612a825d19024a14648420b8a5607a67588c8e80db32041378c90809b04043018c9102b232140f48c8904b2093c6418c7b009a32340368ff3190e49c421392a11d4a13ac00f92191fbe2abc0b4c33f18ed01b67f98159048207a464486031922093c63d804d191a0954640895300da321c1de820b18ee07540b4420b82b2093c63d8c8703d232241de86031922109c036804d191a254c1208fcd191e12c464281d10676095464082cd0a56102c7ca87ea83d305640f48255190107a608086031922254c0ac820b046a324c7f98c850d4607a46488c930d460b3464384a1098a12e425f8c8f191a322c24b8d3303a210c4047890f185d07a60ac824f18f6321416681d50c0632444a9810100da03a446c824118fe427414d81e918f20bb43d38284846b0b9c92e420b98ee0564642825904aa320c640833f11e905663018c91020231f41308ff30e72323c11a8c891c4a3adc7d48c7f004600e463d927103d641d480a85e90a7e3d2c63b879b0f26082c14d8c8104d6320c1a08158846b1ce46478ff3190e098463e86031922254c080806d0bde109c1de84b1081a1fb47a78f1f10123d2c63f82e5046a31dc0ea8fd32386130c6468c8b0c82320407b86ad219d08d663e8603192217bc7f98c87084e0ef439c8c8f096210343f68f1f0fd63b3411a863d868a321211ac23500262272130cff3192609846438603192231f42f681011fba31ec9388ab72106109c21887a31912323442784b90c7a13ac37d840484c3321c3018c9118fa17b435086a3191a32041308c7b21061e8c3f78739191e3fdc25a8c89084e0ef446a4ab798f649c48ec4603956e32243018c84956f3c8455b8c93099e008c75b4ab7820209a463d8c8504e2320c8e78f650f6a09bc6408bcb1d4e3232301c25d0c0631f2026c04d1f3d05a68e18c930d464a7a0accff304c209bc45b8c851fe6))) (q (q (ReplayFast.packedGroup 6 0x63432786510ff7156c2318c8a8be31fec64485f118fa0ea40738033048614fc21147fb8be231f43fd8bd100ca048463c83a9190a0b8c63f83810c821804045859d09661d8c3dc86411eea1a2c86247fb824231e41d485f118fa32141718c7f070219047ba824f18f517c632085f1191e12d43fd490b8c8217cc4858c7b252e4a6464647fb8c0201a40908c79011616747a88f4f0ec63c7c03687fb191217cc06e8f39002e0cec208852702e91fee1d480e700da4122398c0411e8d17c63ff86410c02048463c808b0b3a0ea4073803300da17c464485f31e720cec814460182424a1a2f8c547083515263278690889b4a9c4768bd0875332141d48c7d00d2048463c808b024616740868031039217c430887fb0f0e152425084c70992130c3b28c89191e322c3fe855d17820f041c08731089915263fd87870be218440908c79075231f4092812300622eec2a485e90c263224301860118fd180e0e4859d021a00cc0f58381233e3d2c0c684ab0f36156c6458f5308c6193c14446018d2618022a4c0330be21524308812118f216740e483a918fa048c092896f0ff61f5c01886030c0231fc38ac3810759180e0348bbb0c9e1c54367866516c515262f88611024231e4045859d03920ea463e80690066048c092896f0eca1ff43fd8787021a00c45dd8c8f1d42322c2ae8bc1070231fc30086650c9e1b3c22683c1191215243014ea198f23a84231845d0aee15ba750c0690c9e199c5b1cb6318fd25be5dd8ea1191e12c42568c89191607ee30181fb12dd3a865dd885b19123a842558c8a90b7151c30147fb8066048c09285f1024231e40e4808b0b3a0ea463e80690c22032c250885b191e1e7c0188bbb0ff632242558c8b1d4217a47a58c7f0cce1802750c69f0cc7198c64cc7150d9d1fee5dd87fa90b72eec2588c890ff7184c83a4611804a00ac03680eb1f2a03a425e8c8c8be3048463c81c9075231f4091859d021a0094015803100da324c2f880eb1f2a03a464684b9097612dc6448c8f191617cc2ae861110b61fec8c188750e63193c3008c7e8c233e5464684bb191e12dc645855d0f0e062c0d28ed28be3324c0908c7903920ea463e8069011616743988c991ea23d3c2f885270a7e32242f991d3082117c60908c79011616740e483a918fa01a464c8763105e00cc2f88c8f0c2217cc20f8c888c2316748c1864f0c2117c664c803320e232248f483a918fa17cc0908c79011616740e485f09933048c09084b5096612bc6478c8919163b9c8ed473180da1cc437a86f702e918460908c7903920ea463e81230b3a00c430847318bd2324c0908c7903920ea463e8125024616740188bbb0d9e16cc308c60118fe467c0918121006612d425484b3191e32346448ee71d41180614b910105210ea6300834d004a00ac03683a901d63e540748c8d097a12ec38f43a98c223224035812118f2180464281c9024604945dd834d0d9e0cec045859d0e62324c64c8c8d094a1d8c3ec81c90b3a00c47fc83a918fe0df433292089933048463c8601067632143088c890e62324c012802b00da470a398c06b0392022c2ce84b30ec61f640e4859d075d1866259823517a24a0c21682570e6217ac64846118c02048c0928bbb069a1b3c0b680330c22180c21184c50e3d1806092812300622eec12486011912185630886190d9d18065dd8125024600c4124860f192617a40908c790b3a18540268bd10c0212cc08680311f2a03cc6468c81096e12ec12b8c8b191e32441e0855d085e103494e87e718fe1e0c3fb8bc1089a0df495b4601809a18045e846159776049409180310492183c6498025005601b4074861517a208d40828c8c8c2b00ac012806d01d203ac0928123006209240908c790b3a18065dd860f192612cc2f4808b00da05d437a86cf0c0232442178c990e61167630a8c931f1e16749588c808b3b01b4125825504ae31ec5e88c911f7e1674646521b85fa320278ec03f1e52059230ac2db1909183e3078614872344042668390847f1c5c361866a83f7130c331913e83f308fc5dd81f903f6284a11fc035083d009e018806d257e17a4013823f18f9009e8ec802d004e01b478e808d011e31fc64582dd097e484608380e89e3b0b642548f9503ca3c728ecc1cd1909445616c852b0be64b12862cc7b04a232427dfc06d04ae32444a98fbf211b0bf47d94fbf898e0b546444fa38bd2185c42f8c889f3f095c6484f6d89520b6c7a84eab8be6103255bc95319212abe1708f6c909f1e8c79887ef0e86103400380808e5f324416a8c7a82d3095c63e415985ae01bc63b81cd1e562aba09ec3450e5e4842062cf1f111101b60b48ab717a205647cd8c8d1f2a213c644813d18fa071407280d1094e3ea475a8c7b0046015420e8c870bd210c4062890b00d92ade0ac8f9b191a3e544278c89027a31f40728433086e321c6488ea9216a410c2f486050a4e14fc6478c9318ee2adc16c875b847232120accf9b191a05642518c8b094e323c427922f191103167cd8c8d1f2a213c644813d18fa0394047808b018a322c63c83cb03b231dc64282390a4e106a0accf9b191a3e54755813d18fa07140ac81d317a231e4642808b05ae1d6a7cac0f51c493aae2f48eab17a2213c64480e501a23a5c20e4eab8bd2213c64481c501ca3e5420e90f90786322c643808f1d55) (ReplayFast.packedGroup 6 0x1de43f78f3d04be31f40e7852b019631e409380670b3a00c47b092ad002231fc20882e30bd209243798352850b096430a8c89021a049463b889d0ef21fbc12f8c7d039e14ac2ce8253050a3204205864100223d8212cc25f18fa049463b81cf0c2a3224295859d06760a2419f8c811906190412c824d050a2f4463d803f00fe1d343fd89150fde17a467b428584b60964648842f17a1097e1538c810c2a322412f8c930be60a1430a8c89024a31dc08682dd18fe32141a283a911390a160928c7707620a1212fc2a71902049463b81cf0c2a3224295859d021a0b84308825f0333032c63c8033006202340478c7f0332322a206c667241108ce2f98232854f1904142c12518ee073c30a8c890a56032c63c859d006600c411985f319260a14046808f18fe322c17281998986199c14b819908c50a160928c770b3a073c30a8c890a56043412fc63d1ec108ce85f91d50821032e065825f19260094015806d05c21844908825f1926049463b81c70116185464480670b3a128426184c9097a1d946458c8f191a1fbc1e0852b254e102a065c12518ee032c63e863d190232141198641024a31dc0e3808b00ce167414292130ec50a1630a8c89004a00ac036840c8467190412f8c93019631f40928c77038e1854644859d021a00cc07382e5190a31fc1a283810466186c0c684ab0ab6322c34c846284bf032c63e812518ee097c64086410c7a0a1212fc25f01ce185464480cb18fa17cc0928c77038e043403682dd18fe32140f592c707020d1488a852710da323c3cd8783054e063212fc6151912032c63e85f3024a31dc12f83b18c7a04aa12fc615191212cc0658c7d0be6049463b81c70116019c2ce87630eca3c7c3f7828504be320448580dd17a2005c002841102c23c5a12fc12518ee032c63e82850682320c30a8c890966071c2ce808b00ce1d8c78f85f304be420c63d42858c2a3224259812518ee071c2ce808b019631f42f98f3882571854644812518ee0434012802b00da03ac7ca80e9191a12ec25b8c8f178a322a065c6151912049463b810d004a00ac018806d050a032c0758f950c82323464082df1f662abc7e78249096e324c647833b04ae322c64885eb1789032e1d8812518ee071c04586151912167430b8c9301960b8c63f8c850c360cfc641825b04b232445e885eb1f21032e30b8c930116049463b81c70b3a019c0c282850762032c766861519120434018806d04920cec18b86191ec222740958c8d0a4e323c28584bb0b35185e045812518ee071c2ce8067050a0ec43b187d900620b9c124854986760ebc64243b18c2a3224012802b00da12cc2528c93191a0b9c8e14285876232442a48641050915260928c770bd232141d88c910c0e324c30b80670c2a322425981c70b3a022c3b1882f0c3631fc355837d0a922fba355c12518ee022c0e3859d00ce21fa30dc12518ee022c0e3859d00ce1d8c3ec8ff88c2f049463b833f04b6320a1d8cc85030a18546448125004a00ac03686270c2e0b9c1d8840d8942129430680e88763049430a81850c4e185c17386110bd231dc0e3808b1912019c2ce810d004a00ac03687630eca032c3ec87ef1d9a186c44e8c8f099203a4306842b081a0f046458ff9076231fc1be866717dd186e0928c77038e022c30a8c890b3a0cfc64182591f222f4230bd179186e186c364812a8c2b049463b80670b3a2eec35587a10bd21dd44638c7d0c2e182c6498c910c2a31e404581c7125a1d8c4178c8505123204347c6a30d1d24b63d088c718fa090c012802b00da03ac7ca80e911c712e46464615824e04a430a48c7824a31dc31e86aa8eeb1aac19d812518ee00c43ff8c93125a1dd242dc12518ee00ac036885a8f4300cc3d0841c90b7042c6428fb3068a31f23fdc59d1d2231fc04689148f431aac19d812518ee00c407382490eeb18f463e46ab824a31dc2ce810d00661aac25084c5097e12e46478c8b191a073c0478f951ec2149c20f86ab098a323c0928c770942073c25c8c8d1f2a167425f8c8b011e019c3b1882f1e3e131c64985e90eea3244305823718f91dd6350868e8d571aac646860d09dd1aae019841b25863e54019841d0bd2106c2838527024a31dc2ce810d1776073c2538f610116231c63c8c7d024e1852301c8f7192117c62f8807e8c0321942f8c0050461108e4718f3887531dd44444289824a1aac63b42338f0a3d940f581fb868a08c2092c59d021a00cc5dd81210246049463c808b075218042118c9305c20b941738c81190a31fc63e8641070201a42f882331912216c64781fb19162f042568f2e84670ea42118c9305ce31f414482e518fe07ac2ce82e1190208cc2f78c91190a3ee419e8c83024231e41c0864104ce3dd463d42898752108c64982e718fa01a40908c79190a0b9463f838103d60b8464086410c02039c045859d021a00cc3cd8f651ea61e0c7a88289031a12ac32787fa8be30ea42118c9305ce31f41728c7f03d60b846408641190a039c0908c79024a048c2ce8bbb0bd2184c64486030f4208ca211c3a90be2320416e82df18fe31f44b7879b084617a47a5442392de1e6c1d485f119020b7c63e82dd18fe07ac64a83a90242048c34180e70066108c773901092df048463c83a90be2320464282dd18fe0e0416f8c7d03d61804073859d021a00cc7a987830512)) (q (ReplayFast.packedGroup 6 0x186c0b78074804f0b7c4a9802500da218420a8419191a186401c8ec7048e009a30cc04d17a20b7c4a9806d10c2323421b86a125661d2c42688d50c8503064a9804d17a201b430c8c7d05120b7c1258c7b0182186c64488610752323230dc04d17a200fc8568c8b096e0b5616a8c8c8c33185c6498953009a2f4403682d902563ed40748c7f00063d2c79887430c36322425986188c3701345e892bb009a2f44398807e82570b644a9804d17a201b407384a1025618646448861098a12fc6468c8f191610dc22692888c3310bc394412b809a2f44012806d00ea04ac3f68f1f208a05ba30bc953009a2f4403680c505c232340748f950942131c26184c91912322c6478fa1011e3d3c856803f18f6092c63e8bc7190918560b88c768c230cec2f8c345257d162e012806d02e1142e64484bd804a01b47d64285894a109480940dd991231f41428c7b03ce12f464980dd1eca1ed45e54285859601ac7ca84a1004a01b494b8c93098613246458c8f011e0f04953828523ae1d8c41b8f510bde3c7c3a18f4f1922102c0bb833b0be24a52142c02500da073c63b804d01862f4446087ed0fde3c7c3a682850be112f617492a924fe2f421d8cc810d5a190426384bf1926322c1d881ef03ee31ec8938c7e876312fc64584c5191e131c6498641004a11347128437076111360e88c848763019404782cf094230bc48a912b00720f0c76343a9a212323c7ca8bbb049631ec01f83a9098e12fc6498c8b04ae324421b86a100fe40743a18c870ede0f0c20f85270a7e14d429e8c771e22094c0e7824919060cec95e43a98512095c55b428980da4232142c33b02dd097e2d685e484b3223411ac08f191506660848124832b132c306812482d70f0c2674125897a13ba061c02500da413203ac12512a619046408f95191a01b403a800310c2322406183b7190a320c0b580c118f905ae21785ef109e4852092cc770c8232040be813c80072f443208c811f2a323407580e705c20b7c16e8c9318fa31fc2f68f4b0f461fbc0018c89024a0f041de87a71915000e5e8864119020b7c63e82e1192617b416e8c7f1e961e7c41687d7190a000c094c02500da05c40b785270a8e0cec6478e0d0b163c6c1be855b0251000e3208c8118ee000c09ec3b71905000e3208c8105be31f41708c930bda0b7463f8f4b1e621d0c3cf8ecd190a3e5464680bf02fa04f459f85270006020421a85a9190d04ae03680eb1f2a32344a9864119022abc649886101d2322425b81250782322a060c9530c8232047ca8c8d018203ac036807105be09547d98aaf1f9e21845e884b71926323c6448c8b0bd60f0409287ed105e460c327865118fe07dc17c82908253068c63c4125885e442a065c06d00e2236463f87430fea254c0748fb305ce320464986a3095e4462062c10b155d00965dd80330c2a32240658c79024e04a401284a1096612c42558c93191e322c2b5866308c50096012802b00da04ac64780c502d6324c26480e90c1a185464492a702d6324c0958c8f009a2f440928c770b3a019c11a80c504b206648ec875e82d703140958c8f004a032c63c816b19023f5464686151912065463e82590b3a0134226416b8c2a32240ca8c7d0256323c0628025005601347e68bd125263232062c235032a31f430a8c89024a31dc2ce80c5050a097c64940c581ce08d40ca8c7d0c2a32240928c77021a02fc7ca8641191a320442d82e105ba05ac6498c7f0eee17cc0624285846a065463e812518ee167408682e5190a31fc0e683451f81097e2f9875a846b065463e812b191e1854644806d0a4e097c7ca864104b2323464080e710b60b8416e859b192631fc2f98889232608d212fc12518ee476464286151912049463b819518fa019c2ce834504be0a1464981991ea23d8c7b282890bde1024648872d0be24a5463d42898b3a065479c8c7c850b065463e8615191216742f98f390c2a32240ca8c7d0be61a0c0958c8f019631e4019808d011e24e463f8c8b098215ac23186691985097e0ca8c7d0256323c0658c790c2a322401980e704be02340478c7f19160b942b58463192619a42f98cc31271097e0ca8c7d024a31dc033859d1ea23d9412f8c9305ca444212fc615191216742f98236846b032c63c86151912156c2b588751915065611a82e701ce034c0958c8f019631e40368ead032a425a11ac12b191e032c63c8129024e049463b859d021a00c45dd8259050a08d4649860f0332092419d91d91ec108d612f812b191e08d45e886151912009401592830496095c3979138850b097c0958c8f04b2032c63c86151912049463b859d0a4e0a140af828919260a9c645808f0c310a260928c77050a057c0958c8f04b2032c63c8129024e185464480670b3a0094015803100da2eec30781990992092441b80e90e861bcc8ca92a518f50a161428e24846b185411a8c88850b1854644812518ee149c12f812b191e09642ce810d00620a248ec8284854f130492c42898256323c0658c7900da023c64584c10ad6166a142c0671e6e1d947e3833b0fde001c12485e910bd097e0958c8f004a00ac7e68c8c84b30094015806d01d63e5407484bb191904ae12f8c7d0c2a3224012802b00da321412c828501d63e543208c8d19022abc16f8c93025617ac7cf4285990a0a1430a8c89021a049463b8259113a) (q (ReplayFast.packedGroup 6 0x3224001802718fa0b2c0268bd10c820194046919f228a3d442f4882f1ec6030464383c321f241d46458c930ca21aa434640c1808210cc9594083832a03040418c8b011e030c065c0cb1909030e001802718fa0b2c32080831916023c0268bd100ca01d43b287fd192642f43d8806f191212e42f4841d0776030a065c0750006009c63e82cb0c82009403686111e71030664281d101b9020e0378c8921f217a4013806f1912000c642807518fa0b2c3208ec50a4e08e40604075894201d464784a70e7101d63ff8c93019201bc64480030c8214e4946913480e3142c037c02500da01bc064807480df032c0378071190901be065806f191a01345e880030c82009c63e82cb0106065464987290852321c0708129239a322c095c4b70e8d04a6012806d0a4e057c30a40e1804e31f40378c8d010601345e88003059608dc79887430f461fbc0658641004a01b403d80070822149c0b88c77039e03767fa8c8e81970094036807580ea413406540838be6020a065c0dd095612c464580cb191d03760378c8d0006009c63e82cb0c8208cc04140cb80de323425d804d17a2032c21487a6819701bc6468003004e31f4165804d17a21904476808280eb01bc64680750107065464940758006009c63e8c7700de323416586410966082c119406f8806000c0138c7d059601345e8864100da4a4c06e842d094a324c39485e900ea31fc04a82e501d201bc63b91d904b2001603288371ea224543af87431eca00140418161046101d6642802718fa07ac04684a5009a2f44216800305961904032802500da01d47a8875f1eca149c11883450c2901d6252804d17a210b4001802718fa0b2c012806d039a31dc03882310f463cc43a18865000e05c4293908680e3073463b833b1a81009e00182e9009a2f4401382e7192601d4646807125063222038c075191a009c1718c7f058e039c001804d17a201c447b8c87008210cc0704071804e000c03a8c8d05c631fc1638641009a2f4464884370196090c63d90f900e1032e01f829b200a01fa03ac02705c631fc1738c93000619040268bd10252324435180cb18f63d7403a864f0ca21ed46458f632122429464340cb8006009c0948c9100e201345e882e71926190412190f919121a2c21787b91f5d01c60f78003009a2f4401382e318fe0b9c64980e701b201c40128c8b0ca2032c8528c8700c200dc1e183c9191219cc21785eb04862d12094c02705c631fc1738c93000604a4644860b21f204ac6454129804e0b8c63f808d190a0b9c64982c7000619040268bd100ca12cc094813d191642441e284771d46193c33683fd251e01843b18c7b0f56443209ec02705c631fc1738c93000604ae32082e90ca209448f24129804e0b8c63f82c7000601345e88c87008210a4070c641009a2f44128807f18f61d2c14d9002804f01c40368027191a3d04645812901c23222094c027191a01c403684b901d200bc4a98c910c1641f2070c027191a07a40138c8d00060654649844d059e0f04255808f0c8201345e88065004a01b47a887631e9e1f6407084110a9205da070c2cf0c82023c0268bd100ca1d943fe90bd0f62030e16782f30d0a13a42328448804f01c4001864105d201345e8806500da009c64889530d5a03a425083b119124a1464984c90986323c645844d011e21ec6424027804e322400182e9009a2f4494183ab192501d616492a2804f000c0268bd1004a01b43059109191e129c0138c9303f20b3c124825b0676113464190f91916023c3b98128804f000c0268bd104a2098463d400381863234640802700e601d40018c9100da09b41318257190631ec63e80e10e863cc4960908318fe324c2638fb481c301345e88f95004a01b47c5817d0251030e6408ea7004f030c01384ee8187009c644807500da32340618c8b01c231fc04a8fb51f6631f40378c77009a2f448ec890f110103860618c8b191232340018c9102d201d40268bd11e9a3e82061cc8d004e01b404b8fb318fa32247ca8003192201345e880c319260b8407481591909030e16c80c2804f322403a8003004d030e0268bd11f2a4a42013c0e701c2036c648804d17a201b4131825718f631f401f80271926420c3d18f310fde1d0c0628c8d1f9e12dc6478c8b10d645040618c76818b10b49594027809a2f4401f802500da06542648c8d191e3e54207842d02ee0cec01340c18a7e31da03ac0031922098c63d826d190601d463e85e900da0bdc0628c8d025632240608f950942131425f8c8f1916023c6428bc71eca473a095c00300ea31f417b80c5191a01345e88c9104c631ec01f826d190610b495987431e62473c64241299f5a31da060c073018203a2062c5e900da065464985f3191212e443080c1805e107203acf9f000701345e8806d12a6000c2f4807518fa01c4144824b18f6030464485eb1926031416a40c185be01345e883a911c501d6001895300da17b42f78c9319120b8415f40279a6e00fc7934003800601345e8807118fa01bc03a8c77190a0b5c0e68f2b0279000e30b8c9312a6189c0268bd100da03040138c7d0c3e0b640958fb501d231fc001808d1e9632143cf8f650fae20b4123812918ee07341a287ff0845091e0268bd1086a321c82187ff178e323a013c0c10c2e324c4a9804d17a200940368fb3004e3224122824b18f6) (ReplayFast.packedGroup 6 0x3ec859435781f60d5a350c05d10d11a3e0e391fc8d17016c1e2848307f919a616d83ae8cc715ac761465785ca199c865465191e6392a321d1b31d1d190606f863d8cfe384230fca950e4a2a7a21ec4d524060f7421e461b8482091434f46198de636ec1898c9e8c2f19fc84546158b56437a308c2451a61183633f894e8c1708441054603a2b620522fbc5a30c5a17da300c67d073a0be46c445f1826e145a2e5c6cd06260c540cd91508b8f171c65e84bc8b3b0c4c09389348b17162c07485950e35162e2c99060832316440c845878d26428c339867912351526091831c866f148419b453180be49b2185c30b13aa325a0c0c1610301142e02f85211dd6054a25ec303065112ce6f9893c889b3e0c5f1443b8c964612211c6771c2110661c1871a84bf19d412f441587260ee2207c58f0a06436a203c4a509c9100e02383e523ba027a1e4c20710761ef492b85c6804f009c36490b6876314ec8f443ab86062a221d4c69b0e2d0e0e1dc91b50e3106860cd81a103b615b21a5cc6308d231821a3cccf1ae50cde02f8d0d07fd0c2e04c89d51a7e0a846a942f181320a7466342e3879a106a16fc6ef0e350afe21482be85ab12b489142cb818a12948c742bfa152230215bc2830cad0a2632a915d0705098633c8d2684b3046c0e9819c848f03ec11cc057016d0606098835d03021dec1d342378dae33bc3674235958641a45aa4003800621dc11986390c662eb2119c877176216fc43b898a846300d4147829505ca0ada0afc15f0b0e14c2105d0d30bc507e66da812106de0d4a0fbc5e30bce1b2c387833683d70f842e241e987e6101a0cac7f3087505ee7208e1b070236820bbc39b061630141b68f71077105a6266923e82cb00cc011814c82b30564099813513bd05664fe8131150104f604b84c1226d04a650781311545038638783b881bb03746798d6102fe304206ec0dd17fe05f469040dd82f605e462940cf83a64892065c6c50d9a0d4a061c6d322fd020e7d585570dda0d4a03bc5b30b5a193203ad1851c1e095c1dc407383a6078a038c303040e48ec14188cd034e0ca2037c13709e2145a036c6390b95013633c828d0ce1009e2299062804b03fc05a40138d961b0c1a840118cfa0874779400f894e074441b400d821e0d1439b4005894e03c4234855d03161e2c3c387fd0eaa111c003809e80071db45db877d169d00062ce8003019e00040028c890c1a3f2c25392c2800b000c252860c8003000c90d800301d601345e88065004e31dc64281cd00023d447b28f3d106e1d0c06a8011190e001463e834523223ce430081fb00de17a403b8013018a36f4644852720490016002802718ee32140e6804d17a2019400180eb000220dc3a18011190e003401c803f18f607bc00180d3019e03340268bd1004a09242f480371dc20f0c645825119123d24648400d804e31dc64281cd009a2f44032800301d6000441b87430022321c78b817d19061834126807118f50006642802718ee000c067804d17a20094046808f001a003c63f8c8b000231ec0f88bf5190e00443a1876f1e6207ec63e824d190605f459f4011800601345e880c10c1900060478c8b001a009c63b8c850006000463e83450e5a1e7c7988ecd0e8636f49528527253500060018c85000a18340268bd1011a31fc000802718ee03ac748801102fa320c12d9037192100462f4804d17a20044006802718ee073400180eb1f163c743a1833f0fca1fd46418fa304b6324c3478c90800b3214001800518fa01b40398c870c1a00940468c7f03ee023c6458003019e2fd463d808b18f20034000833b004e31dc06a80710e861dbc6de8527216a322444e82a7191d01c60268bd1000603ac06a807f254a01c2039c003243601b4006802718ee0734001860d0676009c63b800301d601345e880730ede05940be8c8300ea1d2c3dc825b19221ab41794075809a03045e84073809a2f443a180c080db009c63b81cd000603ac0268bd100ca20dc3a1806f00da0304643406f8c1a000a036c02718ee07340268bd100ca000c07588370e860cec06a80cf019a00945dd806d19021dcc6418347069601bc63d803f254a2454038cc89086e180a037c1ef1c4501b60838002800b0cec0138c77190a073400180eb01aa01345e8860d020e3204036806f190e42d4644842d000a0004007907710c901be02080c1086624543a1800f1e6208c2036c003004e31dc1158c85039a03ac012806d0a4e1be4437823906b231e42f486cd0626066c0d1857900de14e46c5406f809a2f44001860d004e31dc0758c8921d210b4002856b0469009e00181071902162c293800301d601345e88065004a321416684bd1912009c3a18f83191e12c4226860d254e1d7c00080c4804f32043e9806d004a05bc64282cd06763e0c647844d075d000e001807123b231da001c083191a01d4001802718fa0b2c0268bd10c820094036806f190e010421980c1122a1d0c0078f3104620cec2f88c8480df01bc64483c3018631fc04a8083191a01bc6448073000601b4065841d01d2106c64282e51f49032e0378c89097e322c04780dd083e17a406540dd8006009c63e82cb0c8201345e8806500ea01bc64484bf1916023c3b287db010632342638c930d520bc414c80e7018631fc5dd868d0c9e14d429e922c8187020c646807500de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c8718021073e29ac05e880313e10f460c3809b194d0dfe03b80bb09e60dfc1f083d116ea2cbc45887ae87a30dfc03b8b7516610dfe05d807706f2226c35f82610e7a1a6432f828f004200c43cb430995d227d4571407781761b3436486c50d7e0c24349837f07a2161c3128bcb079a150c03b43d18d8a159c38b437fa4561dcc7578586861331ec1848b2486f31b141e8856720c10c2605d80030c9a13cc1fc8b4307c2369c184837f1cc902ee42c8897161e216405d837911e246944f7437990b21af41f089ff16622d1c27b85a3055a2054407883f11a6189c8c0918506f22ac47028a7293ff2c8c42c8b750d7927d61f08ae515d62bba4f7c01b0dce1c441bd91bc90b30c241e9c7ed169d0c263928721167902ee05d843f0ab21b44373900d08b60f4c36782ff112e0c245868ae1162e2c2c5888b1309ee18a42d18261144a216432e8de11c26160c5558e7d0abd216638990e3073e29a44f78207026e171a184c3091639200e04d818722d10c2621f89f5165a2cc459783090f5e21044018859165527d621f84f70d7a0f844fa8b470b46232415686e3102a2ac441f926f11a527d61f082ad102a20fc40087af185e2cda3cbca2d0e26438c1cf89f50f2e055405e89fe96931c845a44aeb95d611068dd87ae817702ec220889b161f2c5c3928b0e9137226c5decb3116471c94595489b91361af45ba8b1d96461c9458e4b758dce0f845ba8b47055a205441f8dcf11a52dd61568815107e1ebc3928b36966b46ec46946bd96821a463928b34888302ec63d889b07f2000c3268b43164a0f847108da708820e04732444195e21c8c57340bb81761b44373873d228e1a64130828e817731ec35e8c790886193400183f908822d0c0d2869115c6289c0c3809b1b4e36ac6598467017636b2348c4f707c239946d38187177a0dfa221c6ef233111061fc80030c9a2d0c592891b0c9e13dc1f08e651b4e39cc6328dff0882110c16b837f17922dd432f87191cf21bc48838e6f0be63aac72a869086ff2bbc5a78b4706fe1b6c7914bc98e420e7c4fc4bbd8e422bc25bacbc90e251af663d839d0cf20fe45ba86bd0cd61a4c34b80030c9a2f345e4846b08ce2ef45e780ff09d931ee58c8721162d31e65988c778e422cca632ce771ce615746d34b4396861c845a0404d851a3bfc0264c6187ee36e42924c37840e247a4cdc97b040e266a617cb4710b22c4a608c31b061a0532603c01b1d092f8634c871897a31c3c8d4460b8036182a5e5c6931b352f1e08c817095432a840b8434b86962f824acc4291bf925062d3894082b70ef41f2401b80361c8c39289591256056a5e2c57521d92f06252840a9777156c22d4bb78cfa422a059c3a5016619fc16240bf817e01f219fc1490746485c3668334867b0cfc19e8d5091ef23dc6fc47cd8b661a4c66147af8b4618a42e240719072210c3e687af0f8a01c25d6c4fd1d292d8e367838723ed2d561c98fd7083101de37780770d26366c82086248fdb1c8c59d47b38fda282a08ac7b318e604547404b538cd619c417291f68fdb1c9450747b38f661fb46344b3f8e4a2c22579cb0515871c845814ab787622f8a557c5b103de178254fc46910b92a56584863715e12a260498c0695072a0c67080f719ad2a0e07780f11c550a8e3d782a293ff026c000429b853632da4eaca750e4229ca4d8c721168d216e2f8813710b5262e044808f195d159e2b384c107a126163918b9e92df3564445c83f1115259e7498524929f1c845794347999e0d1c650846d1b01139e25486a909cd2216442927d0bc9251603f8763007a000249cc397051a4002496c91b06a10dce261837291c3025447047379f061cdc1d849219b7e32ec14e8dc8921f3dfc37f462b8c563a0a485c6d5204124061c9838891ef0d046b748f59cbe25146f748f382b2259409b898291db340400048e39c5233b414e8e3a91bb1c648da871a91b316cc50943a18742086419c48c7811a0b247a8410b821613ba1c1c79f1f6e23021b6cd8d06da0e0a0f5c3e11afa07aa44ec4c31c31225631685a324052236261845c91130f5c685482185c618922ddc4f90b0a2082100c5bb040113c627887069103458c412487f83b6067a43cc8791db921ee00e91fe90ef024415d48758e060aea437c02b029921b6019802302a921ae030900889e30d6c2788824826721ac4ff813302622a0a435c9b112ce04dc4c241298252273a434c25717de0aea432d1e30a49218616b82d31bb5217e748824905ce19b242dd1630651213e2c78b80909b362c41ac53b213243ea417c5030b1e498c44386f10ebe42642a58d8b0d2635a2416c6c70d821b3447a47ff8b2e44a23fec1a10ae11fee3928b5e887346cc21c47f589b6135c5a945878b66161a334c1d10cd11906211864083f30c5c0fc41fb85ae07ea3f6c42b18c91f6e36a8f028f6b03bc8fa4209872e08223d3c39d24611e8e25489208f43038c8b8479f895624023cdc46705d91e2e08581248efb1294790477b8af622523bac36f22791dce2d9921e8edb03b48f74763807648323afc57521a1091e0dc824684b306c412c475b8cea417a3aac08919510cce32583328e8f03fc926473980d642222c6c5030b191cde18b8d228dbb18dc36e47318726360a397c4b91f011cb641a8eba8e5319ac33884c711b91aae1c9909e8d47) (ReplayFast.packedGroup 6 0xe6c6c68edb0179219e44488669253061c5f948fba4161c62446c83910a246ba443c6ef13e51ed633b890a8e972a841a746358b1e18d2211c0d305ce353a109c1d502e9021e0438c19144e084a1d4c18f05e9084e04380770afa1b542118087073e01dc2be86d50e260ea43408c1903c2077c2ab86f10425117e2cb80e887530e7c03b857d0daa1c4c04388870cf230640d2850d03c2077c27485570a4e1bc45c089290a7242544f988dd0b2e14ec22f88e101d223a415d91c5036209941338003111a0ea46008c7317d231bc634804321610ea6857894507521d2c0008d1b1a261ee43da488d99ea32946c38d851afe304c01e90b0910f0ac40d988e89043326c6a1829f1aa90e0e2ae8382810f208404386e700ee0e7c76d837b08310d1e1a3834b02fa1dfe3bf888708d2119c66e48879c8a11b466f482197c6021a1a5c34b2156119c2368be48eff3384729846b1c8d1d9e310899e8753043c01e807f02f21d9a043c77f00ee021c1d4908f0aae221c36a81490afa20841cf87130cee14845c085971fea125c04b8ec3189202ec1b79268904301dc04383a90afa1b5438fd18b1e290ea61cf857d0daa1c4c33b86d90e3e485c2ab849309021bc40e18bf103c2077c8a191130d9e3be41d491c501d10ea6378859707511c7e1cf857d0daa1c4c27e85010572124c20242b9a286070a043c39f00ee15f436a8713010e1a042ab86f1104207840ef82138e361c642cb869901d102b61cf8966810f1dfc03b80ad04260e7c2be86d50e2619e404384fd1c3a155c2c78bf124c6363438f888c810f01dc056851b015a084c15c855705f21dd41cf871b0b2e021c05d8821a2a62412043c1df03c201dc0a0812d073e15f436a87130cf20d6c04380e90f42471415d800304061a84410926922de16845a185c713a90ae612380ad8efe0e7c03b857d0daa1c4c33c82b900ee15f40568a2d0a4902b603b857d073e1b6405681c323c6450a056c213073e01dc36a80ad07fa259c8f04213873e01dc2be86d50e2619e447d877f042523ee0a482b98afa155c5f89263098623ea109c07702920e7c2be82b90386074c8a191130426336215cc07702920e7c2be86d50e260ae48644a458d262cda516c4fb0aad28a60a48f068217113c085496fa3c20ff2465c6931d351c7e0a381410daa49a41e685570a96232c3068f2d01c6039434f871e820709e413a8055020520865748af112de2bb2112c6c90d9a2082109cf5f029215f436a8e9f044a084c8d1801a80ef01dc60c8859144f0dec4f84a2594de1c94539493785fa24da4ffc7211675259e3798378923b15a40ce831b1239006e00d896691c3006c47049f580362a224f9c01b16a91a8600d86a091bb006c46e46ab80361aaa394c01b0e5127c600d91b88b97006c2e5458b8036162a20cc01b0831082e00d820a827b006c09e45f5803617d2465c01b119508de00d823693df006c7a0499b8036388a4cbc01b17e925a600d8968930f006c5fb497b803635d24b5c01b21a5257e00d8c3a926f006c7e4492b803648e247cc01b23cd23c600d907291df006c86e42f580360bd2464c01b126d22c600d91b49137006c522458d80361632440c01b1dc1213600d8d96827f006c09f4823803633ba407c01b18191aee00d86ba9007006c60447978036427a1fac01b07e91dce00d88ee8e83006c7da46fd803644e235fc01b21751af600d8fcc81d3006c0744037803600da352c01b1d2518362dc916e8847183421180de8cbf163c5f146358de2213203bc077109e1542315c725164d161e33f8d268abf0d8c1af8986897b482438c44018b6646b203bcb1d10b201dc20084bd168113c61cf857f1f3112f65988aef097a28bc373899f0a8629cc1818135040e13c419486270f86171c40b85a50b4645645a58b4716521a4c84a45438036240c37383770736106225ec6d11d3e27dc40e899e8803150c42c840108821a4425e8a6d1452265c1818135040e0ca43e0883f127a157a25ec07710b2150c20084410b0e18ac25e881d09e518ae00d86e7073e32e420c46218e4a266225ec96b12f6257c4cd8137110212f22c3c37b10b1110622088588abf225c597444186ee0e6c22045458e4a2ab22a1c859073a0dec22044f38e4a27ca220c01b0dce1c9447c841888031c9457342a3854635621f0c6ef1b1a0dbc310837f9db218421bcc01b06de10621b6c7210fd905de3798176861309143b942a38546210a03bc077161d02ee00d91bc80ef2ef435e80bb00ee2c7422283e109ee0ab440a880f10aa3c2432991770abd01de35e807701762c8458a8897169611045a240bb817631ea05ec01b0de60db205dcb2500ee02ec37780bd16860f841bc8b3116962d3c27b85a506121bf441188c904060bfc1818edf14e50c2622283e106110de663b807716860de431a924486f30f841bc84450e7e10043528d3c86f31c845a643098e82151420040bd95da2ba45728aef15e213dc31a919a81772d0c1f080bb16622d2c5a78b4709ee18aa03bcb0f163a2ef435e83e100ee02f40c284f7055a203c784892b0ac102f62218c7b164a000c5a180bb07c22cc459a8b4681772d241f087af237631da03bc443161e02ec364807706f202f43868671012a19ac34b89ee817b01dc18480bb06f21afc44d837f16362c7c130873d144e1a6432f9133051e)) (q (ReplayFast.packedGroup 6 0x2d2e02f83fe969317b460d4365a01e0d943e5874920b2332c2198cd085a30b4416c8c3c966f36c465f829f1bb525664ac8b36968f1c843918ba685c718241714b4581a6038c0f14b43822a01da5a0ca570e4a293a59dd25f139d2ce66108c25084a307a59bcc3118561094616495992b210cc2168dfa92b325647014b35807a00ec0004487988210946214115890e0452598c17d165a296a597c36b0f961d2403d905901ea33a42148ce6965b10cc2148d7a965705fc0be91ec964f017c030833896433ea475a814b067122be5858b208ca319444578d6718a52c962908ae987d62ba2591c3f109d1242e33d890a9643315472c842d1c9d0dde1bb839b17c60ee40838eac8b6f1c9456745b58d9616d42db8a2b94560cd258fd107226a378258ed1e90e352c6e26a8b5e915f22bc2128c4c962f0b8434f4b158bb61a94419453180be14c4019814e96272ed43928ba896233b4c7ec47af9afa1eba319c96b101e2ee210acd1507e218ca00dc8a31a2a0fc42bd867b1b6e351c02c801b042a02d406a80ff08c63bba10bc4fd042e0f142b842e785ce1c62587c67d0da62282586c0f500f92bbe1f88bc495db178c7794ae989ce0cd210bc4fd042e188a572c5ab0fb52b8e19f8f5f07de04fa535c8a321be28b60a3814112d5262e1668bf885970ef416549419df2358a479c8f302b226ba49dc4db16ad117e2cc845e924f0af41628e912261242686f8d1515ca228a477c57d23950f3e3ff83ce89cf1b3449340f781ee139a1fac77b07e922de1ae893a809b0e5c02647ff8de21ffa3bdc5af15d913fe045898a80eb13fc3bd406986e201d2006c069001921a62ad8e708b970c5c2e542f181c646fa165c42d05950afe02082be85d30ba4178400583960012416c1cd24811f467eb88ee828b1b844a0413f827e0512310ce491c9e109472c43a1a1fe05cc18890e084330dd41d0814b0fa20be4484882d04322fbc51643a38c8e22da112c6c50449086617c862106ea08641d1814b105a21a407d80b6921308647a18bef105b471c10c8273010a3ad448480d3105929761ef83dd134528b610c8aef121126c634d80ba934f436413a44f38dde0dd448b84f287470e8c5fe498d94561aec19c4927861e28ac0f4882285670acc882491d8e4228b2472c57b1da91fb61808aa68c7704c48e046398dbe2972319c6c915c625aa0c8c1910a062d847e841458746421419c81451045021e18380868c5f269c15e436d826e371a0d6c36d035a26c431787ec86db06b4319863b14d50b0607d82c0835b06b41b645d38cfe242a081c103116d0a960ed891c83ef16ac57441ad8c72004431c8aeb03ee189c31c8aeb0b562ba431d82a501be0de43918a4d15a62d642e989c11412026c0d681850e611eb652f836313190a9631c8aeb054a07de4a981f7124e3c4c352c3ef061e28aa152c9530d4a189c31c8aeb0b562ba431d83790e4629345698ba716b22c0c2e98a2f13822824141893b01361f040d687ad030a061c1528b8d040613f42ba903e890f23942438c5f0862319a585cd1718a610bc7254aef810a09f2536c05f029d26163918a968d4b1bbc16f91c50e32078434d81d701d118e631d863913090de64a9862714da1b4c379837915de16b433a875b22ca0fdc40786cf1eb21a92577caef0de6189c47d871901a60904170836f13992bbe53680138da6004a576c3ed24cd0de61bc85df8df615521e3c66d1fce1a5c22d437994da254c31383c715d60de41fb83ef101e2ee42ea85de95d71bec2ac45df86de29a484a861b02050de6379895306f229b431385e70bbe1b2c2d789530bc61bcc0b6919495d30fc493343798e1e0de24cdc58f213507de11081f68a0314042f143c78df21b4c4a986270b5a19d4448875b15c2489c7ac85e3132e266c1e3831316a5178e1118211006d07de4a986270bc607dc572c5af0b6228aa571c141242d2b8636985ad17b9269e6d282c092e70fdc4b5496392c6269c04d89728a9713ec2a541918a0606420ffc1ff0cdd2ac627e85750ffa046c2b84aab9846426493541698626037c6da89dd18a205a2544c6d509fa1b3a539c0510a4928ae0a58a2a93ef13f44fb4a6d91121cde31c807680270dbc12286f71b1a1844009873694d71c8c5d14a699b1a13247094a458626327c6da4a2f952e0d8c4e04a2d8e462822494c9291db928ae0a18036944f3eac1ac4a258992261a34ec69d0d3603a24fbc6d51de2407a4a2c1410035240e1b78db2919b0b3400748898e4226121aac11906a920f61cb90cc8fa30c341ba91c68d230be48988d068c430dd41d04391862607740ed839106b1172662883588a870f3476540bd87261bcc6c680bd1c2511062d287cf0fa220f43d688550b9223342358658817b48cc4ee408785063072031c6d500c501de05e807710b2021c22089f7133e150c53981810a9a2ca22a1c8590882150a279c39b08311106310807710b2153422080bd09e61c945378181164d15161bd89f289e7021c27940bd8a8a02f442c86e7010e240c5a089f7133e2ac4539813106e2384c8c289f30832189c577839d145e081c2e385a50b462d2c3498b468a8b02f403b88590dce021c34884f30a8a0dc46c68e13230a27cc76d862708320e74512872513322b9c5158131040e171c2d285a3148a2ce205ec07710b202f42a28ab0817b) (ReplayFast.packedGroup 6 0x16d40ee88e08473021c932825f0b5a2bac1fb83ef101e08e231ac39f1141159637c90f321cd08e63798a8883231bcc20c408782160d9493080870cfa18d48458564810f18d411c81910aca0e7c2be80df0dbe042c30e86d3204e1c843918b4716b22c0c5c68a4d088a0a0c389866f0f420e8c5d185a7010e19644158d0a8f433f942eb8e268cdf1e8414941918c6a08e437d81910aad159630e810b204e1c8437d866f0e46447c68f4239a4ca19d431a86d3073e22843898063047207840ef81b50566159453f47db874a2c3a2aac7210aa91e4e3908a4c8e5b04dc3598c4b0dfd1b5e36d86df159d1aee7698d790d7d19be180835f0cde0c92339c721130a49841af91a710e624743de835f0df643d468f466f9e1a469a31ac10b0c3a18d41b291a68c6b247443987bd021618d2336c96d02622842335c8730f7a247431ac7230e4249844e088b7152d0d96391872124c20d7c54b42398cea097c2d690511dd617f434c8365051e2d8210fc21f0472034c14b45c98b92440230ec627112206b2309c1cf0e5917f63368925051e039c70c45f58bfa184c5a145ef8de623ea2f6c6f301c623ea2dcc0e508b916d60688d4a8b2343e483a866e8b1b1c845ac4579911a3562159c6990d2e03a20c8c6f117e2163c0c8405980b20aca2b8cad70e4a2b322aac723149911be2378b4e897b451c25e4531a2a641b21c2c385218209fc21f8fe68a5f2e943928bb28a131c9455344f3967e2c1200dcaef0035139e51f809b16a1121e3fd8b5a88eb1e84899445b9b2219cc24344598a06358a22ac4091abd104e26b893a880b026c23a43cd8ce219ac34c91328743117c71941919ad206421cdc4fb10c90e56283894085cf0b9c1244377a0ca1c6a1bace9b0e310d9601180210d321a5c147845b0ce103163c9819e816b09841b240259a8e015c01280b5092a0354682403f807e03121b3c6f10aa90cfe4768cfe8287301c0a1803686731bcc1208350866b009424a43338aea18d2188c6ef06210cb67cb831e84d709ac43a43118b66445c48d861c861f0c2c0bc8bd88587148429842bd9ab612720cbc1970af2142422c8570846316e40a1c2310285088662e8e6b085a39a210fc2c30579086645c828311d5083e746836683ff107483a90f901ce07fa0bbc0330aea11643fe414b8de21a5c297414388a2418a085c37502163f74085839b1eb60ce2085c17702160dd41cd90c68217050c199810b06ea050c5718558828717bc1ca814302960dd410c82630ab21bac383414b82160dd410c839b0afa052419f8a29066a2c9c1d083fd078a0bdc17e83110566163415c414386ea042c84286c7072a2372085c37702ee1564085814b043213ec1ba839b0dae245c592853d080a050c107821f0d420cb41e6421f86ea0e6c484864d07720bdc187420f882e16d2085c14b06ea08641cd8917164a10140a184f30216088435d864d07720bdc17e8b431f363ac40b789ef0a961b0c88d410b87360dd448b8b25043213ec41989090d96139c03b864d07aa0ee40858114829705dc1bb8559122e115410c839b06ea052c107821f0bda104c29e80ba8297086422a891706ea0e6c19c883302961b1c4118413017511562ac85f50bde0bdc27483750736115418782210b220cd403b8995022916461cd8375122e2662187c83304f20c3c1244455843213ec17e82f7122e0e6c131864d1d920ce44198b1502961b1c365851f04be208c88d856308aa20d407485910a9517d648b837504320e6c2fa84170ab216d62da87db06220c3c4c645f58ab2245c2f7837504320e6c2da87db06220c3c4c680230bea092c13188f08beb0e6c48b821906ea16d43ed8311061e263401186f50bde13a419c8521074601dc08a8257136217d24ccc6c70831189633c8ed48bdf0dd42f745f58dea17d431242bf9bfa381c15f8e028ac7158c0198460932b14848e4431f932a0c7c21484331ccd26567318c57085a3982467c41d02290d061a08c128f970d1470446a5a1f241d449244e189c234ac2148d2e8ce710cc2168e30845f08bc5ff465d9a664a0469445238b661f6a26ac49521f20452269c03307fd0e867af814915d10d9e5a78b1909b22cf210cc37504310d964cf899509b226621a0cd87086635da18fcc59084a316a10cc551073608640808b208433155c10c918085a31c9456f4219843215441cd84d30a420ce2130c4d51382135c4d242198aae08642a8839b063e1bec44b8333246e134c60288331d920ce41d089170d9a1b2c187814b0a3e13a42f683b904c240c412b82b5202e0d04168807686833b1433942d187aa194422789590cba0d941a08b3905a20d9c69644d38736098c1dc447b96aa30a2227ca5b165a134a1cac3950b9908661cd85510f9620cc1878339029608646028ec90b9a17b422786a50a460fac467444f873615443e58833061e0ce40a58219180a3b242e685ed0d961b1c36686d70aae147c389847b06663c543408497089e02ea269c4d3181d11ee2748fd908f612e41ea436592b22cc41b247cb8aae17bc13191808bdf0e6c1dc4219843215422f6c8231455135626a84db13510dae2bd849c86cb0dac3e5874906ca2cbc82c8b4c8bd717ac2f685ef1ca117ae6f385eb1be12d265a48c2d0bd630d25b0c25f11023f9a339d1350ce52d566f3842d1bd52d3602083411939))) (q (q (ReplayFast.packedGroup 6 0xc2e528817d138908061008725137506be77e81ae85e70e740c842bd857a13a2000c00111da0a8468740e190461142034c86500d20384836422f84a2095c35840e180d2225c06d80d924ea01a404b802b012a0d6c8c2844d16d20d3c070867082872764098897880d302b403481430ff6225c2ac41f58c2243c42a3882e828702b4179833900d2156417992211c260acc08480fb020203ac1ad81910e16363453489370d321be452280c50eea01a408581510a4e21942df833b230a01dc29c85330a7647dc0fa90e7069e0c5c128831f02860fe4270822e8287193c232814300720c2a18fc8f312ba1c94187897f180626aa185c35b0002274405087531e7a1f241b480dd16562fac6fb8bec85e701a42a842399b3224f20afcaa11df205c208ac3690f8e3cca034c069022a153437688970daa08e2070c25701c101a608a815f06260e4c034415f8c9e0d6c08a86ed0a9a15548c28627112e1b5408588650b7e0cec05687751c2629a46c68191163e01dc34c8711051e0fcc0bb84d113ee020c2c5893709d203ac08080fb02be2f1c4ca8b69063e116c227811f059a07341d787d50fae1f243db836907d60bca0afc4e909fa16fc03b8b1f178a0f5c8f183fd089a066c3fe80390eaa10fc0af89d106162f641878fbd016a368c49081cd0641057e90e84e9081e08045268a5502be28f2207c0b512da2f4c4ba43f39b1a29a475e407582ca01d208ac115015a1fec37b8d8d0c220cce29d882e822b0d6c0568333081e17ec08a9221022a03942078ebd1b19045620785bf0b661dd47098a691b1a166c11886990566193429d8101021204541f989688b6719dc2bd86d502161bdc2d9861115421cdc1f98b451da6078c35f8109093d0cce19992210aad0cce19980ad06b617dc2fdc3930c3117de1ad88650666166c2fb84fb0df21b542df820f0a5e121c89e8d8d032201dc29d870f17a62da421f8b528bef1be4122861116de3e0c6c6459b94d2166c6c644d18b2a3632199c0ad0666155a228cb7f212508e647d85ed047105f65ec817d0615105e0a387ac810713f485b859524ee020a1f5c19b02e21d5490e8201066e116c18f844f16620b340e68b3917b23c647fd84d1120d08061ad80dd09b62cac26b8bd9146107d618a823d03ea451c10043d58b66105c22883eb07a90d4639289c885b31b341a8415f88121b842d188d31072210440d88450fe6057c2fb85fb1d160b64254868d09ba32d2321c3dd0c86225240cc31702322062038c20700e10dae2d185c6841f083c5d58b1b169d0cd62bd833506d5219e2bf81c290cb042c81383630e461c844e04819848a20621c8c283072248ea39bc4fb0daa2f7439b897a90771b0474f411580ee045487c849724421afa39bc14d00e91b5e37d864c8d63025443b4555862a08f41a844d59ef21d8a200c693179614e420043c9821601b62aa806c874316fc03b406d86ca01b21ccc6f109f60e82036c06d079215fc57586d523160e62211c64d09a90e660368aeb0daa0f2432085cd0df616fc0f088d50de213ec84a871b1a8a15a422f91c50c9a108a0b1c39f0732058c38d8a250e310ea61d489388793409c2c686b10e461c848d3887307921ef441d806d0df639345268d1f24c215f403183010cf22e9c2d288670e7d01b6085806c881f103c2ab406d86ca01b42aac5bf0e6d0c46349831080db042c03688650daa15ec8c58555204e1c843919261130229322aac06d0aaa19fc43286d511c915564329027168e01b42bd86d50cee367c2aa82070e461b5a432d0270df624743968d1e80db16fc085806c906b00cc0ce406d80da1636391858c80e301c46ac406d8e6e0d9403647ed80ba40b40a6479386061fb2335d0331e7d01b603b85c104060f74445806c843f087c8d843338666163c5e545c1810e222404387370e4617043ba810b0f2641e433591a68f27042c78045c1810e1cdc2e046d78e422c0c3588365121d170639185c10e96488c1b191a710e60f243c945c18e961c8c36b836f0de627cc390891d13820d8c2e081311492288436d88788daf1b5c83c86ff10e61ef41e489d712e222dc50d474b8216409a2e0c20706c604c41e4832b10e61f0437f883f0b8108e63798d8d105e384c1b78699048208e43a5482f86de09143088b6f25691eb602a8bc48e131eb41b091eb0f591b262df86c88d772d1c589417789fa05da10bc575042d0d6601083588c1f1b547d8460b8e222f422e4c575105d108e17084228ad3042c80f400d80920032220c46510d102f605e8db48723081c2204359805a182a129c25306b10a2e5348d8d1c261bcc1ce925117b627741898db507220a2c2b482f50d76482c16287090c1e0e2c19c85c890670a3410488d687530a3402688e9107a130c1d4482b997a23fa364c3dd00ed19be9348dc287170c4c513838a843f015c10f43338aea0ccc2c7899b1ed627ec67d4633a4ca097c570810283bb1b24516921682070fdc1f78632810f0774043866f0de6384c170810324150ae62be801f028e0ae2081c36f0c8e0914081482383aa0d3a337c087104619bc3239204904719bc90781dd010e1fee37986588f432dbc95a834e8cdf0dbc04346599c262d1490543398b1e363211cc36f0d861b2c19c88fa83bb08e404385ad15d6097c1f7926507ee203c5dc836f0de6384c6c683c706a6) (ReplayFast.packedGroup 6 0x37ac253856509a214b4404856b9ec61d8a27ac1091bd6129c27a88090abf3d8c2af4565820e377a2afc4d101f632fc3b185048aab03046f244f589a204246f580eb09c611a42338cbf1bca03f46ef82cf09e9152603f854781f632fa296c4d1021237ac07584e308ca3abc26881091bd62f0c07b92ab1be237bc30289fb08b2476a03fc1091bd637b425384d101d60354044807f1a92019c0e788370eca201441884e308ca11b42348de51bd23abc2ad85890a4e42d203fc1091bd637b425384d101d6035406980cd020211cc6148ddf007601fc5ef874d08da20346f280f709eb4aac6f8816b1bdd1386614803b021237ac253924709a304246f584d11bde10dc28244d189c2042406a84f50c0a040426844f589c2035427a852d1bca3aa430487168a5b04246f584330a0b040461444f5821237ac27080d5208614e46f2841b0866008c75b8c2889c30424080847a89af0da46ed44d38a763522268cc291bd611ec2198ea91bc912c644b8b6c847708ec17343f58ef6178c1fa43a58cfa1b4c10e84b124320e7417c83a48963192c1ce890b0ab10e963898491058908264078fa6822b0e9408a404d809a08245f344a3826206bc45b443d887a05fc0f5447980d20c621a0c56b1f850cfe1df846b05aa1abc04f423d8a4244b20b9c33b02c21c1419f823d1476107c903803302e60d0219fc2130e0a35fa187ca970c522a42000c30f00020cfa22dc021240111360469056867b48d419e88f680db2b7c0368ad6869f25ac93340b182164994065834f24ca0dbc08580b0869f10ec33a85ad24ca1b4c085838f01961be4570844d0bc614145a992650cea10ec08580cb089a178c651825106de0d3c0859265019614ec6c6444d8c6615621c7c39306260e3c4b3442b873e0452207c40f085601a42af806915660d744d0442b881e042c4ea44138cfe249a207c4070c9601da203c35b23010f4e1e983ff8dce0fac03b42c386e20b0a1f9c62b16510fae32590c2875f0a0c8728edc875310b41cbcb3500f9094e36186cb04a62da20b8c171109a05ba1c0c1f30a910a4e06f829286ff037c7bb436983e2042c1144355872e0ea44194353840e042c530434d8c0a44d2190c0ef118d0c7e251846710f90c5e01e90ac862b109420342d98fba137a160c76f0fca14ac258927b0f11095e23c8a8e84ab075c5f14245886e10ac62c4241803e134a11ec421083e035474b422f82ca0534407835483d3441c89a871683233ddc4d3415f8de61e846c640d99146021a065c0270876155a01cc6c505b1009e1b780690de6384c6c68a6900ee1e844178421004e095c12a878b115d009e1b786f313e61dd46c687a1123609044178a6908420644388870b0aaa01dc16180691d7a075c35e86bf244a2a0c3288b0b115e47cc01380cb06a616742e5803900be0364117895d03d2057a117c06906762f646638821061e3ef4656415f82be19b44e9415f82be28f45268a550c8629420afc4d70e4a03744b840279f56057c0b8802723c508666f384b11bd9057e1a6815e82fb3ad40978a7281b334746888cf90702340a041c21912ad01a60be86f7010601a412286471cb603646c6833906fd036606d80d901ae03346d7861082fb020c034926501b6036493a4069821601a4041889f01b6033404b8091005e00ac00e88c506c6252c0be854d09de24640a983ff092e04d432e890c82fb020c00e80cd00d2227c1b1894b1d6a461406d80d901ae0d6c6d7845101220254117825104ae05f445940838216020a08ac6d3022905de33e825f236102ce160862e816302c417c821d0c02353433e8691047a090405985590c6623bc14b40b38cfa08743488241047a0be43008d4d0ab23114300821d0df218cc0bb8297020629141238bc48163087417c86011a9a19f4348823d0482156462280b1043a0be405986f917f618cc0bb814c86171b4474f41f98cfa1b4c76a41778c0207e414b408386b60bcc04140ad84d21792041c177010602b44ff41778e46020e0418177015a2cf20fac2c30cb105de056808321a902b60fa8177015a28ba0fac72302ef02b40418aa306160ce4056808302ee01a45d8835b170e2de46c682c303ea160c60a88bb176505de19c80ad010601a45d8835b02ed0c2e04180ad06160d6c5cc86d30de606444f982c303ea1c3c3888b09141e0fcc4e78659103a16b45708b790c1e13ec18a8c610ee62d4a185c06917610b0e1cf8190815b1c843928083153201a45d086d306b60b0c37c81911b1a27cc056833903ea1c3c2c18b051416270c32c8b8f030e04c42d685650d9a3c3c5a9878d087e207a161c06917420d6c5c1817716e613d46c680ad03ea160c5058ba50a5a04dc6ee417787e61bcc4f980ad03ea05dc32c42018c8e16ac3bd903c83eb3634379864703e907764b981dc82ef13f42ba86750b5a2a240bb8c61101d020e44b8083230a09441ad8b7f089a0d3a08ac57f1fc1020e1ad81911b1a442421d8e1307260e7c37686d100d2196432786990106153422f85330a76182c4d682fd01f604048fb830b13a21c9452340839c261a64327843b00ee29a46c68393073e1c4437686fb00d20d6c19d85550aa20fcc14784d10b1613f4041892b03321afc075810104021494847910306a60c2c227831707d6104c08a89631961080621d807700d20b0c8f1844d0402)) (q (ReplayFast.packedGroup 6 0x14fc0634017997e03c401b846d002e109421984311bce30a46f782691d6a09bc6d880231bbe0a8402284cf0eae37c43dc82cf05dd005e65f846d008e0f5c265801701aa00fc06080971bd2125c1df83e502161434015801d117a054c09a8d08818330a4236804701e202840608bdf0e9a20348c3403f802e30a465f87e3007d035600b8c291bbe32fc2b5846d0ea61fe4404885d008a1e8c14c829d1b6237c46ed81f10cae0b941488de90c9e0bb2063c5ff083d005e65f80c70046014c0288db11a1203546f785c308da011c07c87950fc20cbc00b83e881f31d4c5d780cf834a069c0678d9281ef25446a440d588da011c1378ddf008a1d4c3ac8f4f0fc220343d18df1099e379c0ad877d0a1a196a063c0371d69028625484a71be222c46f64017802e04d4106409d88da100a046c33f1bd101fe044828f081a0a646f8809d05b63cd201fc74d0ec500de01b8ded01ee035406880d30d7e041c65f8ddf00fe34242af8785007e0a6414e82e31bb6364c0e581fd051e069c0889022807f157c3a980d101a6035435f8cbf020230a401d803f021237ac0758fed153e02846f28de908ca386203fc03f006e37b412c8d93039603e201fc55b007e01fc6c980fb197e069c6848101020e023402e8272811b03dc2ad803f00fe364c07d8cbf034e342408e80370c46055203fc54701ee00fc0d2812701a2066c1c38ddb011a378c43080371bda074428281091bd600dc6f684a709a200ec31f403f821237ac01b8ded01ee134407580fb197e022408081071852377c032803b00fe00fc6f380c701fa35240b891f91b260b8c04e8de3119a1d3a0b8c56b0f0903f6091853f12a1031e01b8ded03a2378a03fc10101f632fc01b8ded01f2031c03f84e11bce05c46f440f9821237ac01b8ded094e03ec65f8101020e377c6f182cd01f903361e28de8806f03e407b86cb0d8e03445e181011852065c6f28037154235240bc8d090a42154201bc1971bca033406a80d30dfa377c06886bf197e040461480f70d8e1b3426881091bd62f0c3b687431ed20b2423284691bd20f141a0912f1b26193c0f98863034e342408e805f006e1a840fe8db1221a376a0f9c0f701a6033414c82a1053a36c46ed81f300c2200c14742c989a21db43a28751007603dc36386cd01d6034c0668bc3229e011404f8299053a0b8c6d881a51bb6364c0f980610ad20a3c0d3880307de0c344368d08832f033406a80d30dfa377c06886bf197e040461480f70d8e1b3426881091bd603ac5e1846d0596364c0cb8a71229e069c14c82a11a1236c408e805d0d4215a41dd85bf0685065e06880d301aa1afc65f81011852033437e8ddf01f203dc36586c70d9a2f0c5508d4902f234242da811d05920a64150829d1b62376c0f986a11dc60a3c0cb837e859304246f5846d05910b2e06880d301aa1afc65f81091bd611b406686fd1bbe040461480f905c621743a787dd0b6a0a9c2ad82ca85c703dc36586c70d9a034c5e18299053a0b8a165c4df1bd103e6080852701f237940848deb185214e46f38041059503e60848deb01f212948218de685c72d8c6ed4155834a042c0aa40fd985200ec04484d101d6245207ccde3019a035406986fd1bbe0b3407d8cbf020230a401d808909a203ac29d8d49039a245207bc10101f632fc07e8de7185203dc0848deb094a134407580f90ec50a1e293877c81f346243a640f781f630a465f84d10ad603e40848deb019a035406986fd1bbe134440480f7044b13641e940f788ca03ec65f81091bd603e42348de90ace13445e180f71be227ec64c40fd8aca03e40848deb1786035407e8def09a21ab41e940fd8a720b8c88340f9821237ac06a80d101a62f0c6f684a701f2040435f8107185232fc6ef803f1bce03f41438321069a108411285fe864314f429a8542850f13440848deb01d637bc3b186ad223903f607c803f1bce034406980d5021237ac35f8cbf17861194234846d1bd237946b490b511b243e201fc0d101a603540848deb1bda1afc65f8101185200ec0838ddf09a20a1c6f4832109b200fc6f882cf1f1a37ac2368de51bbe0a64150829d1b62376c03080fc86430a1c6f480d101a603540848deb0d7e32fc0808c29020e377c253832105320a8414e8db11bb6195c8658df10c9e0b3c35488df2056202a190c0d101a6035435f8cbf020230a4164c4d109aa2172143c1091bd6041c6ef80d101a6035435f8cbf020230a425384d1078211a41438a9f0ea61d3c7a787dd118216142234287821237ac23484d101a60a64150829d1b62376c865864f089215ac3fc40f99bda03e46f380fb197e04040b884e11bd105c60808c29007614b40848deb094e13445ef803f820e377c0808c29011201ac0848deb094e134407580d501a203345e1846508da15544fd8de51bb60f1470c82c908ba193c14387a91ea61eac7b18f7d1bb200fc0e58d4900c2364c0908170850f0a74164806b050e44340f28db1132e15ac19081cb039e364c0908d488aab11942368373078a3792296cdf10a5a15922a4c55b1c3114b6044806b021237ac26880eb059e03dc40284f5801e378a07ed01906d100fe614803f1b6103e60848deb1bda129c2a484f51bd20f2c2c48cbf01f203f46148ddf059e0b242968df11bb620241b98f63090615522c4cded0a92141427a8de90212) (ReplayFast.packedGroup 6 0x30a40028080802f1324074400ba14e1a3a003c00b000a00dc0038de51ef630a42a88527002e37ac17d87430fca1dbc3be8de70a7e35243478d93036201ca00bc08d0016154429380071bca00dc7bd8c2900822f0c7538de7002e1d0c3f2904f1182128410c8de909d6075c6fa8256802f001400b408d806e3dec0038de5006e0234660803b9d4e37aa003c00b0aa200dc0978007000a13a405a8dea800f03340058c29000e37ac245805f022e44b2003c0050076379c2938bd71d9a03d421684a5019a017c0058007029e1fbc0dc874d0eda32fa003c465019a00ec6f3805f00160014460840b1bd20eec00390f7090222045a5807d197e16c43a280af0ea2364c04f868f034a3acc6a440cd819a002c1208559006e2f0c3758f7b023e173c2ea8278819b002c2a8403b80be002c5e1900707860fec232803b1b2603345368031021a047408c8d4901aa16ac61c811f0dd2153a06ac1c70786001487c841f083a375480d86a51bd2149c07384a11bda1a3c2ae87710f061fdc0c6844b06fa0a5c49740cd8016017c1e183fb200e15fc664800b00be401c1e183fb022a19ec0028037178603347bd8c2901aa21ac2ea8def023e3b4407284b9097e131c3948deb01be064421b892f1339035601b8f7b0016017c80380d50b9e09e206ac05f200e0f0c1fd867b1786047c2f086090a7a107a066c00b00be401c1e1813f02a500ee005805f200e024c08d896b07860fec33d803b0afe06dc576849a8077017c80383c307f619ec01d40af823606c401dc10b1109002e00584650075002e0058deb0a423794046850d000a00dc7bd8c2900820bec3a287df07420fa2046c03708663dec614403b801637ac00280b4801713a4232850d000a41ec2908c291bca01040058de71982056c3f1874d002f1db403e8cbf01e6412c6ef400b89723f62002c037000a37ac00b81a5019a06c40dd81bd1b2603546f2800b197e02bc614803b01da00146f580371d6213bc6f684b7011903560858521066e142c2ac867b206103360578c291a1205e46a480051bd6002c01b8bc300570e7c01584e90242219a057c00b000a37ac01b8bc320f600e6752801f002e00ae75884ef1f3613a41cf84b70afe070c32081a30ebe308c2a840179f36078a005c0051bd6005c01580af00163a94614400b800a37ac015847d1bd2123c23280170366364c0dc8d09022207040d28bc302f2352403380c7076a37b46f18ddf095a157416680f3001500ae00284e91bd5005e01b81e3010a30a403280051bd61d1c6f281c503a6075c0ea8d931bda378c6a4808b02f2342482582471bbe119423e80f3059a37a41df84ad0eba0b52002c0050056005c01c8c290f320be47724039805600dc0f18017000a07546a481791dca412c68440178056005c6f3806b000a00dc0f181c503a6075c6c98ded1bc6022c01c879920b60a644c58dde807300dc01581e303aa35240028bc3185205e4684871f048d00ae00b8de7094a01ac00284cb034a06e40d981c11a12364c088802b185211ec07a8179007a35240ea8067007e37941de80c71bda378c066840b0a4e05d401c80e10a4a154a066c08b0fce3d3c3c18f511eda062c1638df10aba1afc2618de8818f14ec0af83b080cf07246f1403f985203d40458bc3007e0ed46f18ddf059a18fa01fc05b006e3f142498db122920ad41588ddf23be376a015c0850009005e0028085000a132c5e18c29002e00ac68482471e2a19fc01f84851da900fe78a80570372091c85c8fdb0a3e3b947aa9052805730a400b8de502f235240ea853f01fa25440198175007210cc20f90ef00ed005e0028bc30786005c68481791a92075429f80fd208605d47d580391d8a28ec4418ded1b2615cc6f485ff0aba37bc1bc84370e0e2cca00bc2471e2a12443f840059786005c6f2802b1a92001406b80e5018e30a40bc8d0900be148401f83c3216a2d2c768841d0a6a16ac11b811f047900fe00b8de50056031c6a4800503a6364c6f181d71bda00fc06b80a101ca32fc07884cb1bce11ec29580671bd20f141f9913f0c9e1ce46ed86672021031e00b8ff31bc9019e2348382800b00fc0158d49178600dc00b8de5025e30a40bc8d091bc607340338cbf01e2078c0d281b10932364c08980c71bda129c00287351bd2376c33082dd05560a4a063c0f1011200dc8218de7094a1cd46ed82dd11c204f46f88de905b63cd4892407f97c60d9c38d402b8056011e2ab81d508a205d2015c53f197e07540238f2d1a12010c84e8d93034e00fc0b7802b0142007c29380f1099600dc6f3806b00fe37a48588eb508f501fe0ea8f2d1a12010c84e8d93034e05bc0868033003e00c46f181c90e6a376c16e86ab00fd030617084c31fa5011e65f80171bca00fc02380c1034a3424021852701e202242658037025e30a4032853f0a6e14ec6f3847b1bda08648588de9012e0f140638de3041207444308061106e2cdc89040c7834a32fc68480430df22f0c16e91471bc622640e8807e8183075479d4047802e37940858119047900fe00b8de51fe600fa022c0f11ee6027a01fc0171bca09ec13985db00c230a401f810b197e00dc19b8d0902f235240ea804508ca11a406683fc808b00ec95987450ea203c47f1809e807f132c01b8bc3139a04bc614847b04e60f0c43585190a4234240bc8d4901fa)))) (q (q (q (ReplayFast.packedGroup 6 0x146f28cc1001e012c6f68527013237ac75f855b0f3e1fe47b180808133075c0058de90956001417d80f50e861d3485087dd101a1e6c26f90cf011b1a142ad91731be1022e01b8c0a8097012c82780898fd61fbc766874d017e3aea01fcd49007e37ac23284e8807f11940058de908d2119c65f8de500b61a8c1ab81c11b26071c26580071a12002c6f48de7095601ac7f98c2908f600f401f407ba10232fa039cded008b00dc7584015898a13ba005c037002a32fc00584b708fa13aa005cdeb00f6002c02240678ab6118a032c0e31bd630a407a8065006e378c0e6827b01421d049568dda801700140058de500e630a417d874d101a1d0c3f28f6301ea019403d8015197e0a140448d4912a23eac0ea801f1b26022c03384a50016379404b80371ea20b1c07484c31be2113434382cf1bb60c546ef846522750226252807b011200140058de500e630a417d87430ede3d8c07a8065006e1e246f682a7027a364c163808b038e3d42044c0071a12043408780f680f7002c6f2800500f61d0c17d8073185101ee293800b1bca1f943b7877d1bce14e408b8dec80e70054030c085197d00560038d09002a0184067800880c312dc7ec4015802a149c04c8089001637940038d09000a00dc61480ed00c2069c6c98073097e0f2c29c853f13ea37b46a482c7022e043c0e78ecd0fd21d2425a8f891be2133c6f740739852149c0058de5000e34240028de719820e5c3a187e50ede413c06482191d76134a030cc2901da001c684800b1bca012c0028037001212dc0308cc11f7601ca030c009002a001c684800b1bca012c397853908ca37b404f90a7022d005604c800b000e342401b8bc3002a364c0d38009007201847628cc080c32f0c01b80070016026468480151b26069c004803918523794025800500e6119407e40158112002c6f280071a1200147d58d49021e0a9c6f681cf002a23241638ec51bce08643c4852b0ef21fa43f780ed01de413c6148ddf084e09bc6f740159f5635241538ded000e3424087800b1bca00146f58015008b3b146f34015884a1294007c7890a561de43f7904e8017001c6848005001632fc0078ec51bce03e46f5800901e2069c6c98ff3185211ec1cb87431f56352416082a71bd9002e02d8037090602dc8a483c507f62edc3454009811a002413d80091bbe02346148045001601840038d09013a04446c9810f1a9200142ed801510c60a6414e84d6802b02bc7d54009811a30a40058deb001210dc1318dee801302346148045001601840038d09013a04446c98093021e3524004810d1bd603c40218005006e01cc3b6846508d23d8c6f483c511020d040f88ded1bb6129c0608df11bc60744226400b811a002c614800508fd002e0668c29000e342404e810f1a9204446c981d9002a04340228deb01e2010c04c8005006e2cdc3a0807b0e861d143f28751224a37a400584bf1bce2f042938950813b37ac07880071a12010c002808d185202746f4900b224902760468c29008a37ac07880071a12010c04c8005001e3b146f3847b075201cc3a1876f044a02746f68789008e352204ec007000a03c404c800f1d8a379c1d4874d101a12941e280d5054e041a046c08d008b37ac04c80051bca29c46148045084a379c0938ec5092e0982022cdeb1bca2ebc3a987691e9e00145388c29000e3424021809d0a1a143c0958139008a379c0938550808b2ebc3a987e11e9e1d3c236808900d601141de877d050a0f9c39386e1040a18a41828f568257001c684810f022235246c9894d1f560a1c6f3409d975e1d4c3b480f10086027400a813a820f156c0838d92808b1294022412781e2001c6848043000a14e429f8ded1a92045c08787710ea23c945d7809f02763794232850d00aa40d2022c46d084a011208bc0071a120014293853f02ce3522005c037001604ac23d40cd985236c40028a4b1bbd003e29380071a12001401b800f001648bc29f8ded1a92073c75d8ecd0e921db4066400f801e37ac07cc47701f1003e007808d1851003e07881171bce12940038d090086149c0028bd700fa1dac3c387430e8a1f943a8840b002a049c6a4853b1bda003c6c981cb034e223c70a809f10c60624286855b08ca0a641be8fe520a20fe444e85fc801f149c6f3811701e200140038d09008601f43a181271a92076429d8ded00d6022404b8037001e130c07482c709e9003e6f38005000e342402180f100fa1d0c03580891be2378c16d800e824f00145eb8ecd000e3424090d2491bc5045e2658037025e11ea005d22f006e37b408b812f0015045e25f8ec5006e045c757855b024204ac6f541218a4e001c6848005006e129c29f8d490c2613740898cbf036642ca08bcec50a4e12fc23b84831bd632fc07884a70226045629f8d48822702240038d09000a00dc08781cf0fd20b1c4fa400b985248bc7628527000e342401e80051b26044c2328477090637ac0578cbf01e235240d3800b013d044e87c83c51d8a00dc757862321f640ec1fd83f90e1a37ac0308645010e083a083c0071a12069c08887430f02019c0c540fd800e34246c981a71852001401b8de514e237ac25b84ea81f312dc01b84ec81cb157470a40e185f63e4c18f40d589823f0c71f8465197e03c427140cd825e30a2057c53f08f5023601b812e80e71db407690668083) (ReplayFast.packedGroup 6 0x121c23581aa8147169437787190d361a0c1c98fd7238a080c48182f915be273c6bc86bf130e0aec507827f21ca22da04fc6ef0e321a4c35d868307263f5c443835b0082042c17f83010712058c036827f051619541018129187d027637787190d261aec2d285bf0e4a1a0c1c9888706b60b7c020810b0532081c06f8731030a027404f82ff06020e2403684cd02d202862c7838a813f160c19187c10f76215478487330caa158413f8b9913ba163c56f86e5170d02763928a0f040e0a642d287190d060e4c1ad86b906461f0442a865504fe27744808adf0d820a94427808f970e06044e7408d928e459a045caf30116192c046837b22990236581808f011610ec44b808c81172bcc0858a6315fe2c0c4c887a71442081c04588e7112e2c0448f84b316ca04c416189ea8133001c1ef917a811b042c5318ae70a9a012e4c8809916022a9457d804b011902665808b030c622b9a047c721160902364c88afb154a05840458be323d2460439e8ae7069a357c20486491601022e034835d154902262738a00810301a41ae8ad48087010c50f407d8136128a03dc131141501ce86f808680d701a4085870880cb2efc27e8bc5001e42da005c00b130501863738366809710240b940498b5e1792023ce351c72346418b8c46808b17ac47a404386a62b62020c10b207100fe14183070dc6169c34282b71dee0a2201cc069138641e4085897e806f01a401b8039007e101c56a403f80d20d8c0858a58807b042c52f403b80d20f2418c4039821600dc203806900720d8c168403980d2101c8138a60806f01a41ad803700d21c8c4c44037a302263a01ac06914f60d7455d402b84420914733842f18b5006641387cf070900560b781230729003e02b811b036e0532005c72512fd002601a80230451001e68f80070f4e28da003cd1f000e0e3c57b806916e212c4085843b14fa2dac1818c36800f2af40858a7d1a3e1b9c1808b710962430c3258b6b040e247c1ae89aa800b0024614800f006e00546f28005086600ea002c00b1bda00140038d09001230a401e800f022e3b343a480408017001429c800e800b00146f580191fb100160058de9002a37941df80091852001407a843308ce0e841a14019802a37940048c29001e002c6f48005097213146f58ded08660bec07083f30e86161416c4015801e0f0c00a85270836405451d800f098a366a00ac0071a120024614803d001e001400c8deb01ea00548218ded1e52045a00ac00f002a28ec32485568033003c01b84b909da003c232801920d6352200cc037001e00e465f84b9001637a400a816b1be212bc0398009185203b40038d09007a00140e781131d76364c3b881a7249500560048c29001e002c6f480071a1200dc00c8deb097216a40158d49007232fc07680151bda12b40e7811702261dc46c9878301c900e6246903a805741ac00740199bde0024614800f086e0fcc08a8005001230a46f78437000e342401e80f500fa1d0c3b78f630996254c00780371d761a3c0e78d931bda131403289f48013006400580071a12001401b8ff3010a32fc3bf8497021600244be81a5034e04dc6c989a303a62eb40ae817c80333fdc007c007006e2f0c0078039007e0064042802a803300fc01c81a5001e07540038d09006e30a401e8019198206646fa8df10086420465f804508ca122404f80c703861d3c6f6909d1bc61f4c19d8668808b13a401f404381da01ea00cc0071a1200f400c800b1bd2379c0029252807f00646f3800b1bd2001c68480051bd600fc46087ef0e9a010c614803d1619010e01c81a50012018201fc039034a002465f81bf038206cc23d873b1d6d00e600781d5006e078a00cc527008e003e6f380371a92003c00c852b1bda3ab40d28085000e00dc5e18cbf0072002200cc00f007e001c6848d49021e002c6f48de7078212ac035808f008a1dc43fb87510f3e11242ad864f003237b42ae8d93009206940d98cbf0086027c07780a30e56377c14c81e505021ad46ed404983a6201c0ce40199bce002c6f48d49007e01143b887f70f3e156c3bb87d90ea21e0c01b81d7003223846ed80491bc6012c6c9819d10fe007c01983930fa1012e16981c70e2901260d2804b0092364a025c1a5000e342404981b3116232fc6ef804301de027a024c1d7006e23846ed80071a12043c82a8de28033379c0058de9078212ac6a4803f0032104402287710fee112432787770fb2003c0038d09021e01ac0478df10bd624bc3448def04d236c4024872b03ca012c6c981c71bc60eb41be8295052e0e7416e83b88097002c6f487f70f3e156c01b8de3039a0eb41be9047228501166a480071a1200140904019800e342400287eb1d9a0482007cd491bce002c6f480071a120014614803d001e006404488c08033003c0038d09185200f401f8d49021e002c6f48de7078212ac035808f000a11ec0cc8df1008a37b40e7878900321dc43bc81e50fee1fbc22484110c9e24bc34487e901e603b46ef8cbf05521ad2007c00f185200fc6a48de70a4e14ac6f6804b1fea11ea025c1d7000e342401e800b1bd2379c1e084ab000a012c6f580f500fa1d0c3a687e50fba20348f8879f08920234272404b9bce002c6f480051d7e022c2ad848d0f3e32fc3fc8f630ed9003e0038d09185200f401f8d49021e002c6f48de70956)) (q (ReplayFast.packedGroup 6 0x26602f857b005e005401b8081006a04c4368862700d2462c2d18725143a171a040c02f006e01a4325857080bf00bc2078035008e005401b862700d2192c02f8007159a168c1ef86030131017e2a8865f0e4a2a9c560881d1595011e017803706b6011a02dcad3158e032455c4035806e00bc1ad8035008f1c044f9403580d200d44f1872513cd00d601787a7006900f617c835b077100d6034802f0dce0d6c1cf85cd083100be034801506c62b7c3928080802b019403487250079003600a8117001900ae085809c802b00341ce810b0daa19e476a81210f6a052c00a86f10eea4254910871b09d21a6434982f5083202cc07c86bf0cca0b143078c4504ce086c934807712de233a00ac00d0cf20e740318832801b15341ce800d0ba600542e0821d0eea04e400640158eea00345db8138801b1dd4378800d0daa15f48c5820f09d207e4015810b03c2077c84a869d002a19340018d87006a03a4017823b1cd61f2c036403581ce0e62017c57d03f2425434e80030c9a1b548c5820f09d21bc43ba80e9047639ac7048725068a2b52015c00d0afa0e7436a802f01b63874482893312ae1b644ad8fd903f2462c7b38e8d1296244c1ee8440801b0e742e984e90eea13ec378802b001a0084085801f063a1b5425e8035073a174c27d804700b60294292870d05f218ba023c4fb05f20aec8ba8ece806b358c0118021073a017c02e805700a205dc09f85bc8057003400f801d073a174c37887750a4e0a641be89f317020ddc2c7859922d6165c84a821b05f20bc4074819d01d6029408084e9041e23ec00885e900ee14e4015805f017e113c5a1882d0c0e2562015c5e90056181c0238d951a76363c6d181e701e100361ce85d30de21dd427d852705321b5401a82f9015e0df45c084e91af22d140f1922501f625542c7916b212a03ac6228077023a03d453f879709fe0c6c60883bb02de04ec1e1851d1daa0abc10788fb0bd200ac303800d008f011c09e8d19188e336c7c28d5c827b0b347f48ed705d5011e6928d6b19ca3e1462d400d9b2a34ec67e8d8f001a368a015c02b008e0b3417587b10fa60eb40e481cd1a75011e0238e3a827714e444d40f58de206741c3803301ea478c2fa411d8fa220d41c640af873a174c37884fb0daa12f409e86d50eea042c378839d0ba600d427d84bd0c0225bc057870d0a4a13a40a6811d027604fe2fa9094806b0e742e986f102161dd427d86d513e612f42e4856309d2488479d81e3244a03ec09e82bb22ea19f4101807712de1494096814d023247ec2d083cf0ca22d0c01a86270016038c2e389c6827b0e749108f3b016504ee0a6811d072900d61ad8347006904e61e48888826b1c34292412b8efe049e488872112250486048809505f245d208bc67921150456191806482272ccc3b38a7515e218ec4fc411186de2062087c58f155600a2086c95301220254049817b117e22b2083c6f10e36425434c845e81fb050c50c401783ae005a07cc1d7244903de4158e0081eb00c400f8ef912bd03c616b81cd068a1e740fd402580ea0092076c2670eb503963ff92c8816f0f2456a80b70f4e286a05bc3c915aa225c5678ad3127a21043f9883910a218a42d1837b11b61b9c4f8808b155a0adc2e38ad101ca278c1cf84f101762ad40a583dd016e2b12072c1311311038e4c987250115032e085854d01950386392800681ab017c0b2814d1ece173c08f40cf8216002a066c4fb07a903263168642818f163424340c580620d62060d027154502fe196802a817b0a9443f40b78c622e5a057c26504d502ae09b84f722be24a2050c21d074a021a032ca9701421e9c03240a386e20bca050c7211531027e0bc8d8680cb2a5c0518a93204e2a644618a6f0c62019421d8a910b46032c2a6800707be171419c8841102e089a032ca9701462a4c5378631204e2a641bd80a10c962a442d180650a9a001c1ef85c51082205c32f822680cb409c54c80a114de2a44380800b01462a4c2d18a59152e18c44618a850aa210240b081e913e22adc6af806507ae0cdc2e28cf1108205fc0ca40658116409c54c809f1ae20f7453b84f100ca276c54580c5030e34e2051d027112e2a6204fd0271532225c549902715321b9c051830f152e187c3428a91142a0dec4f98a6f01160a0c15b83e310a60f7c4248007028a027a051d0271532192c1bd80a1a04e460454c409f8a9a2a12040c08100810276934860c811f471402086ef05be1c6434d8693011e0274505809f0e6206140508ad5138604c429488b681430e4c377871905be1a4c18981691f3a028204fc08f0dde471416f87190d361a4c04e8a0b110e0d6c020809f030a270c09881a90f1e1efc1d3832b15aa080c145409f811e1bbc8e282df0e321a6c349809d14161aec341804111d2452c13f8ad51386004445b85111741027635d87190d06160c1c98fd701be261c0b1818f0b32165441d88e917062e3c243827f127e4582047c725013a2ec436986ef0e321a4c16f83930082027c50780a30e6202f4152808f15bd028e392809d00222ec204fc7250d763fc406f87db176e121c5cc846f1a3d023e2c7808e813b1c9437787190d261aec34d868307263f5c443835b05be471402085bf0b4a027452b809f01460c8c51c87c10f8621543c886530caa09fc474818503b61a744c380ab141e) (ReplayFast.packedGroup 6 0x960929094803700e403680190046005c21586fb004a006c2ac4025802e008c00c80f508561bec085805f004a156202fc06d0032008c01c85ab0b620b9c08282fd035a080c2e8827b06b6017a026c0390032008c00b842b01ea01340d680f102160094035404d80460394026401b8da6042c039801b0422047c28d8b9280d706b40858672809b006407a804c804b19ec039857b01b20fc4012404d8bda166a01cc0190046005c215806d0da603d41c9871b0e6202f438c4019804602c40119265002e10ac03686d301ea00641c989f30e36242c38c80bd14fe0c6c76083f4803301ac011803904be0f5c2d68073002e10ac08580f5204e0d7c39080ad009a1e4c5608aa7026e0062035c10b0046005c2158443007218742d6807300d61c8481387930046042c813801708561bfc43987bd11e60c92035c6df0db62afc31c872d13c900e60118211002e08c40119265007214042ef8023002e00e411892650a0e178a01cc017004616b403686d30df6042c367831d023e25242ac4017807203d40118087002e11d403686d3021619d42d683cd078e02c43374039802e008c04382030df6042c06b801500d61c9401c40d7835a042c8d3872310e601948aa8ac2802f01b460c871b0e32035c06f8be103c2005a06bc023010e01b438c871b13e63064369839301ea042c05e8a7f0e623ba418d86751b3e160447c80ec815b409c1af89e6812b19d4056875a80db1bc446a403d8d02018a011c13900460e7c8a98966804703d437d811d00460e7401e883300da1bc404a85d30a9d025601e80f5023a008c1ce883300da1b1c53f86f1022e35e40ce801f0066478c20f8fff012901b617888fa807b008c1ce811d00da1dd417c86fb00060ee41ad803c812b3adc5a1406d80461bec1ce85d30ab100f62e0820300bd008e01e810b00460f2408e86fb00061c840368a0d0216409c8d388730f7a22dc4e2403d80460f2408584788047363404a803d14d20de408e811700ee042c06b8121004604341e58ea91c5e125a090c117023a29a41bc841d021b01a403b836f115e3fcc31040d786f201a42e080090cd60dbc20e8620812b384c6c68a69023a045c07a810b005a025400e809701ae3a74114859b0b8214ec086825320c62c5a086c06906de043208ec139022e03d41f041178dae1bbc09c8d8d1c26181c1998d30822b042c337846281e3080c078410f8de22fc48ab810f24ee0f3c22c40298de21b4c085866f098611744fd83730cea1a4c22c8591070200a2078c10b01e103d637d884f0aad03c61b2805f8216017c8d3409996920262075d255136e1b8c70f40e987de0122072c38f04021d2c07288730f7a01a4074808704063dbc4a740e98e9601a407288730f7a021c1018f6f01d220443908af915fa3bb41e940e98e9616ac03980e901ca21cc3de820300d20cac7b7872113da04c407140e981ca21cc3de874b0b5601cc03482031c7a15f42d58db70c8e40f2072c37900d2469a070c67b1c15016e378839317021cc442780df05e216640ce8e3700b5036e5ae8a3505062bd205fd06f15b902de045872309e502be37386d101ca2c7a051c0b7014602fc070810b0e4a02bc0328bbd0216036c00a832681b71c941038a40817f028c05b8bbd02162a344988b6714860f7c36e88ff1082210c40b87c50be228141618acb236e26e2051c0bf02162a3449880a315960c045de80b716ce0f7c4dc8015231902fe05f80b701c21c943ba89b70e4a2b240858015177a1c941ef80b70b7e0c041b68a0306160dec3fa84e907f2391a05fc10b0e4a019205bc0bf015e02da05fc0bf0197363476d80ca817f0dec2a680b7017e153455b810b002a2ef43928ac9112e058458f8455171502fe3928b7a816f24c4065810b137200542a68b7d171a2ef45658ab702c21b7405b80bf09d208d43828d60817f15345be89b91596058455b8b8d016e13a411a8d86816f042c5468181140a0c0400a8617148646ac2788b9480bf1c8c43987bd00bd0136034835f1595012e025804c806f042c00a80368167005459d40af8e4a26da054ccc705d20a7c6e240a5869202760918fde813330cc63485f318e900de01b8b3b06be042c92740818b26496c38e405f80ca2d9408a405b833e067400f811c8033061c28a88130031012e1cf8355051a235c41e80a9071a076c159404794f6278404d8a18807b2d1435e40358daa1562017c01d10dd005600a835d06c201041ad8ef5002a0d741b0804106b6225c017803d15362a742d191810c4e103c01a8a79019210f4543854d150100d600a835d06c20104373840f007a0d6c4f98a65112e2a7454d8069008e187c0258a87163e2c742a88161081215ec2c38a1706ea00d2025d1810c4e153432f8a811d322a32023c01506ba00f41ad836100821b9c4f98a6509e2277c0238a870a9a197c540881d1519011e017801506ba00f41b0804109e219dc1ad86e713e62994183840f1536225c54e85a30a4e16ec2a88a8d0af63b4c5a282551fb21afc785403d8e4a00ba01ac2831aad00be00a835d00c9005601b802f0c92005403485b715b50056207802f002a017c02385e900d2153401a8509009500d6017801500be153404085bf006a04c403483030132016c11c872524f20e7401e4099810216fc00a85e900d20d6c04c80b7040649e41ce82f90825))) (q (q (ReplayFast.packedGroup 6 0x4f4060811d00d213ec292887107ae214c709838f0d06043c8b383ab0d76189c184800280f7057c03d412b8256053c6c6412b802e1dd408580c1023a1be4034838f2442043c0b58169011a15f41cf839b01aa1aea05ec033003e02f48e8817101d901060518040819b077c4c340b5819a037c05a8008812f024404b812a819b0334020416182c2394a04fc36f14d2384c34f8b170c36027a0c5c6c9233906261038cc50069061608683248303338471582a11b9505fe09880f713d1058e7a28e2a82c3395c2ae8d9c81530ecc054415d8d2e058c0b0823e80f705740a7807a80a71094029417d8866014a03cc07900a505ee21b805282f3109c029417789b6014a0bac40900a505ce31b805282e3156c230416b8ab6067a0b4c55b034501ee2b7807a82cf114c03d416388ae01ea0b0c59300f5057e2ba807a82bb140c03d40e18af6038204ac5ad0129056e211885882ab03dc08941538dc2211a057c0af05cd02361038f6f0f822154046410d86060c04086414f8b1e01ea091c123040e28ca073c465087e111403d8ab101cd005e00b83d88053005c0144027802e009a0a5c0170f65036e00b80da808f005c02340fd802e03f2021c0170085023e00b808e828b005c2974143802e299a09fc017168104f600b88288277005c1074139802e2a52094c017025104ce00b88d0824b005c4554123802e29ea090c01716bd047e00b8a0e823b005c52b4117802e293a08ac0171171044e00b8ad4821f005c584410d802e2aa2084c01715bd03ee05882f7002617ba07ac67b07da0122079cbc500f503c62bd8f8681af035c03d40ef8ada01ea076c62300f503ae1ed805281cf085c5e240e589f23bec3708f0481b316b40564035840e0caa015c0350055035e01a863481ab00d47f540d1806a309a066c0350c79032601a8a12817f00d45ee40bd806a41fa05dc03522dd02d601a8e10816700d46cf40af806a3c42056c0350d9d00ee01d80b2815300d438940a3806a1902050c10b0029027e06989cc811315dc03d4087806a3b3c2b440838cee1bc466680cd0a46200c20040818cea2abc42f407b810201ec454819280f701ec5c440818146064a03ec63100a5018603089f280f71c945c84077800e300c0324073885a014a036c42f00a501ae21a805280bf10a4029405b87be014a02cc0830e4222d201ac6d10069014e1ff8858809f02fc032404d8afe437c1f88223042225142f1404b8b7e012c03b86bb07be042c30f80612186189c026801522f6463440a86b722b501364e58725137d012e003872516ed010600480410072155c022c00d00b501062ac80398dce15141bd913d00121b9c44b837b0072173447d82550dce034c0738df5017500e65348e1324e607d201bd1850c0e384a004c4430011006e00b8040801300242cf800906f6005c59d83b712aa0dbc1ad86f1020e213c38d80d303c203ec084801b009600dc02080c7002e00e43928adf141e01f452b403995aa282c52783a7013606ba01bc01702162cec0948725004f01ec032401b9676042c00d8b8f0116019431d8a0a8037042c378853300361b54006802b23ee083c08983c7046619344718b40803704cc39280c11612283c8e08b988013005c08580090c4e006c00a8037004e2cec325854d0e4a011445289c9138a26bc08385a303d607844794027806e4884013810b003600540348009002e2cec00586d10c9615345b280b500ee26ec4de8989134a001c52e85a317a603ac21f810e806f002401b864b00ee042c00d8015007201340278725136a03244e2404f8012042c00d8015006e192c1a88038809b042c00a80458e4a26a201cc9bd134a01dc4d98409016a189c4dd83dd0872225201bc10b00360054018c017167500a65d880c1161220a41b540278216006c00a801713e61b9c59d401b804e006c3268008804f006c37389f300ee13a4013854d02960fe40148651020241740834029821602bc29c841d1b1a49a2013c6e703d2006c03b89f304aa1b4408584e90aa200a4328903310f6147401388dd0c4a0b9c3358272805302140808eb5244a37d420b82b88037002432580b10b5a19d4369801702162cec00d80d301a20bf408081e101f604241078557082a3114378802b03fe00c412f8651079a044c014902e80631b4c08585db01aa09cc92180dc8037002432592650035002600488911fba460400480b10cea3d6442f926504f60bf400dc1070aad002689e8017230214bc327810b003600e400484151c5a00c401b827b009e014c671822906d203bc0f28e1b117e1e9201bc2031c5a093c0f7891b18aa23f470d80f3117e1e9450c8a5314ae07b448f40319c5a09f413a8dcd009e246c6718ffd1c35002601c801b2302005c08582fd05ee00246e688d11256237408380430d8a1b1c0228e91049224040108031006e02e40bd90eb14450116109833c801300e400d810b0012092c02c8ce3008a00b400e8228808b0bdc17e8017230214bc083841f020e460400b8e4f008a1a5c45882b308e639740ef8d650a56022201cd181000500de4fa9143126a06d40404023998e02a414d8cd68037460401b4019813e31ca00bc02301420064026801714d23634709861b0a7634c200bc01b0046005c026803901ea0064215810b035a01b4369909500be3bbc339405f8986045200dc04d0036) (ReplayFast.packedGroup 6 0x4fa007c00f0216007403a854d0026009c0008017001a425401580231bae096c32684cf0f9a232c014402b8af60e4c06a8044803b003c2a680130216000400b800d00821bc4031867706ea0074014c6bb1b7e050c0868922804f372c011c54d0002005c006801d827e081c00d400f8216003a00cc06502aa045a007c00f001a15340008017006202840088019027e006c0c580c6803300042a680410afa004c27d812d242e0e6c819831d0c9a148c01e40118a9a000400b813f0296031c364801b018e081c202400f9bae00740af854d0002005c00984fb0062042c00780330022008c36480ef1cea419419b8d351fe60062011c54d0002009c00b401d9bae1534000801700460074013c3c500221b2473a40239d0e00746eb854d0026004422286bb0046010401540238a9a000400b8dd700221b2473a80130062028408581651a6a0034669804301fa33b407b80468023153408580010022005a00ecdd7001f15340008017002600c4085800f1cea1b24008c00d0245003e19b91e307fa34d402a8fdf00310006011800f09f6009c00082651fe604d42f34001800214f429c871a80031534013800f17f604ec01884e9003a25541db810b004600a401a81450dea16ac57288a7002235b4449854b049a090c0eb84c911221afc14880cd000203f201ac00f17f613a42a6813b004600c400e80190026009c1db810b09f617a403e8129045a018c2ee86f1015e09da00ec027004615340078bfb027613a400984fb0a8214ec29f801c80532ffc69a806d1a5d007684e80ed003a3a246d68c731d02157402f8e871cea15241d98ed30a3a030c887401d81da00a40bc806d18c6305c1f7801d177605c434a84c3010202640a2402998ce39fc6d4806b0aba39b473d8fdf014a036405e40278a9a00c40508023001e2fec09d84e91cb2009c06e8c5300da14fc7254027801e13ec080812f242e48849124023801e13ec01185250bae02a42a6800f004600c427d85250b9e2fec09d84e900263fcc06e809d01a1008e2a6800f17f604ec27480230bb609a401880a104ce037429f802c8047057c2be870d0a9a003c5fd813b09d203a40858023004e00a428e825f188a1aec0b884450cba33ac04d80fc805315340078bfb018d009e2a6857d0295008e0078bfb0afa1c0c2a6810b0e1a008c2f28031004e003c2a68bfb027613a45ff8d2b00be0f3c6974023801e15f45fd800d19a5003e007805d0a3e008c68a867b07e200a401a81f7069e1dec3ad92672342046408d86c30a9608740248334806b003c0148ee30ba2183a014c0230cf63454007805d0026052410a80b5009a49a405d4023801e004c01180290292050429080350c4e254c3ad81dd01be08442f1831d017500d62a68521027613a40148141029200c4050800f002600d472c80970ba2176413485e3016a00b493480c8806b1534290813b09d213ec01481410292008c007801304ce0994062875b1cea31cc06f805f0a620c7474081dd0a7a02b2014c521001e008c6e88ee30a9a00c4050805d025a004c274813b021605340b2811b00521d6c29186a5012a099c016402994fe0142011c21d001f008c28f8029121219ec1f8861521be03d412f86c32342152c01a80e11dde003c024c4c100ce01ea01ac3f10cf6147c75884bb01fe1274033866300f500a62a68031006a148412f854d002604ec085802908b60594050851f025a13ec0248051245219f41ce821e80a3052c35d8c45003606143e0813f018e200404d80e708e1012608d81a10b72055a01ac52104be0112014c0290a42097a014c141028e00a42a68031014205240068023002617344b58a6b09d204ec290820b00921bc41ba81e121ae3dec01a4049801a004c2e68a6b07461bc4307837524d21bc42a6826d04b609c409d84e90d7600340d28527212a133c5ea84c90d3e44bc0a780d301720124028834b17b228ca028c03100f20afc02f8e35232e374a024c441018d00a600680de8047004c7f74021802e04fc00d820700420ca439283010225008600b813d01823704084401d98da157463840138a9a00a400e83f100ae1be43ba806906de0e3c0118b230276385c02c8103017e004c2e7809e803b007402b810b0df213ec028836f00920084292814d005e08bc0888251013d00860108028809300a402480218e220082024c029003a0244024836f00a2042c27d8525029a00bc0b68968812300a4387802080af02c40144051873e00840144023925a07f414a402186de03ec1dc401d80520e3c058877500520fdc010803100d20a5400e805d00ae01442bd867b01e20af41b782fd004604fa028c0690eea00a402b805100420a541fb84e902760dbc01ac02d1c2e14fc6b4834701b5007601483f7003a13ec01a8524804f009c3928128805b391c629805f1c9500a60858029005a00d63888966805b00a42bd815f0afa1c443ba8093005a00740488c6b0452153408a8cab024e04cc1e88124805315343ba838f002e043c09686f900d2006c09f80b7011a081c01a8e130d761f04349883f028a000c49e8028821f1534087411f94721aea087c775027e006c27d852507ae00c400b810f02e601a4103919d075604c40a58041016d043e0958775023a005c08580c100f605a4388857d0af636ec08f81210012043c0c383910d7505a600b87750216)) (q (ReplayFast.packedGroup 5 0x20540c1883f02f61cfa009c00d0002042c032800502ee00240058a810cf62a6c02d86770c3e19fc50b86eb0146299414190c30c4e3a0c1f184f70d06053c808400b8216013c0024009801a042c032800502ee000437583eb2186225c54d862715022a7402d85a30c06042c0008517055a035c4794005801a042c0678015000a1bac1f5837b001214ec29f80011b1a4884808816f048206640164009800a4174004870f1d72077c75b801f12ce05ba004c00d0216033c00a837b0dd6430c134826f010a019468380090302215a004c0850ec2041427484ef057a15fc7694005801a0dec00486eb2186069408580cf002a004c042826904ba09bc002800b19c2058c6e54013801a0dec44b86eb07d6002408580cf002a002c06e81b1037a0cdc01685350a7243e40b080ee801700240f0802480130034067837b021600040a8800916220372004c00101f201fa000c00d06f60034000839d0ba600e2000c00101960032000c009001a460400680011fe60fc444b851d0a32004c3808255015e021c79d8272801300e40064001801a006c00080130e0203e438d400180262c44006801b0c96007407986490e021c143138013021600044f98b1f0012005400580e3060600844a38018804327144b289b5139200840c385a301c900868b689c0803b0034000801b0c92042c0098165083e147c28d802f0e021c147698b4511ba00e412a8b110b0e1afc00480e100d21fb40578272803745f4006401799aa13a2009c00d06f600348c08013002d006639289bd136605d427c89bb0b46054a00bc00d0e021c6a009c00d0e0a1c041cf8edb083100360068558802301f401f400f829e1c6a006c0010aad00260168009189a01cc721400980a605f462740038112059c24a40018012153401880a10002003c00186f5002e00340478173023a042c0608627062204e404686ba8013153401880a10002005c00781730026042c060810902420c04364800d0182005c09e8009023d003e006854d0002003c27d86f1010e15f42bd813b0021003e2a68001002e004c00784cb0216003409d801b003a15ec015820700761734086892300321aec1eb8677020e127c05380850106056a00cc01d0036006407b81770211007608e8177022d006e03281770181003e085800f09d215340008017003a19fc245867706621aec09f801b025a00ec2d28188803b15ec2a68001002e02cc01d801d07ae0cc4096801b016e0034378813f011a062435d85a3212a1a4c0a2401d8002153401d8031002e004c0068063003a006c0bf813e803b00042a680130039003e2a68001021600ec007401d801a005c010801b1056) (q (ReplayFast.packedGroup 4 0x3c2a84005800a000431d89ae801700340018005000e4604313800100c204dc359800b0d6e1ae417f83030f26144c7098e0f102a1a0c1158037109617e4583400b801a00140038137000646041b6832500b61f0c40b882521fa192c00686e7001e2e12004c00d227a000c003800100c21b9c002810b00d200543c983eb12ee27144d7805b040e216a003c0070016042c00a800312c9001e003800100c2002c002810b000627b450689fd11e60c0c00440079dea0032001c725001a0014000806101160c0c00580070dce042c1f58003002a2584008801300b626ea009c0050002001c085801510b626ec0028207002500463d3800c8007003437383eb00220014000806101160c0c00580070216000c503805b00ee371a001c00d0002001c3738005015601bc1eb805b01d62d5c33b800302ce02240ae8016802300343d3800d00020184045800b23020064325800d0002001c0028a07173e291c5ce8137112e2e6c34285a7075e01a40088acc8033001431380010096004c141820700e20a8c2bc86a71411004e0068001000e00144eb8a4d026e225c524805b0f5d002e006810b00020e7c37380390afe250c20c400980b6371a002c00500021542002c10b0002033c0328015000a05dc004800b0cee19ec540861f1536016c00981590a2e) (ReplayFast.packedGroup 0 0x341bd800d0002000c030800900162be400380050dce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31153 : (runProg 6 (evenMask 217) (s31153,get4 s31153 0) p31153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h95 h96 h100 h108 h112 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31153 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,Z5027,Z859,Z859⟩,⟨(R Z1764 u100 100),Z6746,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2643,Z7612,Z2643,Z2643⟩⟩,⟨⟨(R Z165 u20 20),Z3881,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1030,(R Z5379 u120 120),Z1030,Z1030⟩,⟨Z1956,Z6890,Z1956,Z1956⟩,⟨(R Z2821 u120 120),Z7825,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4502 u100 100) u120 120),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1239 57),(R Z5567 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),Z7084,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u108 Z3105 108)⟩,⟨⟨(R (R Z569 u16 16) u44 44),(R Z4793 u76 76),(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,⟨Z1461,(R (R Z5799 u112 112) u120 120),Z1461,Z1461⟩,⟨(R Z2396 u112 112),Z7278,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R Z5228 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1816 u100 100),Z6799,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2663,Z7665,Z2663,Z2663⟩⟩,⟨⟨Z270,(R Z4030 u76 76),Z270,Z270⟩,⟨Z1088,Z5413,Z1088,Z1088⟩,⟨Z1977,Z6911,Z1977,Z1977⟩,Z2884⟩,⟨⟨(R u65 Z424 65),(R Z4594 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,(R Z5668 u100 100),Z1302,Z1302⟩,⟨(R u108 Z2177 108),Z7132,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z650,(R (R Z4847 u76 76) u100 100),Z650,Z650⟩,⟨(R u126 Z1544 126),(R Z5841 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2507,Z7360,Z2507,Z2507⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z5285 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1873,Z6831,Z1873,Z1873⟩,⟨(R Z2690 u20 20),(R Z7739 u95 95),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4286 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,(R Z5470 u120 120),Z1126,Z1126⟩,⟨(R u71 Z2018 71),Z6963,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2953 121)⟩,⟨⟨Z473,(R Z4666 u112 112),Z473,Z473⟩,⟨Z1349,(R (R Z5695 u100 100) u120 120),Z1349,Z1349⟩,⟨(R u108 Z2225 108),Z7204,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3341⟩,⟨⟨(R u80 Z693 80),(R (R (R Z4886 u76 76) u112 112) u120 120),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1672 1),Z6202,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2563,Z7510,Z2563,Z2563⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),Z5325,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1922,Z6857,Z1922,Z1922⟩,⟨Z2755,(R Z7769 u95 95),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z329 71),(R Z4358 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5521 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2050,Z6996,Z2050,Z2050⟩,(R u57 Z3032 57)⟩,⟨⟨Z503,(R (R Z4744 u76 76) u112 112),Z503,Z503⟩,⟨Z1404,(R Z5754 u112 112),Z1404,Z1404⟩,⟨(R (R Z2318 u46 46) u61 61),Z7252,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3386⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z4950,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1729,Z6723,Z1729,Z1729⟩,⟨Z2608,Z7581,Z2608,Z2608⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z885 u20 20),(R (R Z5039 u112 112) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1773,Z6754,Z1773,Z1773⟩,⟨Z2647,Z7625,Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3931,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,Z5388,Z1049,Z1049⟩,⟨Z1961,Z6894,Z1961,Z1961⟩,⟨Z2838,Z7846,Z2838,Z2838⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4528 u112 112),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1250 57),(R Z5584 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2126 121),Z7097,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3204 126)⟩,⟨⟨Z620,(R (R Z4806 u76 76) u112 112),Z620,Z620⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5817 u112 112),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2423,Z7308,Z2423,Z2423⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R Z5250 u100 100),Z915,Z915⟩,⟨Z1822,Z6808,Z1822,Z1822⟩,⟨Z2667,Z7680,Z2667,Z2667⟩⟩,⟨⟨Z287,Z4102,Z287,Z287⟩,⟨Z1105,Z5429,Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z6920,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2888⟩,⟨⟨(R u65 Z431 65),(R Z4610 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5677 u100 100) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2202,Z7146,Z2202,Z2202⟩,Z3318⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4856 u76 76) u120 120),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1574 u32 32),(R Z5848 u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2521 57),Z7378,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R Z5293 u112 112),Z969,Z969⟩,⟨Z1894,Z6837,Z1894,Z1894⟩,⟨(R u84 Z2701 84),Z7746,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4304 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z5481 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z6973 u95 95),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z485,Z4686,Z485,Z485⟩,⟨Z1370,(R Z5700 u100 100),Z1370,Z1370⟩,⟨Z2235,Z7217,Z2235,Z2235⟩,Z3355⟩,⟨⟨(R u7 Z719 7),(R (R Z4895 u76 76) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z6622,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7517,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3583⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5352 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1928,Z6867,Z1928,Z1928⟩,⟨Z2764,(R Z7780 u95 95),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z333 71),(R Z4412 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R Z5526 u100 100),Z1182,Z1182⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7017,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R u121 Z3046 121)⟩,⟨⟨Z518,(R Z4768 u76 76),Z518,Z518⟩,⟨(R (R Z1419 u20 20) u32 32),Z5766,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2334,(R Z7258 u95 95),Z2334,Z2334⟩,Z3415⟩,⟨⟨(R u1 Z817 1),Z4964,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1738,Z6729,Z1738,Z1738⟩,⟨Z2613,Z7591,Z2613,Z2613⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),Z5197,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1791,Z6759,Z1791,Z1791⟩,⟨Z2655,Z7637,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3974 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z5397 u112 112),Z1072,Z1072⟩,⟨Z1968,Z6899,Z1968,Z1968⟩,(R Z2851 u63 63)⟩,⟨⟨(R u1 Z392 1),(R Z4544 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z5657 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7108,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u126 Z3209 126)⟩,⟨⟨Z629,(R (R Z4819 u76 76) u112 112),Z629,Z629⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5825 u120 120),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2440,Z7320,Z2440,Z2440⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R Z5261 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1830,Z6813,Z1830,Z1830⟩,⟨Z2672,Z7705,Z2672,Z2672⟩⟩,⟨⟨Z292,(R Z4228 u112 112),Z292,Z292⟩,⟨Z1112,(R (R Z5451 u100 100) u120 120),Z1112,Z1112⟩,⟨(R u7 Z1995 7),Z6927,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z452,(R Z4640 u120 120),Z452,Z452⟩,⟨Z1328,(R (R Z5684 u100 100) u120 120),Z1328,Z1328⟩,⟨(R Z2214 u44 44),Z7156,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3322⟩,⟨⟨(R u80 Z679 80),(R Z4866 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1579 u63 63),(R Z5860 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2542 121),Z7491,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1000 84),(R Z5300 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1903,Z6842,Z1903,Z1903⟩,⟨Z2735,Z7753,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),Z4308,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z5490 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2036,Z6977,Z2036,Z2036⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z489 u76 76),Z4702,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1389 u95 95),Z5723,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),Z7225,(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,Z3373⟩,⟨⟨(R u7 Z725 7),Z4921,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z6713,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2590,Z7541,Z2590,Z2590⟩,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1016 84),(R Z5357 u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6875,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2770 u125 125),Z7803,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4476 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1206 u32 32),(R Z5530 u100 100),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7046,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R Z541 u76 76),(R (R Z4777 u76 76) u112 112),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u96 Z1427 96),(R (R Z5771 u112 112) u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2346 u125 125),Z7265,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3424⟩,⟨⟨(R u65 Z843 65),(R Z4992 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z6735,Z1755,Z1755⟩,⟨Z2629,Z7596,Z2629,Z2629⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),Z5206,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1808,Z6794,Z1808,Z1808⟩,⟨Z2659,Z7649,Z2659,Z2659⟩⟩,⟨⟨Z247,(R Z4014 u76 76),Z247,Z247⟩,⟨Z1076,(R Z5401 u112 112),Z1076,Z1076⟩,⟨Z1973,Z6906,Z1973,Z1973⟩,(R u127 Z2866 127)⟩,⟨⟨(R u65 Z415 65),Z4568,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5661 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2164 108),Z7123,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z644,(R (R (R Z4842 u76 76) u100 100) u112 112),Z644,Z644⟩,⟨(R u126 Z1536 126),(R Z5835 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2446 127),Z7332,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3775,Z35,Z35⟩,⟨Z943,(R Z5274 u120 120),Z943,Z943⟩,⟨(R Z1839 u44 44),Z6819,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2680,Z7718,Z2680,Z2680⟩⟩,⟨⟨Z296,Z4248,Z296,Z296⟩,⟨Z1121,(R Z5461 u120 120),Z1121,Z1121⟩,⟨(R u71 Z2010 71),(R Z6950 u95 95),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z461,(R Z4655 u112 112),Z461,Z461⟩,⟨Z1340,(R (R Z5689 u100 100) u112 112),Z1340,Z1340⟩,⟨(R u108 Z2220 108),Z7181,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3326⟩,⟨⟨(R u80 Z689 80),(R (R Z4880 u76 76) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5990,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u121 Z2550 121),(R Z7503 u95 95),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),(R Z5320 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1914,(R Z6849 u95 95),Z1914,Z1914⟩,⟨(R (R Z2744 u54 54) u61 61),Z7761,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4342 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z5497,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,(R Z6983 u95 95),Z2044,Z2044⟩,Z3018⟩,⟨⟨Z493,(R Z4722 u120 120),Z493,Z493⟩,⟨(R Z1393 u95 95),(R (R Z5735 u112 112) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),Z7232,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,Z3380⟩,⟨⟨(R u71 Z742 71),Z4935,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,Z6719,Z1720,Z1720⟩,⟨Z2599,Z7567,Z2599,Z2599⟩,Z3611⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,⟨(R u84 Z1020 84),(R Z5370 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1952,Z6885,Z1952,Z1952⟩,⟨(R u126 Z2807 126),Z7817,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4488 u100 100) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5548 u120 120),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u57 Z2095 57),Z7058,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3060 121)⟩,⟨⟨Z548,(R Z4782 u76 76),Z548,Z548⟩,⟨(R u84 Z1435 84),(R Z5786 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2384 126),Z7272,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3430⟩,⟨⟨(R u65 Z851 65),(R Z5000 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u100 100),(R Z6739 u95 95),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2635,(R Z7603 u95 95),Z2635,Z2635⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z5029 u112 112),Z864,Z864⟩,⟨Z1765,Z6750,Z1765,Z1765⟩,⟨Z2644,Z7613,Z2644,Z2644⟩⟩,⟨⟨(R Z166 u20 20),(R Z3895 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1032,Z5380,Z1032,Z1032⟩,⟨Z1957,Z6891,Z1957,Z1957⟩,⟨Z2825,Z7826,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4504 u100 100) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R (R Z5569 u112 112) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z7085,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u108 Z3107 108)⟩,⟨⟨(R (R Z572 u16 16) u44 44),(R (R Z4796 u76 76) u120 120),(R (R Z572 u16 16) u44 44),(R (R Z572 u16 16) u44 44)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5800 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z7280,Z2401,Z2401⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),Z5233,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1817,Z6800,Z1817,Z1817⟩,⟨Z2664,Z7668,Z2664,Z2664⟩⟩,⟨⟨Z272,(R (R Z4038 u76 76) u120 120),Z272,Z272⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5415 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6912,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2885⟩,⟨⟨(R u65 Z427 65),(R Z4596 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5669 u100 100) u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2180,(R Z7138 u95 95),Z2180,Z2180⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z651,(R Z4849 u76 76),Z651,Z651⟩,⟨(R u126 Z1545 126),(R (R Z5844 u112 112) u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2509 57),(R Z7365 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),(R Z5289 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1876,Z6832,Z1876,Z1876⟩,⟨(R Z2691 u20 20),Z7741,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4288 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,Z5471,Z1127,Z1127⟩,⟨(R u71 Z2019 71),Z6964,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z476,(R Z4668 u112 112),Z476,Z476⟩,⟨Z1355,(R Z5696 u100 100),Z1355,Z1355⟩,⟨Z2226,Z7205,Z2226,Z2226⟩,Z3351⟩,⟨⟨Z703,(R (R Z4887 u76 76) u112 112),Z703,Z703⟩,⟨(R u65 Z1689 65),Z6410,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z7511,Z2576,Z2576⟩,Z3569⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u84 Z1009 84),(R Z5333 u112 112),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1923,Z6858,Z1923,Z1923⟩,⟨Z2757,(R Z7771 u95 95),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z330 71),(R Z4360 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5522 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,Z6999,Z2052,Z2052⟩,(R u57 Z3033 57)⟩,⟨⟨Z509,(R Z4745 u76 76),Z509,Z509⟩,⟨Z1410,Z5759,Z1410,Z1410⟩,⟨(R (R Z2319 u46 46) u61 61),Z7254,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3388⟩,⟨⟨(R (R u80 (R Z806 u76 76) 80) u112 112),(R Z4959 u112 112),(R (R u80 (R Z806 u76 76) 80) u112 112),(R (R u80 (R Z806 u76 76) 80) u112 112)⟩,⟨Z1732,Z6724,Z1732,Z1732⟩,⟨Z2610,(R Z7588 u95 95),Z2610,Z2610⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3694,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z887 u20 20),(R Z5040 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1787,(R Z6755 u95 95),Z1787,Z1787⟩,⟨Z2649,Z7633,Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3939,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R Z5390 u112 112),Z1051,Z1051⟩,⟨Z1962,Z6895,Z1962,Z1962⟩,(R Z2846 u63 63)⟩,⟨⟨(R u71 Z370 71),Z4530,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),(R Z5653 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z7100,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3206 126)⟩,⟨⟨Z621,(R Z4807 u76 76),Z621,Z621⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5818 u112 112),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2427 u63 63),Z7309,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5251 u100 100) u112 112),Z917,Z917⟩,⟨Z1824,Z6810,Z1824,Z1824⟩,⟨Z2668,Z7692,Z2668,Z2668⟩⟩,⟨⟨Z289,Z4116,Z289,Z289⟩,⟨Z1106,(R Z5443 u100 100),Z1106,Z1106⟩,⟨(R u7 Z1990 7),Z6921,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u64 Z2895 64)⟩,⟨⟨Z436,(R Z4612 u120 120),Z436,Z436⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5680 u100 100) u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2207,Z7147,Z2207,Z2207⟩,Z3319⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4861 u76 76) u112 112),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1575 u32 32) u63 63),(R (R Z5850 u112 112) u120 120),(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨(R u121 Z2535 121),Z7386,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z997 84),(R Z5294 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1895,(R Z6839 u95 95),Z1895,Z1895⟩,⟨(R u84 Z2707 84),Z7749,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z317 7),Z4305,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5485 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z6974,Z2030,Z2030⟩,(R u121 Z2962 121)⟩,⟨⟨Z486,Z4688,Z486,Z486⟩,⟨Z1376,(R (R Z5702 u100 100) u120 120),Z1376,Z1376⟩,⟨Z2241,Z7219,Z2241,Z2241⟩,Z3357⟩,⟨⟨(R u7 Z720 7),(R (R Z4898 u76 76) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z6634,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7526,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3585⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3839,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5353 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,Z6868,Z1931,Z1931⟩,⟨(R Z2766 u125 125),(R Z7789 u95 95),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z334,Z4416,Z334,Z334⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5527 u100 100),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7022,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u121 Z3047 121)⟩,⟨⟨Z519,(R (R Z4772 u76 76) u100 100),Z519,Z519⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z5768 u112 112),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2336,(R Z7260 u95 95),Z2336,Z2336⟩,Z3417⟩,⟨⟨(R u1 Z823 1),(R Z4972 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,Z6731,Z1743,Z1743⟩,⟨Z2619,Z7592,Z2619,Z2619⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,Z5198,Z895,Z895⟩,⟨Z1802,Z6762,Z1802,Z1802⟩,⟨Z2656,Z7641,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3990 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1073,(R Z5398 u112 112),Z1073,Z1073⟩,⟨Z1969,Z6900,Z1969,Z1969⟩,(R u127 Z2862 127)⟩,⟨⟨(R u1 Z398 1),Z4548,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R Z5658 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7116,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z631,(R (R Z4823 u76 76) u120 120),Z631,Z631⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5829 u120 120),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u127 Z2441 127),Z7322,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z5265 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,Z6816,Z1831,Z1831⟩,⟨Z2674,Z7707,Z2674,Z2674⟩⟩,⟨⟨Z293,Z4232,Z293,Z293⟩,⟨Z1114,(R Z5452 u100 100),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6930,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z453,Z4644,Z453,Z453⟩,⟨Z1336,(R Z5685 u100 100),Z1336,Z1336⟩,⟨(R u108 Z2216 108),Z7158,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3323⟩,⟨⟨(R u80 Z680 80),(R (R Z4869 u76 76) u112 112),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5866 u120 120),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u121 Z2544 121),Z7494,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1001 84),Z5301,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1905,Z6843,Z1905,Z1905⟩,⟨(R (R Z2740 u54 54) u61 61),Z7754,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4322 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R (R Z5491 u112 112) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,Z6980,Z2038,Z2038⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z490 u76 76),Z4704,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1390 u95 95),(R Z5725 u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z7227,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,Z3375⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4926,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1704 65),Z6714,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2592,Z7547,Z2592,Z2592⟩,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z5360 u100 100) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6876,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),Z7806,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4478 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5539 u120 120),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2083,Z7048,Z2083,Z2083⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R Z543 u76 76),(R Z4778 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u84 Z1429 84),(R Z5772 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2347 u125 125),Z7266,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3425⟩,⟨⟨(R u65 Z845 65),(R (R Z4995 u100 100) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,Z6736,Z1756,Z1756⟩,⟨Z2632,(R Z7598 u95 95),Z2632,Z2632⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),(R Z5215 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1813 u100 100),Z6795,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2660,Z7650,Z2660,Z2660⟩⟩,⟨⟨Z267,(R Z4016 u76 76),Z267,Z267⟩,⟨Z1077,(R Z5405 u120 120),Z1077,Z1077⟩,⟨Z1974,Z6907,Z1974,Z1974⟩,(R u127 Z2868 127)⟩,⟨⟨(R u65 Z418 65),Z4570,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5664 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2166 108),Z7126,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z646,(R (R Z4843 u76 76) u100 100),Z646,Z646⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5838 u112 112),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R Z2449 u112 112),(R Z7334 u95 95),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z944 84),(R Z5278 u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1842 u44 44),Z6824,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2683,Z7725,Z2683,Z2683⟩⟩,⟨⟨Z297,(R Z4266 u100 100),Z297,Z297⟩,⟨Z1123,Z5462,Z1123,Z1123⟩,⟨(R u71 Z2012 71),Z6954,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z462,(R Z4660 u112 112),Z462,Z462⟩,⟨Z1341,(R (R (R Z5690 u100 100) u112 112) u120 120),Z1341,Z1341⟩,⟨(R u108 Z2222 108),Z7183,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3328⟩,⟨⟨(R u80 Z690 80),(R (R Z4883 u76 76) u112 112),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1659,Z6030,Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z7505,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3822,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1005 84),Z5321,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1919,(R Z6851 u95 95),Z1919,Z1919⟩,⟨Z2746,Z7762,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z326 71),(R Z4344 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z5500 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,Z6987,Z2047,Z2047⟩,(R u57 Z3020 57)⟩,⟨⟨Z496,(R Z4724 u120 120),Z496,Z496⟩,⟨Z1394,(R Z5736 u112 112),Z1394,Z1394⟩,⟨Z2295,Z7241,Z2295,Z2295⟩,Z3382⟩,⟨⟨(R u71 Z746 71),(R Z4945 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,Z6720,Z1723,Z1723⟩,⟨Z2602,Z7568,Z2602,Z2602⟩,Z3613⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3866,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1021 84),Z5371,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1953,Z6887,Z1953,Z1953⟩,⟨(R u126 Z2815 126),Z7818,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4490 u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u96 Z1222 96),(R Z5552 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2112 121),Z7061,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3071⟩,⟨⟨Z549,(R (R Z4787 u76 76) u100 100),Z549,Z549⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5789 u112 112),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u126 Z2391 126),Z7273,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3433⟩,⟨⟨(R u65 Z853 65),Z5015,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u100 100),Z6740,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2637,Z7605,Z2637,Z2637⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,(R Z5033 u120 120),Z873,Z873⟩,⟨Z1768,Z6751,Z1768,Z1768⟩,⟨Z2645,Z7616,Z2645,Z2645⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3915,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1044,(R Z5383 u112 112),Z1044,Z1044⟩,⟨Z1959,(R Z6892 u95 95),Z1959,Z1959⟩,⟨Z2826,Z7834,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z367 71),(R Z4508 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1244 57),(R Z5570 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),Z7088,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u108 Z3117 108)⟩,⟨⟨Z599,(R Z4797 u76 76),Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5804 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,Z7281,Z2402,Z2402⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R Z5247 u100 100),Z907,Z907⟩,⟨Z1819,Z6801,Z1819,Z1819⟩,⟨Z2665,Z7671,Z2665,Z2665⟩⟩,⟨⟨Z285,(R (R Z4040 u76 76) u120 120),Z285,Z285⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5424 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z6915,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u64 Z2886 64)⟩,⟨⟨(R u65 Z428 65),Z4598,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5670 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2187,(R Z7140 u95 95),Z2187,Z2187⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z652,(R (R Z4852 u76 76) u112 112),Z652,Z652⟩,⟨(R u126 Z1546 126),(R Z5845 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),Z7370,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),Z5290,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1879,Z6833,Z1879,Z1879⟩,⟨Z2694,Z7742,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z309 7),Z4292,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1128,(R Z5474 u112 112),Z1128,Z1128⟩,⟨(R u71 Z2021 71),Z6971,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z483,(R Z4682 u120 120),Z483,Z483⟩,⟨Z1358,(R Z5698 u100 100),Z1358,Z1358⟩,⟨Z2228,Z7208,Z2228,Z2228⟩,Z3352⟩,⟨⟨Z705,(R (R Z4891 u76 76) u120 120),Z705,Z705⟩,⟨(R u65 Z1692 65),Z6550,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7512,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5337 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,Z6861,Z1924,Z1924⟩,⟨Z2758,(R Z7774 u95 95),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z331 71),(R Z4374 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5524 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,(R Z7004 u95 95),Z2053,Z2053⟩,(R u57 Z3034 57)⟩,⟨⟨Z514,(R (R Z4748 u76 76) u120 120),Z514,Z514⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5761 u112 112),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7255,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3390⟩,⟨⟨Z811,Z4961,Z811,Z811⟩,⟨Z1734,Z6725,Z1734,Z1734⟩,⟨Z2611,Z7589,Z2611,Z2611⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z888 u20 20),(R Z5044 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1788,Z6756,Z1788,Z1788⟩,⟨Z2651,(R Z7634 u95 95),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3963 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R Z5394 u120 120),Z1058,Z1058⟩,⟨Z1963,Z6896,Z1963,Z1963⟩,(R Z2849 u63 63)⟩,⟨⟨Z387,Z4532,Z387,Z387⟩,⟨(R u121 Z1268 121),(R Z5655 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,Z7102,Z2136,Z2136⟩,(R u126 Z3207 126)⟩,⟨⟨Z625,(R (R Z4810 u76 76) u120 120),Z625,Z625⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z5820 u112 112) u120 120),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2438,Z7310,Z2438,Z2438⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z932,(R Z5252 u100 100),Z932,Z932⟩,⟨Z1825,Z6811,Z1825,Z1825⟩,⟨Z2669,Z7695,Z2669,Z2669⟩⟩,⟨⟨Z290,Z4200,Z290,Z290⟩,⟨Z1108,(R (R Z5447 u100 100) u112 112),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z6922,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2897⟩,⟨⟨Z440,Z4614,Z440,Z440⟩,⟨Z1322,(R Z5681 u100 100),Z1322,Z1322⟩,⟨(R Z2210 u44 44),Z7152,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3320⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4862 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5854 u120 120),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u121 Z2538 121),Z7390,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),(R (R Z5295 u112 112) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1897,Z6840,Z1897,Z1897⟩,⟨(R (R Z2713 u100 100) u120 120),Z7751,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4306,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z5488 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2031,Z6975,Z2031,Z2031⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z487 u76 76),(R Z4698 u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1387,(R Z5703 u100 100),Z1387,Z1387⟩,⟨(R u108 Z2271 108),Z7220,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3359⟩,⟨⟨(R u7 Z722 7),(R Z4899 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z6666,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2587,Z7529,Z2587,Z2587⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1014 84),(R Z5355 u100 100),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1937,Z6869,Z1937,Z1937⟩,⟨(R Z2767 u125 125),Z7798,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4470 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5528 u100 100),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7029,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u121 Z3048 121)⟩,⟨⟨Z535,(R Z4773 u76 76),Z535,Z535⟩,⟨(R u96 Z1421 96),(R Z5769 u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2342 u125 125),(R Z7262 u95 95),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3418⟩,⟨⟨(R u1 Z828 1),(R Z4976 u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1744,Z6732,Z1744,Z1744⟩,⟨Z2620,Z7594,Z2620,Z2620⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z5201 u112 112),Z897,Z897⟩,⟨Z1803,Z6772,Z1803,Z1803⟩,⟨Z2657,Z7642,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4002 u76 76) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1074,(R Z5399 u112 112),Z1074,Z1074⟩,⟨Z1971,Z6903,Z1971,Z1971⟩,Z2863⟩,⟨⟨(R u1 Z401 1),(R Z4562 u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),(R Z5659 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7118,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u127 Z3254 127)⟩,⟨⟨Z632,(R (R Z4838 u76 76) u100 100),Z632,Z632⟩,⟨(R u126 Z1533 126),(R Z5832 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u127 Z2443 127),Z7327,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u20 20),Z5266,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1834,Z6817,Z1834,Z1834⟩,⟨Z2677,Z7713,Z2677,Z2677⟩⟩,⟨⟨Z294,(R Z4244 u120 120),Z294,Z294⟩,⟨Z1118,(R Z5457 u112 112),Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z6947,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z456,(R Z4650 u112 112),Z456,Z456⟩,⟨Z1337,(R (R Z5687 u100 100) u112 112),Z1337,Z1337⟩,⟨(R u108 Z2217 108),Z7165,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3324⟩,⟨⟨(R u80 Z682 80),(R (R Z4873 u76 76) u120 120),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5869 u120 120),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u121 Z2547 121),Z7501,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),(R Z5304 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1908,Z6846,Z1908,Z1908⟩,⟨(R (R Z2741 u54 54) u61 61),Z7757,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4323 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z5492 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z6981,Z2041,Z2041⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z491,(R Z4712 u120 120),Z491,Z491⟩,⟨Z1391,(R Z5729 u120 120),Z1391,Z1391⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z7228,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3376⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4927,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1706,Z6717,Z1706,Z1706⟩,⟨Z2596,Z7550,Z2596,Z2596⟩,Z3609⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R u84 Z1018 84),(R Z5361 u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6883,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2803 126),Z7810,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4482 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1210 96),Z5540,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2086 57),Z7051,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z544 u76 76),(R Z4779 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5776 u120 120),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u126 Z2380 126),Z7267,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3427⟩,⟨⟨(R u65 Z847 65),(R Z4996 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z6737,Z1757,Z1757⟩,⟨Z2633,(R Z7600 u95 95),Z2633,Z2633⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),(R Z5219 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1814 u100 100),Z6796,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2661,(R Z7654 u95 95),Z2661,Z2661⟩⟩,⟨⟨Z268,(R (R Z4022 u76 76) u112 112),Z268,Z268⟩,⟨Z1079,(R Z5409 u120 120),Z1079,Z1079⟩,⟨Z1975,Z6909,Z1975,Z1975⟩,(R u127 Z2869 127)⟩,⟨⟨(R u65 Z421 65),(R Z4578 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,(R (R Z5665 u100 100) u112 112),Z1282,Z1282⟩,⟨(R u108 Z2173 108),(R Z7128 u95 95),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z647,(R (R Z4845 u76 76) u100 100),Z647,Z647⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5839 u112 112),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u64 Z2462 64),Z7357,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),(R Z5282 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1844 u44 44),Z6828,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2688 u20 20),(R Z7734 u95 95),(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z298,Z4272,Z298,Z298⟩,⟨Z1124,(R Z5466 u112 112),Z1124,Z1124⟩,⟨(R u71 Z2013 71),Z6959,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2951 121)⟩,⟨⟨Z464,(R (R Z4662 u112 112) u120 120),Z464,Z464⟩,⟨Z1346,(R (R Z5691 u100 100) u112 112),Z1346,Z1346⟩,⟨(R u108 Z2223 108),Z7185,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3331⟩,⟨⟨(R u80 Z691 80),(R (R Z4884 u76 76) u112 112),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u1 Z1663 1),Z6094,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,Z7506,Z2556,Z2556⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1006 84),Z5322,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1920,(R Z6854 u95 95),Z1920,Z1920⟩,⟨Z2748,Z7766,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z327 71),Z4346,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z5504,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,Z6993,Z2048,Z2048⟩,(R u57 Z3021 57)⟩,⟨⟨Z499,(R Z4734 u76 76),Z499,Z499⟩,⟨Z1397,Z5748,Z1397,Z1397⟩,⟨Z2310,Z7243,Z2310,Z2310⟩,Z3384⟩,⟨⟨(R u71 Z749 71),Z4946,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,Z6721,Z1724,Z1724⟩,⟨Z2605,Z7572,Z2605,Z2605⟩,Z3620⟩⟩,⟨⟨⟨Z163,Z3868,Z163,Z163⟩,⟨(R u84 Z1022 84),(R Z5375 u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1954,Z6888,Z1954,Z1954⟩,⟨(R u126 Z2816 126),Z7820,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4494 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5556 u120 120),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u121 Z2115 121),Z7063,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 Z3076 64)⟩,⟨⟨Z554,(R Z4788 u76 76),Z554,Z554⟩,⟨Z1447,(R Z5793 u120 120),Z1447,Z1447⟩,⟨(R u126 Z2393 126),Z7275,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3434⟩,⟨⟨(R u65 Z854 65),(R Z5018 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u100 100),Z6741,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2640,Z7607,Z2640,Z2640⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R Z5036 u112 112),Z882,Z882⟩,⟨Z1771,Z6753,Z1771,Z1771⟩,⟨Z2646,Z7618,Z2646,Z2646⟩⟩,⟨⟨Z194,(R Z3927 u100 100),Z194,Z194⟩,⟨Z1046,(R Z5387 u120 120),Z1046,Z1046⟩,⟨Z1960,Z6893,Z1960,Z1960⟩,⟨Z2832,Z7835,Z2832,Z2832⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4518,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1248 57),(R Z5578 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z7090,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3119 u128 128)⟩,⟨⟨Z609,(R (R Z4801 u76 76) u100 100),Z609,Z609⟩,⟨Z1490,(R Z5814 u120 120),Z1490,Z1490⟩,⟨Z2408,Z7285,Z2408,Z2408⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,(R Z5248 u100 100),Z910,Z910⟩,⟨Z1821,Z6804,Z1821,Z1821⟩,⟨Z2666,Z7676,Z2666,Z2666⟩⟩,⟨⟨Z286,(R Z4042 u76 76),Z286,Z286⟩,⟨Z1103,(R Z5428 u120 120),Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z6918,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u64 Z2887 64)⟩,⟨⟨(R u65 Z430 65),Z4602,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1312 u58 58),(R (R Z5673 u100 100) u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2189,Z7145,Z2189,Z2189⟩,Z3317⟩,⟨⟨Z657,(R Z4853 u76 76),Z657,Z657⟩,⟨Z1564,(R (R Z5847 u112 112) u120 120),Z1564,Z1564⟩,⟨(R u57 Z2518 57),Z7375,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R Z5292 u112 112),Z958,Z958⟩,⟨Z1893,Z6834,Z1893,Z1893⟩,⟨(R u84 Z2696 84),Z7743,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z314 7),Z4294,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5478 u120 120),Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z6972,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z484,(R Z4684 u120 120),Z484,Z484⟩,⟨Z1369,(R (R Z5699 u100 100) u120 120),Z1369,Z1369⟩,⟨Z2233,Z7210,Z2233,Z2233⟩,Z3353⟩,⟨⟨(R u7 Z716 7),(R Z4892 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z6602,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7513 u95 95),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1011 84),Z5338,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1925,Z6864,Z1925,Z1925⟩,⟨Z2761,(R Z7777 u95 95),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z332 71),(R Z4396 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R Z5525 u100 100) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,Z7011,Z2055,Z2055⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z515,(R Z4749 u76 76),Z515,Z515⟩,⟨(R (R Z1416 u20 20) u32 32),(R Z5765 u120 120),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2332,(R Z7257 u95 95),Z2332,Z2332⟩,Z3413⟩,⟨⟨(R u1 Z814 1),(R Z4963 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,Z6726,Z1735,Z1735⟩,⟨Z2612,Z7590,Z2612,Z2612⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z892 84),(R Z5054 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1790,Z6757,Z1790,Z1790⟩,⟨Z2652,Z7636,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3967,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,Z5395,Z1070,Z1070⟩,⟨Z1966,Z6898,Z1966,Z1966⟩,(R Z2850 u63 63)⟩,⟨⟨(R u1 Z389 1),(R Z4541 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R (R Z5656 u100 100) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,Z7107,Z2145,Z2145⟩,(R u126 Z3208 126)⟩,⟨⟨Z628,(R Z4811 u76 76),Z628,Z628⟩,⟨(R Z1498 u125 125),(R Z5821 u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2439 127),Z7315,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R (R Z5255 u100 100) u120 120),Z935,Z935⟩,⟨Z1828,Z6812,Z1828,Z1828⟩,⟨Z2671,(R Z7698 u95 95),Z2671,Z2671⟩⟩,⟨⟨Z291,(R Z4206 u100 100),Z291,Z291⟩,⟨Z1109,(R Z5448 u100 100),Z1109,Z1109⟩,⟨(R u7 Z1993 7),Z6926,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z446,(R Z4624 u112 112),Z446,Z446⟩,⟨Z1326,(R Z5682 u100 100),Z1326,Z1326⟩,⟨(R Z2212 u44 44),Z7153,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3321⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4865 u76 76) u120 120),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1578 u32 32) u63 63),Z5855,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u121 Z2541 121),Z7489,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),(R Z5296 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1898,Z6841,Z1898,Z1898⟩,⟨Z2719,Z7752,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),Z4307,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R Z5489 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2035,Z6976,Z2035,Z2035⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R Z488 u76 76),(R Z4699 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1388 u95 95),(R (R Z5705 u100 100) u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z7222,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,Z3372⟩,⟨⟨(R u7 Z723 7),(R (R Z4901 u76 76) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z6682,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2589,(R Z7532 u95 95),Z2589,Z2589⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1015 84),(R (R Z5356 u100 100) u112 112),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6872,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),Z7801,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4474 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),(R (R Z5529 u100 100) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7040,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z540 u76 76),(R Z4774 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5770 u112 112),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R Z2344 u125 125),(R Z7263 u95 95),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3422⟩,⟨⟨(R u65 Z840 65),(R Z4991 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z6734,Z1746,Z1746⟩,⟨Z2623,Z7595,Z2623,Z2623⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,(R Z5205 u120 120),Z899,Z899⟩,⟨Z1805,Z6774,Z1805,Z1805⟩,⟨Z2658,Z7647,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4006 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1075,(R (R Z5400 u112 112) u120 120),Z1075,Z1075⟩,⟨Z1972,Z6905,Z1972,Z1972⟩,(R u127 Z2865 127)⟩,⟨⟨(R u1 Z402 1),(R Z4564 u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),(R (R Z5660 u100 100) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7121,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z635,(R (R Z4841 u76 76) u100 100),Z635,Z635⟩,⟨(R u126 Z1535 126),Z5833,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2444 127),Z7329,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R Z5270 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1837,Z6818,Z1837,Z1837⟩,⟨Z2678,Z7716,Z2678,Z2678⟩⟩,⟨⟨Z295,Z4246,Z295,Z295⟩,⟨Z1119,Z5458,Z1119,Z1119⟩,⟨(R u71 Z2007 71),Z6949,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z459,(R Z4654 u112 112),Z459,Z459⟩,⟨Z1339,(R (R Z5688 u100 100) u112 112),Z1339,Z1339⟩,⟨(R u108 Z2219 108),Z7176,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3325⟩,⟨⟨Z683,(R (R Z4876 u76 76) u112 112),Z683,Z683⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5962,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u121 Z2548 121),Z7502,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3808,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1003 84),(R Z5310 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1911,(R Z6848 u95 95),Z1911,Z1911⟩,⟨(R (R Z2743 u54 54) u61 61),Z7760,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4330,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z5496 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,Z6982,Z2042,Z2042⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z492 u76 76),Z4716,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1392 u95 95),(R Z5732 u112 112),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z7231,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,Z3378⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4930 u112 112),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1712,Z6718,Z1712,Z1712⟩,⟨Z2598,Z7559,Z2598,Z2598⟩,Z3610⟩⟩,⟨⟨⟨Z156,Z3862,Z156,Z156⟩,⟨(R u84 Z1019 84),(R Z5366 u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1951,Z6884,Z1951,Z1951⟩,⟨(R u126 Z2806 126),Z7815,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4486 u100 100) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5544 u112 112),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u57 Z2089 57),Z7052,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121)⟩,⟨⟨Z545,(R (R Z4781 u76 76) u120 120),Z545,Z545⟩,⟨(R u96 Z1433 96),(R Z5783 u120 120),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2382 126),Z7270,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3428⟩,⟨⟨(R u65 Z849 65),(R (R Z4999 u100 100) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z6738,Z1758,Z1758⟩,⟨Z2634,(R Z7602 u95 95),Z2634,Z2634⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),Z5220,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1815 u100 100),Z6798,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2662,Z7662,Z2662,Z2662⟩⟩,⟨⟨Z269,(R Z4028 u76 76),Z269,Z269⟩,⟨Z1082,(R Z5412 u120 120),Z1082,Z1082⟩,⟨Z1976,Z6910,Z1976,Z1976⟩,(R Z2874 u120 120)⟩,⟨⟨(R u65 Z422 65),(R Z4580 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z5666 u100 100),Z1288,Z1288⟩,⟨(R u108 Z2175 108),Z7130,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨Z649,(R (R (R Z4846 u76 76) u100 100) u120 120),Z649,Z649⟩,⟨(R u126 (R u96 Z1542 96) 126),(R (R Z5840 u112 112) u120 120),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R (R Z2476 u16 16) u44 44) u46 46),Z7359,(R (R (R Z2476 u16 16) u44 44) u46 46),(R (R (R Z2476 u16 16) u44 44) u46 46)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),Z5283,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1871,Z6829,Z1871,Z1871⟩,⟨(R Z2689 u20 20),(R Z7738 u95 95),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z304 7),Z4280,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,Z5468,Z1125,Z1125⟩,⟨(R u71 Z2016 71),Z6961,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2952 121)⟩,⟨⟨Z472,(R (R Z4664 u112 112) u120 120),Z472,Z472⟩,⟨Z1347,(R Z5693 u100 100),Z1347,Z1347⟩,⟨(R u108 Z2224 108),Z7203,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3337⟩,⟨⟨(R u80 Z692 80),(R (R Z4885 u76 76) u112 112),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u1 Z1666 1),Z6138,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z7507,Z2560,Z2560⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),(R Z5324 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1921,Z6856,Z1921,Z1921⟩,⟨Z2749,Z7768,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z328 71),Z4350,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z5506 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2049,Z6995,Z2049,Z2049⟩,(R u57 Z3022 57)⟩,⟨⟨Z500,(R (R Z4739 u76 76) u100 100),Z500,Z500⟩,⟨Z1398,(R Z5750 u120 120),Z1398,Z1398⟩,⟨(R (R Z2316 u46 46) u61 61),Z7250,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3385⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R Z4949 u120 120),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1726,(R Z6722 u95 95),Z1726,Z1726⟩,⟨Z2607,Z7578,Z2607,Z2607⟩,Z3633⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3875,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,Z5376,Z1023,Z1023⟩,⟨Z1955,Z6889,Z1955,Z1955⟩,⟨(R u126 Z2818 126),Z7824,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4498 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R Z5566 u112 112),Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z7083,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨Z560,(R (R Z4792 u76 76) u112 112),Z560,Z560⟩,⟨Z1459,(R Z5798 u112 112),Z1459,Z1459⟩,⟨(R u126 Z2394 126),Z7276,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3439⟩,⟨⟨(R u65 Z856 65),Z5019,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u100 100),Z6743,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2642,Z7610,Z2642,Z2642⟩,Z3671⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31153 ok31153)
