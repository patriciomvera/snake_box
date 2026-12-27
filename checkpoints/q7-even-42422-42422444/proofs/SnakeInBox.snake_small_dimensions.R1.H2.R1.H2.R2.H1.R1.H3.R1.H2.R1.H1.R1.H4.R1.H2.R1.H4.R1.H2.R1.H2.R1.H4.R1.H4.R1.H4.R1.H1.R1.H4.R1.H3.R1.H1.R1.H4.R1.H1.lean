import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s42538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 8781442893991406600212) (lf 57349)) (node (lf 11879637129) (lf 8412580087702768582708) (lf 8781560015069509140550) (lf 11879637129)) (node (lf 125907840344261) (lf 1053967665184194660) (lf 125907840344261) (lf 125907840344261)) (node (lf 8634112179769926238370) (lf 1130531061630828592) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95118293049477) (lf 3359063) (lf 8191147084731138834454) (lf 95118293049477)) (node (lf 4228259887) (lf 8412679167994082541622) (lf 4228259887) (lf 4228259887)) (node (lf 50033081294923) (lf 1103478675124649996) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860028488) (lf 1103512766159634536) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10256777044238822162438) (lf 105560632983559) (lf 8560118000500578123808) (lf 10256777044238822162438)) (node (lf 105015777091751) (lf 7822338327135587500096) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159329734856) (lf 1103490770423824406) (lf 123159329734856) (lf 123159329734856)) (node (lf 974899) (lf 8191120055436793167880) (lf 974899) (lf 974899))) (node (node (lf 1826967) (lf 1053928083168247836) (lf 8781505956480817807402) (lf 1826967)) (node (lf 69823216705583) (lf 112158642667596) (lf 69823216705583) (lf 69823216705583)) (node (lf 121510733373595) (lf 1103489671851704356) (lf 121510733373595) (lf 121510733373595)) (node (lf 991345) (lf 6789140486433576091660) (lf 991345) (lf 991345)))) (node (node (node (lf 1597573) (lf 3260721) (lf 8191246162823429537812) (lf 1597573)) (node (lf 1044936280432230564) (lf 981883682867068980) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 56630687899719) (lf 1130480481410842632) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229124) (lf 1103512762938409016) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1140957193) (lf 3457381) (lf 7453376400973216923670) (lf 1140957193)) (node (lf 12953460909) (lf 1026920778652483638) (lf 12953460909) (lf 12953460909)) (node (lf 128657491853515) (lf 1130534357749841932) (lf 128657491853515) (lf 128657491853515)) (node (lf 131407411962059) (lf 6493920521460625080328) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1261038684136964104) (lf 774704905868115996) (lf 8781695102167609573408) (lf 1261038684136964104)) (node (lf 9076653868811560468630) (lf 1026926276210622528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698602707) (lf 1130496975293464602) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 8560172030501967134728) (lf 2056371) (lf 2056371))) (node (node (lf 2617548835) (lf 7527109346167288709164) (lf 7674701315354766327856) (lf 2617548835)) (node (lf 35737953509409) (lf 1053958869493825620) (lf 35737953509409) (lf 35737953509409)) (node (lf 1826911) (lf 1130504672680280102) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 7305766414088694906892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3244351) (lf 7231844335302459260950) (lf 9463472261)) (node (lf 129205167022243) (lf 98964503134260) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535120453701) (lf 1130500272620437512) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726957799) (lf 1103496271069052996) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10403094675) (lf 3342703) (lf 7305631313796454940698) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 8043681238323460374586) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121509793849485) (lf 1103486372243030036) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 7231799291609604079624) (lf 1957999) (lf 1957999))) (node (node (lf 981886983818403986) (lf 8043618171436002656284) (lf 8781541981979301953572) (lf 981886983818403986)) (node (lf 105565532897460) (lf 963880279876485192) (lf 105565532897460) (lf 105565532897460)) (node (lf 9003002017000365523092) (lf 1130494776672829472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798679) (lf 6051198665889813790732) (lf 7986798679) (lf 7986798679))) (node (node (lf 55528894341157) (lf 8043744281021662281772) (lf 7453376419664914595896) (lf 55528894341157)) (node (lf 1597507) (lf 1035945569556414550) (lf 1597507) (lf 1597507)) (node (lf 15101321431) (lf 1103478677137915946) (lf 15101321431) (lf 15101321431)) (node (lf 3326221) (lf 7674521155976508391444) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1140924421) (lf 3162443) (lf 7453232285785140805654) (lf 1140924421)) (node (lf 103915460059301) (lf 8265006136212335362102) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455614601) (lf 1130531058946473992) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 1103496271471706186) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626131) (lf 3416479) (lf 6272631663363885400096) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 981886981401952314) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376005711) (lf 1130488178931875862) (lf 6376005711) (lf 6376005711)) (node (lf 16040935654) (lf 6789122469836043321352) (lf 16040935654) (lf 16040935654))) (node (node (lf 103914386137229) (lf 954848890963263516) (lf 7674728331454972461094) (lf 103914386137229)) (node (lf 12953559227) (lf 1053952272424058952) (lf 12953559227) (lf 12953559227)) (node (lf 15101255893) (lf 1130517866417356832) (lf 15101255893) (lf 15101255893)) (node (lf 2007277) (lf 6493929530858903093260) (lf 2007277) (lf 2007277))) (node (node (lf 8412526040113556504708) (lf 94566053969964) (lf 7674737351848366751806) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1053962167089184858) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 1130534359763107882) (lf 6913040483) (lf 6913040483)) (node (lf 3293467) (lf 7010483405318030360596) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548869) (lf 3195179) (lf 7453313349478921994260) (lf 548869)) (node (lf 15637733513) (lf 900818889037381684) (lf 8560289158177139441734) (lf 15637733513)) (node (lf 125908377247941) (lf 125352782266468) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 1130507972423172152) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112160656171140) (lf 3359067) (lf 7305739397988488773654) (lf 112160656171140)) (node (lf 7449468971) (lf 8412697182392592056374) (lf 7449468971) (lf 7449468971)) (node (lf 58829979639883) (lf 1103486371706159116) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638241481) (lf 7231754255613330292744) (lf 15638241481) (lf 15638241481))) (node (node (lf 2214780949) (lf 126451354222603) (lf 7453367399271520305184) (lf 2214780949)) (node (lf 105015642841255) (lf 954868682172563520) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728595) (lf 1103496267982045206) (lf 1728595) (lf 1728595)) (node (lf 1666396739890462770) (lf 8560081958509419560968) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 4362346525) (lf 7822230229749414133804) (lf 7674737340853250474026) (lf 4362346525)) (node (lf 11732696719070832541742) (lf 1008922872280514644) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 9224371956933029609626) (lf 1130514568150859812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 925761) (lf 6789149493632830849036) (lf 925761) (lf 925761)))) (node (node (node (lf 106663500726404) (lf 3391797) (lf 8191264177221939052564) (lf 106663500726404)) (node (lf 1044936280432214152) (lf 8486529193584326639668) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98531217821735768226848774) (lf 1130485978969063432) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074085041038983332) (lf 1103490773108179006) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2214731785) (lf 3178857) (lf 8781541974282720559126) (lf 2214731785)) (node (lf 3959857203) (lf 1035927978309894198) (lf 3959857203) (lf 3959857203)) (node (lf 44535388921925) (lf 1103469879568367636) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234498250) (lf 7305577260705321746440) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 50031738724379) (lf 8486313007608072929308) (lf 8560054952304818077732) (lf 50031738724379)) (node (lf 66524279136309) (lf 1053947873438023744) (lf 66524279136309) (lf 66524279136309)) (node (lf 14698569875) (lf 1130511268944838682) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 8191246156226359771144) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11208532131) (lf 837764096744439852) (lf 8781541988576371720240) (lf 11208532131)) (node (lf 106115691421873) (lf 8412697199984778100822) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701911) (lf 1130511269750145062) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 8781541968785162420236) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 8560009908611962896406) (lf 10000375941)) (node (lf 1053944578930204834) (lf 7527109351664846848054) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535120453641) (lf 1130507969201946632) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608413863) (lf 1103512763743715396) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013723795) (lf 3359091) (lf 7674611231267590848538) (lf 12013723795)) (node (lf 1387139475112869908) (lf 8412634134196832010298) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 114912724033677) (lf 1103490770289606676) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929839) (lf 8191029983444245594120) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 15944730714125) (lf 8043645193033766928412) (lf 6789194543922755797030) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 981894678385999944) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12618104422856248672278) (lf 1130500274231050272) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 6789068428839538032652) (lf 16577781943) (lf 16577781943))) (node (node (lf 11611185315) (lf 8634058105779951190060) (lf 8781541992974418231352) (lf 11611185315)) (node (lf 5570650179) (lf 117655798153302) (lf 5570650179) (lf 5570650179)) (node (lf 53332689952801) (lf 1130507971483648042) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260687) (lf 6051225691885624573972) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13422895236) (lf 3457357) (lf 6494019608349008805910) (lf 13422895236)) (node (lf 103915728511117) (lf 864791192066850870) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 1130484879725854732) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 1103509465611436106) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117108525670533) (lf 864785690750451719) (lf 7305658338692754096160) (lf 117108525670533)) (node (lf 34638441930775) (lf 8634103149472806371386) (lf 34638441930775) (lf 34638441930775)) (node (lf 7449731147) (lf 1130493676490096662) (lf 7449731147) (lf 7449731147)) (node (lf 7584211049) (lf 8191075019440519381000) (lf 7584211049) (lf 7584211049))) (node (node (lf 8117414157133615939732) (lf 963856090218020892) (lf 7674755353052736733222) (lf 8117414157133615939732)) (node (lf 12953559221) (lf 954875278705459276) (lf 12953559221) (lf 12953559221)) (node (lf 123159665344712) (lf 1130531060557086752) (lf 123159665344712) (lf 123159665344712)) (node (lf 1941693) (lf 7453160222693544607756) (lf 1941693) (lf 1941693))) (node (node (lf 10847144912192639614982) (lf 8043600170231632674868) (lf 7453376426261984362564) (lf 10847144912192639614982)) (node (lf 55531042086981) (lf 119855224062042) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 1130507971886301232) (lf 7181492323) (lf 7181492323)) (node (lf 3178785) (lf 6272631656766815633428) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3375405) (lf 7305766418486741418004) (lf 286731)) (node (lf 12416491657) (lf 918833288486420532) (lf 8781587038866296668234) (lf 12416491657)) (node (lf 8412670172896167502018) (lf 126451891175526) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1603338648727093284) (lf 1103492971728814136) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 139275) (lf 3490139) (lf 8560117995003019984918) (lf 139275)) (node (lf 1450033) (lf 981884782378696758) (lf 1450033) (lf 1450033)) (node (lf 99740291233317385855918090) (lf 1103490769752735756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545429098570) (lf 8190984947447971807240) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3825475607) (lf 8456634379) (lf 7453376406470775062560) (lf 3825475607)) (node (lf 135802505322663) (lf 963875881829974080) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839151171) (lf 1103509462121775126) (lf 5839151171) (lf 5839151171)) (node (lf 2007251) (lf 7453313342881852227592) (lf 2007251) (lf 2007251))) (node (node (lf 6510092321) (lf 6863008545114027376684) (lf 8560289142783976652842) (lf 6510092321)) (node (lf 12819325111) (lf 1026937271326900308) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 1103509463061299236) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 8560081960708442816524) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 8781695095570539806740) (lf 2483101701)) (node (lf 58827831877675) (lf 1026919679543509044) (lf 58827831877675) (lf 58827831877675)) (node (lf 127008023060679) (lf 1130491476527284232) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 1103496270666399806) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436088337) (lf 3359083) (lf 8781559988681230073878) (lf 5436088337)) (node (lf 12550840499) (lf 100063612108854) (lf 12550840499) (lf 12550840499)) (node (lf 1495239061920104516) (lf 1103473178103300116) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9224444022773874507946) (lf 8559955857719852957704) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10404369013426299748362) (lf 6863008536317934354460) (lf 7010591500505180471332) (lf 10404369013426299748362)) (node (lf 4362543157) (lf 105561572900928) (lf 4362543157) (lf 4362543157)) (node (lf 186922681647124) (lf 1130517866014703642) (lf 186922681647124) (lf 186922681647124)) (node (lf 2023543) (lf 8191264170624869285896) (lf 2023543) (lf 2023543))) (node (node (lf 11476983971) (lf 7822320301741961707564) (lf 7453340390867895566392) (lf 11476983971)) (node (lf 106115557171377) (lf 981902374967394390) (lf 106115557171377) (lf 106115557171377)) (node (lf 69825364451407) (lf 1103496269055787046) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260681) (lf 6051207677487115059220) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 6789140491931134230550) (lf 13221666949)) (node (lf 26941055131661) (lf 8486340043499488362550) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 1130512367248523272) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941383) (lf 1103496271203270726) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7748434236364146507923) (lf 3539315) (lf 7010591495007622332442) (lf 7748434236364146507923)) (node (lf 103916265447603) (lf 954865383637680186) (lf 103916265447603) (lf 103916265447603)) (node (lf 8707854109071898132676) (lf 1130517865612050452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 61030076833871) (lf 6272586614173472079880) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1279039888305586188) (lf 8412616103305648078876) (lf 7231952430489609371686) (lf 1279039888305586188)) (node (lf 103916399648939) (lf 1026930674257133640) (lf 103916399648939) (lf 103916399648939)) (node (lf 14430134423) (lf 1130507970812559392) (lf 14430134423) (lf 14430134423)) (node (lf 8121032761) (lf 7453151215494289850380) (lf 8121032761) (lf 8121032761))) (node (node (lf 125906229436579) (lf 1026915281094344748) (lf 8781560007372927746104) (lf 125906229436579)) (node (lf 14161584323) (lf 1008926171352268890) (lf 14161584323) (lf 14161584323)) (node (lf 15101321377) (lf 1130512369530224682) (lf 15101321377) (lf 15101321377)) (node (lf 3227927) (lf 6789095454835348815892) (lf 3227927) (lf 3227927)))) (node (node (node (lf 614411) (lf 3293521) (lf 7453250300183650320406) (lf 614411)) (node (lf 6936768500368374268044) (lf 8043699250522946633782) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490495625) (lf 1103469879031496716) (lf 13490495625) (lf 13490495625)) (node (lf 66527500755017) (lf 1130525566220091472) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 954848892909928580) (lf 864793387331960839) (lf 8781415878990712094752) (lf 954848892909928580)) (node (lf 30239992635415) (lf 1035930177333149754) (lf 30239992635415) (lf 30239992635415)) (node (lf 1712209) (lf 1130496975025029142) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 6272640657369000624136) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1319067) (lf 1026906484464451612) (lf 7010591503803715354666) (lf 1319067)) (node (lf 12685058205) (lf 981896877409255500) (lf 12685058205) (lf 12685058205)) (node (lf 15034122440) (lf 1103475378200330276) (lf 15034122440) (lf 15034122440)) (node (lf 8523735103) (lf 8781325796003048243212) (lf 8523735103) (lf 8523735103))) (node (node (lf 15503515811) (lf 819754096281436212) (lf 7674755369545411149892) (lf 15503515811)) (node (lf 97926681115941660810297348) (lf 1026943868799320160) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772459235) (lf 1130512369932877872) (lf 15772459235) (lf 15772459235)) (node (lf 3522851) (lf 6494001592850987663380) (lf 3522851) (lf 3522851))))) (node (node (node (node (lf 548899) (lf 3522861) (lf 7674728321559367811092) (lf 548899)) (node (lf 15637881009) (lf 954862085102796852) (lf 15637881009) (lf 15637881009)) (node (lf 8412670172895966150788) (lf 128651317084266) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 1103503966845255736) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385035) (lf 3514795) (lf 7674728322658879438870) (lf 385035)) (node (lf 11216124826914795126800) (lf 1008906380545622070) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 129207314784459) (lf 1130517865075179532) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407546245347) (lf 5903624711100845686792) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 3825377289) (lf 7822194192156302082076) (lf 7674755349754201849888) (lf 3825377289)) (node (lf 9076653869361651925158) (lf 1008911877164236864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430150867) (lf 1103469879971020826) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 8781478916191355863048) (lf 2023635) (lf 2023635))) (node (node (lf 15101075617) (lf 819749697698054188) (lf 7453313364872084783152) (lf 15101075617)) (node (lf 35738356228129) (lf 1035944470581657684) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101304989) (lf 1130496976098770982) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 7453313345080875483148) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 6125039690877872898070) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1053941276368257076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035945575462789314) (lf 1130494775062216712) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 61029808136231) (lf 1130531062570352702) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1812111379) (lf 3162479) (lf 8781650060673777647638) (lf 1812111379)) (node (lf 12282388643) (lf 8633941019886220738618) (lf 12282388643) (lf 12282388643)) (node (lf 121510062301387) (lf 1103478675661520916) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676941) (lf 6272568599774962565128) (lf 15906676941) (lf 15906676941))) (node (node (lf 102814874558611) (lf 8633895967397272535068) (lf 7305766427282834440228) (lf 102814874558611)) (node (lf 106115288719541) (lf 954873079682203720) (lf 106115288719541) (lf 106115288719541)) (node (lf 14295916693) (lf 1130534358689366042) (lf 14295916693) (lf 14295916693)) (node (lf 8121147447) (lf 8781695088973470040072) (lf 8121147447) (lf 8121147447))) (node (node (lf 15235113123) (lf 8043699245025388494892) (lf 7453367412465659838520) (lf 15235113123)) (node (lf 869299194305118368) (lf 1026938370301657174) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 12913288357932668993614) (lf 1103509463195516966) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3195149) (lf 7010438369321756573716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3227975) (lf 8191093041535610290198) (lf 188423)) (node (lf 1351104630041640972) (lf 837769594705231926) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 128106595147973) (lf 1130517864806744072) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266394310) (lf 1103509465343000646) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5704491029) (lf 3449251) (lf 7674728324857902694426) (lf 5704491029)) (node (lf 103916265447573) (lf 8265123232001670463546) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854107422429315212) (lf 1130531059751780372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332299202606) (lf 7453178234893030866952) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 103914386186389) (lf 918820093944234012) (lf 8191183122324250886182) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 1035937873511891016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577650887) (lf 1130512368859136032) (lf 16577650887) (lf 16577650887)) (node (lf 2056379) (lf 8781316788803793485836) (lf 2056379) (lf 2056379))) (node (node (lf 15369412773) (lf 1035922480751755308) (lf 8781650079365475319864) (lf 15369412773)) (node (lf 15235342531) (lf 1026940570264436826) (lf 15235342531) (lf 15235342531)) (node (lf 123709890896033) (lf 1130525563669954602) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490073) (lf 8191048004439824875540) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42334217805837) (lf 3424597) (lf 7231916392896497319958) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 918834387998048310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 1103473177566429196) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 1130534362313244752) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 954862087519248516) (lf 1053944574500093959) (lf 7231952427191074488352) (lf 954862087519248516)) (node (lf 93696104730989123407855654) (lf 102262635364410) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 101553901350691461298454544) (lf 1130504671606538262) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7583965233) (lf 8560036922513145774088) (lf 7583965233) (lf 7583965233))) (node (node (lf 1269911) (lf 1035913684256079900) (lf 8560118005998136262698) (lf 1269911)) (node (lf 35738356244535) (lf 1035940071998275660) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224275530) (lf 1103483074781839396) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1040505) (lf 6789122472035066576908) (lf 1040505) (lf 1040505))) (node (node (lf 12416508069) (lf 837768494790950964) (lf 8781695121958818873412) (lf 12416508069)) (node (lf 125907571876035) (lf 1035953266137808996) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 1130517867491098672) (lf 15504007363) (lf 15504007363)) (node (lf 3309861) (lf 6494019607249497178132) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 7010591491709087449108) (lf 90117)) (node (lf 15637815463) (lf 8633941016587685855284) (lf 8191291226307494019142) (lf 15637815463)) (node (lf 125908377215173) (lf 1053967665586847844) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1103512762401538096) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 3408215) (lf 8560081966206000955414) (lf 112710479093893)) (node (lf 7449485359) (lf 963870383869182006) (lf 7449485359) (lf 7449485359)) (node (lf 50032947060803) (lf 1130500272888872972) (lf 50032947060803) (lf 50032947060803)) (node (lf 128108608659657) (lf 1130534363923857512) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 118209782145171) (lf 105561572507655) (lf 8781478929385495396384) (lf 118209782145171)) (node (lf 105015777091735) (lf 8412634137495366893632) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027423944) (lf 1130512368188047382) (lf 14027423944) (lf 14027423944)) (node (lf 811091) (lf 8560054936911655288840) (lf 811091) (lf 811091))) (node (node (lf 1827007) (lf 85769960947740) (lf 7674728333653995716650) (lf 1827007)) (node (lf 11732417495893935570990) (lf 112158642733132) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 122610245001371) (lf 1130511269615927332) (lf 122610245001371) (lf 122610245001371)) (node (lf 991329) (lf 7010501415318493364236) (lf 991329) (lf 991329)))) (node (node (node (lf 1335443) (lf 3309873) (lf 8560181044298291658772) (lf 1335443)) (node (lf 1044931881714614408) (lf 1008905280094470196) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 98530627489893313900199942) (lf 1103463281693196296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 1130534360702631992) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214731789) (lf 3506533) (lf 7674737329858134196246) (lf 2214731789)) (node (lf 12886352044) (lf 1026920779055136822) (lf 12886352044) (lf 12886352044)) (node (lf 1053962173263995074) (lf 1103464382010146836) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407411962027) (lf 6789068426640514777096) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1269787) (lf 6862999529118679597084) (lf 6789149506826970382372) (lf 1269787)) (node (lf 1515577) (lf 8634112159970596012096) (lf 1515577) (lf 1515577)) (node (lf 14430134467) (lf 1130500273828397082) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 8781532959386884407304) (lf 1859795) (lf 1859795))) (node (node (lf 2885984291) (lf 8043618180232095678508) (lf 7674728336952530599984) (lf 2885984291)) (node (lf 4362477601) (lf 116556286525524) (lf 4362477601) (lf 4362477601)) (node (lf 53332690034775) (lf 1103486373450989606) (lf 53332690034775) (lf 53332690034775)) (node (lf 3416479) (lf 8560172032700990390284) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 3277119) (lf 7453205264187376533526) (lf 10000343173)) (node (lf 102266125508770) (lf 98964503199796) (lf 102266125508770) (lf 102266125508770)) (node (lf 57729259987013) (lf 1103483072902791176) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777095) (lf 1130517868833275972) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12013707411) (lf 3408241) (lf 6789140494130157486106) (lf 12013707411)) (node (lf 1482805) (lf 900822187572265018) (lf 1482805) (lf 1482805)) (node (lf 130305886871693) (lf 1130507970007253012) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856929895) (lf 7305586267904576503816) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1286173) (lf 8633913981795782049820) (lf 8191264186018032074788) (lf 1286173)) (node (lf 1531963) (lf 8634058121173113978952) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 1103475377931894816) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 6124985642184786214924) (lf 7986798647) (lf 7986798647))) (node (node (lf 10773132750418740527108) (lf 8265105209906579554348) (lf 7674737348549831868472) (lf 10773132750418740527108)) (node (lf 4765294659) (lf 1035945570093285462) (lf 4765294659) (lf 4765294659)) (node (lf 14967070935) (lf 1130500274902138922) (lf 14967070935) (lf 14967070935)) (node (lf 3162383) (lf 8191029990041315360788) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4899086345) (lf 3195211) (lf 7674593214670058078230) (lf 4899086345)) (node (lf 95119232770189) (lf 8412580088802280210486) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012103) (lf 1103512759717183496) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 1130517869235929162) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108525670547) (lf 3359103) (lf 6789140497428692369440) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 981886981804605498) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7449747535) (lf 1103469879702585366) (lf 7449747535) (lf 7449747535)) (node (lf 1958122) (lf 7231844327605877866504) (lf 1958122) (lf 1958122))) (node (node (lf 121506572181645) (lf 954848891365916700) (lf 7453376409769309945894) (lf 121506572181645)) (node (lf 12685107381) (lf 109959216758856) (lf 12685107381) (lf 12685107381)) (node (lf 14430150857) (lf 1103503965234642976) (lf 14430150857) (lf 14430150857)) (node (lf 2007261) (lf 6789077436038792790028) (lf 2007261) (lf 2007261))) (node (node (lf 1368103) (lf 94566456623148) (lf 8781541996272953114686) (lf 1368103)) (node (lf 46734412161093) (lf 1053962167626055770) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 1103483075587145776) (lf 7181475939) (lf 7181475939)) (node (lf 3440925) (lf 7231844334202947633172) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 286727) (lf 3244331) (lf 8191183112428646236180) (lf 286727)) (node (lf 12416589989) (lf 900818889574252596) (lf 8781650087062056714310) (lf 12416589989)) (node (lf 117111747289221) (lf 1053968764158951526) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727339076) (lf 1103489673193881656) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 112161729912964) (lf 3391835) (lf 7453313350578433622038) (lf 112161729912964)) (node (lf 4228243495) (lf 8486484158687564480566) (lf 4228243495) (lf 4228243495)) (node (lf 58829979607107) (lf 1130507969470382092) (lf 58829979607107) (lf 58829979607107)) (node (lf 128108541542600) (lf 7305541231908302716936) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1543675913) (lf 8053981191) (lf 7674728328156437577760) (lf 1543675913)) (node (lf 105015642841239) (lf 954868682575216704) (lf 105015642841239) (lf 105015642841239)) (node (lf 5839167571) (lf 1130517865746268182) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 7010591485112017682440) (lf 2023669) (lf 2023669))) (node (node (lf 6509830173) (lf 810742498443296812) (lf 8560181056392919564330) (lf 6509830173)) (node (lf 106115691405495) (lf 1008922873220038740) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224362949183415074970) (lf 1103496268921569316) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 794689) (lf 8560054939110678544396) (lf 794689) (lf 794689)))) (node (node (node (lf 1089541) (lf 3424565) (lf 8560199058696801173524) (lf 1089541)) (node (lf 1400875) (lf 8634103146174271488052) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 1103466580228128776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1130512370872401982) (lf 1892455) (lf 1892455))) (node (node (lf 3288473609) (lf 3228009) (lf 7674755344256643710998) (lf 3288473609)) (node (lf 3959873587) (lf 1053942375879884854) (lf 3959873587) (lf 3959873587)) (node (lf 44535388921869) (lf 1130491477332590612) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234498218) (lf 7453151213295266594824) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10404224881745549475850) (lf 810733702350274588) (lf 7010555471708161441828) (lf 10404224881745549475850)) (node (lf 4362543159) (lf 1053947873974894656) (lf 4362543159) (lf 4362543159)) (node (lf 8043744303020015894674) (lf 1130512368456482842) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007269) (lf 8560181037701221892104) (lf 2007269) (lf 2007269))) (node (node (lf 11476967587) (lf 8043645201829859950636) (lf 7674755358550294872112) (lf 11476967587)) (node (lf 106115691389105) (lf 8634058128869695373398) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701903) (lf 1103490771497566246) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178761) (lf 8781695091172493295628) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 8781370837496880168982) (lf 11074117765)) (node (lf 128655344099490) (lf 7896044233139708969014) (lf 128655344099490) (lf 128655344099490)) (node (lf 57729259986953) (lf 1103489669972656136) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526599) (lf 1130534361507938372) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161207443) (lf 3391859) (lf 8781415875692177211418) (lf 14161207443)) (node (lf 11363446580124630417428) (lf 8633995063081749282874) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 121510062301325) (lf 1130512368053829652) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826572574823) (lf 8559964864919107715080) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18143888187405) (lf 864776898818342940) (lf 7305703377987562766374) (lf 18143888187405)) (node (lf 1414164371814563866) (lf 8486529204579442917448) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12618104419007622332438) (lf 1103483074513403936) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577650871) (lf 7010429357724455305228) (lf 16577650871) (lf 16577650871))) (node (node (lf 12148056227) (lf 981879284820557868) (lf 7674755362948341383224) (lf 12148056227)) (node (lf 6644392003) (lf 117656200806486) (lf 6644392003) (lf 6644392003)) (node (lf 6510338081) (lf 1103489672254357546) (lf 6510338081) (lf 6510338081)) (node (lf 3293455) (lf 6125012668180596998164) (lf 3293455) (lf 3293455)))) (node (node (node (lf 106507) (lf 3178833) (lf 6789167513528898502678) (lf 106507)) (node (lf 130304007577741) (lf 864791192469504054) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035269) (lf 1103464381473275916) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273498697) (lf 1130531063375659082) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117110136348821) (lf 981879282806915079) (lf 7674593220167616217120) (lf 117110136348821)) (node (lf 31339772698647) (lf 1026922977675739194) (lf 31339772698647) (lf 31339772698647)) (node (lf 6375989319) (lf 1103473178237517846) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913489) (lf 8560009900915381501960) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8117414157133615939724) (lf 8486484144393913319452) (lf 8560226090190170095654) (lf 8117414157133615939724)) (node (lf 12953559213) (lf 954875279242330188) (lf 12953559213) (lf 12953559213)) (node (lf 15034138836) (lf 1130534359092019232) (lf 15034138836) (lf 15034138836)) (node (lf 1810621) (lf 7674521151578461880332) (lf 1810621) (lf 1810621))) (node (node (lf 10847144912193109417990) (lf 8412535051706494795828) (lf 7674737355146901635140) (lf 10847144912193109417990)) (node (lf 46734412128261) (lf 119855224127578) (lf 46734412128261) (lf 46734412128261)) (node (lf 6913024067) (lf 1103489672657010736) (lf 6913024067) (lf 6913024067)) (node (lf 3211553) (lf 6493992585651732906004) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548875) (lf 3440941) (lf 7453340371076686266388) (lf 548875)) (node (lf 15637880997) (lf 8412670159695316156468) (lf 8560289160376162697290) (lf 15637880997)) (node (lf 7822338331541218279556) (lf 126452293828710) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474425541) (lf 1130514569493037112) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 139271) (lf 3162463) (lf 8781478923887937257494) (lf 139271)) (node (lf 35737416605713) (lf 981884782781349942) (lf 35737416605713) (lf 35737416605713)) (node (lf 99740291233317385788735498) (lf 1130512367516958732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098538) (lf 8559919828922833928200) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3825393673) (lf 8456699915) (lf 7674737335355692335136) (lf 3825393673)) (node (lf 135802505322647) (lf 8634058116775067467840) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839151123) (lf 1130531059885998102) (lf 5839151123) (lf 5839151123)) (node (lf 2007219) (lf 7674674271766769500168) (lf 2007219) (lf 2007219))) (node (node (lf 10625756967207516209168) (lf 7084369473998944649260) (lf 8781695107665167712298) (lf 10625756967207516209168)) (node (lf 105565935583414) (lf 1026937271729553492) (lf 105565935583414) (lf 105565935583414)) (node (lf 14832853149) (lf 1130531060825522212) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 7010591487311040937996) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 6272586621870053474326) (lf 4630585349)) (node (lf 58827831894059) (lf 8634112153373526245428) (lf 58827831894059) (lf 58827831894059)) (node (lf 127008023044291) (lf 1103472077786349576) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808365639) (lf 1130517868430622782) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 5436219409) (lf 3391851) (lf 8560226081394077073430) (lf 5436219409)) (node (lf 12148170915) (lf 100064014762038) (lf 12148170915) (lf 12148170915)) (node (lf 1495239061920104460) (lf 1130494775867523092) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726117) (lf 5682272789415183171592) (lf 15906726117) (lf 15906726117))) (node (node (lf 10537361555) (lf 7084369465202851627036) (lf 7305739405685070168100) (lf 10537361555)) (node (lf 66524816023605) (lf 105561572966464) (lf 66524816023605) (lf 66524816023605)) (node (lf 1531270608053633044) (lf 1130525562596212762) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523817079) (lf 8560199052099731406856) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013854883) (lf 900814490990870572) (lf 8560145035292481929272) (lf 12013854883)) (node (lf 106115557105825) (lf 8412724221582542372950) (lf 106115557105825) (lf 106115557105825)) (node (lf 69825364418639) (lf 1130517866820010022) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293449) (lf 6272568606372032331796) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 7305649325995941199894) (lf 13221798021)) (node (lf 24741897609229) (lf 8633913996089433210934) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 1103492968507588616) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941351) (lf 1130517868967493702) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1220629) (lf 3252619) (lf 7231952423892539605018) (lf 1220629)) (node (lf 101716973740181) (lf 8043744288718243676218) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117504253868195217548) (lf 1103503964429336596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324303) (lf 6789095448238279049224) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 88521223397525) (lf 900805695434719260) (lf 7305739406784581795878) (lf 88521223397525)) (node (lf 103916399583387) (lf 1026930674659786824) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967038151) (lf 1103489671583268896) (lf 14967038151) (lf 14967038151)) (node (lf 1693419988264484920) (lf 7674512144379207122956) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12148121765) (lf 8634112148975479734316) (lf 8560226100085774745656) (lf 12148121765)) (node (lf 15235326147) (lf 1008926171754922074) (lf 15235326147) (lf 15235326147)) (node (lf 123710025113761) (lf 1130514568553513002) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277079) (lf 7010456383720266088468) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155085) (lf 3342673) (lf 7674611229068567592982) (lf 1155085)) (node (lf 8707709976289488486564) (lf 8486421108292781178934) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595131529) (lf 1130491476795719692) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642341) (lf 1103509466014089296) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 954862087519248530) (lf 864793387331960843) (lf 7305703374689027883040) (lf 954862087519248530)) (node (lf 34638307581975) (lf 1053944574903140410) (lf 34638307581975) (lf 34638307581975)) (node (lf 62127843418185) (lf 1103478675795738646) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584161873) (lf 6789149491433807593480) (lf 7584161873) (lf 7584161873))) (node (node (lf 1319063) (lf 1026906485001322524) (lf 7305739408983605051434) (lf 1319063)) (node (lf 12684992669) (lf 8486529206778466173004) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 1130496975964553252) (lf 1794139) (lf 1794139)) (node (lf 8523604031) (lf 6272586616372495335436) (lf 8523604031) (lf 8523604031))) (node (node (lf 15503646887) (lf 8043618184630142189620) (lf 8560199085085080240196) (lf 15503646887)) (node (lf 97926681115943859833552900) (lf 123153356292192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369789635) (lf 1103492971191943216) (lf 15369789635) (lf 15369789635)) (node (lf 3178789) (lf 6789149498030877360148) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 8560172037099036901396) (lf 77978150488493595035746308)) (node (lf 15637815433) (lf 954862085505450036) (lf 15637815433) (lf 15637815433)) (node (lf 8412670172896167501956) (lf 128651317149802) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307766132933) (lf 1130525564609478712) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 647175) (lf 3375461) (lf 8191237156723686408214) (lf 647175)) (node (lf 91882494649641645491191824) (lf 8486529194683838267446) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 129207314768067) (lf 1130525561656688652) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407546245323) (lf 6051198663690790535176) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3825475593) (lf 7895981168451274506268) (lf 8560199065293870940192) (lf 3825475593)) (node (lf 9076653869361651925142) (lf 1008911878103760960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698586323) (lf 1130491477735243802) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 7305793433487435923464) (lf 2023603) (lf 2023603))) (node (node (lf 123708011454621) (lf 819749698234925100) (lf 8560118009296671146032) (lf 123708011454621)) (node (lf 35738356162593) (lf 1035944470984310868) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832804045) (lf 1103478676869480486) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 7674674273965792755724) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 6272613643467817746454) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 1053941276905127988) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 126458200129735) (lf 1103475376321282056) (lf 126458200129735) (lf 126458200129735)) (node (lf 108203214782563847118798886) (lf 1130534361105285182) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812127763) (lf 3244399) (lf 8781695096670051434518) (lf 1812127763)) (node (lf 12282388627) (lf 864793390553235514) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323595) (lf 1130500273425743892) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676909) (lf 6493929528659879837704) (lf 15906676909) (lf 15906676909))) (node (node (lf 120407060603027) (lf 819740901605031964) (lf 7674728330355460833316) (lf 120407060603027)) (node (lf 12416639157) (lf 954873080219074632) (lf 12416639157) (lf 12416639157)) (node (lf 14832804037) (lf 1103472079396962336) (lf 14832804037) (lf 14832804037)) (node (lf 8523800679) (lf 5534689831825006821388) (lf 8523800679) (lf 8523800679))) (node (node (lf 8338730055520019054755) (lf 918828890037256236) (lf 7674728341350577111096) (lf 8338730055520019054755)) (node (lf 869299194305052832) (lf 1026938370838528086) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 12913288357382577635406) (lf 1130531060959739942) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3244301) (lf 7231799298206673846292) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3260743) (lf 8781388851895389683734) (lf 319495)) (node (lf 1351106279510409228) (lf 7527136373262611120182) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 110514274869385) (lf 1103503963624030216) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266394278) (lf 1130531063107223622) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5704687637) (lf 3539321) (lf 7453376403172240179226) (lf 5704687637)) (node (lf 101716973625493) (lf 8486484160886587736122) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854109071898083468) (lf 1103512760522489876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110621361574202983892762670) (lf 8191047997842755108872) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 88521223348365) (lf 8412670146501176623132) (lf 8560118003799113007142) (lf 88521223348365)) (node (lf 9224227824150619963546) (lf 1035937873914544200) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14430036119) (lf 1103492970118201376) (lf 14430036119) (lf 14430036119)) (node (lf 2056429) (lf 5903633720499123699724) (lf 2056429) (lf 2056429))) (node (node (lf 15369281669) (lf 1053936878321745964) (lf 8781695115361749106744) (lf 15369281669)) (node (lf 14161633475) (lf 8634112174264247173210) (lf 14161633475) (lf 14161633475)) (node (lf 15101206689) (lf 1103509463463952426) (lf 15101206689) (lf 15101206689)) (node (lf 3162395) (lf 8559982885914686996500) (lf 3162395) (lf 3162395)))) (node (node (node (lf 80999653353768227677749252) (lf 3473749) (lf 7305703369191469744150) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 8412670160794827784246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638012041) (lf 1130494775330652172) (lf 15638012041) (lf 15638012041)) (node (lf 13282160193960349040712) (lf 1103509466953613406) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1237015) (lf 981890277923356679) (lf 7305739403486046912544) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 102263038017594) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 101553901350691461164236816) (lf 1130507970141470742) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488242360368) (lf 8781397851398063046664) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1564827) (lf 1035913684658733084) (lf 8781478934883053535274) (lf 1564827)) (node (lf 69823350956091) (lf 1035940072535146572) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558297154224275482) (lf 1130504672546062372) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1040497) (lf 7010483400919983849484) (lf 1040497) (lf 1040497))) (node (node (lf 11208532105) (lf 7527136372163099492404) (lf 7674755370644922777670) (lf 11208532105)) (node (lf 117111747289283) (lf 1035953266674679908) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 1103503966308384816) (lf 15504007331) (lf 15504007331)) (node (lf 3162407) (lf 6789167512429386874900) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 7231952420594004721684) (lf 155653)) (node (lf 12416508041) (lf 864790092018352180) (lf 8560226107782356140102) (lf 12416508041)) (node (lf 117111478853765) (lf 125352379547748) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139264581) (lf 1130534360165761072) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 112711552966797) (lf 3424599) (lf 8781442895090918227990) (lf 112711552966797)) (node (lf 3154468903) (lf 963870384271835190) (lf 3154468903) (lf 3154468903)) (node (lf 58829979623499) (lf 1103483073171226636) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257893) (lf 5460866824533992112136) (lf 15638257893) (lf 15638257893))) (node (node (lf 14429905047) (lf 105561572507659) (lf 7305766425083811184672) (lf 14429905047)) (node (lf 101717107859607) (lf 918839885153534016) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034097868) (lf 1103492969447112726) (lf 15034097868) (lf 15034097868)) (node (lf 811059) (lf 8781415865796572561416) (lf 811059) (lf 811059))) (node (node (lf 999903581619568790) (lf 85770363600924) (lf 8560172049193664806954) (lf 999903581619568790)) (node (lf 11732696719620923932718) (lf 963886876543598676) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 9224371956933029675210) (lf 1103490771363348516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 991297) (lf 7453223273088327909388) (lf 991297) (lf 991297)))) (node (node (node (lf 1597587) (lf 3326257) (lf 8781541973183208931348) (lf 1597587)) (node (lf 1044936279761125512) (lf 1008905280631341108) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 98531217785703672605851654) (lf 1130484879457419272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003056068993060733092) (lf 1103489673596534846) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 3288473613) (lf 3539301) (lf 8191246163922941165590) (lf 3288473613)) (node (lf 1466419) (lf 8634112154473037873206) (lf 1466419) (lf 1466419)) (node (lf 128657491845314) (lf 1130485979774369812) (lf 128657491845314) (lf 128657491845314)) (node (lf 131407411765419) (lf 7010429355525432049672) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 32437539397651) (lf 7379508363183486566428) (lf 7674593222366639472676) (lf 32437539397651)) (node (lf 35737953558581) (lf 1035933474928508992) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134419) (lf 1130504671874973722) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 7453376393276635529224) (lf 1859763) (lf 1859763))) (node (node (lf 2886000675) (lf 8633913990591875072044) (lf 7453376415266868084784) (lf 2886000675)) (node (lf 11806208975238511067168) (lf 116556689178708) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 53332690034767) (lf 1130507971215212582) (lf 53332690034767) (lf 53332690034767)) (node (lf 3449251) (lf 7453376395475658784780) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3309887) (lf 7674566193072293806102) (lf 11074084997)) (node (lf 128654404575394) (lf 7084387493895012302902) (lf 128654404575394) (lf 128654404575394)) (node (lf 40136939708425) (lf 1130504670667014152) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777063) (lf 1130525565414785092) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161191059) (lf 3457393) (lf 6789149501329412243482) (lf 14161191059)) (node (lf 31339638464533) (lf 900822188109135930) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510062301381) (lf 1103489670777962516) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574827) (lf 7453160220494521352200) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 18143888236565) (lf 837755300651417628) (lf 6789167522324991524902) (lf 18143888236565)) (node (lf 34638576050203) (lf 981894677446475848) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641470535) (lf 1130496975696117792) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986667575) (lf 6272559594774731063308) (lf 7986667575) (lf 7986667575))) (node (node (lf 10773348923200854310916) (lf 963864886311043116) (lf 8191246182614638837816) (lf 10773348923200854310916)) (node (lf 5033730115) (lf 1035945570495938646) (lf 5033730115) (lf 5033730115)) (node (lf 123160269373654) (lf 1103483075184492586) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211535) (lf 8559964871516177481748) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205138888510980100) (lf 3260747) (lf 8560036930209727168534) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 8633941017687197483062) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490512009) (lf 1130534357481406472) (lf 13490512009) (lf 13490512009)) (node (lf 1908841) (lf 1103503968053215306) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283283) (lf 3383707) (lf 8191093047033168429088) (lf 117110136283283)) (node (lf 1499191) (lf 1008908578629353530) (lf 1499191) (lf 1499191)) (node (lf 5302214727) (lf 1130491477466808342) (lf 5302214727) (lf 5302214727)) (node (lf 1958118) (lf 7305631303900850290696) (lf 1958118) (lf 1958118))) (node (node (lf 6936696433977169445004) (lf 8043744272225569259548) (lf 7674737338654227218470) (lf 6936696433977169445004)) (node (lf 12685107373) (lf 109959619412040) (lf 12685107373) (lf 12685107373)) (node (lf 15101255881) (lf 1130525562998865952) (lf 15101255881) (lf 15101255881)) (node (lf 2007229) (lf 7231799293808627335180) (lf 2007229) (lf 2007229))) (node (node (lf 10846928735012479320070) (lf 94566456688684) (lf 7674755366246876266558) (lf 10846928735012479320070)) (node (lf 55530505183301) (lf 1053962168028708954) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778806339) (lf 1130504673351368752) (lf 6778806339) (lf 6778806339)) (node (lf 3490077) (lf 7674566191972782178324) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548871) (lf 3260715) (lf 8560117993903508357140) (lf 548871)) (node (lf 11879620745) (lf 918833287546896436) (lf 8781695123058330501190) (lf 11879620745)) (node (lf 125907840311429) (lf 1053968764695822438) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727339044) (lf 1103490772705525816) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 112161730035853) (lf 3440987) (lf 7674674279463350894614) (lf 112161730035853)) (node (lf 7449468967) (lf 8634058111277509328950) (lf 7449468967) (lf 7449468967)) (node (lf 99739700883462732043010058) (lf 1103489670241091596) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 7453115184498247565320) (lf 1925227) (lf 1925227))) (node (node (lf 3825393685) (lf 8053981195) (lf 8560172043696106668064) (lf 3825393685)) (node (lf 100617327796375) (lf 8486466149786613104704) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107603027) (lf 1103503964563554326) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 7231952413996934955016) (lf 2056437) (lf 2056437))) (node (node (lf 53330676293661) (lf 810742498980167724) (lf 8781541985277836836906) (lf 53330676293661)) (node (lf 12953575611) (lf 8486529211176512684116) (lf 12953575611) (lf 12953575611)) (node (lf 15101305051) (lf 1130517866685792292) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 7010555458514021908492) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3473717) (lf 8781587009179482718228) (lf 872488965)) (node (lf 25841543503907) (lf 1026919678603984948) (lf 25841543503907) (lf 25841543503907)) (node (lf 118210990497987) (lf 1130488177992351752) (lf 118210990497987) (lf 118210990497987)) (node (lf 61029942616135) (lf 1103492972131467326) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5435957257) (lf 3309929) (lf 8191264178321450680342) (lf 5435957257)) (node (lf 3959840803) (lf 1053942376416755766) (lf 3959840803) (lf 3959840803)) (node (lf 42336231399437) (lf 1103472078591655956) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 7674512142180183867400) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10404368996933625331722) (lf 810733702887145500) (lf 7453277329477995986980) (lf 10404368996933625331722)) (node (lf 66524816023607) (lf 1053947874377547840) (lf 66524816023607) (lf 66524816023607)) (node (lf 1744981) (lf 1130514567479771162) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 8781541966586139164680) (lf 2007253) (lf 2007253))) (node (node (lf 12013838499) (lf 8633941012189639344172) (lf 8781695110963702595632) (lf 12013838499)) (node (lf 106115691389089) (lf 981902374027870294) (lf 106115691389089) (lf 106115691389089)) (node (lf 52232909938767) (lf 1130512369261789222) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211529) (lf 5682272796012252938260) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 6272631657866327261206) (lf 13221601413)) (node (lf 1417261) (lf 8043618185729653817398) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 1130511267736879112) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526567) (lf 1103492972668338246) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12013756563) (lf 3424627) (lf 7231916395095520575514) (lf 12013756563)) (node (lf 1387137825643986964) (lf 918836586081779770) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 130306155323533) (lf 1130514567077117972) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574799) (lf 8781325793804024987656) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1279039888305635348) (lf 7896107269240841109532) (lf 7674638259462424887334) (lf 1279039888305635348)) (node (lf 1414162721943142426) (lf 8634103157169387765832) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967038163) (lf 1130504672277626912) (lf 14967038163) (lf 14967038163)) (node (lf 135805122822326) (lf 7231790286609372577804) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 15369281699) (lf 1008900882584829996) (lf 8191264197013148352568) (lf 15369281699)) (node (lf 13356277955) (lf 117656200872022) (lf 13356277955) (lf 13356277955)) (node (lf 6510223393) (lf 1130511270018580522) (lf 6510223393) (lf 6510223393)) (node (lf 3326223) (lf 6272586620770541846548) (lf 3326223) (lf 3326223)))) (node (node (node (lf 221195) (lf 3211601) (lf 7231889371298733047830) (lf 221195)) (node (lf 103915460010125) (lf 900819989085880374) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455598217) (lf 1130485979237498892) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642343) (lf 1103512764146368586) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117110136283269) (lf 864791188308672523) (lf 8560036935707285307424) (lf 117110136283269)) (node (lf 34638307680295) (lf 8634112156672061128762) (lf 34638307680295) (lf 34638307680295)) (node (lf 7449731143) (lf 1130494776001740822) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913457) (lf 6789140484234552836104) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8117414155484147122316) (lf 981870488727535644) (lf 7674638261661448142890) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 963882478497087564) (lf 12953559197) (lf 12953559197)) (node (lf 14363033800) (lf 1103473179177041956) (lf 14363033800) (lf 14363033800)) (node (lf 1126034063100707004) (lf 8191029985643268849676) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 88859811120685952352403462) (lf 8633895980591412068404) (lf 8560181070686570725444) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 1026943867859796064) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181459523) (lf 1130511270421233712) (lf 7181459523) (lf 7181459523)) (node (lf 3244321) (lf 6789140490831622602772) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3457325) (lf 8191210134026410508308) (lf 286739)) (node (lf 15637717129) (lf 8486457135990288580660) (lf 8781695128555888640080) (lf 15637717129)) (node (lf 8412634141899923931268) (lf 126452293894246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474425509) (lf 1103496270263746616) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 385041) (lf 3277151) (lf 7674701301061115166742) (lf 385041)) (node (lf 62126769446957) (lf 8634085132875273601078) (lf 62126769446957) (lf 62126769446957)) (node (lf 120410282221763) (lf 1130514566540247052) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545428901930) (lf 5534689829625983565832) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 2214764553) (lf 6641602571436743295004) (lf 8560181050895361425440) (lf 2214764553)) (node (lf 135801968320663) (lf 981890279936835648) (lf 135801968320663) (lf 135801968320663)) (node (lf 6107586627) (lf 1103512760656707606) (lf 6107586627) (lf 6107586627)) (node (lf 2056439) (lf 8191183105831576469512) (lf 2056439) (lf 2056439))) (node (node (lf 12953329821) (lf 8043600165833586163756) (lf 7231952435987167510576) (lf 12953329821)) (node (lf 1581121) (lf 8634112170965712289876) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 1103512761596231716) (lf 15101305045) (lf 15101305045)) (node (lf 3227907) (lf 7231952416195958210572) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 7674539171474529533974) (lf 1409392645)) (node (lf 58827831861283) (lf 1035926877858742324) (lf 58827831861283) (lf 58827831861283)) (node (lf 117661167575234) (lf 1130493675550572552) (lf 117661167575234) (lf 117661167575234)) (node (lf 56631493189671) (lf 1130525565012131902) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1204243) (lf 3441003) (lf 8781587010278994346006) (lf 1204243)) (node (lf 12148170899) (lf 100064014827574) (lf 12148170899) (lf 12148170899)) (node (lf 1495237412451287052) (lf 1103475377126588436) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726093) (lf 5903633718300100444168) (lf 15906726093) (lf 15906726093))) (node (node (lf 12550643867) (lf 8043600157037493141532) (lf 8560118002699601379364) (lf 12550643867)) (node (lf 8120639541) (lf 918844282663174216) (lf 8120639541) (lf 8120639541)) (node (lf 186922681532436) (lf 1103509462390210586) (lf 186922681532436) (lf 186922681532436)) (node (lf 8121147495) (lf 8560226073697495678984) (lf 8121147495) (lf 8121147495))) (node (node (lf 15235080355) (lf 900814491527741484) (lf 8781505964177399201848) (lf 15235080355)) (node (lf 106115288670369) (lf 1008923972329013334) (lf 106115288670369) (lf 106115288670369)) (node (lf 12913153249393756520526) (lf 1103503965637296166) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326217) (lf 6493929535256949604372) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 7453223278585886048278) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 837769593765707830) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 1130514566271811592) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 1103503967784779846) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3556941843) (lf 3375481) (lf 8560117997202043240474) (lf 3556941843)) (node (lf 99517816152213) (lf 963872582892437562) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707800064226900869260) (lf 1130525562193559572) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324271) (lf 7010456377123196321800) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 88521223397517) (lf 900805695837372444) (lf 7453313359374526644262) (lf 88521223397517)) (node (lf 102816351084699) (lf 8634112164368642523208) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577716439) (lf 1130511269347491872) (lf 16577716439) (lf 16577716439)) (node (lf 2056427) (lf 8191020978444014092300) (lf 2056427) (lf 2056427))) (node (node (lf 15369347237) (lf 1035922479812231212) (lf 8781587028970692018232) (lf 15369347237)) (node (lf 13624729795) (lf 8634103167064992415834) (lf 13624729795) (lf 13624729795)) (node (lf 15101305041) (lf 1103496269324222506) (lf 15101305041) (lf 15101305041)) (node (lf 3293463) (lf 7305604288900155785236) (lf 3293463) (lf 3293463)))) (node (node (node (lf 42333143965709) (lf 3375445) (lf 8560054944608236683286) (lf 42333143965709)) (node (lf 8707655931444491223180) (lf 918834387058524214) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638077641) (lf 1103472078054785036) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227529) (lf 1130531063778312272) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 954862087049461892) (lf 918836583665713159) (lf 8560081971703559094304) (lf 954862087049461892)) (node (lf 65425170161687) (lf 1053944575440011322) (lf 65425170161687) (lf 65425170161687)) (node (lf 101553310987325458780586000) (lf 1130500273559961622) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584161841) (lf 7305658325498614562824) (lf 7584161841) (lf 7584161841))) (node (node (lf 1564833) (lf 1026906485403975708) (lf 7674674290458467172394) (lf 1564833)) (node (lf 7084401006900703232156) (lf 1026932872743518284) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 52232909905947) (lf 1103478676735262756) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826438225983) (lf 6789095450437302304780) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 126456052375714) (lf 8633913994989921583156) (lf 8560226106682844512324) (lf 126456052375714)) (node (lf 97926681115943860034904068) (lf 123153758945376) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789603) (lf 1130514568956166192) (lf 15369789603) (lf 15369789603)) (node (lf 3195173) (lf 7674593213570546450452) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 7453376399873705295892) (lf 1204357)) (node (lf 15637880969) (lf 963869283820683316) (lf 15637880969) (lf 15637880969)) (node (lf 1630279) (lf 8456700016) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 1103509464403476536) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647215) (lf 3391845) (lf 8560172038198548529174) (lf 647215)) (node (lf 11216124835161333678096) (lf 8634103147273783115830) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119860459299010) (lf 1103509461450686476) (lf 119860459299010) (lf 119860459299010)) (node (lf 131407546245291) (lf 6124985639985762959368) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1261038684136980500) (lf 8043555121041219354652) (lf 8560226086891635212320) (lf 1261038684136980500)) (node (lf 9076626847213796245654) (lf 8486529200181396406336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916739) (lf 1130493676758532122) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 7453367386077380771848) (lf 2056419) (lf 2056419))) (node (node (lf 123158188531868) (lf 819749698637578284) (lf 8781478938181588418608) (lf 123158188531868)) (node (lf 4362592305) (lf 1053958868554301524) (lf 4362592305) (lf 4362592305)) (node (lf 14832803997) (lf 1130500274633703462) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 8560117989505461846028) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 6493974572352735019030) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 1053941277307781172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 126458200121538) (lf 1130496974085505032) (lf 126458200121538) (lf 126458200121538)) (node (lf 131407277777123) (lf 1103490773510832196) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3422773267) (lf 3285391) (lf 6789122479731647971354) (lf 3422773267)) (node (lf 12550824099) (lf 864793391492759610) (lf 12550824099) (lf 12550824099)) (node (lf 114912724082829) (lf 1103483073708097556) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 6789077433839769534472) (lf 15906480301) (lf 15906480301))) (node (node (lf 120409073885339) (lf 819740902544556060) (lf 7453376408669798318116) (lf 120409073885339)) (node (lf 12953526455) (lf 954873080621727816) (lf 12953526455) (lf 12953526455)) (node (lf 14832803989) (lf 1130493677161185312) (lf 14832803989) (lf 14832803989)) (node (lf 8523800663) (lf 5682263784414951669772) (lf 8523800663) (lf 8523800663))) (node (node (lf 1351717) (lf 954857687056285740) (lf 8560172056890246201400) (lf 1351717)) (node (lf 869299194036617376) (lf 1026938371241181270) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025195735) (lf 1103512761730449446) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260685) (lf 7305586274501646270484) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3293511) (lf 6494001593950499291158) (lf 581639)) (node (lf 97318390292645) (lf 7822284278442500816950) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 1130525561388253192) (lf 14027399367) (lf 14027399367)) (node (lf 8781695141208057757862) (lf 1103512763877933126) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 46732801187861) (lf 3187075) (lf 7674737332057157451802) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 8634058113476532584506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465227) (lf 1130534358286712852) (lf 5436465227) (lf 5436465227)) (node (lf 16040935654) (lf 6051252706886319079432) (lf 16040935654) (lf 16040935654))) (node (node (lf 103914654638221) (lf 8486457122796149047324) (lf 8781478932684030279718) (lf 103914654638221)) (node (lf 9224218816401005428890) (lf 1053952271484534856) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16577650839) (lf 1130514567882424352) (lf 16577650839) (lf 16577650839)) (node (lf 2056413) (lf 6051207673089068548108) (lf 2056413) (lf 2056413))) (node (node (lf 125906229502117) (lf 1053936878858616876) (lf 7674728344649111994430) (lf 125906229502117)) (node (lf 15235375299) (lf 1035947768579670106) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714698912) (lf 1130531061228175402) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195163) (lf 8781343814799604269076) (lf 3195163) (lf 3195163)))) (node (node (node (lf 81000833945388945089052676) (lf 3490133) (lf 7453277321781414592534) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 954863184614424630) (lf 3288719403) (lf 3288719403)) (node (lf 8560226109437932765320) (lf 1103475376589717516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196222757368004680) (lf 1130531064717836382) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5838659603) (lf 1053947873035026439) (lf 7453313356075991760928) (lf 5838659603)) (node (lf 93696104703966975552176150) (lf 102263038083130) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085556937) (lf 1103489670912180246) (lf 123709085556937) (lf 123709085556937)) (node (lf 974947) (lf 6789167505832317108232) (lf 974947) (lf 974947))) (node (node (lf 1826971) (lf 1053928082228723740) (lf 7305766430581369323562) (lf 1826971)) (node (lf 69823350956087) (lf 1053954471044661324) (lf 69823350956087) (lf 69823350956087)) (node (lf 1558297154224209946) (lf 1103486373316771876) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1040481) (lf 7305631306099873546252) (lf 1040481) (lf 1040481))) (node (node (lf 15637733541) (lf 7822284277342989189172) (lf 8191264204709729747014) (lf 15637733541)) (node (lf 125907840311491) (lf 1035953267077333092) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 1130525564072607792) (lf 15772442819) (lf 15772442819)) (node (lf 3211559) (lf 7453277320681902964756) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 7305739396888977145876) (lf 286725)) (node (lf 15637880999) (lf 864790092957876276) (lf 8781587036667273412678) (lf 15637880999)) (node (lf 125907571875973) (lf 125352782200932) (lf 125907571875973) (lf 125907571875973)) (node (lf 55531981545509) (lf 1103486374658949176) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 94568470126724) (lf 3490135) (lf 7231952421693516349462) (lf 94568470126724)) (node (lf 4228243499) (lf 8265123229802647207990) (lf 4228243499) (lf 4228243499)) (node (lf 50033081278531) (lf 1130504670935449612) (lf 50033081278531) (lf 50033081278531)) (node (lf 15638257865) (lf 5903588682303826657288) (lf 15638257865) (lf 15638257865))) (node (node (lf 117659959222418) (lf 1008923970718318603) (lf 7305793446681575456800) (lf 117659959222418)) (node (lf 135802102669463) (lf 954868681635692608) (lf 135802102669463) (lf 135802102669463)) (node (lf 15034097864) (lf 1130514567211335702) (lf 15034097864) (lf 15034097864)) (node (lf 679987) (lf 6789194527430081380360) (lf 679987) (lf 679987))) (node (node (lf 1318945) (lf 85770363666460) (lf 7453376411968333201450) (lf 1318945)) (node (lf 11732696719620923899950) (lf 981901275053113428) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 9224371956933029675162) (lf 1130512369127571492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 925793) (lf 8560027917512914272268) (lf 925793) (lf 925793)))) (node (node (node (lf 1597603) (lf 3375413) (lf 7674755343157132083220) (lf 1597603)) (node (lf 1044936280432230536) (lf 1008905281033994292) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98531217821732469624815622) (lf 1103464381204840456) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 1130511271360757822) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5435957261) (lf 3408231) (lf 8560181045397803286550) (lf 5435957261)) (node (lf 3691421747) (lf 1035927977370370102) (lf 3691421747) (lf 3691421747)) (node (lf 1679437) (lf 1130488178797658132) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 7231790284410349322248) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 50029725442067) (lf 8412526031313100505116) (lf 7453250307880231714852) (lf 50029725442067)) (node (lf 3825655861) (lf 1035933475868033088) (lf 3825655861) (lf 3825655861)) (node (lf 14698569923) (lf 1130507970409906202) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 7674737322161552801800) (lf 1728691) (lf 1728691))) (node (node (lf 87650737709102135901454371) (lf 837764096207568940) (lf 7674737344151785357360) (lf 87650737709102135901454371)) (node (lf 106115691421881) (lf 116556689244244) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825498701915) (lf 1103489671985922086) (lf 69825498701915) (lf 69825498701915)) (node (lf 3482023) (lf 7674737324360576057356) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 8191075027137100775446) (lf 13221568645)) (node (lf 128655344107691) (lf 7379535399074901999670) (lf 128655344107691) (lf 128655344107691)) (node (lf 57729796874311) (lf 1103486371437723656) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805324288199) (lf 1103509465208782916) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403111059) (lf 3482023) (lf 7674593216869081333786) (lf 10403111059)) (node (lf 1387139475112869924) (lf 8043699252721969889338) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 130306155323589) (lf 1130511268542185492) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856929871) (lf 7674521149379438624776) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 18143888236557) (lf 837755301054070812) (lf 7674611237864660615206) (lf 18143888236557)) (node (lf 1414164371814629418) (lf 981894677983346760) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232641372183) (lf 1103478676466827296) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 6493920523659648335884) (lf 16577781975) (lf 16577781975))) (node (node (lf 10773348927598900822020) (lf 963864886713696300) (lf 8560181064089500958776) (lf 10773348927598900822020)) (node (lf 5033746499) (lf 1053959968602800214) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 1130504672948715562) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 8781325800401094754324) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13490004101) (lf 3440973) (lf 8781397859094644441110) (lf 13490004101)) (node (lf 97318390243469) (lf 864791191529979958) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147913) (lf 1103463281961631756) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454243941) (lf 1130525565817438282) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 99516339626117) (lf 837764092583575559) (lf 6789149504627947126816) (lf 99516339626117)) (node (lf 34638441930791) (lf 1008908579568877626) (lf 34638441930791) (lf 34638441930791)) (node (lf 6375989323) (lf 1103472078725873686) (lf 6375989323) (lf 6375989323)) (node (lf 16040935654) (lf 7674566185375712411656) (lf 16040935654) (lf 16040935654))) (node (node (lf 8117288054694580748428) (lf 963856089681149980) (lf 8781541983078813581350) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 109959619477576) (lf 12685107357) (lf 12685107357)) (node (lf 15101239497) (lf 1103509462792863776) (lf 15101239497) (lf 15101239497)) (node (lf 1941725) (lf 7305586270103599759372) (lf 1941725) (lf 1941725))) (node (node (lf 10847144907794593103878) (lf 7822239241346715402292) (lf 8560226103384309628990) (lf 10847144907794593103878)) (node (lf 55531042054213) (lf 119854821408858) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806307) (lf 1103486374122078256) (lf 6778806307) (lf 6778806307)) (node (lf 3522845) (lf 8560009907512451268628) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 8781478922788425629716) (lf 155659)) (node (lf 15637815461) (lf 918833288083767348) (lf 8191291228506517274698) (lf 15637815461)) (node (lf 125908377182341) (lf 1053968765098475622) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603336999258325028) (lf 1130512370469748792) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 918828892453707908) (lf 3473755) (lf 8191183113528157863958) (lf 918828892453707908)) (node (lf 7449600047) (lf 981884781841825846) (lf 7449600047) (lf 7449600047)) (node (lf 99740291179273090748661770) (lf 1130511268005314572) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 7674476113383164837896) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214780937) (lf 8456634375) (lf 8781532972581023940640) (lf 2214780937)) (node (lf 105015642742935) (lf 963875881427320896) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107619411) (lf 1130525562327777302) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 7305739390291907379208) (lf 2007267) (lf 2007267))) (node (node (lf 4362346513) (lf 810742499382820908) (lf 8560226092389193351210) (lf 4362346513)) (node (lf 12953575607) (lf 1026937270790029396) (lf 12953575607) (lf 12953575607)) (node (lf 14832853205) (lf 1130525563267301412) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 7305703363693911605260) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 8560289130689348747284) (lf 1409359877)) (node (lf 32438747504683) (lf 1026919679140855860) (lf 32438747504683) (lf 32438747504683)) (node (lf 127007083520195) (lf 1103469878763061256) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029942616103) (lf 1130514569895690302) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288604689) (lf 3342697) (lf 8560199059796312801302) (lf 3288604689)) (node (lf 12282405043) (lf 1053942376819408950) (lf 12282405043) (lf 12282405043)) (node (lf 44535388872717) (lf 1130493676355878932) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224435015574619766954) (lf 8191020976244990836744) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10404369013426366930954) (lf 810733703289798684) (lf 8560081973902582349860) (lf 10404369013426366930954)) (node (lf 8120639543) (lf 105561170247744) (lf 8120639543) (lf 8120639543)) (node (lf 186922681647172) (lf 1103496268250480666) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007221) (lf 7674755336560062316552) (lf 2007221) (lf 2007221))) (node (node (lf 15235063971) (lf 864785694911365164) (lf 7305766438277950718008) (lf 15235063971)) (node (lf 106115691323553) (lf 981902374564741206) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825364451415) (lf 1130514568285077542) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227913) (lf 5903633724897170210836) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 6493992586751244533782) (lf 11074183301)) (node (lf 26941055131685) (lf 8264979114614571089974) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 1103490769484300296) (lf 44535120437257) (lf 44535120437257)) (node (lf 127008828350631) (lf 1130514570432561222) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161240211) (lf 3506547) (lf 7305703371390492999706) (lf 14161240211)) (node (lf 1387139475112755220) (lf 918836586618650682) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 130305886822541) (lf 1103496267847827476) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324327) (lf 6051225685288554807304) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1279038238836817932) (lf 8043681221830785957916) (lf 7010591501604692099110) (lf 1279038238836817932)) (node (lf 105016045559979) (lf 1026930673720262728) (lf 105016045559979) (lf 105016045559979)) (node (lf 14430134471) (lf 1103486373048336416) (lf 14430134471) (lf 14430134471)) (node (lf 8121147497) (lf 7305577262904345001996) (lf 8121147497) (lf 8121147497))) (node (node (lf 125905692565667) (lf 8634103141776224976940) (lf 8560199078488010473528) (lf 125905692565667)) (node (lf 13624713411) (lf 8412724223781565628506) (lf 13624713411) (lf 13624713411)) (node (lf 15101321425) (lf 1103490771766001706) (lf 15101321425) (lf 15101321425)) (node (lf 3227925) (lf 6493947549655459119124) (lf 3227925) (lf 3227925)))) (node (node (node (lf 352267) (lf 3244369) (lf 7305676347593705472022) (lf 352267)) (node (lf 130303739076749) (lf 900819989488533558) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012101) (lf 1130488178260787212) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243913) (lf 1130534361910591562) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 810733704834072708) (lf 100064014286859) (lf 7305676353091263610912) (lf 810733704834072708)) (node (lf 34638307680279) (lf 1035930176393625658) (lf 34638307680279) (lf 34638307680279)) (node (lf 7449862223) (lf 1103475377260806166) (lf 7449862223) (lf 7449862223)) (node (lf 7584210993) (lf 8191093033839028895752) (lf 7584210993) (lf 7584210993))) (node (node (lf 8117414157133615890572) (lf 981870489130188828) (lf 8560081977201117233194) (lf 8117414157133615890572)) (node (lf 12685058221) (lf 981896877006602316) (lf 12685058221) (lf 12685058221)) (node (lf 15034138824) (lf 1130494776941264932) (lf 15034138824) (lf 15034138824)) (node (lf 8523735135) (lf 8559964867118130970636) (lf 8523735135) (lf 8523735135))) (node (node (lf 12282290339) (lf 819754095744565300) (lf 8781541999571487998020) (lf 12282290339)) (node (lf 97926681079912863791333380) (lf 1026943868396666976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 1103490772168654896) (lf 15504023779) (lf 15504023779)) (node (lf 3277089) (lf 8560027921910960783380) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548883) (lf 3506477) (lf 8560145015501272629268) (lf 548883)) (node (lf 12416589961) (lf 954862084565925940) (lf 8781695136252470034526) (lf 12416589961)) (node (lf 8412670170696942895236) (lf 128650914431082) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497681061) (lf 1130517868027969592) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 647185) (lf 3318163) (lf 7453367393773962166294) (lf 647185)) (node (lf 11215908654132681342992) (lf 1008906379606097974) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 129206375243971) (lf 1103496267310956556) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630361895557480490) (lf 5682263782215928414216) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3825475605) (lf 7084324429206577840156) (lf 8781541979780278698016) (lf 3825475605)) (node (lf 7010591510958326464662) (lf 981890280339488832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107586579) (lf 1130534358420930582) (lf 6107586579) (lf 6107586579)) (node (lf 2023651) (lf 8560117987306438590472) (lf 2023651) (lf 2023651))) (node (node (lf 15100813469) (lf 8633895976193365557292) (lf 7305739412282139934768) (lf 15100813469)) (node (lf 35738356228145) (lf 1035944470044786772) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305037) (lf 1130534359360454692) (lf 15101305037) (lf 15101305037)) (node (lf 3252619) (lf 7305739392490930634764) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 6051252714582900473878) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1035926878395613236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 126457260597442) (lf 1103473177297993736) (lf 126457260597442) (lf 126457260597442)) (node (lf 65428391780423) (lf 1103509464806129726) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1543675923) (lf 3457387) (lf 8560289131788860375062) (lf 1543675923)) (node (lf 12550856883) (lf 8043645209526441345082) (lf 12550856883) (lf 12550856883)) (node (lf 114912724082885) (lf 1130496974890811412) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726061) (lf 6051207670890045292552) (lf 15906726061) (lf 15906726061))) (node (node (lf 14698127515) (lf 8486322014807327686684) (lf 8781478931584518651940) (lf 14698127515)) (node (lf 8120705081) (lf 918844283200045128) (lf 8120705081) (lf 8120705081)) (node (lf 14295916741) (lf 1130531060154433562) (lf 14295916741) (lf 14295916741)) (node (lf 8121147479) (lf 8560289124092278980616) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013887651) (lf 7822338316140471222316) (lf 7305793459875714990136) (lf 12013887651)) (node (lf 869299194305118384) (lf 8486529212276024311894) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12913288357932669026382) (lf 1130525563401519142) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3178765) (lf 6789077440436839301140) (lf 3178765) (lf 3178765)))) (node (node (node (lf 73735) (lf 3211591) (lf 7674584207470803320854) (lf 73735)) (node (lf 1351106279510458404) (lf 837769594302578742) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13490512069) (lf 1103496267042521096) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 1130525565549002822) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3557007381) (lf 3408249) (lf 8781478926086960513050) (lf 3557007381)) (node (lf 103916265447589) (lf 963872583295090746) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898132620) (lf 1103509461987557396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110620845065368920025317422) (lf 7305604282303086018568) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86322065875085) (lf 918820093407363100) (lf 7674674288259443916838) (lf 86322065875085)) (node (lf 9224227824150620029098) (lf 1035937872975020104) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967038103) (lf 1103490771094913056) (lf 14967038103) (lf 14967038103)) (node (lf 2056411) (lf 8559955859918876213260) (lf 2056411) (lf 2056411))) (node (node (lf 12148056197) (lf 1035922480349102124) (lf 8560289150480558047288) (lf 12148056197)) (node (lf 14161600707) (lf 1026940569861783642) (lf 14161600707) (lf 14161600707)) (node (lf 15101304993) (lf 1130517867088445482) (lf 15101304993) (lf 15101304993)) (node (lf 3408153) (lf 7674539170375017906196) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42333143932933) (lf 3391829) (lf 8781415873493153955862) (lf 42333143932933)) (node (lf 8707709976289488486540) (lf 918834387595395126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399305) (lf 1130493675819008012) (lf 14027399305) (lf 14027399305)) (node (lf 66527500738633) (lf 1103512764549021776) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7822230220957683957892) (lf 981886979388424199) (lf 7010591498306157215776) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 1053944575842664506) (lf 65424633159703) (lf 65424633159703)) (node (lf 101553901283135817486237712) (lf 1103483073842315286) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 7453232278088559411208) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1826977) (lf 1035913683719208988) (lf 8191183124523274141738) (lf 1826977)) (node (lf 1564735) (lf 1026932873280389196) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1130500274499485732) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884494345342271550) (lf 7010456379322219577356) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 11879637157) (lf 837768494254080052) (lf 8560289157077627813956) (lf 11879637157)) (node (lf 112713432342723) (lf 123153759010912) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772475619) (lf 1103496269726875696) (lf 15772475619) (lf 15772475619)) (node (lf 3227941) (lf 8560036929110215540756) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 7674737328758622568468) (lf 1335429)) (node (lf 828759099600830600) (lf 981883682330198068) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 47834058006599) (lf 1103458883646619656) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497435301) (lf 1130531062167699512) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9961593105863934033926) (lf 3424613) (lf 8781532967083465801750) (lf 9961593105863934033926)) (node (lf 11216124835161333661712) (lf 1026920778115612726) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 128656552321218) (lf 1103512759985618956) (lf 128656552321218) (lf 128656552321218)) (node (lf 130307900137643) (lf 6272559592575707807752) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1261038683465875464) (lf 774704905331245084) (lf 8781587015776552484896) (lf 1261038683465875464)) (node (lf 9076653869361651826838) (lf 8634103152771341254720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916691) (lf 1130494776270176282) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 7674728314962298044424) (lf 2056403) (lf 2056403))) (node (node (lf 1335331) (lf 7084387488397454164012) (lf 7305766433879904206896) (lf 1335331)) (node (lf 4362592289) (lf 1053958869091172436) (lf 4362592289) (lf 4362592289)) (node (lf 14832738461) (lf 1103483074916057126) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 8781478918390379118604) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3211583) (lf 6789122477532624715798) (lf 4630814725)) (node (lf 129205167038635) (lf 98964100481076) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646665) (lf 1103478674856214536) (lf 1646665) (lf 1646665)) (node (lf 128108608643271) (lf 1130514570298343492) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10134659219) (lf 3309935) (lf 7010483408616565243930) (lf 10134659219)) (node (lf 12550824083) (lf 7527172404258653405242) (lf 12550824083) (lf 12550824083)) (node (lf 112713566560397) (lf 1130504671472320532) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 7010438362724686807048) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14698373275) (lf 7527109337371195686940) (lf 7674737337554715590692) (lf 14698373275)) (node (lf 12953526453) (lf 963880278936961096) (lf 12953526453) (lf 12953526453)) (node (lf 14295802005) (lf 1103473178908606496) (lf 14295802005) (lf 14295802005)) (node (lf 8523800631) (lf 5903624713299868942348) (lf 8523800631) (lf 8523800631))) (node (node (lf 29140078338083) (lf 954857687458938924) (lf 8781532985775163473976) (lf 29140078338083)) (node (lf 869298094524989600) (lf 8634112172065223917654) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15101321435) (lf 1130534359494672422) (lf 15101321435) (lf 15101321435)) (node (lf 3293453) (lf 7453160227091591118868) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3342663) (lf 6789149499130388987926) (lf 1122313)) (node (lf 97318390292621) (lf 8043645207327418089526) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 1103509461182251016) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076843046387410583718) (lf 1130534361642156102) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 83418980840616371454885892) (lf 3219847) (lf 8781541976481743814682) (lf 83418980840616371454885892)) (node (lf 9002857885867424759956) (lf 981886980865081402) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436465223) (lf 1103466581167652886) (lf 5436465223) (lf 5436465223)) (node (lf 16040935654) (lf 6125039683181291503624) (lf 16040935654) (lf 16040935654))) (node (node (lf 121506840682637) (lf 954848890426392604) (lf 7674701309857208188966) (lf 121506840682637)) (node (lf 9224227823600260169882) (lf 1053952272021405768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798001593970114710) (lf 1103496268653133856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056381) (lf 6272568601973985820684) (lf 2056381) (lf 2056381))) (node (node (lf 125906229436549) (lf 1053936879261270060) (lf 7453376422963449479230) (lf 125906229436549)) (node (lf 8338874188302428700867) (lf 1035947769519194202) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 1103512761998884906) (lf 1859683) (lf 1859683)) (node (lf 3277083) (lf 6789122476433113088020) (lf 3277083) (lf 3277083)))) (node (node (node (lf 81000834017446539126980612) (lf 3539285) (lf 7674638250666331865110) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 8043744286519220420662) (lf 3288719399) (lf 3288719399)) (node (lf 1663051) (lf 1130496974353940492) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044872) (lf 1130534363252768862) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5838921751) (lf 1053947873035026443) (lf 8191183119025716002848) (lf 5838921751)) (node (lf 101717107957911) (lf 8412616123096857378880) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159329734856) (lf 1130511268676403222) (lf 123159329734856) (lf 123159329734856)) (node (lf 974931) (lf 7453250292487068925960) (lf 974931) (lf 974931))) (node (node (lf 1564823) (lf 1053928082765594652) (lf 7674701312056231444522) (lf 1564823)) (node (lf 69823216705591) (lf 112158240014412) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558295504352788506) (lf 1130507971080994852) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1040449) (lf 8560009903114404757516) (lf 1040449) (lf 1040449))) (node (node (lf 12416589991) (lf 8043645206227906461748) (lf 8560199086184591867974) (lf 12416589991)) (node (lf 125908377182403) (lf 1053967664647323748) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 1103509463866605616) (lf 15772442787) (lf 15772442787)) (node (lf 3227943) (lf 7674638249566820237332) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p42538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b1e0ba817b02fe060c6e18d2119e237646a2828300da016427780af013e1f0c3c7881b258e04446e352c785061d641808393072a081c14e86ed1bb91f7e45e87de93930a2403787570eaa13a434789c9047220243c987c5013e02bc68d85771ac900360bd8027003e1d7c3ad929904e623ac3ac87570eaa07bc0f88393072a022c043818302fe05d42538143094a0efc1028207001a4b1c67a8ce919c2341c687824f0d1e15dc4e452c78eaa016495b868f258e277c4ed86cb13a54b1e34787570eaa4b1c1278d1d1b1e364c2bb86ed17c14b1e6a4810f188100360068cf09b07360c61a84451b0d4ade144806f1bea36246ae8e67049e02bc27792a8801b35146e18d211bb2374c057828300da02ec277857700194a663ac875525ad23ae3af875b0eb21d544759299258e4adc13992d78362092a95bc8eb0eb24b5c96392d31c4605d46b5830f256d4b660d1806f099212f47258e6f007e0f1400d52d58c5610aa969c75907560c041c9525ba4b60a5a963cdbf25a6381496a88eb258e097c6f0828500de016c3ac818302fe39fc68b929f013e1f1c3cb87ff25560b9417583930756388a96ac8eb25a638140ba8d6b0eb202a4632817f25aa4b5e1508392a5ab1c8438a821706394b4e94c8d971b7e0684475824d0ebe1d6c3ac8755052209cc125801f02f634e403692d325a202cc0558e79248e3192969d29f030639fa968c27f00b61d6404f92a90f8e0e543cb83930ffe0b940f25299a58e23ac126875904c6099c6f08e0500de09f40c1817f02ea39fc68b8d6b253e0164057809f0f8e1e5c3ff92991b7e4aa4967d2ab072a0b941c95299a58e23ac1318de100de099c702827d030639fc94f817f1a2e01640ba8d6b015e027c3e1878f1036093494c8296a59b0444711529982ea35ac96388eb04ce38143ac839507424a641c9491b92361fea956d2a9253e4ab2965c8dd0ff54b1e47592c502ea35ac3af875b258e09e40bf8d17021e083463252c991be1f72963cca111d64b140ba8d6b014601ac12687590eae1d5412e824b1b2e009c01b817b1a72051c03d87b70f1e1f6c0c1817f094a39fc68b8e6f017615dc09652c58ebe4b0e3ad87590eaa09dc960c27b257f06ac12548eb82ea23aa95ec8dd10a94aee26f805d013e1f0c3e3878f0f2e21ac42c84f50b46108a95cc12d013e21963ee879991be1f12006c12d0fba1f7c3c987990f8a219404f800d091923ae4758e231ad605fc95bc1111a2d23ae3ac81751ad623ac70283ab07260c0c68b8217021e3192475d2b31bc223ac1278d971ad60844632817f256b043c68b49c18fa6247645e8800923723743d548eb92361d5c47592b31bc21d5438f8715030605fc0bd81751cfe345c69c80bb123a39bc5bd89c0938f010492349c19cbe157c2a389c09237246c3ab87550e3e1c540c1817f02f639fc68b8d390aee39bc5bd8e5f0abe151c4e352b38eb21d5412352b1897a12824e1c79d1005246e3af875d0eae1d5438f8715030605fc0bd81751cfe34e46b585af0b4e15dc9518e6f16f612842af891b138605ac25e85dc9167238445952af9006027c3ce87caa55b05dc73f52ab834a0792954c297254f027c40d88dd0f854a963ab875501660a5c40d878f0f86027c26e84df1189247669c8d6b25464a7c036875f0eba1d643ab87550aee27244d18233123a04b40b581690fba1f7c024808b0f261e6425387c510ca123404f83c50162392c2648e78a547050c0a2814719ba3284950c049010d4a7e3ab875509d6139c462ce5f16f639ba3d3c7a711894a7694b929b8ef24a4294cc3011c454a5e4f292958ef62782949c1d916e54a463c089e2a5134a2441b41b5836606d4394528f82520532414c8e110514a3639782af05bd4a2e925802890672394419528991ca209a943c50d0a61233607f82fa90f3233438447e38fc61f6646c88788f4703fc2bd888b0f46220c2a447a98f521f62444c875110b239444447a5910a15e43d2888ca50b21d4440c8e511014a0e3ac835906b60af41225281859249fe41787a910fa14c293ec2c924f71f8c415c8d9105549e6287857aa4ef008c0128600a4eb06e4122527381fe1522913c71d0e1e489a938c36d0ed949be2cd86b908121342936c50b0a5d49ae00e8025082549a61ae926783560912130c1ab04c2090a931c76b0b2a498a932c76b0b2e498e0ce926182ea0eda92fc2d5018603ba92ec3d509392dee1ea84a496e71cbc19f836905b92b365668b730cce19cc5bd4b7396fe19a45bc4acd96ee2dd43368b7295932b24567867315990006003800104fe079c14c925b8ff6496646e881a86bb1d641ae525786d61db292ac4370e8e10d2929c8bd0fa5494621b924f8c7e191c394524d86c60ac416e524b835a06bc394524985b603ba923c47700d114ae062852aa48b11c4034489391ba224a921c0bf01e149062cb84daa47f1d543ac8af6a47b237443545d98bb21db291dcc550aee3172918c3cf246148e622a9237879a10da91ac461086d48ce2368068a46312dc24e522f88c210d20efc4610a0d07460ef81d1005148b635e871f0e2248ae2cf83730ed948a638f8711244f0db4912c59f0ed9488e0d882428d2b121434a489d91c22272910c5970ed9487e242857ea43b195490c48e391ca238a90dc51d0a3e00a2364c6c70d92027a90cc1b103e9) (ReplayFast.packedGroup 6 0x16c47584e900e20244141897725664d340ba8d45013e1f1c3cb87ff021e30f410e82111bba35cc31781a103cd4d3695980af16f305d46a24977a68a4cec02d88eb09d201c404882830ebe1d6c126897704e6084c1088ddd187a1bb405592a692ef4b141269345267623ac2748071012200343ac87570eaa1c7438a824b02ea067c0bd92d1015e02ac68d8c31043a196c6b486ed0c5e2f744bb8c0b090a02145bc534ba68a4cec47584e900e205fc048800d0eb21d549a58cf1048e092c0ba824d033e339405792d0a69701c4141875f0eb61d54115868f034a4d2410e8213185233a413980ab049e4cb411c89df0d96202497e8298a6931d5438e87150cb6344c9a3c6ed0c5e302a9a2c17f001a4bda9a1c24f18ed4d060218068a67b1d545578aab0d962a9299dc17f001a4cec97bc17525ed4cee475800d012205fc99d8d990d1e1d7c3ad8755267a35041d69341042609cc6b7824f13be1dfc4d653418eaa1c7438a865b1b761bb460c877f16494cf6475800d012205fc99d8d9919da01642748071050602bc99f8dbb0dda4a9c1278d6f04224cf299fc21d267b043c61c533b99da0164274807105061d643aa8247049a05d497b8d41015e043c61c92a7043a1bb46dd53399b5e18e472747b991be1ee2953d2a705314cde05980a51b66321c63d53358eae1d5468f8d2d0c722dec69553338ef22bd2998c76f17c94cbe0258086a65b01bc02d81a51bda08e43fe932b91be2022994c46100d14b9e97387fea64f066c1df532580b637b24eac7590eaa275460549d98eaa274c4ec86c501354c8e0a3809f00fa4c863e188dd0f6d4c7e052825505314c760208086a6371d643aa8af10d8a2bb24bbc7590eae2f74577812912ed4c6603493178ebe1d7498ac041008605b242ac02d0f3a01940f387ab00321e3c42a8424a62713a42768e4e8f43217c04f87a10f991e763fd88030f1e1e743d5885d25c14c463e3809ea61f027c3e187c70f1e1e5c3d5885925c34b84032530d91a62162985c803112e2172984c7590eaa302c577823105314c1e02d805d1b594bee0f392f1833e092a6f6c1a503cd02460bf809088cf18bc31c8e0108ce37c2643c7570eaa4ac24eac23115dd024667a8c87012227544758917001a3674146871d0e2a060c0bd81751bfa348c6a480bb016202a46fc8c4125ee4bc4108865b1c0218bc6f652f78ebe1d643908715063a0efc1c94ded8082016c3af875b0eb21d546bb81a103ce1ff440187930f3a1e4442e92f7004e0f04125801b04e600fc04584c91bd94bde3ab8755094a48d46fa8df125d70f1c2a3842a990f23ac48b800d1b3a0a3402d87590eaa05fc0bd817519ea348c036809f0f8e1e5c3ff92eb05d637949788e010c5e079c0cf81a5190d4bd631c8424a5e3087498352eb80b61d643aa81e52556067c643c24b1b8527564758917001a3674146805b258a320c9598dc3190e27543ac8393034a01ac146805b0ebe1d5c3aa87c50f8e1e4c3cb88090ffe079c31786391c0237c45bd8df50d1e08e41298d7704264b1e0ba83be990f00346ce92c52566370c0d28c8311d6245c146805b05ca07943ff87970f8e27560358175013e028c6a449178eae1d5427484ed1bea2dec6f8430f8d1e0f1c2bb849281371d544ea830f13b5003647592c7001a05d404d430f8d9e278a04dd2c525661d7c3ac809b077e0e4c187818302f64bec3af875d02d60a240378c8704a2029448b92f109de016495b809f0f861e3c40d82990dda4bd41d092eb04124bda97ad2f50412387a04dd2c525661d640fc8301040a0e4c1ca818302fe026c98392b718e631b40878c20a60f35246209305821e33d295bc06f04a20294005409b8eae1d5404d84e909de13b495b92ed96f6395a963c00d258a4acc96388ea922f359469992ed028e245a981cd2b16f634b2643cc8718e6044463652e3a5c6027a980c07b052e4bfe3dc92fd91be207297dcde50ebe1d641df8d4907260c3c0888cf4a5f31d643aa8a55133208c4555400d801a07e400688eb0ebe1d640bf8175077e0e4c0fd81fd03e64be46728cf519f2344c1d086ed16494be697a811125ef044c61847d191a61f42592c75516622ca43678b24a5eb35340878c44a5e702bc1d092a8a5e3339467c8d0f015e0e84277800aa5df35641d08e0ea5db35941d08e1aa5d7344c0888d68a5d31f44973c8d30f8d4b962a38baaa5c71f2c14d88238f3a208a970c0090849002e14187570eaa0a5c954881b0016016402e878f19e2340c4038b7b04724b7e3478d06a5bb01b40378d20a5b702cc0558c589393056c950400d82fe05d40068ce91a7a04440878d7b040a30d2049c143028a021c0248cae801b05d40bf800d1a9233d40878c41022208146f2400d91d64a6400692c703460a24037817502f605fc0c1875f0eb609cc3ac87570eaa1c7438a824f01262724180839303ea0e5410382970cb2206c5bd878f100e08e43478d0700b24ada4e4c0930ebe1d641df839305ca4b6a049c7570eaa024c05780b3139235849588d5ca5b70a2403787570eaa4b6c68d8ce51aca02ec02c84ef1392027c6ae87c716f61e5c6ac87d10a8e040296dc28900de4b6c40d878f0f86201c11c92dd074223a44d786d3013d4b7667c8e1b00b213bc04f52db85121d5c3aa829705320e843788cf91c2e01644e492b11c25)) (q (ReplayFast.packedGroup 6 0x1c743ad87551a3a2dcc1278a3d1a4607046018623043234941948c1aa6bb4d749b2c37f26c94d9e0b883b8a6cb1d549b1cc190f02306a9b0c17107754d760bc837726b60dec0bc935b049a1c8438a935d06361dec97c535d82f24d6c3aa935d26bf1de4556535d8eaa0cf43bc8b2aa6b71c8438a8755155e0c6c19e8b2d26b31e1460d534f82f20c6a9a4c9c9077d4d0e1269343269205ec616934f18de094c1288d1d041a348a9abc2170422348c1278d1ca69f4d3c0bf8ce0a6ab02c404f534fa63a4d3c65389c91a36044469282171cb602429a7c75f0eba034c9a5c17502d14d261268d27189205e467d934919164c749a28155198604246a8534984a609446bf820d1bd14d0e9a18d27269205c46a8534982f24d1e0878cfaa68b1d5c3ac80c102ae05029a1c17b02fe05d4670810f1a354cfe19e833f13d94cee155837f06914cde264808aa61334843478d2ca5ef48ec61652e9939616bc4e252db82fe0c72967c62b0dbd0a4e27584e705254b1696292cf18d2051463752cf8296051c65352c59956346c0a48c72995f32bc0848ce89ceb38fc72dc7550dc538fe14880909b27027c3cc8808921324249a18c7e9b1b1d5c3aa8b7b1817043c6814b798eae1d546e98b7b1ba127663ab87550942394c253802d00f9275646987fe921309541288d728f5f234c3d747938eae1d5427484ed052736bc5bd8dac8137016404f92e90201024600688eb0eae1d5438e8715012205fc149809b1b5e33b499b8b7b0cc636b497b8c0b1b321e4c0ba8d408f2701bc276805905064cfc6dd86ed0c5a2754953409b82fe003404d92f68f1f2aa43628aa681371e4c149817f11d60244006871d0e2a026c10982110cb63634108821300b60a0c3ab875516f64b3c3cb878f13b24b146438b791826242436992a6906f239441b4b798de21bb473a478f8eaa1d5c5bd879718161e3c376931b046237723cbc62f0c72396a3c7c9d5187a33c40878b7881371e4c1498091001a23ac3af875b0e3a1c543cb865b013636246c98c0b0dda18bc1398d7313aa276204dc71d0e1a1d6c31182230ebe38fc3c78c0b04e6026c37686c31bba093c4ec409b8136093c12a8dd118fe377431c804117f2022c30484bf1b99302e3ac87570eaa4d523c7c1a100b60a0c99c8e6b1816079c37687fb0f1e206c0ba8299015e357271fc7570eaa2dec7358c0b0dda18bc04d8bf9258a18240208e3f25a3116c0344797852605fc3ab8755043a1e5c5bd8d8da5a2341a605c24d049e21569598dd28f2f087414988eb01220a0c006871d0e2a198c3cb8d891b0e4b3c276863910aa36343788c130ef2304242acc351b0e016c3ab8c87246231dc6c188548f2f23ac048817f05261e5c60592d198aa043c0ba8d5c981723ac048817f05261e5c605863925a1302e04892cf0342003438a871d0cc6016c475828303ce302c968cc51021e05d46ac52cf8156029496d8c871841302e47584ed0ff61e3c40d87b701221d5c3aa92cf25a2321c9188c210942313403582550072302a968c8eb01220a0c62c86f105324c2412692b318794b3e3fd878f0f6e00c43ce8449088a043c96781751ac14b3e3ab8755190e48c464784a100d60954605c4a700fd1e5e02d82830eae341c6748c291a06068405584ed0c72079c3ce8449088a342c9188cfe8f270a4c0bf88eb01220a0c00687590eae1d5439087150f2e0e4c18e92d10f2633b4683934916f6084c6818ce90c72093c9964793801a02440bf82930f2e4b4438a87210eb20e4c18e82e511d61d5c3aa871d00b24d145bd86630f264b3c99d4793801a1c5438e87550eae23ac04882930eb21e5c1c982e50e4205fc18e92d100b24d145bd866300de0a0c0d292ab0ffa1e4c404823918164b3e0ba92ce98171d549a69347052a396c31c8c0aa68b01bc14187550e3a1c546d781a525561ff43c988090472093c6c482130cb64d1c73552d191d61d643aa934525a223ac3ab87550e3a1c545bd86630eaa1d5c5bd87590e3e1c540c184a50abe009c125934b1b314d163ac87570eaa4d3a3cbc29302fe1d643ab87550f2e4d149a7cd0726aa33c29a2c797052605fc048800d11d61d643ab87550e3a1c549a28b7b0cc64d3c6cc93558496009c252535385d62a929a7c7550eae2dec3ac871f0e2a060c252855f004e092c9a5cdd11bb22efe31c8547177d4d163ac875525a3374c6d78247049605d4126819f1aba05ec0578d2d00da060c96884ef1ccd1e5e006817f25ee01bc1498091001a23ac3ab87550e3a1c541d692cf0cb64cec9a3934b1cd602bc3cb8b7b09da396a729c7570eaa2dec2508c93097a394a99dc7570eaa36bc6dd8b7b0dda36b43168c0aa59f05fc00692cf19da4cfc6a052cf812208744bb821300de0a4c47582830eae1d54967824f1b122dec6c384ed0f2d25de05780ab18610a4e048800d11d64cec9a289770d1e4d3c05780ab05260eb49a5821d18610a4e9a7933b12ee0694475868f00b601c404882830eb21d541c982e525561ff43c9880904720a4c9a8cb2b0ef22cb29a7c8eb12ee4cec27480710f2e02429a6c75516462c943658b2ca59f069402d87590472201c404878f0f26206c3fe92cf052d4d2e3aa871d0e2a196c9a38d688f2f016c1418759013e1f0c3e3878f0f2e206c3ff92ab05ca0e4c1ca86ef053925de9a593452676) (q (ReplayFast.packedGroup 6 0x280e693817919f521de470887693db0aa416449cf85520d2247fc7570eaa1d64501899713da23fc0bc89cf1bd233ec02c81711aa202bc0be8e35155e37241259299004e3694252827f1c5e01c427392f3254e043c7048c490dc6087471d86ed1c712abe3aa8aaf163f1b8c71d4aaf89de2aba57ac4a51c5d2abe13e806f015e027c97992a70f8a382437688df1c7220241038239034a369254ece090dda081c71c4a95849637224e7c1790ebe273c54a936113bd2a563af87210e2a1d6c190831b253207e419e82731359273e3af87210e2a1d6c1ca89ad14660c8418d9299139d28ce1ca87550eb22bd49b4923e900f201c92c829693bf1d543ac8a9c935b1d543ac89a513be0dec4d648ff93da349c4cb8a030ebe2a5468f88ff076e0eec19e8a32952b349c3af87550eb24a6454a81f3155e26944ef837b135a2ba619e83b6955f348c693875f0eb61d5413981f903fa075469283b71a6e0e5c58f8ca716452a566918d270ebe1d6c3aa8759152a09cc0fc8d25076e0e5c54ecaf515712a563aa875916562692519c7570eaa05cc0bb819919c234cc1798aaf151a169c54a4a2b80b61d543ac92ab03ca4bc469048ff93da28ac47f81731a3528ae68f8d270e421c543aa875919c20c841798af514a523fe68f805b132e348c4f68d270502280c3ab87210e2a1d543ac839b015e2ae447f8b13165a2bd495483210b62060469949f58dc602424f6c99702f639d469149d38ffe07924e7c1f904e5265e501899702f6280c4cb81750eb2346c4e78393075605fc9b28d24939f280c4cb81751a361c8438a817f19c2273c18e82171455273e0bf8ce102ea28cc68d499793ea1c34390871d0e2a1d6c3aa89ed1a4e265c1508af5139e0dec60c89d3063207dc10181f31a6e188c60786671805274e386871d0eb61d5410582191a6e188c60d86731805273e4fa89ed1a4e265c1508af50e421c544e781f30632086454e8d36939f1d5436f934d1a71265e4f68d2713ea1c34390871d0e2a1d6c3aa89df06f60dfc4d68997067a276c18c81f7040607cc69b862313a6199c4e749ed93ea1c8438a875502f227b40ff832115d22bd41508b2b93be0dfc4cb4af58eaa2bd41bc837f16592bd63aa8aaf06f62992574c9ed043238e454e87550efe4d6254ec7550e3a1c34105875b0432188c54e81ff0e2a2c7c594866726662c8a54ec2a113b6273c33989dc93db05e43af93670e421c5418d89f50e1a1c743ad875513da29945948b2d06fe33ec70482eb1b4a07dc10186231c722cac3398b1e93db1c8438a831b13ea1d544f6837b06f22aba4f6c7210e2a0c6c3aa8cfb15d2265c4f6820f03aa38e454e8aad0ce62aaa4f6c7551c121d7c386872105ba0cc44f64ae99c121d7c38687210eaa0bac192832d1b4a07dc16e8a3a93eb1d7c38687210e2a1d543ac923f134a0a845798ab925f22bd40bc8ae90636294c1be8cfb1c120bac1928da513ea07dc16e4ae98eb21d54579923f0e1a1c8438e87150eb607fc10582190642188c5298ae906fa38e43338aed26671b8c32d4af58e1a1c743ad87550eb24ccc10582191a6e188c57a867315d14cce69393331a494be63ac875515e648fc1c9817b02fe1b8c97c88eb26d61b2c0f98aeca6db234c3ff92aaa6d7338469287210e2a1d543ac8d1f063a0bac52952f982ea346c10b817f25f14da61be8a52a66748fc3af870d0e421c543aa875906fa294c18c81f705ba27d41998af49407280c3aa8759266648fa97cca2b19c1280e501817b25f14d960888ce0a5f3280c97c817f19c234940ba81111a354be6501824d256605d40bf817b1a36338497c8d20a6870aa41634a039406093495993431b914d7e0fc81ff1afe093c6f4535d82e24d6e0878d50a6af394c71753519c5e13a471d533f8356092297cd357145528ce1008a2b821e30b2501d36514060ddc3af87210e2a1d5499f837b25f228ac0bc8a32a67f280c1bb935b02f228aa97cc75525f20cf49a852f98eaa4d7c5574a3386364d9c5324a2b849a1d543ac82471a41280e1bb824d045e4d749b4936b06f628ac501935703f2084c1058c2d1a3e34dc691805701564aac12888030ff631bc44b88dd00961ecc40d829d0dee34c404584c91a5211440198064940728ac12687210e2a1d546928a03146607dc18c8335155928ce515875f0e421c543aa83b714ca0c640f981fd164634dc595866d1651280e3af87210e2a1d5451983b7140629940ec8319163e07cc0fe8b231a6e329e3348b2a94671c8438a875503ee083c18c8d3713da2ab40ec92f90ce62a72515c24d0ebe1c34390871d0e2a1d6c3aa8d1d049e094c6918c6f267e0b749b6831903e6080c69b8623194e28ac51986691475329e692824d0ebe1d540e082c5163e329c4e483b8a6db34943af875514ca27b41dc82c51392329a99fc70d0e3a1d6c3aa82190c464db45328a9d03824cfa9b6c33d0676280c0e08b1ea6d70ddc386871d0eb61d54557936b1a3a093c691936f04320cec9b6536f8ebe1c34390871d0e2a1d6c3aa831905ba080c9b6ca3d0c460704601536b86ee1d7c39087150eaa4dac18c8d2503ee348c1db839716594dae3aa820b067a348c596829518314da69ae83770ebe1d541bf8379165a4da49b581f90416347c1dd82f302e633829b5c3770ebe0edc69281f705ce347a9b4c70d0e42) (ReplayFast.packedGroup 6 0x171424485cf1ac202b44e9c09f0f8e234c3ff93b491df34cc0bb8d1a8b4b0bcc9d6828b06ee03ec47987150eaa1d6438f85a1030a1694477877506f6169c2d78d39149e292c373855f0c8610c42ed8d37148e114c69848ef91e6015c47789d30a8e16b46959389013e1f1c46987ff1455274e47785a101f623cc02b87570e2a1d5438f8a850abe2dec69684e72712027c04d87c7002a234c4e9538991e602b46988a998bb629be22e85068b4b0ddc07d88f30b4206149d687570e2a1d5438f806d017615dc1be837b025224f40cb8a990b461694542809b0abe02b40318b7b14de1174731437d817601b43ac8a590b62169c2d7809b149e292c2b28063148d0a4e08780fb11e61d5c39087150eaa1d6438f8d1f1a8205d40bb83211b4a36dc14983790aee36bc5bd84a51b5a157c0138547049636641a28a4b06fa2b5a1bcc7570eb24eb41bc837d15c50a4e3aa829327114f9e3ab875914be2c5c1bf8ab68527043c6a081771b6e03ec0ba8da50e421c5419088f31a3e1d5c3aa87590e3e1dd41498d99068a296457185771b5e03fc5bd855f15ad0a4e0878d4102ee36dc07d81751b4a1dd414782930e421c5419088f31a3e01b402b87570eaa1d641258247004e09342528daf0aee2c5c54982e91b420ed46ce80ab255149260279248a7cb0a1c9eec34507054f4e3d7881ea7a3115c21a53cd805600b40198c8b2796389a54ac7550eb2067c0d28a94a797132404453bf8b9e38ca9b3c3cd08694b86016814700f5241e3738e0491e705c447992e127a64b840b8817d02f21d5494c93dd120e4f449b349078eba1d5c38a87550e3e01bc03580711a8a31fc6e98b7916f6321c2a3855f0bba375c2e48906a6cf4a649708171277e4b840b8817b02f2015c3ab87592796044c9b3810f1a9a35449f08cab050e00b4060809f02821f0c0a188dd0f6e01ec12893cca79702849e553e3850e09f46f453e198e64d1465553cb824623fc0b88755015202b46b08c73190e4f2c6ae53df8caa10ea9eed2e102e205f49db53db8eaa13942748e571cfe4f6632a86e6a7af39fc9eac68f1ccd4f4e0878d4085271d5c3aa8292a7a313bc371929ea79f0a3c6f053cd83fe35229e5c68f275d4f266e482e91b8d4f1e1cd829ca78b1b8c32c53c39c5e0ba47094d8380ae017c3ab87551b122dec2528d8707820f3c2a38d8308454b563ab87551c5e2dec2528e2b004e0f042a392d503e94f062a38ad6a77f043c6a253bd9c76365c17481f91c454ee60878d6aa5c323cc09188ff02e205f40bd817900ae33b46728cfb1a1e4a64054939f19e201bc143809f0f861f1c46e88d30f5621649dc82e5277a341c34792e11a2d4ef602b87570eaa2dec2528d03004e0f041e781f519fe18ac9ddc44508494ee60bc817d1a1e4e7c0bd8cfb11e633b494c8cf1050e05c467280a900ae01bc04f87c9117a210c3e388d310b21f0c46e87ab25c2345c3ba838707320e6c67c81ff19e94b8602b87550dce19549ae862b1a06344c22592e0a747172427c535d8eaa191437348f382e205f40bd817900ae23cc9ae8ce519f6343c054828b273e4ee49d1809f0f8e234c3ff92f18eaa1d6495581e525e233c29dcc17902f64d7467d828b02e2339405488f30e421c540f18321024623fc02b875f077633d41cd88ed247d4ed63aa8759255607949788d44a6bb05c40be93b526ba4ede0878d64a76b05c405480a118e64d149d9c10b19554ec6277929ea6bb4d7414588f302f205ec390871503c60c8409188ff02e2015c3aa810f276223bc3718ab31ad61b0c36492e7a5ce07aa9d8c1710eaa1dd49d7c6e31ad54d760bd935ca75b1d5c3ac8a9306f629329d5cd5d16f635629d4c09f070e4e963e4939d917a210a479d39d024623fc0b8817b02f2015c3af875919ca33ec054828b274a0eec9cd839b247e23cc1bf8904a47f05e40b88ce502f633ec1cd817d1a1e4e7c3ac92a9049a4acc6788231247e2af29d2c17902fa343c9cf817b19f60a2c0b88ce50152048c47f80570eae1d543ac93a3013e1f0c46e87b7274a31b40169367194a03040a0814300fa01ec253824d09424acc6838cf10d1e4e9e3718d16a74b05e40b88ce5268a045465253a380de01ac67893a1a71631b29cfc7570eaa139c2758d0716f6340a9cec17102f60bcc9ad539b9bd20bcc67a539994662ae23ccc01b013e1e643c853978f9608dc407c897101d4e560bf8318a7271d543ac8d77257e370a9c8c303164521163aa8841108a234c44b87ff0f9607b404f862b09de1b9c94f538fa71e34e29bfc1ab26fd4e3e1a28de0a71b12946fa485191a6214242fc84710bd4e2e3aa875904be091a9c4c6e31b7d4c86990809ea70f1f1404f4865868a027c432812aa47b027c91e84f4a70b027c27c923da47a1f0a9c1c0b502814e066e183451bd14dfe3aa875904ba09229b3c10b26cd4df63bc8c06a6f72a9c1bf8c12a6671c7438a875526654de61a2812aa6ef02a40508d491a7a4be463953758f5e1eea9b9c345046d4dc62d18bf0a6df01bc11b536b8ebe1d6c3aa875926d3092c13c483991c220e29b3c11519c94d9643988470f814d864079359912e1efa97cc267265d4966407801b112e1e6a91fc1790eaa05f43718ca79a1e1dd468b4c0f803a01040b78140965722f43e44b238eb20eac1c9488b91c2222a557c7cb013d)))) (q (q (ReplayFast.packedGroup 6 0x1b2695781e685e301843aa93a700c233b414282931a1e4e7c4798ce10eae1d541788d07079715dc1e4c68f26610bc61be80570eae1d545bd84a51a060f041e7863919fe1114212885d112e200c0f3429380c20604676818319f605dc67287210e2a0c843aa829314660de49d3839919f20e6c67a837d11e63384036828b0152015c1788803112e1f2c04f848909da363468342f18516079c31782191a250a4e030818119da0df44798ce100da060c67d828b02ee339405487210e2a0c8402b87570eaa0a4c0f3862b07921b9c67a8d170c72340c5bd8d0709d2027c3e187c511ba237c3db880905e233c41a2868f04790f261be88f319c201b467d875f05220eec4ef8e5b1a2e1b44424437d8eaa1d640cf81a5049633c2149c05700c206040c18cfb11e63384676817719ca02a4149806d05161c8438a83210ebe1d5440187fb112e23743e5881b06fa4e6c1dd829d13be1b249d3437d830201840bb8ce5015223cc670806d19da060c67d828b00ae200c44b87cb013e1ffc469884110161efc3aa82f119e206941a28385047a1b4c9d342f191e60604670806d02ee339405487550eb2091c9c5824d25c231b2149c06d05161d5c3aa875925e2200c3ff889711a61f2c420809f07060d14678824b004e129468384e9274d018602b87210e2a03ec087829305e20f241bb828b05e60c843e98061079602841be817713a64ed463987ff2716234c6a2884127b90df6179837701f623cc0c2837d022624721bec0bb05e60a2c02b87550eb20df41a292ad03d60794315819f03421b9c12593931ae6378463f877525f2065453552ad8eae200c3ff889711a61f544208101070e16a42d793e703322a1a1e5c2f30fa602ec036828b06ee03ec479805702264ab40c2891d079606840f288030ffe225c46987cb0faa210404f81010b660e1a956c2f305161f4c03680570eaa05dc9da8803112e1f2c04f93af14cb1d5c3aa84e909da4eaa48ec37711e61d640c28e1b1bfa0ed49f3935914890186087829305e20f2417980fb0e421c541bb83210fa6015c14880ab1cb601844e9891d1cfd274e17987d306ee1d7c3aa817707764f9c4e98a64923b01b414587550eb224746ec834514b24fa4529491d8eae1d543ac824b048e009c12684a5255213a4733406180ae0a2c17980ab1cb61f4c03688f300c20df448e877509de4ea258fd3a5013d24763aa8759255a4e3c470c24d048d1f4e14588f30eaa23bc51587ff11a621041c387750dc634e21e5c37d068a4e4c1e583b527ce29ac09485a71266065c53043cb9b8e4dfc6bd437d8eae1d641be8a4c879323cc1e48d27021e354414980fb0e421c5419082f727120bc49bb82eb1c121f4c1e58e5b1c750f2e1758e0911e6349c0368a9501f6015c3ab8755051a13bc424939b11c2079c40188970f96217404f83cb014238bc645857727162c4c3478dc891c318bc10c8e3890930a3402b80ab013e1f0c3e388dd11a6206c3ff829d03ce1b0c315934c8fa723cc693806d00ae1d543ac8195076a4e6c055827f1cb638ec27792a9049a091c6e492b7049e322c9978d7e8793043c17b9389052623cc3aa81751a3624743e988f31a361d5403082eb1a9a0eac1e493ae8b4b092c6a243c98d820242178c10f11e6169417b82f11a4e05d468d42f782ee060c6a842f181f6043c2d29389072a0a4c39087150eaa24741908b1f152a02ec03680570eae1d541788e33015a138404f87c30f8a1f1c46e88df11a61eac3c887dd10c61ffc0f3862b0dce38ec31c8e2b16f638bc2bb812d02860bdc1e08009074b10dc21f806485ef015c00d848d005600b4253808919150bc66a8937705d6382417b82f1152a02ec1ca80570792079c401889710ba0f2c71784e70aee0e921e5c7570eaa2dec2528e2b0782151c275842a87931d7438687550e3e18ac3738e3b0c5e18e471c8e2b08be48e42ed819d0ae20d040758540874b01b402b87cb0f361f8404f812d0156050c9e683a5003621241e483cb119723844658708a6ef2a5405d806d00ae1d5c3aa937703ca200c44b87cb0faa04042a38e2b16f638bc2738577013e2a4c05685a91c66176c54353778eaa2c7e1468b1e923b0a4c08787550eb205d41c982e500c21f4e14693ae80c3015c05d87d31aba15dc273806d00be4ed440188970f961e6c3ea87e1013e04040968977015a01842a18547028635846ac937708ba068421a83c100351f4e3ab87550eb22dec2528d59004e151c12581011a8a1f4c142891d25554e2671a81751ac916961ca8293021e03ec47980570ebe1c8438a875b0eaa1d641bb828b05e60c849d68a330b4a23bc03689d3030a4e246fe80ab021633549f48a59068a04a46ec893d0496091c0ad81ab04f54fa69f481eb1006225c3e5809f0da6396c73f53e98eaa4fa29c4c37701f623cc0c282f30516015c3aa875926b229649c48897100607ac9f4c62b0d9e1b9c73f5389817601b402b87b30fc204ac08981431c36067410582190bb6363c73e8e710062114c0568064a6b301b414580570eaa1d641a281291bb2092c123938b033e093464d81e5014200b403d93591005274e179828b13a5292e126823693a705dc05d806d00ae1d5c5258d5913a635842e785c50a8604043e988bd10024ed24e9c17700ae02b426f89d2949705dc03680570eae1d545bd85531aba) (q (ReplayFast.packedGroup 6 0x1dfc5f24849831a027c3e388d310b21d5c3aa8e2f25aa2dec1728e2b0a8e026a366c0612532372447992dd00ae1d5c3aa80310346006c11c83c10d1e2bd2363c0610eaa1b8c0068ded0d8e0e6c1d08a9d1c751b1e03087550dc600343af8187077637b495692990fe623cc96e80570eae1d6c3ac86cd0d8e34e46f0938f10922adc55c827725524a942448e79190e39ba363c8f300c24a6496e80570d8d1b36479806125324b7402b8e3b0d8f4aa43aa86c70d9a2cb2956c7550dc6018494c92ad1c763724376824f1c7207f46bf52ad852a1d543718061253223cc3ac92ad1572277c9c781f326994ab614a87550dc6018494c8759255a2af43628de1049e365c0fc811b1c454ab63aa86e311e6018494c938f04621bb46ee82070236371a6f6c75f030e01843aa86e3001a0eec94c87591bda4ab45988abb165208c46f08dc90eea376495bc181255f043c67852ada5320e6c1d08dc926be38226f6c06125321d54371800d0fe61d7c0c383bb11e6015c3ae875b255a0e6c6f68d2700e6051c0b58277123d4ab696e87550eb24b8c5988abb16521b4c9c78e3a9bdb0e6c71d8ded09c613a427693569bdb23cc030929925ba015c9534da9a626397c2728e6e9b1b38d40c08cfa9a271f0c04f49d3990e38ba424c39b068a267a3f9d3e3050237222d2c09f254e1f0c46e881b278e37241278d7e80c31d543718060874b1d5c3aa84e709d64c0a1bec7550eb2067c0d285a4831b1d5c3aa84e709d638bc5bd8e2a80c301840bf818d05270a4c146828f1b490a4e6df828b1c7506361be806102e605fc14988f300ae1d543ac818d1b7e34e46b58e3b1cfe4a7c036809f0f8623743d587f3074a37841258247033e06ac1268d9700621b2403281c50c5610fc301866b0d163a0a1d2c8f31a7201b402b929f013e1f1446f88090fba1d5c3aa8345034a08dc12692a3025604bc00b80050aee39bc5bd84a1094a397c25383cf2646392c6508445190e4aec73c418d86fa01840bf829311e61d5c3aa818d1b6e38d469983a51bb20d1442484e909da24169768e6690930e946ec81a511e634cc03680570eae1d5404f87c50f8e237c469880910b208f43478e6716f6129472b83c1079e18e43e9d3bb1c890e964798d3300da015c3ab87550eb2092c013819f035612946c78e67006213a4364809f0c5618e43e18e5711ba0e920c6c37d00c205cc0bf80570ebe1d5c27789d307760634482806d013e1f1c46988590fa621246a08da51b5e36744ecc77513b12126424875f02fe05cc1dd87570eaa1d640cf81a1152a092c9c987751a8a374c4ecc39b0aee2c5a424c4ef00ae01b404f87c9117a22543e388d30ffe1f0c46e881b0ebe05fc0b983bb0d92079431c82e51a261dd44ec88491aba15dc1bc4d138c5613bc3aa87591c5e38ac6e48de90aee092c1238027049a10f414c85430d9616ea4ecc77510920e6c4ec8378909301b42778757162e21244ecc5771be924163af806102fe05cc1dd84ef11e61d543ac8d1f1a4e346c6918d210eea0e6c1258905033e21220c6c75f00c205fc0b989d3077613bc479806f031a347c6938d1b1a4606941cd884893a713bc1be88f300ae1d5c3aa89d311fe347c4ec92dd1a424c2404f868f16f612943e393351a560f041e788d31a5221649dd49d991e6015c3aa875904964e2c013819f18de01ac016809f0d921f0c315863911ba34ac1d2c7ab0749274e277837d00c205cc0bf80570eaa1d64036809f0f8e1f2446988bd10b21ffc44a818d0fa6274c6a08d511aba35143ba8577049616ec01193b50a860b9408349d389de0df402b806d013e1f1c4698859031a1f4c3e488bd112a1f0c46e87b700c205fc3aa875913a6344c3ba89d90aee374c123938b049a4b8464a4d1380da1d543ac8dc9048e4e2c12692e11915276603081730b6e171c2e489d91ba229bc6eb49d991e61d7c3ae8757271605ac0c5896e93a713bc1be805700da027c3e388d310b206343e987c9117a2254030817f0e3a1c5420e866313a636946d785cb8eea15dc2e585b693a713bc02b806d013e1f1c46987ff0eaa1d6431c92fb123b1d5c6e48dd30eea15dc5ef47d380ae1d5c3aa875908fe129401383c1079e092c6e68d99123a2de20c6c4ef06fa015c036809f0f9222f442187c711a61ffc42c87c311ba1edc030817302fe1d5c38e87150eaa1f4c5bd84a1094a198c25383c1031a0f3c2788c8713a636346898c93028e27626c6c06d1b5231ec019814700f9344e02b86391bd9274e02b8d411ab2355448ec639277506363ab875500c205fc0b984ef00ae01b404f87c9117a210c3e984a507822dec3e388d310b206346a08d611ab2112497a418d852601840b9875d0bba1d543ab817f09de015c036809f0f9222f442187d30942129c5bd87c311ba21ac3db8759123a1dd41a2838515e22b9c0c685c913b218e46d9491d9c6638ac2e4844909e91f4e3ab875505e21f4c1e58e2e8fa71dd41a2839f07090bc63ab87550eb20bc46a846d18d1e2b721bec06102e605fc14988f30eae1d543ac80a9015602840568d1b1aa235946b58d4918e635849c58c871a8a0bc66ae83450d1e15dc56e40618526018447980570eaa1d646708ced1a1e01b41be939f05e233c412580271cb6345c14686d10d9202ac05093a119e91b4631586390c5e340c6898463086d) (ReplayFast.packedGroup 6 0x326a952c0612532396c9568e0111e64b7402880491c8a323a63bc0612532396c95683771c0223cc96e87570eaa35ac6a28d651c8a0bc46aa8947879e1292426c1f700c1172e479806125324b7470080571cb64ab404f87c9117a225442692f1128e172c6f049479cb6213497888f300c24a6496e8e0100ae4ab404f87c511be20241a28947046e09349524947928e396c479806125324b747008057255a027c3e188dd0f56002c0038c7708960192952c9471cb62134978834500c2002c725c093089631de0ff82031c3e046c6b4409391e6018494c92dd1c02015c72d92ad013e1f1446f87dd0f8623743d5800b03ee0194002802d006204ac69e809318ed391602b92a4928f396c42692f1068a23cc030929925ba380402b92ad013e1f1c46988590f8a237c43188090fba05cc0bb89471c9639146878e7f1cce0f1405d868f025608ec2478143049a129c03c808d1935392e02b8ad70eea392c7378d17088a0f142a38422928f05dc0b98e5b109a4bc41a288f300c24a6496e8e0100ae4ab404f87c511be1f743c8894700560144029804d1bda2b5c3ba8e6f1a2e365c1e380bb0346006a6f6cd0f19aa326c05d81490255251e0bb81731cb62134978834511e6018494c92dd1c02015c956809f0f8a237c43188090fba37b40cf823d27ae0d144a38ad7078e4bd26f6c17702e6396c42692f1068a4b54479806125324b747008057255a027c3e288df0fba00a405a81311bda2b5c2bb92f58eea39ba6f6ce5b109a4bc41a288f300c24a6496e8e0100ae4ab404f87c511be1f7496a8029016a04ac0a193cb10c620246f68e6719360f1c97a52d59cb6213497888f300c24a6496e8e0100ae4ab404f87c511be218c40487dd083a1c743aa87590e3e00841e083df25aa0d144a38ded25f605dc98152fb868a1d543ac92fb03024c0e5328e66a5f70d143aa875925f6299468352fb868a23cc030929925ba015c04f87c511be218c40487dd017604ac0a193cb021e31cc6ae92f58d1e08ec03c848e928f0d1420e87570e2a1d6438f85a1128e05cc2af8ad70eea345c73785470aee2b4a56bc71f0b421c5420e855f0eae1d645718ad70aee151c68352f180c24a6447992ed91fe4c2469c494786ee251c0a193cb25da051c1788d6aa5db3254650857725c31a3c2494947868a1d7c3ae8759025e04ac2bb80151cde08dc3ba824d128e4cdc0b552d5909a23cc030929925ba380402b8e5b255a027c3e488bd112a378469085cb9ba64ad46a292b70b96376295bc06125324ada95dc7570eea15dc4b752b582e605dc6788dd90a8e1dd42bb85baa55b0a1c9e7484d9c02396c479806125324b7402b87570eaa128425284b7190e129c4268de11b9a0a3c952d29f013d21361e08021004a380472d88f300c24a6496e8057050e027c426929f1c9634a46478775068a00b4952932302e63552952c5a1083a1c543ac871f0abe4f0467f529f8f8623743d58057253d2136479806125324b747008057050e027c3e188dd0f5621340bb8e45253f00cc2228064909b23cc030929925ba380402b8287013e1f0c46e884d0f6e1d7c3ae816b253e35546398033088a0fb403e852d01e24b1294fc2871c0223cc030929925ba015c95281811a66391494f8c9aa54b0a1c70088f300c24a6496e8057021e33fc6368ce1253f00cc9914e019cb613b42758ded9cfe05dc0c092b51ad52bd62e493848fa70bdc9c4400b80161f4c6f4817502fe4c146a447d380161d543e989170dc638123e9c0612532002c6e188f31a460d143ab87550eb21f4c6f88b7b1bea241c7028a658d1e1dc457b49078eaa4f62482c287068a005c00c8131091608f23e9c8f300c24a6496e800b1b860a1c02b809f0f8e234c42c87570eaa1f4c700844b120a10941e083c7271924163aa862b0c5a241a3e9c7c9117a210c479800b1a46018494c8dc3068a4d7470287d31a9224146fe81812609241694c8dc3050e0d143ba83850732081c6f247d3883a1c543ac871f02e605dc67a855f1bfa1b1e2a3877515ad002e3aa86e300150f2e02b930e80171b1c479806125324b7402b87570eaa00343f9800b05ee35446938e3b1b9238d40b98cfb01760f2c424400b94ca018494c800d0fe61b1c47992dd00ae1d7c3aa87591bda23bc04f800b0f8e346c6a283bb11a60d1455e8ab910b21a3c3e948ef89d22412005c17702e61b1c030800d25321fcc5328ded11e64b7402b809f0f861f2446e88bd1036210c005877511de3764687834507060ba470d81f915ea363a005c8f300c24a6496e800d0fe6015c04f87c9117a210c0b98a65070a002c678834519c1002e479806125324b7400687f300ae027c3e488bd108629941c383850f86237440d81730d8e37b43af875b05d2002c6e381f904e60a5c484810b139232da005c8f300c24a6496e834511fe08c40054ded91e6018494c92dd00ae35ac6f0938f02e605dc68b8e7f253e027c3e187c911ba22f440d884307064ef457ac24f052d299602b88f300c21b1c00692990fe60e7457a47d3920a015c3ab87550eea1b3c3e981771aba2dec2528d5907820f3c21284451aa91f4e02b87570eaa399c5bd84a51cae0f041e787d2920b1d5c3aa8a6509de13b40bb8904965b2dec7334af5a5324b743ab875505ee35446938e3b1b9238d40b98cfb017621243478577153b))) (q (ReplayFast.packedGroup 6 0x4a6409288f325ba015c3ab875502fe0c3c1a28287013e172c3e288df0fba202472d812b002a08dc11e824d109a395c73f8b7b27a92136479806125324b7402b809f0f9222f44218093001615dc2dd8775070a0e5415146cd8eae1d5472d93b11cae4f6c59645cb8286018494c8093024a05fc1878287068a23cc96e80570eae1d5404f87c50f92237c45e88091086396c2e58e571cfe35945bd8145028e399c66a8c9b0d1e4a84126823a8b970c3c14383450eae1d542bb85bb0eea0e140c48d5916f60bc22ddc7570eaa2312187c7570eaa38ac71a8b7b0aee38ba092cb790aee3762049c8f300c24a6496e80571cb638040498d391a422134144809e8127024c72d806125321d5c3aa87590d9a04942e58add061e060c6e48e3b0b761b563478e2e861f1d5c36681250eaa1d642e58add15c60c3c72d88f3030a23ac3628ade8b970c3c04985cb03064d1c17b45cb8d9a0c3c7008e5b11e6018494c92dd00ae172c647809e8b97172c366c30f0126396c20e806125321d5c38a87550e3e061c0ba81770fa6372471d85bb19f6157c2a38e2f0d1e15dc5d54125824a0c3c0498e011cb623cc030929925ba015c6c186cd013e33fc20e87570e2a1d5438f855f030a1b5447546cd861e024c00588f300c24a6496e87c511be1f7409680bb19f6339496986cc9b070c3c0498e011cb623cc030929925ba015c2e5809f191e33fe0c18ca79b920a2471d4c8f80c24a64479818518ef23ac1448947a55e35122e5c0930b9616840c182f71093043c6c645cb861e002c03088f3030a4b4c2e5810f061e1d5c3aa8d0f0aee341c252929f079e33fa187c0931c02396c479806125324b7402b80fb02fe36346e48e3b0512027c3e288df10c616ec1878e2e8b7723cc030929925ba380402b80931cb638ec6e48289013e1d5c3aa84a5253e0f3c71341258126396c20e88f300c24a6496e80570eae1c543aa871f025204942dd818702e605d40bb87d319f6157c6e48e3b0a8e0a245d5868f10911b561448cf11bb2151c5d586d5176116ee2dd817f0016018496988598b96043c366c11b19f1172e6a6811319c916ee0a180931c02396c00588f300c24a6496e80571b9238ec6a88289028a051c04f8cc319161f1497c92a111be35fc126879110121b32049ce011cb6002c479806125324b7402b92ad013e1f143e387c911be234c45e87dd1012216444a85cb109a024c0b981770b76251c647812b18ee005405c80bb046e329412681f7139233a41298c6c991f05dc0b98061253223cc02b87570eaa4e3c1a292b51bae33c46ec8dd30892151c25283c1084516ee96e87570eb216ec57181310176329a2ddd38f068a33c46ec87750a8e16ea4a3c14311e6018494c92dd1c02015c72d92ad013e2134049817702e6172c3e388d310b21f1446f88090fba002c0948c77128e323c0fb8ded1c86093411b8d83034633a2721c75d0eae1d6c3aa8087011a008402684a509a137b638f8715083a157c3ac8ded19421b1c6364c8f8e3e1c5420e855f0eb201cc0a48ded19ba1b1c652494780c223cc94c92dd0016380472d92ad00ae027c426809302e605dc63b8e450b961f1c46988590f8a237c404875d0eae1d6c3aa81f71c864a9497d92d51b0609349508c8f128e135a6c1c8f300c24a6496e82370476068c6cb8d8f0d1e360a721c0610016396c479929925ba380402b92ad013e213404981f70ebe1d6c03982791c8606641514e4380c2107472d88f325324b747008057255a027c426809302e600b40bb8e450e3e1c542af85cb1c9610fc2248e430a7e15a2725c8f300c24a6496e8e0100ae396c9568cc7813e1f0c46e87ab00c931de38f8715083a157c3ac8de119e21b1c6ec484d9cb623cc3ab875525e2129494f83cf1a51024e2e588f300c24a6496e8e0100ae396c956809f0f9222f444a80931bc2375c6a2884d256e37643ba85c90b6d024e04988f300c24a6496e8e0100ae396c956809f0f8a237c40487dd00160d140958015046e0934725484d8b9623cc030929925ba380402b8e5b255a027c3e188dd10d61d5c3aa8dd71a8a112495b8dd90aee17246e984f5094e1282049c8f300c24a6496e8e0100ae396c956809f0f8a237c40487dd028631dc04992c5109a0d147228131002a02e411b8cc7049a33460268086909b35140a28cb6812731dc0a185cb11e6018494c92dd1c02015c72d92ad013e1f1446f88090fba002c97a8345109a04c46688015254a08dc12680870126112464c52f58286172c479806125324b7470080571cb64ab404f87c311ba21ac6eb8d450892051c63f80490112129c0c584f498ef172c3ae8c770bba060498185cb0eba31dc2ee81810b8e018494c88f325ba396c9568e0100ae027c3e288df101204a4005884d19a2050c3e188dd10d64a9497d810f1ac231cc2248089094e13d263bc061253223cc96e8e5b255a380402b809f0f8a237c404812900162134668814318ee060497a9303a6064ecc6725303828a043c65252f591e6018494c92dd25f6043c6398d4525ea34f297dccf118da33a497ad2a11497068c5254cd1828e351469e81a304a608da63bc00b1cb623cc2e58129109a050c1bb818518ee05140a392f50eb2334466e8cd50b921dd457352f5801601843af870d0e4202fc95280ef03fe0b7296ac7570eaa12840448c950aee) (q (ReplayFast.packedGroup 6 0xf1c0c5428980ae062e2248424824f21ac27b4093a59e1b22030c39d0539002e3aa88f300160284056806118de34c464386e325e1018600580ad01421d5c3aa8759024e05d40bb80931ca6062c72d8061051238d47338e7f068a1b42144c0610316002c05080ad0126394c09381750eae1d543ac828915ba2b8c17b87750da90bde144818b001602b40498e5b1cf2397c3ab875908ba018c5604289824e05d400580ad012601841a28e33153238aa030c061001602b40498e5b2532378409381751b9205dc6ec87751bae37440c5875708ba018c5a4418b8126049c00580a1015a394c0c58e631532393a0c5c093024e05dc2bb8e57001602b40bb8a991ce102562ed85068127049c0bb817502e6002c05680a100c24a643ab87150eaa1d6438f841d0abe396c049818b05120d1456e8ad315c60bc43478775012a0bdc68742f19cfe151c68b42898e3e1c5420e855f0eae1d5471a8cfb1c7638cc6458547190e1b545d5418b8e3e1c5420e855f0eae37246788dd91bc2151c3ba8bb08127396c38f812702ee1c540b9841d0abe05d400580ad014202ac030929903160a24178834505ee02542bb80931bf90bde17b83c91936321c73843c98eb21b1a17bcca1190e39e204ace6f1cce1dd456b409380c24a6400580a1015a049c0bb818b02ea0bc41a28173051202ec72d809511e64b741e385771cfe1a3c04981f71b1d0bc671a8e33191615dc4e942898b9631b46438d0a8317376463f8dd70aee321c6e94127801602b405080ab0152018494c870d0eae1c743ad87551a9235146398d61190e357472d8d6b0d1e062c6ac812706ee1f4c2bb845d168607dc1018d690c462f8c33b8bd4824f002c05480a118e602b46b08c871aba018494c8d451cb635ac34787570eaa1d646a88127068a0f1456e8d5509061324565418b801602a40508c73015a35846438d5d00c24a646a28e5b1ad61a3c3ab87150eaa1c7c20e83c7024e0ddc0bf81830fa633942af857725c9049e00580a9014231cc0568d61190e357403092991a8a396c6b5868f0156352404a88f325ba354417883451aca060467280bb012607dc69e409380ae00c40d192590479002e03088f30eae1d54049800b1a562dec48392f08017024c00588f300c24a6496e8057024e062c0b9817502ee0a24366809f0f8a1f2446f88bd0fba20244318843112a1f3448387550eae1f345bd884905ee241405d8131068a38d41e48e2e85ef345c17b8e3a90931d5c6e48cf11bb237843ba85b70f160e1c58b83b527911f366818dd11c560bde05d83450261062e093809311e6018494c92dd00ae1d5c3aa87590316060c0c082891cb61f3417b8b7b109a21643ee88df0f8a212404f4859825a04bc05d834519f51f3672d818b0302060c09380930eae1d543ac88590f9a23bc5bd884990924d441a28ae315ba1b4c9dc48ef9cbe35646d484e3028e394a3e6c8591cb60184049818b03060a240c08127001623cc94c92dd00ae1d5c3aa809f0f8a237c3ee880910c61f344778b7b120a02ec098834526b5241667d8d07120a4b82477ce2b068a292a42cc84d0317024c03092991cb6062c144817f18ed062e72d80610016024c366812711e64a6496e8057013e062c969817f10b1062e3e488bd112a1f1446f886310121f7496e87570eaa062c097812d002e23bc1a28e2b1c762dec9708e2e91df1f2445e88950f8a237c4318dc91ba22de46a28dd91bc212343ba84a70b6e171c2e48dd709231174280418b8eae1d540a1818b0f9a23bc7158d5116f605140a38e2f1986322c34780490922129c04448ef8eae1d543ac834514962b8c56e8b7b0eea4f523e6cd6b1c764a8c1a2824d0262005411b418b9b9235146ec8de10eea062c2db423b8f9a027a093c093001623cc030929925ba015c3ab8755024e05cc0ba8177061e0a2409286cd013e1f2445e88431cb608ec5bd85bb0b960d144628e670eea0e240ff93c2918b0d143aa875914c9172e68785771a0d16ee73f85770b7508ee94c8125068a397c72b8d030eea0e2417481ff1c1d049e04980610eae1d542e5818303020a2409382f716f6241c424810f0475212668b84e91a0d0bde0c088c485130bdc14382891c56241c71d42f7a53237246e889072559049e09385cb0302060c04988f300c24a6496e80570eae1d5404f87c511be1f7440482f716f6241c42688490256005405d823d25be345a424c5cb109a060c2d0834510923542426c06125324adc6a242f79a06374471580bb26f1049e2e5818105ee396c093823b91de35aa093c0612532024c426800b11e64b7402b8147024e138c2748e5315bd049e0a3809d024e04a43aa87590b764a8c65084dd0912120412682671cf22b2c11d8d9725b2202c4a3c8d30f2921365bc84e91bc10bde2e581810306018494c884d05ee4ab465342f78b96060442681290286024c00588f300c24a6496e80570eae1d5404f87c511be1f744048863128e292c5bd8b2d1ad60bdc6ae89050d1e123c11d84a700f209340468c72965b04a40a18181001623cc030929925ba05140a3810f194a31b497c92fa9497050c6ac8145028e332c64992f92542292c6c3494780c24a644a3484d81260184483884c8b97172c59693b71a1d2cb62e587570eaa15dc4628b7b1aba2b7e0878d06918b024c426cc0b1ab1172e03080930d9a) (ReplayFast.packedGroup 6 0x9c36887d3123b086c32d92348fa7002c3ab8c391852319497b8c5d05e63742368c41d00da1c7438a8a7f0436196c52545bb8b760d1472289328b7737846cc8cf105e6394a092ce5b05e210743aa875902e6060409287d308c24c64034801f0082092c3ab8759123a0d142dd86d115c6250457b8d6a8b771d543ac85770b76359464d868f028e250a499c7570eaa1d645298a4d0d1e16ea48ecde118fe35145968dd88fa7002c3af875d18ca4bdc62e8c3115c630f49c5816b0f2f2cb46104125830205cc72d82f1083a1d7c3ae875b0fa6202c092938b09ae05ac10b83b91b0e1e5a092c1251c8615dc5718ada90171c8438a8e0e8fa71d742ee800b0eae319497b8c5d18b230c43ba85c917a51e5e1bc83c9025224c23c7c17700da375c6a28d9919e2137405886d580b60bcc5bc46cda48a1342092c75d0bba1d5c3ac8dd71a8a04946ec85c9150e2f4c1bf8ad887931d5c3aa875914a629342428a4885e301b49838e5b1b520a4c1788e2f1b4a120c7158a95078e18e41e48cfb01761b343478dc915da4dfc6bf803700361e4446f87c510ae027c97580a30fa51b361e48cfb0e421c541908da51cb6120c71586390016312438e86630eaa392a1e4cda51cb6120c71586390e2a1c74331875f0eba1d5c07d81731b1a35442bb8ca50d1e3724576938b028e05ac4b542f18e2a396c38e86630e421d541788daf1cde4ce43c78e5b1cde4ce438a871d0cc61d7c3ae875702e60604733877507922f7c1a281291ba625ec9c5816a85e3396c14987150e3a198c6d4930700da1d7c3ae87210eaa1d64499832105e205dc36a86cd04564dfc9c58247049605ac126819f0f2e202c6d68ced1a822bbc6b783c70176051c01b80a30036251c03d480b85e6340c6728c6d0c72028c3644797801624743cb8dad187218b410d8dba8f2f2474405821b0f2d24763ab875914a22a2c09489369017002c6288c21186218e40a389368d9b1c5438e86630eaa1d645398acb04361b346d68d991b760d14347880a8dab1c5438e866300161d7c3ae87570eb231946df8d171cbe086c1798e830c622944545938f02524e2c0b5893685e31c8438a89330642396c3aa87590daa2f5448e821b05e2091a499c7151cb61c74331875f0e4205cc0c08bd50436085c18c83b906f215dc6db8e1b05ce24ca3c7c3211a0e0bcc3c78aa48d9b0bcc366834519e12b2e3aa875919fe29961a28a6494e7002c61e83451595247648e8dd894971d6c3ae84d71a16292c539925905e62ec46d986eb1b7529ce539933d0d9e1b0c5594a4b9b7e0bcc3ab8e79149616ec2558a7094ff002c63284e91872016c9514a738eae1d545458aa5090a29ca178c2f124b24a9249ec78117d10bc638a871d0cc61d5c1788dbf1b5a36dc6dd85770c5a2a2a178c71f0e2a157c3ab8933151629fc3cb82f11cbd24ce2bb8e7f0f2e393a498c759127a24c41bd893297ab1c5438e866300161d5c61c8c6518a24bdc5ea8c5ca54b0a841bc4947928e1eea685c75b0eba135c3ab87590b96342c63684ab158e2dc41bf8a70a547002c61c8c59186a308414580370956029c94fd32100fd391692c86d106f22b8c1da8e44a4b315dc2e582f31b6d392e7258aa48d9b1d543ac82f31a06345c68786cc9597002c3aa8759187230a45658c648dab1b546054e538eae37640928dd18eea2a4a67fcde10e3a1c546e8866319fe393e3b88aa89c970bac10b8e089c7733b41738cf89c03135c70084d098171c8438a832100161d5c3ac8c391852312497b8c0a95ef051c6504adb9cfe1d7471d46d5868a1d543ac8adb0d1e2bdc3ba86d495b71c5438e86631cbe39fc2bb821b15b538ee2ee8e3b1cf11f3634787cc9c8b36fc1738e229c87231473f4e3b8eae1d641a28ae315b217246b54adb8eae1d641a28ae315b636fc3188e829c4f4db44204e0f842e0c62700c041248937b63758aa6923b378438e87151ba2198c67f891c9997332c14382851b49332e6658dc89b0f0b94005837925ee085c6c185771b6e0b9c70d4d839b5e0b9c7094d59a6661b7a6aac4e5120e38aa695c6f109ed343e6878d169a4337d46e1868f1c091fce9f187f31b85343e3478cf099ff378431c8d9899970a2c6cc4ca7a57a1eaa652cda509061d5c38e87150eaa198c715863917b5324e22f8094991f09444d1437986f24f9a645c39b27cd245e48b8e0498f71bb45f44c778cb62f7a605c34505e629325eec7570de21dd45f448a79196229a5eac7750c722f7a5d8c7570eaa2fa45f086cf17b92b8e3ab8759068a1dd45714bab813e218c3e246d18eae1d543ac8e571bb239fc5bd83450da2399a5bcd2e7013d2d0e14292aa965b051c95d4af390ae218e46f886295e3015c04f87c311ba1eac03280070d912bbe6cc938b18f52bb6645938b1b912b7e3ab875509492b763aa875915ee1b2c56b47cd95ae1f3457b4ad78eb24c6c5774acb85e629963478a52949737849c58ca093a7113c27a490587362ae2426c06d109923ce0cf86c891df150c04d485985020a2c6ce484d81760bcc04d48498d9e2bca405c62d15d91f363658af28dab36dc73f871d0e2a1d543ac8e570cc61b3631c8aec8d8f08f400a812a80c30a3c04f87c311ba0182241c8eb1c750f26737871d0e2a1d64331933915e10e763d7880a85ef1d540494061903601820c5c4dd00ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5e12a80a525511bbe3ab87550aee1dd45d88be50b771b0c5ef446780161c343ab871d0e2a1d6c6328dbf1cfe08442bb821d067a196c3118e8308ce0bcc0b98d1688cf2a2c54786671511118600587550eb231047028dfd042215dc3ba8461003e01049b5824888c3002c6208e051b3a1d5c38e871500d208742338c76861f04943af83b700c2396c39087150eb605cc0ca8321061e1f4c1088273263908de0058c411b3a370c230823680c3396c092885900da1d7c39087150eaa1d641dd80611b5e37d47378d5d00b60e6c057891d1cce06041908d0713be0bcc5228a6b068a1b4c3628dd311c24b8a030c75f024a0eec72d87210e2a1d543ac806103020c841bc8797048e24143778d411ad633941798793146612143e485bb14b11bbe12687210e2a0c841bc885900da210c1cd80af13be1224498891719da016437792e2926336fc48bc05b2551210e390871506423674702939b073e1e4a3e4c37902520dec498808514f11e5e390871506421d7c1dd88590eaa1d640c887971a8235146b58ce505e629923cbc37900da0e6c05789df0912343c02c809f0f9222f442189170d1e1e5c6cc49179b7e378417993dc83231d543ac8d2127024e62030c75f024a0eec72d80611b3a352448b8e051bfa016c0c849338d1e39fa48ec00b18aa3574737806d0eae1d649d88775013e2c5c55e87c3025223744a587e9262e064c2e492471cc5240e3628aba91f718245fc479785e61e4e3b88a6a80c31d7c09283bb1cb61d5c3cb8903123a0e6c0308dbf0f2636dc2bb88fb032124763ab8d6b1aca15dc3ba846d043a31ec6b4406180821d7c1dd891d015e016c274875f077606441cd8933265213a402d806d1ce21bc403049338e3a1c543318e570c721dc4593491d815e016c42c806d1cfe4ec42bb809f08da322c3e382e511a61ffc10881e50342365a481c00b0eae319461892f718ba0e6c3ba8b168f2f1d7c1dd875d02d61e5c1cd8933123a016c48187751b6d1e5e3af875d02d61e5c1dd87210e2a35ac6b28577257611b41bc92c50642010c05f833b01dd24ce1cd891d09d2064464d81470ee2252a48ec7571cfe32842bb814712911e5e0058c6518621e5c62e41e780b6079a482c75f0eb61d543ac92c1048d064642c806d0eae15dc3ba8b170322063c2db809f16562252473c6f71d051f3600587550eb2319461e8c310d1e0d14482430f824a239c3e68c0b08c20c3a473c75f0eb609dc39087150642002c3ab8c3d1b8636646ec8cf10aee0bcc23689950422242222dc45b00d1202e05984e1013d116e38e87150eaa116a3e6c345024a2164036875f0eae1d6c3aa875904ee202c3e68251014a268c47389a50aee12246db809f034a4e5a405c00b0eae1d6497b8c8f184111861a2875702ee002c3af875b0eb231046fe857708da08441398d771346094c4e38c8288b7118423c845a8f8b1f2404f445b8cbe1b7211bc05b10b20c3c22d8345034a1f1473884dd046d1f1618780410ebe1d743ad857708da084413986cd8d9a022a11bc06d1bfa02cc04f87c511be1f744048237049a4c744e4814319aa02e4095445b80822164036875f0eb6370c6ec8dd70166139c2bb809f08da1f0c10888dd00d209cc435821d087e022c6ee84a70dee13da187c75f0eba1d5c3ad875904ee135c18783450f9a116c6fc8e7104a215dc4d147cd8ebe1d6c13b87570eb2320c64d857713462424108846d8ebe1c8438a8319076e0de222dc7570eb212ac4d08ac704a215dc6fe430f8ebe1d6c13b87570e421c543ac8dc318fe37646eb8577095626e45638b7112120dfc108831914e10bc62b28068824b002c3aa8759024a349c6968c2d1a3e01c402d828b1cb64bb469c937f2716091c12584e91a3a31bc126801f006e0bc494f80a7248e34c2178c00b185a129c25684ab1a5234c42368502824b002c38e87150eaa1d6403682f1024a31246d2805b152a396c149848326a20c3c6e48aed0496009c10d865b1c7248d4317845b1c650c3e0928e5b09063694717800b18920bc4390871d0e2a1d54347830f064233ec10d865b1c72085c31793531c110c3e2418da50016312420e87570e3a1c543aa8181061e086c32d8e390c5e2f6a22dc0a70d910496178800b0e421c7438a87550eb2396c0928c551b5e39bc22d83211a0e0bcc3e68dd30496009c10d865b1cd648d43178ded1cc51f3673787550eb20d1452c8a530b771b1452a445b9cb60494737800b18aa1d7c3ae81730302202c6ae8e670eea116c1a28dd3271632540b58217028e360c1dc893088b7002c62a875914b2085c6c141259cb60a4c178875f0eba1c8438e87150eaa1d6409283210b7605dc22d937f2716092c0b580270f9a2474036800b0eae1d5461c8c2918ca30c461a8c2100b60bcc2748037028e028c49c9323090a24d23e6c7590eaa116c1258027048e09349c5937f0e2a396c178806d0e3a29fc10d865b08ca10da3c7ce7919423a0c2558acc88b716ec3908715024a0c8472d829305e21c74539845b08c2086c32d855308751b46347939888b729cc38e87150eaa1d6410d865b0da20d143e6871d0e2a196c3ad875d0eb236fc68b8e8305e629441e48a5509a219bc22d8a468da337846cc878f0c5e37722ddc7210e2a04941908e5b05e2107438e87550eb206142dd822b26fe4e2c123824b049a) (q (ReplayFast.packedGroup 6 0x1bbc655803b1a791bbe9aa81111c2d1b36659810d1b4116963ac8ced19ca33e41cc82e708cf2914118899288c31d546ac43c98e3a1c343ad8623046e36646a28cf11bae371c6b98ddd05e602c41cc81a10d9229a43348a62858b121416282f7074b0ba41798da085ef0f2452d42c599da339467c839905ce296a11bc05900b633b20c8c12311fe05e40058757187231546188c2900b60a2c03882f31cb63194274868f187a4acc9bf938b049a30d461080a3006e4a7c242817d15261dd462e406180c24a640c88e5b25d906460309299032238bc6e4846700160bda0c8c19100c24a643af875b046e0b141a28461040a07ec1db82730b4a05dc1d245a58eb237d470986cd1b110e96390875f0e1a0b741a287570eb21694377857713460e943c7c24f1af51bbe3ac8e1b1b1e1b361cb824f133d16966fe8de50aee0e92230c19100c24a6472d800b18ca05dc23042c580c24a6411b87f303224b74005875f0e1a1c8438e875b187a370c6e98209040a07ec6ee8623076e371c1398d7305ba0e5c2d28041139232dc1628a010c1249146e645a58eae31fc48480a5135a26ac4748489255111b60138418874b1d5c3ac8ab715c20ccc4f9419180c24a641d281911c5e3724233ce5b09061a3c24192991b9237a40058c490ebe1d6c3aa820903f638e46bf82730dda093c4ed41918ebe0e941dd806125321d543ac81911bea35746e9839b068a2af455c8e5b120639ba22dc1fb04e5064603083a50ebe0eec22d819108ee1d7c03083a50776116c72d8467068a11b403444678ebe0eec94c87f325ba370c6f08d4509d202bc1cd820903f6377437689010b49064672d8061074a1d7c1dd845b25321fcc3ad87c7068a11b4104820503f609cc36686d108ce0642368c4dd09d239e2233c75d0eb6022c96884d08323018494c83a50ebe0eec72d87c7068a1d743ab875b0eaa1d6426b819111ee23e424288f483231d7c3ad806125320e941dd845b03f609cc10282091cb61f1c1a287f325ba1e3c37781f303221b4447384668d9b1d7c3ad82730e2a11b496e871d1b5219643c9878f0eba1d6c366478f8e3a1c343ad86230eba135c3c786ef0d1e2b723e3cdc31bc235146eb839b0de21dc459846ef8dde1f0c6a480a518e51f0e05780a319051e4e3ac805d11e24bbc6f846ef813e1f0c46e87b70dde35246bb8c83028e00dc129807a8ddf2424953446d8eba1d5c3ad87550eb2010c0209317008e4b1426c89411286121449f445ba532002c6208e5b0f990e96030800b05ee08de030800b046e396c03082012532002c63288c518790cae1958d61014e31ca195c0b10146326217bc201189108de1008c54824b364c11e4061865605dc03040938c5e1b22030c32b00c2347c6968071024a349c69187210e2a34cc0498d390eea0bdc11b83a5063234941cb86ee874b34e4691800b185a1c3438e875b04221e4c3e48d1d1a6e188c69486ed0c12301a17bcd390eea34b4691800b185a23fc3ae875b1a622f7437884851c022e02049cd331a46347c69387210e2a024c11b82f706323494236839705ce29ac2d385db14c10bde68f8d231a660e940058c2d10b2084468e82f7014a31bc020845a85ef068417b42379a3e348c69983a51a4e002c616805b10b21d7c1ca83b7042234743cb89c718dd024e69983a51a4e347c02d88591a46002c61687551a6202cc40587c711a61ffc11b82111a3a068404942379a3e08dc693479380160874616432b80c2347c02d8d2d00e2049469388591a4623fc3aa87591a360e6c0578e5b25da34e4274809f0f86237440d92a9278e093436188f3049108de69282e71455018609280611c5e08dc0bb8e5b001631246f48da50ebe1c343ab87210e2a38d42bb879310860c641db8e090fa611e410a93411afe0b7466182c513d20cac4ff42f780b60bda3e9ce3504fe016c0368e3310161f1c46987ff02e633ec1758a9503c91f260239232846f01846d281251bd209fc02d800b189201b43af83bb1aa202bc72d848326a2027c3e188dd10361f243e988431c120e8414e86f11c6611e411b48438016087462447d3890637a438e87150cb638e437683a316491f266a8806d1bd202bc6d2805b04fe4d4404f87c311ba206c241875f077638bc0058c490eae1d5471a85770f26085410e8d7f1c1206841d086c9053a1b0c5894793890637a438e87150cb638e43768bb0846f4efc283406180c205dc11b46ef85ce29aa1e4c3c906f629e2368c7550eb20d1436844678eb2375c64c8e17068a09441cb899e861f1d543ac830f06fe212456b430f954e1b3c99e42379cb6049400587210e2a0c3c11b8c551bea39bc733877508ce087418c8e131b060e5c53544679cde37d46d7871d0e2a119a11bc30f00c2396c092800b0e421c543e482370dde31746db87d3043a0c6470d839705ce1e4a3e9cdb70e3a1c5432d8e7d0dda18bc5928ad706f6304a377c7210e2a1bba230c00b187a4bdc5718c5c846f37f411b857708c211b23e4c7210e2a39fc377c57706f205cc190430f9cb60494005875f0e3a1c541db830f18aa36bc6fa8e6f1cce1dd410e84678cb639ac376862f18250c3e092875f076e018472d800b0e3a1c5418784670f9230e46db821d0cb61bba3e4c46708c21c7438a87c9043a0cf432d86ef1cfa1bb4317937b15ad1f2619e81730fa5) (ReplayFast.packedGroup 6 0xb7639782dc86bf1d641af435b8eb20d6a1abc75906ad018623f80608fe71cbc92647dd87aa10d23edc04724891f4e0058c648f9b002c62e47cb801631623e3c00b18a91f0e0058c508f27002c626478f801631123b9c00b18811bbe0058c3c8da7002c61846d1801630a2366c00b18491b1e0058c208b97002c61645bb801631822d2c26d0ed9122e4038238891301b405c81450255119e2fe802888c31ad43b6445b905a0f26463881482cf1ae43b6416582ce1dac0b243a586de1af4139437d850202bc1cd829686f301bc3f787eb117a237c40687dd0d8d0cae97e8808861f1af426842c58b5e16b458f838883230a2c02d8e2727b9027e3b583b681270a2c1a292ab07121ffc469884080c300ec0bd803b0eb201841c9809f007601840bf8b230eae1c7438a8755012606445468be505ee086c3718be10cb60b1447542f7801630a462282eb1871064604988ff007601840bf818316460ddc2e585772712044470d40938076060c3aa809305ee1b8c97640938076024c3ab871d0e2a1d540c842f78aee396c17b419184361b8c0c8406180761c8438a806125b50b163658bda8323196c4758bb10d8a16ea04fc2a12565018610b806100760eac0c1800b0eae1d5497b809e80c3018401d818302ea01c40c8937f27164acc1268217001630b461892f7186a308405d8037028e028c03d812d0f6e08de46e87da8323085c049c00b061d018601d83ab03064e443ab875519c2172c0498061013f2a74589409380764e441d5818319c2172c0ba8ce50ebe1d743ab938b02d631b40a389490efe25ba030ce5b1a1d00ee005875f0e421c543ad875900c2048c0bc8093013e0edc18d88ff007631547178df51c26341c9e18397148a08dc94c8dd30462116c0c8423780c200ec11b81711ab908de01d80931bea027c6d7875f076e1c8438a806102f20c6c68393c31c5e384c1cb8a6b0eb2291447680590502048c47f80af046e374c959824d25e61b4c72d8e6e846f4aac118925a807701840b8803a83231d644c9899106f6267201dc07100c2048c390871502f2027c18d88ff01261d7c1db832b0076280c6a88e091bd201640c88da5253207ec3f98dc91afe1a3c12784831aaa4bca0c8c3a10246280c02c807111fe1d5c3ac82eb04fe297c522848925e6093411892b31b9100ee0308093013e0cac03881230e421c540bc831b11fe1d7c1db875b06f21224242803b253207ec3f9827303220b1411b8d4d1a7a35141cb82e9049e264a11bc0590fe6048c390871502f20c6c47f875f076e1b349a28236858b1d646a48de51b860ba4233423780b202bc1cd85a525520ba43c793c8832301c40bc8ce519ea0f241cd83a48077018409187210e2a05e404f831b11fe024c3af83b706f2122419580710eaa1d6411b819110b20b1401d817d06fa118424586d1257e1692368cd4d021a32aa2d2c759015e0e6c9548a450462042465b448b80c21d743ad934509ae1f2426c44619a9237946fe83990ee629aa1bec17919ca33d4057923e813f01840b8809e831b01ac0528255006e01ea04fc0610126027c0058c55040a36bc1088d89034238bc42c81791a0e016417981e50ff6237440d87210e2a0c846fa812311fe1d7c3ac83bb1aba02bc1cd8a45052e08c41268854813f0cac102821d042205c40bc823700e21d5401d8da51aa237a471c8d7f04fe02bc0d0817d1c6a0634364862b0c5e1b9c241403b8ebe0eec0bc82370e421c541908071024623fc42c83790912122c24283c908c235246a08d3d05e60df49da8803112e1f2c3cd809f014a4f8405b803a88c321640bc82370d9a4d1423080af07364aa412692b30b491b363e189050d9a0e6c48492a88d9b320c6bb8dc304a600dc94f45a5821232bc1278cb688c3042465d43c982f2339467a8ce9015e0e6c954824d049e4acc678432b80e2048c47f817900161d7c3908715189231046148171050201641dd897718620cac1cd92b32532093419092a90912322a1d2d2990eaa017447e8d03120e343a195c179001631046148c3107360cac0848c248657002c61e8c410ebe1d6c9a28c2104ee09440be89af0ee63172049c0610246024c4cb820101264a640058c55061f30f472d868f18c90bde4998dd88527009420c403b8076006a049c06102e2024a0c8c3a51c75024e0308179046e048c47f800b032231247178da51aa201c4106821b1afe38e40d082f704562bb405184610526120c9a8809285ef37243478e5b09050646030812302f21c8438a832111fe1d7c38e87550eb206442d282930d9a085c10d83b90cb60bdc9c5824b033e05f492382370eba1d6c26b832b058a36bc6ae8e6f1c26360c64a8e67061e0e640358845070d0b16162837885ef01840bc87210e2a0c840c882170436169410682f703221b3492342f78ebe0ee41498061024605e43908715064223fc3ad82f704f24d141e48e131a0e043466643c980e2343c36883c90d1e4b346b546cd80861d7c3ae87570eb2303a187c6c5061d169603081790e421c5419081910436118217bc75f0772018409181790e421c5419088ff0eb2332c17b8d5d1ba6384c6c184678732119a17bc71d0e4206ec1bc8179046e048c47f875d0eb601c4244848b090a0f242d283a505ee135c268934500821b340d292ab1006225c3e5879b00d20fdc01480b50036))) (q (ReplayFast.packedGroup 6 0x326e24f84a51933164407c4c9580e2139c4394c8f85164c42645c0a5015e3a1a641c1a1038531fe0248c7698f705d40b9909498ef097c045453ba462161c29d85d50ae131ce12e8c6f8356090a636c04500d131863bc8c6098cb19dc3398b5698c31e046094c5d8cda19c43348b4e98b31e0462ac77916c931466268c510ef61dfc5974c51983a1e245994c4d8f021de43c28b30959714845654c498bc6183a622cffd20021a3c7fc4c418d621ad424e4c3d89be11245318428987315dc2464c3184a230c261ac04f01e930c603d936126dd30b632a81f498531f7c3de807c984b02ec0954c21a6ea01ea607cb7b24ba302e35a86aa816f02dc05d8f3c97cb3b343478ec497c3014c0144bdf8bf21d24394432b84fa0a5c195936e847309f40d1824f04712f76276862d08492f6e378829c97ab15842b2841284d709ac0454bd387160adc1ab4bb18b3e02140b74b798bc218325b8c50b0a6103e6290858681e703e400e80f296870f5421b441b8c16221c45a44118822008420d4b2d809a12fc1e78412965720c41634b2789322932592c877113a182c381852e9647146c2a04b1f88121502589c74b0abd2bde1b481d905c52bbe1b4876c95db0da416f4ae38812189a570d28913d92b763ec883a95b717c43544ad983360ee256bc593159704f42c34ac78bea00a255dc88d0fb214c255cc0e90a812ade2fa85f300512a9628d8584953b0d943b64a9581d60b8241ec3c910792a4e2f88622951f0aa41a64a8d85420eda545c5e30d2d2a1e286857e94ff016c42e930d13864c4400881e694f31da43b584d094e716442c548a7879a4f4231dc8a70c7529c6026808887130d141c44a6b894212941e7924094d30f1c2258a65884a298e653806494c300cc0558a5f88a2019252dc5f70d5129662cc816e94a701040444a518d7a136236bc6eb0c5a1b5a526c5210b1a16f42c249398d6624e2525c7ab00c909a650189c902b60124135826904ce06744a3872d0bb129262ad845d020e27cc21a4a4780620192522c02d028e01f22ffc6e50dc611d449a44678bfe119a519ca3309c213ac8fd4a33a41e137c8fe4a2b8c9619443944a0387660ed44e4815b009209ac1338089128e166c39689da93ff16743b649f385fe0c1c4f4c3d907ae1ca2092c06f050e049411d801910be108a432c06f050e21923fcc37105b904960378287068a04923cdc7f90f35277e48d81e693b70ecc3b649d388ee141a4dcc879111a15e24d7c55b020d24de49b81e8935b0abc16e49ab88ca01a24d1c459086d26862708872933f0f344cbc55b086926561d582a293270ec43b649918d6a1aba4bdc5f10c4125de150931c92d70b9c0c8494b8bc2183a098c573026125261a2812a928f03c407c80c305b9250e37286e30bee1aba4a0c3c3084524fe0f3801908490c4e189830b0e5124e62f886ae926f4c2c21449358bee197a469c25311a524ce1548346926312bc03e44cb82c6132c044491d8aa610d248bc3cd082524262a38100824f21cc093490780460782482c5cf0a0d240e35785f10bfe078247ec3cd087923e61a1812a91ef166c3b648f5a4960782479c06511e3246c3ff48ed8f5e0192475c72f068123a63cf882691cf18c413ac3c3084909c613a876904e123961e68459082d23860ae808691bf100435c92270c41216642c87f091bb0f3420b48d98d6e09da469c037034601ec9b0823891a3050c98e45a585321e2414b439d873a01921e9c3d307a21ca2137c26f0b49233e41988269173029401b8255117123262ad88c788c610ea462c0bf249123062ad843a863f4cac41f4317862e1c6c18f48bf83d622f69858424891709f424548b980d64c023cbc06b0f2d22de035929e8d93016c36448b180b62de23cec05d0f39024e02d8092915f01bc9b948ad815a274a455c4e12745228614093c6909b0a2c426489f8b3e499244cc59d24c50a2626f8288912f0a14996489580164bda448c00b2475019602b8064825701b409541e580b6079203fc06b00fd08e60378238825b01b4096413180da04c2213c05d084d109602e842480f701ac03d448f80e2123a211c05d084510ae02e842a88530174214412f80da04ba0f4c05b03d107b602d81ec83d7016c0f5410180b20402246c071091901f6035807c847b01bc11e449380e2124a43cc8d910f1221e46c889e8f2b234c3ca487d91a622aa3fbc8d30fed1f3e46987ce90e72374689478d91ba1e32430c8dd1171212e46e8860834f212c0d34831909620c240cc84b10311f9e42587e690d3226444848599132221a42ac89910f91f9644c87e490a7231c45b484f918e21a2424c8c711411e7e472879e908f23944584845908e2302421c847115d20564238872901b211c429480b912e22fa404c89711591fe644b87f8900f22f444a47ef917a1fba3c8c8df0f21200e46f884e8feb237c3fa470991a21c223f8c8cf0e111e7e4648708834f1fc40d3401b8f3e006a3cdc79b00351e563ca801a8f231e4400d478d8f1a006a3ffc05b16851fee027925e8c471cac31142e18e5e0b82355c7550d550d663ac83588b0f1d5c2c346af8eaa1aba2c4c7570b11162e3ab858a8b0b1d5c2c246218e561882314c72b0c51189639586248c4f1cac31345418e5a1502356c7550d591ac63aa86b08d531d5435442df8e5e0b7a171c72f05c5) (q (ReplayFast.packedGroup 6 0x4b7258ccb310efa1dec58c4b3196621e1c58d526d87ce49b25aacb5516b94b9e1948d1ca017400c807877520154b969b1877b0ef2305a971ccd319821dd466d52e18ef21e0452052dfa5aa1dec3c08a4297db2fc43bd8beca5bb2fd43bf8b189d1f3a3c29a52d988ea117432e52d594821de451f4dd19ace39ec2e48e729a1f061c6874dc9815a3742002c2810009122e037848a9a270a046e44d0b9a26342a5edc0b317b5323e02d8c8e987b02b461e4389850e0e2236bc4ed0dad496e278925a9e5f00dc79749c1822a2702733c44b1ccd31963348c649263029c4984cf58a1633d2457c287115d22ae05888aa914302bc450448d89ba1232725c59f1c95322e0558c8aa5a7199c5bc4acb8b262b2a57bc33f15ed4b463ab8759028200943aa84a5255705ec01d527585624aaa56dc6b315b5132e02484ca8d471a8c93a52cf80960782966c4a1093e146c1e78540a58b18e43ce52c18116008424f52bf8b0e1c9c1ae52bb8aa6229a95bc77912214ad60e08258a55f066c6c352ad856e0c62955c36306ad4a96392865ea54717c4359862298833104355529f81561e72942c2b106c60d62213c3c3084d4996127837ca4c71a94370479d94ca1e726d7c1a51b5d473e8e791db0d1e45e292fc3e918911d063a087370e7a30525fdc6750cde19e45fd525b88923ff262ecb5516b61b0c5b04b558d961b145aa4b598cce19d43398b5896972d4462e8b4aa4b3068414581e4a49b1634922c51b0b0d48fe2fd8028891b0f14254848ca477190c21b52338d4a326a912c1b10489483e01f844d0c120fba8fdc6b50bfa125c35451ed850202cc37b9384a39b01b405d879888e7011c2398068a36f008421a4dd38c72374a8cdc59f02dd44ae2bb8ec4a1ff1eec3fb81c4a1ef1cb42b850d18b361502861c7110e16157a85fc50d0a5d3f8610c8fe0a12b17543b65087869e098281fc5d50a0d40068ec91cd0d1e45da641c255034209fc45c9001072a1eec3fb89d51906079416182e50681400612a807a9ffb3ff4227845124093ff68f5845323d93f8610586229fbf114471e4faf8c423e3639185409f0715c42b78f7b8b3614642a04f77899a140a733c4471ccd3cbe12a807e9d7b084c7d84e9b83420792747c87f10620b3a743c213006e3a6a741ce51089e38f273fc1a50d9139f60e082cf1a42184273cc285264939c63fa881c9cdf01843e34e6b9e5e12b47474e6788863c7a731c5ef0c45198641482ce8cbb198438b865c9cbf1af492b4e57a10e043c87c4e53888a46ea727d17304a2465a58fc59b163d392e35e808509b539160d08ddc9c870f1c24642d985b20db41a04e3b8382184271cce331e1d299600c800714c938d61f788030f5938ce224844f236d38be3d592bd084538ae3c384f69c4f1aec3b648e991d20b1a70dd3d30531385e0888e949c27042475e4e0f9c1e046c08781151f6d383e4e08fdf02263eba4e0c10b023240fa080c1ed13820402704cec702123ab2702c10f21fd2ec61b98bb09c03043c08a8fc09bfb0d841dd4df98b261db26fac0db1bd237c667489ec9bdb17bc32f4de981b62dc26f2c1a110ae21743fa89c31012071c0f483290cf9378635286a70cb1377613f86c88f3b1e740f341bb8e461c9c0dd4dd986ca0d626ebc1a11ba70a340f34dd189ea23b44374dcd808201a2618c4bf0fc30f3c24e47bd817205240964005868a09443de812b000a005461847bd8fc21f7c40787bd115e001c03d4dc9872e0a726e3c367244930c613e8c309b8702ec0804dbf80b22aba6ddc155010d36de1ee87289b67160c92e4daf850a07b26d6c0510a7e10626d4c40f009e189a6d2c6a11b3b0f7424f4d99832e361a5e9c8530d21284e423882692b70d845e94605904e20c43cf88db0c0a1d4a493c92701ae036c4ad4927924e03645094d6580f235926cbc75906c21db26c9c3e70a6a21ec43f88491062183c38282ca9b1f0f9c6c6c5e30c15362637f87012501361e2cc85dc9b0714842c28b430abd35fe1f286770c1535ee1f38b249aef1da43b3816b02d235ce024808a9adf098449c4d458bde351220dc5e308361a426b5c2b501ca0b826b4c3730d7a021413b440787f2101c0144d6582a21f8c2994293803a0a4a6b0c04d011d35768df8f19088a47226accef322a211148a94d558bc61834595cb2b114935460e9827093bf277c0324d4da2f23e74128919a9a9321d444085489a8b1a0c3104d4186d20b7269ec0d30a6134e669c8f6b09523d9269cc4ab095a426269bcf7504a6430a699c7f11a6321542974d2d90aa1fc2694c59f09ad349e0ec872516e534967ef8fd1028e3d22691c60d1a4321244164d1f854e035c1644d1d854e0b2268dc6d910162aba689c253049e3e32687c3770775342e7c182512255341e2f1860c9a0712143484cff8bc608c43494cfb890a15e2466c745119933d63a280ff01b21524942853099e3121434b4ced859233a6418887e99cb146c2c54ce18b4215ea31ec63d0e513356424860a999b00b4534c4e514d132be65790d0996f32dc659ccb31fc205247bd4cb7996e42fa577c72f15dd332e39c82ab06520b24661c8cf05f532ee3b583be996f3f4c0a58f76996705140a38f4a995f3e4c0a390f699571e842114ca5809a022a0dcc1b703721ca2650c72903720d723c6c05b03421e324d1c3cd1345) (ReplayFast.packedGroup 6 0x159465081230af622343ec90bf07ce497e5b3877b16c5228ea188bea911f4c1485f452f944e16641b3943318a2066c447942b11462f1c5be8c1b17c6142c1f485af0a5e21d4442857b02464cf43d18aac91470d9ca05925f27a2048ca0e888907d2272c5d788a3144150765b78b6d141e50942d7857b111a1f646f4525f944e066c2cc8367275e50d444483e9175e142c297887b1092507492f543596de2db453b85af0f45502ea058beaa7a3289c2cc836727a24e32a15ca27286631441b38599027a50d2447d43318a22e145d38b9f16d650e4091813d170e50942d78485243e223c4298a8b0456256ca155439944e16641b39435a4d24e345b993d09147142c0e088a2a8674b94628940d110650cca1a94378ef62f22a1ac5af262e1dec513819b0b320d9c9d787a3156150cea0694318ef62f9a69ec5a1255e13f42b64883944e066c2cc8367179a2e9c5f58c1d0a1634c45b384fd255e16843d193af15691e8e285874501fe1e8c2a48123110605a443b8d3c8e7b1cf439f8a82a85f218c436542d83822902a15c7a314f950a61f38b36a84f2c243c48ba2a84b14342878b84a813039ca045423a64a4f124f5c335065e27aa9f7d3ef0a814ce60e093391891508623782228e031c04306541f8e8e1ca491fc5f9247d181639c8604a83b06f45b9541ba43650661fd8540a82f0cc45995415845633c2a09d225064150460e581d70051503e3a481f30bf210bc32f4879854e1cfc43c540d86ce04f4a02540b91122e0a425d36509e91ede42587b6a813075c170540781661bc414192a68c0b0a9c194879f1a66181446a82c70c121d4a474c2a7065223a23d1c7450f452fb65f6877d0f0e301a9ead3d5104d50161c68358a8070fa41f38b34a8030a9c1938cec919f233c16453ff822a3b12982d3051891228e451925ea7fb1afc3b64d9381b6364a9fdc50d1a6319d469842bf86ce008c15f40838106466a9fcc2a7064e036c16453f7824605a29fac04f120d4fce2f1869299431d64650938ca7e3125415e44c3898605aa9f7cab907f60af29f6c675054e0c9c9f5c1c11aa94d7e41487d699cb167409e8ce49d1f0f9c06d83271d1d222624283e9217e222443d812310a64d7c1ae4e8f83823a3a9f4d3050c214f4600f802327a14a06153850d25014f9e0b493e382d64f8602480f4a7bb036c7474d498a1635229edc0cb020d10b6291842d07bd4f5e0ec8624a7ab22142bd53d181ea4ef29e7d3bd009a05b233ec8090cf94f360fc865e99db036c67653c98bde4f229e1c74727854f2e2f78624a79310c499453c78e924f0e218865ea783235c3a953bf909e21ea9dec08b02d94eee286921ea773007c0138412a76f076c3144a5d866629729dac5f5039a189a9d9c6890c4110362cf86b90042020c20693a693fb18e46ee49e7943227f419689e6a76310d432e4aa98e661ce439a8aa8a75f04d499e53ad862e1d329d5c3b904160eea9d4c2bd06b10afe09c938c857b0af415f8028a74f129426c53a583b618929d1c6a30e514e861e7849ea73f1cac3ac82bd0bea1ca29cdc74903e617bc342865aa733048c90f5397886a197a6a2c6b91a894e4e39586b91b8d4e4698e847c97ff0b1c5a6c82911052cae59586730cf22d32595cbff0cee2d72380c70116554b9e06b92e6975334845bc45a78b4e2ea29c7c7490bf61ca25dac5af0b4e2ed29c6c24506b92ece2d78bb2a4fb0a9c06b832724fa053a9c5c5f5039a188a9c4d35718914e160578e44a703163c28d805326ff013c2a0537b86c209141c68356a6f30adc1af537791463632698c3e71b1e228e69888a2a6eb07d410f53738a1a0f9c2974dc78eb2371a9b7c053082d2c961f48b24a55b07cc956536d80f205429b5c70b0e1e19629b1c5471ea94d7e1158a8aa6bb202442e5331a662228a9adc2a70e861e7a563c6290c4610345635359854e0b1a9abcd21059d4d563a4831c99db33b46f453538ea218329a8c04b011d36de1538329058d0f6e1ed8db6939b27943be89cca69b0b24998882ea68f17a4367869084b3070403c8258a68b30243be8beea67b0d8415b838b06b14ab63a492aca6733484166533391462294418885526660b3299ac1d504e54cce3838532a663215429a460187ba1802996c0dd07d214d2512ca430efa2892994c7470cb14c961ea849e953b1d6454e53238e8e198a984c36b26112ea62d48ba896bf19cc33a8b5e9573166c2058ab8a6370cf418b5319818203ba58bcb170efe1de458a4b17962e1e145f5531797e61dec3bc8ba297e72e943c08ba6944f289c98b877b0ef22fca98bca2717ea1e045fb4a278efa1e1c3c18c1c94474c5c511877b144d4c5e3be878714814c4e3c187850ef22c6a987c02304954c2e012802101e92ca63c28b28a6130a8413d530787ba1292944d28912654c1642a88a29a8b10046a253038bde1a1432c530191ae4bf6414887705921c1c29852fb8ef6290a97bc1d50c512e7615081d504f52e565ca8b9ca5eb089c12e8224972b1b2c5ca4b578d8a1b3c5ab52f38d8a1b3c5cb46618cc2235a978c029057e4bbe29287289113143454388890a5d4bb6292810316254bae0598126a5bb20ac4464d2d8e161db2585ca8f25124d0a583cd2d16161dec5834d2d8efe1e245d24b9b8d862e6a598c2a91a5922d643c88b50d2d2c6658c87890f16)))) (q (q (ReplayFast.packedGroup 6 0xd8ca06453b8142320a26ac4690a75134e26a876709a5374e17392589a270a0455788231a2522f631c88bd1ba55126028926b01e1511e1b781d305b95116310938b080d510e1b7876ca8830144209543fa51e49ec4f647e38a1a036429887e3251d4e9615d82b90bde503c20393a5175d50f63a481f3272d50ee2f983ff0c410016052800490b321644f34ccd8142333275dc11502123aeaa1cc7250e2e0c6a5d6c733175950d63298728a8670db40cd8a58a8631d2432f542b8bea073c31154298e420c625e8c16f02d6030461a4bb580a203d22d4cbb50b522f429d4c02902724ea255cc52307bd1d063a08ab8a84f0abc5ef54258462095a751c5bd01f1384e7078ee11c263a8a509ca130d2539d673a8772a83b10845e6541b9062236c3a952ef87fe14742a0512d8e8e4bba893d223282d3e167c2912d04a2449aa0bc65d0a9a1f725a0c13b16814ec62a693b0a82708c41a34931807224c2a06c2b105bd502e0b5816f27e203040bd8051007650261e78028a7fb128c2f983cf0c4d28ce2738a32947728ec4c653f1804e05ec9f7cadf00754fb62a087190e4e486c0d49395a72a0c725d6c74117594f46099816902e6034293ad27513c94dde2c9852902762c5a99bc1370b0d4c163a48baf0e514afe1e690bea5230c740658728947727e41188a3aa4eb306c1188afca4e7111c2298f0ea337188c39282dca213038401450bf85660ad40144baf85722eba747c04d266d35fe2ae85510e512ebe15d80288b5316a45d74d3d81d60b8a292c74b0a4a0aec3944d31810a34a25e1c7270631281e5038bc3282e290a503cb33066a281a5e1c33317852ffe160872897c7041458940c3818603143944bc78d6e1d543b6473d8e661cf25a6c2bb06312d1e0bb816894a3167c528437ba6860dec9444a4f85520a9c5274b418a52161a55cc735178929b63bc8afa94bb0dcc11f8a5d027a164c95f818306b529769c985f10d6e08fc357849d079e07543134a0b8e561adc1b987550b321db2474c6b70eaa166492b48798096022a42cca5d0652279a302c4bb0ed915363a3865a8a5f2cfc3bd8b408987499c93a42bf944e16641b387590a5e1cb43b686bf144e0d9c628819b1416289c2cc852f18a2066c3ac872d06ce1db426185610a9a0afc97092e50bc61de449e92910c0a1e04559460583821ce447487810a1e2f2a261c51b098515363ac8a270b3214bc396836718a21db455c86bf144e066c1b38a0b144e15842b3859910b20a94536887901a62ffc191854d17c62ab460d8bc70e7e18145a682c88a9b15345a34bff83360d9c441c38d07711536441873d24be1dec4f085e327d60b2433a88270a9a2f22441c88316cd21665138561281a21644ee8be3155a306c5e381c10e7e0a9c1938bff0c0921662b38b4710b234c43bd8327156134c61938ab490b3178c2b0856724be220c39e877b15622f2415386050a1e2162441c9e5183a2ad433a8882968f2f9c4e58a9127da2d1a55cc2bf25bd1e963a2850f090a16bc3d2860494db1c9c55c813d14d933862f18d7e99431ccc39b8bca98931ccc39c8ab2946b19a43398a3497870cdc5034b298f022ca2565c22b15952e1e51383670a3604f49c68027170d2eb639d8bc2970f166458bc49f0b152b2e23f869694db1c9c9f8858a911f0cc459748898bc61a4243cc72727dd219e1138c6d04411e8e3358c10857f14bc1b38a270e5a16643ac876d0d7e0d9c15880eb05c20afc51385992812072ca0d94108a5f14bc97246058b5e219a297c52f0f021de443c8605275e2aca302c52f262e1e043bc8a2710f2066c2cc83670eb21e8c393871305621db452086bf0c0a130c2868be88f4714bc98b87810ef221e43d1940d148222245f447a38a5e4c5c3c08779144e21e42cc83670eb22bbc35f940d17d214343d18565111e2d923d1c19b0b322f2c69e87a2944314342858bac94170e2c19e83b8911f0f9c33b937691131434302c5e30c09220e15393ea90f331342974869a8220b72433c50f24e51dfe1f494288a5f14bc3898a270b320d9c3ac93fd05621dfc98b92e5144e15542b288671146143492f83e71a62223c0e089e090cf28ec51f8a2127f6282a3bfc2b70e260a943938a270b320d9c3ac8c5103361db498b84c325ca289c0cd859906ce178c441873d286250943cf87f110ea21a429880d3233605a4266812319c24aba261c367027a130c2c5454d8a1e1e7a297d2e510ce14bc2a683670efe21e4536888913762cdc1f3888f037a07045b98a0e94db0d9c433854d0a5e289c2aa9431281521e651385650a5d1dfe513855506ce502c58b88890efe2c12433c52f0a9a289c2aa89bd173e2dac5c3848510f213c4a13856516760f942588867110e31240de81c116e6286243ccb6b173e15545c38485284e066c95785530aca0604250841116760f948f49109212e47c42248111088e3c748dc821d23e515562de8aca8a9b14bc972854d18a2503451385e3262e155427e88a30a1a497c1f38d31111e15ee4f081c1147d1556513940d03360afc2cc8367255e16842aa856503024f9c65081230af6272c5108a911d1e2d1a2bdc50d0af622343ec90bf07ce2d9c5368879141532864ad838b28251536628940d262e228c3978a270b321d64577819b06ce1534266813502d515362868a2706ce4abc2d0854d0aaa) (q (ReplayFast.packedGroup 6 0x165420f85670b7203f40c385dd25760604a5b40fd8b2a028c3ed829b0ac2061c20f85670b72177495d807328660e542e38ead1d52111c75881811d2a03f40c98e17112613cc4b340fd8b2a1f6c14d8187083e159c2dc85dd0b8e0e5405181930fd64b2407d8ead25763aa42238eb101fa385c44984a709563aac3f085730b0604b47eb48938fd61ee4743807c8b7301cca1989530ef2255220fc0a30fb60a6c0399433083e16e401683950b8e064c47687ec8b73173c2b08eaf0ace14dc9b3894d1d52151c74a81791d2e493426a8ea1129d107e05187db00e650cc2b0829b072a171c20f81790b9e25940c9896f0fd23a54757889309d6151c2dc877912d125be4b2844b005a01740bc80a300d60e540c987eb0fd21ee403d824d021e3f0c275817b10e63ee459f8fc492cb05e421f93671689107e2b0843f26ce028c3ed807328660a6c1ca85c7166e064c3f48893083e173c9269021246240742738b5c883f0e54051829b0b8e1f6c2b08b3703261fa444980732866107c2e785c7249a3abc91884eb16ba3aaa20fc41f072a028c14d85c70fb6158459b81930fd2224c03994330b9e4934918810f02fe3f0c7df84eb16b9107e02e839501460a6c2e387db0ac22cdc0c987eb25921fa421f936700e650cc03585cf249a3a749188cb71d3e2594097841f10e60e044b74e9f9d3e112c7578ea18aee3aaa74fd02f0aee40aa74ec05d072a028c14d85c703261fac3dc87e90fb601cca19806b249a48c474e8eaf202a40a401684e500f621cc1268b3e9d3b01741ca80a303261fa403584eb10e63a7c752828105163a841018e9c9d3f48c41ca80a303261fa444987eb0f7200b403d824d167e404c5aec57712da1de42db4b3f830e0a04145828716ba08641dd8ff1167e3fe25aec187077a080c08d8ff2966f10fc9b380a300d6061c1ca85c71d2e3f5402b802d08963f6c2e78fd909d6064c3f587e90f7221cc03d824d295205fc7e98b3705160a1c1dc8fcb1f9a2cfe1b0922285372cfc29f829b028e052c0bd817f021e3eb259fc53f0fb60a6c0a3814b02f63a5a59ac61d290d1b360dc8242853714fc14d814b028e1f6ca5645cb896e140a2dac4090a050a6e3ed8143028e172c366843f296616543968b0b030e2cd42b085c70fb61b3429f843f26ce2cfc0bc814302960e541dd836b06c22d7465b8b45014601ac02e8fbd1d2a3abc7588ea109d6151c14088730b6a206c9118e9f04a2271433c829a9f7b112c75ec10f1f8932de75290110896405a5aec56102f210fc9b3853f0b8e081c5ae8ea5021e3ee25aecb451d762d742758eaf021e3f0a5aec28100ba028c03585b50f2e3af22dac05d0f8a201c0878eaf1d3a151c17985b5013615cc9c14b459d52043c7de4b3f828e052c0398187072a3f6474b8cb71faa13ac02b844b1fb62cdc10c8fcf0f2e084c7e44b37850208647e74b358b9e52ca585c3b11585172e96885ca958752d43b64a0988aa4d9a366c53f0d9926ce1e384e508491b36a59814b028e1f6c1f085950e5a158436685370ace173ca5c8d9724ae2bbc59a8409096e161492f8781167e26cc5618a09169e2d14a55873713da0aa40e093390a1e209c5858b5d0f3e08ac2ef86ae966b2cd459b54b9a966159ca5a4b358f022cd403c89b2a96b131c28154b38ace52d4a59925e966f26d403c8b36a96716543ed81870a7e177495d814b028e52caa5bc10f1c0211247de54b58ef2061c0a581470fb6165429f85670bba4aec3c08b65296705f47ebcfd51fae112474b54b185560d22a57c98b13da269aa56d4ab1c2e05e47e854ab8646046c70b81791d2d517e08b8e169d77517c75d8ea0a9533eb40878e969c2f061c7078e171c25529e029802907fe521a7b9c06f00da3dcaa52c619290d0cae0d1824f0655528e08481111e91528640687c0a93f010c07a549d820e0074034549b87aa10f26f2c62f1bae2014421867a94ff18c46f28424802729fc212801300321b22a4ccd9d0b164e84312547b8bde51ea36dc4ef0db5525e02c805b05f92a361b58a8ca92b373410f5493893229caa48c0bf020d1c0637e8700a91f0cf49ca548d8156386c032548b854e0ca4676446d80a611b40f0548989ba13daa43c05303c1521616e87690c45520e2fc84330cbd36763918d9d0b15509e3979426a9031d242fb865a8b6716cc3e2547f871e0ef2a3ec7030a9551d61b49474a8f71a14311547986d20764a3a547789361612946c339251951d619c89aca8e702cc27092a8a8e3014ca04546f897a1412908c4e709c213bc908529f84fe4a7aa36c36706b21c4c6e386b50d7a4a0a695c0b31a55331e02b8cc6a8d702cc14c84f728d3205441254678952483a607c3d516f6303c2fb843ca8cb13941e38422a8c702e409654618d4a1b8aa2fc115021e3ed2549c6b30d122a4aa2ec6b70d1217c40ea8622a48b163c922545b81560192a2cc6870cb9515e09189cea11f49ec0a64e05a11e381478a545586ce0d6245ec4ed034222f28fac44523e9514e2ce9270a8a3042c0848eeaa89f0aa43cf4a4b9de618e4787478d80621e34525544d8d0e197a467c2a7119e0bf2a25c08904f550ae35d940f9f1a189a5cec36b17392f6e1418bda946716845194a51810a2942a06c687281d2b8e35c8ae29e5f02947974ea38b1a3a8a5a0c5931681320e35d942a86c7) (ReplayFast.packedGroup 6 0x1194080d1b700d1004610a8f41043a3d246e9880124a60b9c0b881731cfe4a9479e400f80b20bcc00793110136275400a81ec801f003c0088100a58b1bc4975491b92360192952cdc31e752bd62708af4a4ff1bc414c522b80de0a1c9884be1923607aa1e9c3d317c140ae2128631205544ae31586e4a1ff00c481750bd82e63cea827c3c31e993f6e1048f4294ff0f0c7ed84df14fe108c73fc1731e7605dc9b14a7f8c1200fc42f87b510ba20247ed902f1d0a29fc7a386f71cfe19ea817c0ad00c939fe98684df00ba02cc73f817526220a047a54bdb97b6109253fc7db1e9a0f0c7ed84df041a3d0475c803f042e3d2453f902b84023d0a36bc7db1e9a0f0c7ac86d70dd63d1c1068bdca04f02cc37b84f8a04318c40f34fdb889211047b08e849cff18ac0388f5100de3d1436b92631eb12f763168f4d1d72110c5ee8bdba6ba19ea4efc1711e7d22ee0378e7e90c312dc9d040038c5e3f6c001801113bd1df6491891b14c11b5e36b8bdb0de20a0c059862d088e137c430886f117613e43be86d890c31bc4316844710fa1e1433f46d7888e0a0c26f881f103620949868861102a2f7436b8d2b07820f1c34684a7093e3d427b0c7db1e9934962ad922e95c32b844e74b0586fa08b61cd822c941f17442af463d8c8218f222cc459247527ee4fd833506622c124fdc9fb066e283a0a5c14b1a493d762ac854f0e512626673825318d5246648c8253049e3d8248ccf5d04a2413a48ac9891232036c48a498981ae03644c450178b264cda72bce570236044c8205015a02a409c2568f52a02b12bc2548f50a0270f0c5ee50119d02396431c8db89fe3014c20c4e9f809a1cac3968e9e81ef014407b4e9f879e3a7a7f5c4a929113f6e1468af09fb33f6431786311cb93f666de862d1b553ad69b284f69d2f176c2b8495d809a3a5a494c95d01b624a274cc0db01b224ba55dc50d157615e2707caef06da03ca086ce0f1c26517c74c810d1d693f5e22484411e413f560e692a29a0717a46814fd3a4fe0b327e7c1f3044d14c628680d90a612e7635d8b9c9f9b094c1288fea9f9712cc22684b49f931af49154fc58e361c9432c4cc38e8a03fc6614fc38a1e4d6a7dec66508963ff222dc45b28493cb63188f2c9f731c943124e4f9c9e3e5a7d6c2050cbd3e3638d92a49d733d043048f4c97cb2f9475c4ef19de21a3c77d4f758a7e105a798c36106b52b1e35c8ac69e531c5c38d94849e4b009c01282c09e2b1ae43104d6b86d235aa788c59b08123e345714a738a4e29ca780c23f06ca022413c41cf8bea073c5714eff87d2363251acc5f146a39ca76dc25f26393b66396872f147e036c5d14ead8892113c7564ed788923612500c33714013b560f9868a9da34b2c73c4ecf8e5a15b2763c77914813ab67568e58946b112472c4a29946a28a43368a2c9d8b198c3454ebf815a02ac6fb4ebb8e0a0b1a5c4c77b17113ace25e85029d5f02cc14b4ead9c8e014c74b4eab83423a9613f81e69d4300640f34e9f897e1062584c4c914e1279e06e8a0e90b321644f38a7d064a2c2274ec04711b93a5e395872d11b93a56395872d173124b64b080db12592e665c88ba30cce2e62743c72b0e5a3a1c5c6c66d0ce62e32743c72b0e5a2e5e5c78669172d25e64bc8667130539c63a48320869b0aa4118834c9c6b1cb41b989fe9c2f154c3ee4d73818600a2539ca73196f05f42c24bc383720912311c1d50d76188a5aec05700b2017476141c3815609f40d18031049e0a5c73881c2968b17240c948b987360a0445c4b3f8ece1da40b54b378e5a1d5c2c7876c961701040454ac1a7de0f3c01d429b86fe0aac1a3414b82960a6c0a490bc957f1e2c27c45a584aa02944ea881f0b4926b635c862892df12f46b94965818203142c349558b3a15024a9c33b1359253e27e8b18929b1d943b181688297052c14d49358d664eca491c28b03d522fe38c8bc2912709fc3188012912309341a18242904318c414588be8fdb1a9412247eb89da4b123e7c033078a12b471a87948f7b08c455f848515811e56050806489130cf4240c1f30441107e37189350dc90e06012843485373de40a28f74845f00dc12a90ff1e5d00d629f8034845b064c3f78820837f008c07741178ef203f63c0898481bf030c07740d586da05aa01ac0fd0fb60a6c084841f01aa173c0c083950b8e3b1c01a80a303261fac96487b900fa129c2558ec50fc215cc2c187bd1d65035629b856701fa045c05187db0536171c1ca8109083e061c2b0806b0b2a1cb42ee936701aa3b243688ec31c26017427581930fd61fa4964887301be3acc0bd8ebf05022c2c75d40df9d92048ca3184d5225503562b38561030e16542ee93670a6e03f408b80a30fb60a6c01a85c7072a107c035872d02f2135406a81930fd61fa496487b928c6122403e807b037e08b402e887301be3c442bb8f14845b3ca42bb8f24837f120479884eb1e49037e1268343112208bc06f8f010aee3bfa06fc243004606e4183810681ab028c3ed856102f203f408b841f006a01cca19829b00d60e542ca85c70e5a14b476d8ed71da63b6402e83c703261fb43f587e90f9e1ee464a807b049a03543ca80df033e08b40df82c31da23b3c12194870c3e365a06ac179016a0354083817f267a0ce476a8923070224ba2dcc5030bb9107e08a80fd8536))) (q (ReplayFast.packedGroup 6 0x3d441ea923a802704c479d81731e7e02a40bc8f3d00da06047aa81ed1e860a2c0098f5700b6046c23a8f490a0e171c4648f4f09d61f1443987ef273a201c40d82191e8e22841cd81930ef60e1409485b68263004c7ab810f08ea025479f401383da3d0c098801301523cfc0b98f3b02ee3d540ba8f4b14de0bcc318844b0a8e208400c8936802704c40f68f43027e3d3c318844b00261f561458de4827f07b47a1813118d2319c09f8f5100e211746eb8f4b191e27543ea8f3b02e6156c79f8435023600945248f488fab0a2c17988b103ca18ac00a88ef087504fe22e813e80070a34001413f87aa07b47a183cb0cca31a46338b430fba495431585cb1e9a00cc22880650f564b2c73c8f450faa2dec64d8521027e24060dc824a8fab17dc352865a82630f2c7aa84e71ea204c421f84510b963d32098d1b71eb2025c1e58f5509d63d3c09887ab09ce3d441ea8065005600cc22e8f4d0fba12dc1d0cbd50a0104c69658237013a07b47a183a10c5639e40f381eb1e8a067c00a81311e760bcc7a58175217904c60bc81811e7a3d542738f5107aa1a9412584a5068604c21d0c3a11eaa0f2e0c081771b850e8627386d91ea107b60f68f3f002205cc0b8817702ea3a1479d8f3d1eaa3d2c05b811300da3d647a4820703fe07e47ab8f471e8202ac140803107423d4c1e58cc709d6139c7a78f510caa1b6622e8b42879711442258f4d1e9e195491c43a188a61b620f6c18707963a14102820904023d24a518f571e8e3cec1d080af02fe05e40c08f4b077a3cf47aa806d03da3d4c27086f71202344a0f6c3cb1d0a0814a518f3b04023d1c1048f5703f61f2423b8069004207b47ac86ed0faa34947a741ed87963a140fd82091eae1f2475c8f4d040a3d2423b94a31e7608040c3817f077a3d2c7a383a11e8232547a781ed0886193457f92a30dc10f2e08780b7023602a479d8f591e9205fc0bc8181040e07e40ff8f4b1e7a3d547ab8f411e8e0a0403680310796267c7a98c951e9e112c2758cc6992b1954460c45d1181267e02b845309c247b21e5c10f1e76046c7a4830503f23d0401881791e7a01b40ff8f4702fe3d2c14082071eae06047aa80b71eb202a42e385c91ea6267c9328f4524324874283862b1e9e10fc27583ca933f015c40f881b0f5e325453080651ea23d3421f84b70a01211679f80111d09202e0d887ec8db70a0c7b046d989c2331a05bd1b7016e3d5c02b86db1e7e05cc0b8817702ea3cec79e8f551e96044c7ed8f491e8640ac10c8feb0db11b6e8db80b71eae046c7a486db040e3d0a36dd1b7016e3d5c0878f3b11923d3c054805702fe3d2c14781791e7a01b43e28807155e202c98889d5261a06047aa8775108a1b6c3468e7f0a86267c21f846f209e109273fcea10855267e7aa8f3d0ade15b42e3924d0b6e15dc7a884a509420f3c28e90d09193118c2ad88a7086a15bc2b683d7118f16542a048458c5618e44648f4e8db30a3c3ba806d0476213442285430a8e1b647a7862b118d02de73f8f43051a18bc4cf8f3b021e3cfc0b8817702ea3cf405b8f551e9601b417981eb1162200405692531ea62424537c5db14de3d3a4cfc28d02e63cfc054899f000539fe02b805f1fb639fc6eb8f3b1e9605e40b98f3d1e7e01b4054811b10e63d2440d8f82a36f13b427784e309d23d3c7aa8f531ea2117470b499f887e112c2288f4f133e3d32815c2191e8e1bc47a9847501293f6e815817502f6060c79f8f3d1eaa01b40878fdb1d0940ae8158011040a528c79f502b9d0a40ac0368f3d02e242f60878f3ea0573a147a5828f0226043c7a48f3f03fe081c0fc81771e8e3d5c7a08f5501561bb401884ef0eea36fc663880b0896114422986d91e9e3d347a9862b24713fae0558f469fb713bc1048201040a3d5c7a38f4905061bb405783a11b7e208c14e4f8383fe3d1c1cd8f618dda0a7273fce85051e37967a58dd782ea05fc6e1cf3f17bb043c79d49df8caa10f23eacf4d07862f7236bc1a11d3607a413f8631072f3d1c10d8f5685d300440888f3e83db0f840088f3f07320ddc0de83231eae1894221860915fe08041de40118fb642f40ef81fb1e823d3401f81ed1e9e0f0c0088f5708863ae43ea8f5302ee3d5427585470846176c23b885710060fbc253850083db05cc79d81df02ea3d2c10282011e923d1c174839683bf3d0c0ef86d703da3d3a36bc6d721791f4637b8fea8daf3d0c0088f570c621f6c7a68443078605dc7aa84eb084a21744e1885b24a61b5c17987d08daf07a400a890883bf1f6c7ac81df1e9a00447ab8f430dae277c21f844d1ea6176c7c185008daf00447ab804518da491c2328f530dae3d3a0efcf4d00223d5c7a1862f0dd61bb47a98f47041a3d046eb880510be05dc2ed8f5503be13bc7a78443078640aa4efcf411d723792008c9df1e9e05d40088f4a93bf277c7ed4a7f804201a24efc1751e9608747a4821b1e8e0b9c0b983971e75004610480111e851f5653f8f608fa305d47a54397872e044c7424397872e0a04148832308ca05dc3ed8c6d00d23d547a68f4100421f4442083870eea10dc7ac86430caa08823e8c4650fa2275442887d524b2150c7a187dd245e08247a88f531eae0f14a3347d59b863cf408889de83db05d47a58173051605c479d8f3d05e607b43ea89c3225607aa0f6cdc30a86) (q (ReplayFast.packedGroup 6 0x164425284d29873139c61c445988b2137c7174dd382d601240b44dc3809e012c0b64dbb8092022208ec0d7064e04749af8d1c97f727a421c4bf98e5e42fc9f7872897ef1abc61882788f4716a45fb46c98d922fec3d186770ce22fe23d1cbfb0f463012698c5bf202d349634382288f47180c5fd87a29a27009c12147a1a02613b43d04c298072028c0a38c29025931a655b862498cf1adc11f836504f1031e1c5933d018e0cf418d4c65a88a4e2c55b8407276d2f7694986891f710b8631286290e4a1da4170460b87d2182a5acc40b21a12d2e1b9816895ff10c40f9945895e317e4219865895b3009401080ee942f285c06c80db1255285e4af80d7142d1e263c48f911f0e093c7c54a959306035c51f4a7f8ed20eda537c4fd248127fe1b083b893fb1dac1dc49ab9c0a26ac82381131dd126ae08d81111d91268e3958e26933f0db456c496b8bee17c4345493f8d7a140a45dc28511750d3615481c1069a08c495a8149059924de3979442923b1aec31348ef86e22a52473d2a329310a6e118829a9193048c547489189322642435c3670eb21cb44ff484d8d7a34c2422c7250e2e0c62410c6bb03aa51ea40dc04b1b751f560798e128f8b0db41dd479d808626aa3c4c78922de094c897478984aa094489446d7897a4b0236ac36925191b265a58c6516b22d8a353c4bd011910a631584288c9b00cc227902e8b6f140c81f8e5e88b3112481743d98062246a186c27f09be111c318902710de4c344ea893e84eb137c2208274836706cc18681f4879717c431343998c86268c91d86e10d160f643598626872f0f3422c4383834a27f2174c6a504950b9e17981e483db156ca4d41df8d4204fe252849f0b22161a080c24b1bb2091205bc64f0cae1ca204cc64d2869004e22f84348023086c100865c800700447aa80b71d0a000c21f80131e9e01a4010891c802302dc7428003087e00447a9813f00263d3c0f68f4309c231b40348f410042011c21b8f4d0c56113404c8e45072d02de00180111ea6004c7a7844f08a63d347ab89a30c8602dc7ac400380223d4c00184e11eaa04041e58e84820300447a9800309ba3d442708f5500263d3c2328e1680070e0c74280131e9e11940088f5303be3cfc0808f4b03063d542e4813f000602640f68f4318da01a47a08021008e068472284351e9a1b247a3828d04363d647ab82e905cd04060088f53027e000c1c18e8500263d3c1cc8f3b08ca156c080439983da3d0c0088f53027e026414586d4813300447a9813f00263d3c0f68f4300e201b404c8f511e7a0f540bc817b1e763d2c007854308ca10d21c1c1df1e7e0e0c0368f3d02f22f721c1c0111ea604fc00181ed1e861f5457842f18f1222aa0efc0111ea604fc00181ed1e86077c0b881751d0a3cf47a5806d05162bc209fc0ad01622112001c62b00263d3c0018e8508ca04fa174c0131e9e0f540f68f4305160a147a58f4502f6060c91942e780223d4c0f68f4300b63d4480a83c509ea21bc436886b10a2218c4399467091e0a1413f8f410d1a3d147a381ab04ba091209fc0131e9e04c653f8436800718ac0098f4f027e000c21b8b43079a3d447a68071026104fe0f687d51e85000e31580131e9e07b47a1846308ae3d5c7a6800300663d64663806f00e23d149318f50826300cc663401383da3d0c0098f3b02fe3d2c14580111ea605cc79f80b102623a1422484df0f3a18e48958f58826307b47a1805b00223d4c0098f3b02e63cfc05884df02f23cf4036817f1e960a2c98889d5261a04c409f806905ca011ca4e8f4d0a8607a62208940826300447a984df00263cec0bc8f3d00da07b47a1805b02e63cfc058817f1e960a2c988930d03d1004e0088f5309be07b47a1805b00263cfc05881310a8e3d540c1817d1e963cf414582f300da4c4498689d5021e3a1409f81e9887e11ec2388f5711ce3d3209fc1ed1e8631b43e2413180223d4c0098f3f0162137c0f68f4300b6043c74281311e9605ec79e806d03d20b9c988930d0852111c09f42e783da3d0c13f8f4700263cfc0878e85042e0ba47a441e980263cfc0878e8503da3d0c318813f9eae0874a51413180223d4c0098f3f09be02c40878e8503da3d0c145800f0c623d5c174813e802700447a984df03da3d0c0ef817102ee05d47428f3d1eaa3d2c05685471099004600886a71e8e04c47ab80131d0a07b47a18477042e08347a48f411ba606847a5817f1e760bac0f486d70c5616dc7a7802108760bc428340118d4e3d1c0098e8500223cfc1738f3b042e528a173c1ed1e8605fc7a5828b02f23cf40098e850d4e3d1c40d820d1e820684400939d0ffa1fd40988f5700223cfc10b8f490f9201a4173839912d63ae400f802b07063d1444881c49037004c23b8e848d4f004c74284770d4d201e17992588d4f141c281859703da3d0c13f81311eae004c74287c900d231b475c89ad003e00840158f41034216dc0f387fd0fea0714126824f1e8a091435a84d90d4a1a9c7ac93b10dda2fe22dbc62b0c6248d47a7413180263a140088f3f03da3d0c10d8f4704fe02bc0098e85042a3d0423c80111e7e07b47a1821d29463cec0bf8179030216dc7a58f3d1eaa27540368c8f09d604c47a747c5a4b23d022dbc1ed1e8605fc7a5821d1e920b9c74d413f843a3d22009c0131bc904c627784e71eb2) (ReplayFast.packedGroup 6 0x4f5228cc519283d3e5656c849e9ec73d8c828825320d52bce2bb8af29cd71a6c35f4e5f9a72397c0898f9b1cd612ac2548f949cd746e42578f989cbf397c73584a9095e3a327cdcf9b239612b48dd545784fa45129b0d36102d951162a085190add09e61b98278a88701a41125435844a50be02380689dab3b541144d9982f605d4a0c8d99099a2cfa9a5c17b269524de35e89369e3f2a7478f82bea833140c6cc4b25964a4f029a9c83928ae05a27e9c50d01b63f4a43dc1c101ba4a1c43d887f109220c416682cf0e0a4d4aa05c32f2781501e03984d295bb04a42988add2961238602688e084f31af404282789b53103c6d4854096a3023c6b080490a812cee0478d6100960f2a3bfcb3b0efe2d42a01c52928ee00a29fbc4670e51383e3b48e0ea6c305c40b75109806e094c0d1807b26c222ba744c0e72211397e72f8e88a7db3b2c08d9048a337044c0888eea87db0f0c1f648bd878622f20eec1dd0d76466a9dbc6b927514ece35a93a98b2e2bba9cfc2a705954c9e1b69326a71f043c0848c22a70711d42ee460b81b2182a66ac3e70bc23352591c58f16454d9696587ab28b5360e2de8d82a6c722746c6535f86e6021435e827aa4b71c9c16f52059cae3c328face571d820444771489b8bc2182a40cc40312690906393852904820d721a6c89b114a20dc40c883106990d5639483550d993cd63b3925a94e729cc79a91f524094d760fe8ec4a4b71b343574a73a4b629cc7954faf8d7210242cd8fae96bf1cac3ac939f25e12b1657c867515892cae5958c0116be305a002c14700094d5e1c783b896671d941df4b1580f2000a209c41708261ae4731496d930e25b42d78968961f2c3c59985af16291cce39b8732a66f137425584f526ca01fa99ad21b0a8142b6604877b1809429642b880307e1428685690a109ce4292856c4eb09ca42b21c4c389068a20fc97fd2c9025d4bde3bc8781170138be3ab87290a5314a429380289a7334e47178f69095e42aa890c4e30de213e2876d121222a18e4876491d8be22472500c53f01e50cc65008b21066228ba975c457168523661b2823f11b11f46059844d0fa14ae603692b8a0430684810529f88f6403270dc0ab1c3629825f8c449253d2ece5d98bf091ef1cb447b51f386c20d5a8c2d1f9230a1a3c8f94d73808635ca969c9870ef6260a67accf517914b465e4877b17994b1627192c49f9b3f3400152cd982a30743338c0894030cd450052c193ae278433389d09e9b17dc7ae4e4386de074c1714c0d981a3d32579ce4315e65192305c3e92662182a95ac71b0e4a196a952c4d719a21342948cad9259924760ea891ca51b0f9c5eb40cf828205e40678025086e157a91ad41b13d92a1679792ff263d258e0a080cf004a1d2c542817902fa2f8c0bd9235086d040e74c896301ae286a068c7250e46040c06848e580a61874472525988be48ea926d26b01ed491e3f2928e9be337c49434a1986d63142496c92d01b2035c50c4fe79fce514482452358eca1d7c05b8320a45f048c99d521d840a0c828e6c20325ae09c28dbc28b050e4512674c53519d23cfa8b7cea30b7a05c42ee45578aae05e407c49018e361c4c480512f8e3624063908727120132de65b858a950b03340a047338e721ccc54247458e7a1d1455a4fd78b522faa063c2bb018d2f760ec8bdc85cf0a2c1734a73888e3f5a24ac49514e534ae2718d2a857f180c15f4e4389ca390a895c45d0a0543fe22990fe97f71c3c5fd4f558d7a3d520f4c4df03d12bc63a38af0a253166ca0c49358be224d274ac1af29493a1e7438e948f2b00b43ca50d18e8e520a552c58f154942f60ad8dbaa09f11dc9a0497b8d6625ea7b9c06b1ee541362ca93ec824b0174092504786ce4ea2815c2bb252140562719406a02701648e64feb8ebe502a7edc0ab14d11d0639987409f730ae49c743d7879a0f5c2a048ad809e4a2a246c4e709521724246942f1159105602683cf097e10527c8c3a90ed93e2e35292669f0f110c8094d1b8eea346a71cce3923852fee38b87250e3a2fea7c1c0e901c648fa7bac5970d7213f420084d09b8f1af46e34f6188c648ea7afc7030a913d6615588cc99ab33549364c658d1231927abc0d327ed3d56200868925ed3d4e3448e7e947b07cc98d4a3994721dec51e4a9d8d7a2a7266accd510f508b6057822c9acb0fa428580d91ac93d4635d836b05424cd27a7c0dd0299299e3068d211e7d0cce5f4812913090cb68bd8f9f04a24672192c325140a28fc19689ee864b0c94533833315610c961928329165d30366068c110d9e305a606c6c50d9630327a6cc15183a1b0c60d4f4ba206424c0878f188b87170c80b4f4981920b027a3c6e50d513d1629f8e269c2f01447ba49199c2e24647af4f43867603ca7a0c0510a7e49ac07a4f3f85520b3279ed35725a53cee873905f021e3bca78fc6b51b8d0f2e35983ca9e3b0aac4654ee989be13da75dc03907da528403e4eb9838222744148ea19d7618323d0c05d0f413a160f98653013206d4160422d845a22825b4c6750ce62d9a59cd40316720f945b44e7f880226b265bccb70281397e78f84ab1e3938be69c90969c4f014498584169c2f01cc48c904d04aa41a2709c9e90869381600f802301e13796011802727722b1c20b4a1585b630d2494c92901b2035c50a4dd789b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9415982b5080e4f5a073caf725262f7407383f884cf099c045474f88d24aba170c1d11f7e1d3c170874f1f7e07449c88c4c85c3100c170539195ee4a4c5ee8e05056a101a744c52515651d3e744874e97732ee43348bc08fe30cfc1b4872f03a60a84a3b9447225e09ca3a7c779130a4c5c3bc85251566289c62680d91f7e1de43a781d10aca301c3bc8bcb16e2142c42a926925ca178c3f85269867e0a94155944724d22bea1fcc3f9217d3efe9708a2703a2159c7df534d9796143c5f44fbf8f02074451385650a4a3ef63bc8ab3174a522c5e5480d953e2e3ca458bb88037006c40683f09f03149454f8669154d3a26a6381d09827304c3348c0695031cdc39c8a8094ab0a9c52a4bb384fe52322d3c5a7176537d600f81c9289507761b781dc9a37202433d4cfb8a1a33ea672d49b2721332e0c183b88ff31fe40eb81cb19951fe61b887f905c6039c85f4ccb86e23a2485f82de970f0664a5c48ef89de346a307c7030c1d22d60e080791f011f9e15588b4896b4efc25a467181ba4d320e8cc590ce219e460981d118b1104e091814e83a30744410943a85971af447b426ba86a4f2a0e8cc4d04d6289c2ca872d299a332c1b08d970d7e104c0cd82cb056203ac47792ef02d204e40e842cb8a4a09ac33c8a27299a332c20994d10e5a16546cb86bf0ac217bc33282cb147228345208a1d0fce1e9450f42cb84d6289c66594cd0e5a16546cb86bf0ac2104c0cd85ef06c2149433c8c490cca0ca4153877925ca2e045e587e701fe2fa4242850f05964bbc0b4816f094605e46e6904327fe3efa165c0d30596209c41788810f52152c225811e8fcf2e1c672871b28450b2e06980e9059606f46fa4413a99a09ac3968a270b2a332c6cb86bf1f7a19e429294d10ef21d4496f92e5130a2e044f18d1f00f220b493e884f0246104c3f38be8999719e4135867726fa3ef433c8779148219941358679144e5334a67867726fa534c3a885610ef2066c1b6859515f62f2c665837727564f2c652853f2865534e33c852529a31de455954cf84d650ec7de826b0cf2289ca6685250ef24b7c559898513c62e0403c927d0246104c1998afaa99b1994135943b299717bc57f543b8cf219dc9be4bf58f061de45fa5291866a27ba7dec2e115ee4a4c793c3ff05662da278dca39131627dc14d8a408a331cb428c4e679f7a399c78d844d1e4d49ce9398f130896470a7e5cdcd04511f9e2428fca8827165428d92910b1509ae98b8c4d28761f9ca65857103b219949e58e630d72104c010833f0336267c993826b02f62cfaa65d43b0fce076419f86651cc61ae49e5926b06d20b8c02880f0a993048c03980d48827104ca20804d286552de07980028fcf3164a5b81bd287617bc332867925be1de43f383e107c63c545c054b798b250ec33c866527960f8429292df0ef21d4455982a701b64d32261c38d098532de2c68cb696eb0f8c5ba543b8ef250ec5a98679180d50ee339867716c9507e91f865a9beb199429f80e318d118663958619296d2c3639b87350f0a2c321fec3fd1e2937b606180f098ab17bc6f683cd272d0c06114830104452bfe2048f1485c3076417045258f022bfc3328df512f614942018c5515fe19946fa897b0a4a1acca1d87552716507c6094df58a4a37d4a63c567144d4d1e23f9346a7bb147428f94c29beb31546098aff0dc64e6a292caff28f21e0429247e7866a4f72292d3170a4a289c3bc8bcb18a2036c19a833d16e237d443f8afb0fce0e2c99e89ff133e048c0c38f4f130949c62cc9270a19708c409490caa8f34b7ca3c8c508a4b1e0429254c585424c9aa60c6bb24ad14965138aff0a4a304c33887790aca2d9262ac67118a9149639586650bde07cc9cd90d11cb61494a6086b30dc5530e0ed81cd00515306332947b2716076c01442e18cca189417094bf8be617d45b454bd874e1db2a0fc5ef081e507aa5dc9db0bb952e62df85dca96f14dc3945277a4ee030a0ddc1bb26692f3e2c6876c97672ecc5e754b381b628c2a58c19506da164c09b94ad9ba6022c06a54ab894200ea2e1c5210b8552a6689849ca94b06541dc53e3a61603cc2c99377026e4f8aa51c51b0b1e32dc060858aa943486c394549980861502a0fc72d24364c129a7c5850ec61ca25b4c0ed29312bfea4486690ce6304c9a794890cee2bfc5b4534fa91219cc334934f18271de4609534fa91219dc5b48c4d067a4d3c0f98749281a507c96f534fa91219cc9a7877917954d3ea44867716d23134a448a270ace4d3aa4ec0c102814d3e19a92ad0ce61de45d28df515f5281615b838b269e4cf219bc337066a28127cccf9913d95266072802893ff0e2c4ff54898f024df2a42c36d03360cf49ab433b8e920abc19d93c783e64e5257fc665278e2bfc2fb86e2a907038c99a52ad87160cf4956541f855e1b54a0f80bf06394f1e0f993c6a83f5044a3a45238a46507a934c2b106c22dcc19f81d724d20d8c06080f0a8ef0ac419f9446a8cf3d6441a883926754d4e0a68035029d332e15580ff119a332c41a80d326a551961b980850b3e05aaa31c2a1292a4c22a2fc19b0f89516619f8e4296d31de45b449378b2e24da92fcc5924bd2da65a98b6916c94a46948849ea8a701e4094927ca7ab06e412451b982f20c82835c0d7246922d611888b49f371cb4a294f998252) (q (ReplayFast.packedGroup 6 0x1b1c37787c7165600e422680a70f7a4cda5aec5c706d229cc5ae93310d921b745aa9215241a47e47d58f39095e137c01c8dc896bb0e540fb922503e60efc36486dd16aa17440b98171242a3eac8c991ad242e2d747b9827d04a251ca9a4c56f06d2176c9ab4e679cce15ba974d2e913c92d5e97c9348811302242b64b5596ae2d525b4d0bf16d1496e92d8540a7af166c26c53d18b2a495a9e4c21b04023e32796c2a1077d3bee35b93088c5f3bec317863123913bee8a9862d22b93bd67968ef50c5a3bea9dfce57088a11448cd91c6a7671f7432186b0a763454c224915693d327a421d53758dca1aaa56dc7dd0c862b6a8ebc0511bd94656028841693d31f7421a86511cde27a2796c62f1e592efe8e791c72122476c5df91d6a303350415993749ef302840548f789e0f465c8ca84451e0d0a16142828d051646028cdd19b27d9462e26d84a0a30b009401080f09a4f12ec8c59185088a349a9d2c6e327614e46371865ca6ef29cc92f5331855e1d241c783189def26f45b289d096af31745ab4ef19de23bda962c1f5044d3b7e10791909ccf0da49624a739cce29ca5f2cbe502220bac76f53038b2e060c2ee52f19cea0eda962c20f242706641df51ff80a2014c1715191a4c20efa8c5cf331e061a3c79c4f0d8d7e021c2694e53a42e464434792129a4f48348ff868f23151f0e3e5879308821f0a5b0c77b170517e65b085f908a6113478645f99e2e113c8de451d8ade16541b480890a3a474c3c78aef1a4e52d472987dd087610d401385f927ae173c55286e3048a473c80092739f8a19d45ddcbbb17ae16bc6044fc597922f9c2d78c1c9ca70da42ed83bf0dc635746068fc50cba07dc16e4d278b2a0da48e9878f15de022471c87dd26ce394c26986bf1a4e4f5a8e9cc6d00d203b41714e39a4e6474a28ec3690a3a08546b5d34105c51476044856f0b2a1cbc3c792f11ad610ec0098a090c86191c28e942707ae27a472985db258a074416a93031e961b145e68ab51c722792981cbc913c22ac471cc0ff1ec535ae2ca878f15de2d661b48e390bb6173c1df83b9041e35ac6a087270e4a0acc0bd8b59248a0f7c25d84a0a5e315bc2ca878f15de022471c8e330fba394c26986bf1e271a1421d4e538b2a147c2a080ed010d38e61b4861b10d21afa719ce391c66394c78948698a7e0fec43445a58342169475252c586d21cbc949851f0e520ac49ea52bf8d7223da8e9cf1723a611248e352938e4a17e42fd8b6996d20b7a6c7c77b1569036606c8b6587ce4cc46c74b5796ae2d92936c231137938ce71984411e19490e16e82df009e490a934c3e727d249b291fce17004a03c25b0d1d31e2611448dd4b5596aa2d826fcc7571bf1073e78884090b361ae497793a700964cd40e7808697bf2f7c91f9304954f1b143678aa6a41317bc3428f149bf31aec3958df8a3ef1d5c6fc51cd8ed61da4a07479b8f360712897c409164544a63d98823053d21a643482de962f146c58b512194321db27f5c10702193f2e07480e3156d3efe725940910993eb6140947288b30f0c22c4f298aca316278fd3411e3b111478b492581b2036c4924f01820e03249e84ead95c652fc78848cf8e72233a434c72710d10fe634483f8970f16345c34e898b3e3c7a707c0b322411d1639b874483bf1c8c0ef490f887e243a6f2c75f1c1d2d160588b44958f0ff45634d7b8d064f226a8c7552765347e1938d1e892b164424a4d3d804a4dda5eec75d1fd50ff62f983fc9797147489445a584fe1692582c75925e114ee016853a95db0a0c96248cf8652233a22cc44908b12b2e00f8de4801f0a2c0074911815e2c120efc3dd03bd243e2298eac91971adc78047eb851a1faa289c6872749130e34294ca874b09e45658a5083a3524408382b515d9022619f8e4301da51dc15083a50986022496b81d085c31a149e5401180220b84a3b8c4c86e347dc90484451e6d02261509459067e074c1b880ed098602248e643a583a60e9496b84c383a601a410f436f893e528a170c01103a60dbc3978c4d067e51645b982a105c244bc6a890bd077d0cee028841883a3074c7e58d508023004434281d90bde4f5c626833f15ee4a4c7948051257e1b8c981401186761e040e885131892039c6268a270ef24c5c97284c317962acc60385e318b2142c19786870ea6004446b92691195144e0e8878101ce289c2b28c59098731243bc931715662f7460341d1989a0cfc0e884c30fe5074667c8781189218ac073877925ca2f2c57d890f1566301c48885e305560cbc3a988d711aa227478e8d071b1a144c01f81d099f315845134bdd9af6502a1b8c3711a792d665b4941105c521a61598b6916b242fa3fcc37f1eb11fc63438fad08f9147e19f83690e4e147c28e88688bdb0754288c2a10451101e0cd85992866030406a42e18d7a1fc2073c78101cd074641980ff119a0bf40d0828b03ce1ff43c885ed0a221e7a008c33f05c21fe499384fd085e0fdc371801108f9039e51381d10ace289c0e8856501ce101a170c3710b320cfc0cd9327133e1fe41508021011605ec0b540e785c2039c0e88bdd09fa314419f899f03064aba5eec7791d121d446288599067e4c9c4cf82a102fe2f2c35f80ff19f22bba073ca2701ce07442b28407a62e14943bc92df1796522c55940e785c207440738c4c87f3) (ReplayFast.packedGroup 6 0x18619f806118da01841b48d6a85570e3c4cf40898d6a4dd2030c061067e02241b48a2703364c9c155872105ba17040fb92af13d239ba155c061144e0cfc4cf872f01d649c20e5cb75171d03b61f283e7136d03660bf81830abd01861b4833f01b21c8416e81d906d20cfc06c872105ba4bc403080d906d20cfc39082dd0eaa1d5c5bd871d0e2a083c37185bb0cb21b2206cc0d9067e03b41b4838f076d03b606c8a27067e02242b0874b055e51d41b4924303ee0c7206cc0d903a6289c19f8369242603b419f8a2703960ebc0bf810c83970da46cc40ed81b2013c51381d91d5a48fc71f838d144e022419f80d91c7e0ebc756804f01e20304751802506d20b549218377041e072c0ec92f903ee0a440de872f18e6497c07693a91aa24c0c25d85cf0dc60bac7ae84370bbe004497285f9128a25cc4d594250462204441b8847068e0d2c34b82ab0aee2a422fcd19b239d0bae32e86c91a7103b692f8ea30e5e140c2fc8a5b0aa649742ee8767086e250c36380110f962cac4ac89bb05d63bc206cca27067e022407682a101b103b66a0871b0e4e0da417183bf230205cc31f8a0e81b30cfc5138e3f075e3ab41b482e31a821c9438d80890e5e399c8eb80d9276e189c3b385030b82177206cca2701120cfc1b487f302f63a8c1bb8d41054a0b8c069925f01da004497280d9128a25cc118834710761f6498b8535250e4a324b9c9d10cea27824a2cac515d503b619f8d8e81b303b406c8231068e4c5c41d8b650fb22f5c298897281b32b444a280d915d53ab62b080889ccf02241b487f302f63a8c1d78d410e4a1c6c39382e30e5e35442b08ded0042140c2e0849d1e6a177271fc33f06d2289c6ccc19907711f1e11889448c9f1d743ab875b0eaa00ec560918a80c300ec3e38e7503ee018231fc72f1b32013c16a81cb0a4618fc32782269b3308a4324821e9b1f1a2c5b44d39a77e466c78b4b699a82089415981f494b710449bb49e98eaa1d5c5bd875d0e2a1c7c2e78c870abe05e40b547738eaa517c3b986e31c7d25ae29f94488fc3447422491148f7b3f9c08a8ebc8d8f1d542fb8523a25a148c01446b18fc23d1a32bcf6b20e6094483f451f89a22d0c539451d804a105a288d10d1e42043c84e40eb83063662044c08906d20cfc2b7819b0b32267c2b680eb02f605a2076cef713b9022619f808881cb514476540138026198a044c56d06d2474c2b6836901ca1ef436383690ada03940e5851d01da47fc288808916d217f428f853f06c5147e63786af258e29fa28ed1ff079e2da2076c1f703960da407291ff0d8e02243aa856d0e5e03b45b48025079a147428f82b10e9a0f4a28fc56d01121b1c07281f706d2072c8ff8b69079a14742fe8c730dca1ac228ec3691f1a1472076c0e50ada14fc36a40e58d8e1444044856d06d20394a3a8d4105c6089439382b324be03b45b481f50cae1f7424b850314e5039636380890eaa15b41b4872f03ae072c4b5822713d24b1436a82af01ca119c28f872906220eda4f4c6c712d6089c0e581d7011214442b683690a3e2da44f486578bee1d5439783df016e195c9ef82b10d9a1ac24b5c08912d60da42b681cb03ae2da436389e98fba125c281937692d707dc97c81cb03ae1b1c28880890ada0da44b5851f16d217f41ef843b0bfa0f7c1b4850313d21d9c2b78199199617724f4c72f14b61abc4f482b104852df699e838b15df05e418b496b8d6a4f5a288c1d30a211b1e2b686c706d214fc76f82e28f7b14fc17146c7811215b44b58e6707961a2c1b48d4105660b8c0768b690e361c9c3f987550ade14f457786b70d8e090c9d983df0d36198a363c2032425147629f82de811315b41b480890ade16543638d4105c61c8415980ed15de2da428e83fb1e4e1afa28ec6e30ade1b1c2b68d410f7a14745be8b870fba0894392871b0cc61a2c75684a097cb1e045dfc779065e2aca5bec51d0f7a1b1c2b7856d0b2a35043908aef044a0da404482e301da1c9c1598b690e4a0f7c7898f0c96b31de45c047cb89a6397c53b451d8f7a1b1c2b7856d0b2a35043908aef044a022415987f3049251d40e885db16b21f7421d864300222d7492f92e50a3a2f94089811b208640ec347904a8f7b15b42b786c71a8216543908aef06d20b8c076872501121ef490982030c4a1f2a3dec56d0ade1b1c6a085950e422bbc04482b30fe60924a3a81d106d2176c2e783bf077205ec0fa82e10406491400886bf24be1b8c25d87bc96df3f144d54b5d9b1e2ac259bd3b11de526ee08989599a72256456789bb16de08c409490329657397c5be486996da2e0c2d78b6e8d8f15b436380890ade014c2ca83690a7e0b7c39090bf10d22bbc1ff86be8d8f0da4044856f0ada165492d80ed1cce1b1c0ec8b2b0d9216ec57787cb8f963c32595c3690ada15bc2ca925b01da07643638e6701122cac11393910fba3c347378aee96570da40fb92128f971f749bb46c78ada1b1c0e88e6706d215bc2ca925b0a7202242ed85cf077e07dc93381d90f9610ec36486e10b762bbc35f84bb23362efc8ad47cb86d215bc1dc856d03a2165492d80e500224a4c3719417071a32dc92f87bd8f7a49cc4d547bda336473c97246c79cce15b41b4856f0b2a496c0448b57269207641b485950b8e1cbc5ae87dd09a61afc6cb8aef166e4cfc2dd87930f96))) (q (ReplayFast.packedGroup 6 0x51ec1e585f10d612e5e1d4931b02f216fc9224a938d661d54395927107962a4c1508b9586d629c413d4b8f8f024b7c98b8a1716e92a4e35985f107961e94549947b067a2e1c9dc8140970f06644ff4a0d8a0645ba3d2c0110f4a282e1978781252125161b689448f4b1e943c094d0827304e49e747a5944e2dbc2cc872b0f4a1aec5068a0b189a4ff492b803b14db1b8c50fc2a10121282e3d28a0b16dd28365ca87a58f022e1c5b78a6d172e31340cd836d16ca1ce43a988d700221e943bc888b1052166460c8be917023474069856102d24d349cc47a5943e28345208a390f4a158450e4b8796de52c46264a6d96de2e5c626819b16ca1ce43a988d7111621dc2cc8a6d0f0231341b693170ef24b9497b8b8717d129b65b280110e721d4c5cb8b6f189a0db40cd8b8f0b32235c3c088391e3620e44148d1d01a605a40918a6d26762a3c60c823113c52e5e3598b6f0e561d549388c4c972b2dbc1b98df8971f289c0cd859906da34f409e93e6970f4eec7ab928696ef03745bacd8926021d4a1b7cad906dd2dce0798a1700052dbe5b2832980221e04624877925be261455983290ea6235c4148d1e93330ecc3ed821e86cb0d9411f8bf69197232c0268c66845f0684117498b84aa3e5a48fc98b123e4b9c4cc4b6da37237625b4c475255d182e30586fd16492ce63bc8b3896cb199495180e696b316342c34b5796d601e44de4b398f022e9459292f696571d549fb4af78b22059a577c07916fd2b6e6e193bc84cf012c13346838d062b6a3c3c78717dd073e89781ce95bb16549774aa7938a01e45b64a91893235ba52dc66512f6039a510c4fd0939283e376942493d350745b3477fa38e3c7c8de42f785ee1dfa4ddc1ef028116a62d48b7e8c7f18fc600436986d200a24b0c9bd16d601e44b049b79c0238224b2c5670d9125663b5938292a74a849d3489b9f9a3fa23f9caef06b10da6294836888c3119c23080288fcf2a7c3368a9a8fc7159c62c41d98d6a07623e5c24506ad0d762fb8c0b2446196a1abc35702f60d723dec5cf0bb606123d1cbcd01fe2ad2072c7bd01ca3ac235fc17903024912356c5f718de1aba31fcaeb046227422fcc5290b0d0ace77082b321f1126e09e85930a4e126c2c541cb9672072a2ebcb9f24da2b421fcc3f925e62e5224ac5fd08c3344c3f343f9974a2e6c5d0436989360f7a199cba30d8a2e9a17bc2f706662e421b1cb9717450cfe121899086670f8c1f38b7685ef0f941f38b6a83af075c96642eb89fa1ad492042e381fe2f2216fc75508c10ad63ab8bce8023004462842b3888a43ea0ecc75511ed075e609866d0ce62ff20e8d37117b10506121937480230da419f8a2700c21cbc0088af71c861b5417182df06c6075c3908565068e42fc4a281d1010e050415981d907ee125427e84d308fe0fe41bb87a313d20cca0ecc6bf0eda175c0ec42b38e4a1c6c21786872789050619f80111c860da451382e303ae1cbc36a836305be1c844a2806115ee0d1c2b281d1217e0ad43938d510282126c65b414182820acc94b82eb03b10ace0ec81d3830e074a0ecc3bf041a0432008c33f144e00441558369067e00440ec82b305aa490c1c780e083b30d1c51341d38f0217e2070c3b703ee0c5a008c2b303ae07640e98369067e289c397801101c2267c993817f03ee083c106863f11361b8c38a85bb05ee1f4ca0f80e7259a2a9c556463f867e0da43978755128900461598369067e0044106919085d7061c2b285d10bae0bac2c3877b06673f1419945f98ef22bec4c28be90fc62e92199cba3156233d44c142eb979a2e0c6048ba71aca261a008c2b303ae289c1a380f101820bac19f863f0566083c0eb8a27068e03c406280c103b20da419f8061002217e4356858706651ab62b280250baa165c149843d08f917e62e88cca866701841b480f101820b5492181990aca0ee42ee83770665004615981d7144e0d1c07880c106d2074c19f8b5705aa490c2fc8377075e060c008858d12c9004651380610aca0cfc1078c73004a0d1c0ec81d30f9617743b38597093a0a4c4a186ad00211f2e2b2833389fa11a419945f986d20fe60cc93aa868f159c03042b3944e0da4030833f0e5e2dcc390871b0e4a159c4a28ded00ce0d1c15082b2868f0da44a98061067e34948c042b3867e0da44a98a270fe601843978b730e4a0acc2b3871b0e4225146f68067136e074412180490042475c1fc80d31c7e0ddc0bd83af03060d1c5b486e50cca11d42ee8b870b2e31042508e5f13762e0c3bd85f8868f0cfc1b4895303a21cbc51387f316e61c844a280610ace0fe43438225141e117432a85dd170e0d1c60785970023004497287cb12b2397c07f8b6c941f1c9c23e84fd0baa161c199c34b06662dbc4f4d3170ef62fac55a898715ba2bf2199c78116b24df498b87790ea20fa457d833321a51e8e55492e50f024c5c3bc929b26fa288455987a315f526ee5548781262e1de45df937d164a2e024dbc56500c1251699382a11137267c0cd859924e205ec0c1816b1aee13342ee483b8e4a1c6ca2648118eaa1b74048820f041a16ea3f3c49713211e8e2f187e68d8f11c423782268c7f0da48c845f996fe3014608889b174516a61f48ba28b4704d4175434ba3363c5c880810f21210d1e2fb8c4085d70e3494242dd8b521e8c7eb85a31799) (q (ReplayFast.packedGroup 6 0x7642b3893b0b3e24ac48f8bcb118e4cd421a87190e461b8c4974945a4e201a44a2878f04321dca48fc701144e1584399870106521cb41978e8901a60db40ec875311ae2274414891f1a0e1e04a578779285924ae3808a270ac20ca4396832f06da159c3018c5912761a2c4a2892b179650cc21c8dcd099a29ca4a2d27100d216ea495ca270e020ca4396832f1d121d6c4a280d312ae180c1b681d90ace1a2c36e85610e9a1ccc62c85390ea64f5439488d71e4a247c21c892a92af180c1978a270e020ca41b681d90ace1a2c36e85610e9a1ccc3968e8918b21c8c38e8bfb244e231c9ea894501a61d4c46b891f125724ac1bb945f042e349c539492b86521c04396832f1d121ccc4958752927703a4041492f83e2198a495c78111aa20cc46b8829295e3ae44f789f71439247e51c8eb9246a2692483c0c1176921ee23784751c951f9e38a8d2c8e031c045134739817e4f9a380c329065e167c38080850d7a066c1b68bd126111c06970870111ae3ae494d47018ef21d4c39c870113391f8e4f68f57139d0cbe1978a26848304f42c98ad71ba60902197c7e70fc60a8419747e38fc61f9e2b38ab68fc70ca407e875182fa5062197c32928be060ca0c4329989a004419783290ce619dc073875118b2289c1b5824d0d6a1d541ca84a70b8e165c50684fd0eda03cc50b8ccf054232e4059829f28d213ea3a8c751065219cc5fa4751865219dc3f183290ce61de44c287511482278c5f4887b17491d460738673065e2c9c7de8a408e030704380432f80220cbc97b434d869a341a197c32f0ea2289c3f38907065e19cc07681bd0ef22acc9ac882f10aa4cb448f9316920f0cbc3398b94865f3134505832e914b013c48380ee865f1de4970832f144d20361548a54865f0cbc07681bd11491f9e3bc87e70ce626123f3c7e7066a20343f348b5a8364d62406c0ed037a2034153873928360b1a406c78112751f9e3c0892a8a670fa429947a58bee4c12076c0ed189917d629287e681db289c2fa947501da182e19a92e081db03b44ab4489830228f2076c0ed0bea033c2448567101912262fa833d28ea023497087790f024bdc94d88b5130903b607685f50a4a51d430582a10aca1e9434384888f4b1d0459c460b8f4a182a076c5f5067a1494a3a80cf01da203619e82a1151a0e2c4068ed5043d20361508a5300d23bec138801f049503b630580cf082203cc3bc81031fda40145ba81c101da26c2305c77914362844305892e8beb00442fa880d12ae247e33b87e2901b247c067897d12ea1e04406497d8bea247c4b8c6731f7a19cc763491f923e255e0679488923f17d433b8f288beb033c2fa85610022247c3c089eb1502506c4b8491f8bea0cbe3c08011123e28345ca832f18921d4c46b889d105225f46c689570ace2dda4abca751a3e255a4bec97d1a3e2aaa5cac0111d8d27de7ac89f6923f0cbc6248ec727820cbc4148eb9123d2dde1f28c58962f004497047a58f021de45d28b81130a278c1f487a48beb004450585f4865f0cbc948497192e228b468f8a9e8beb033c0088ab70be91d160cc83ba8bf3164c2fc458f8b1e2c5a373c5430e89120e3b58de4801b1d543ac839303e61b9c0068201040616ec0738377181a120a5b9c0111d0923d600888f486ab4acc1aa48ef851e23ba3d0c4430f412bd60588af496db1d5c9a74b0d89be2fc22fac7790bea2e4a0ddc54100aa06ea4bac7811459229698b82c307d21844452883112e92ade3c08c491671283639687550d6e4f424bac103059d1e9606e8e7c8d630fa430845f592ea2ddc518455f8f02285a2abcb0b02c9148e58687528903143ca2740d18e9616342ab80d0819f033c626426b8e463f2c4aa40cf8f4a0e3c06787a5067a267c51340cf944e033c2b38480819f033c3d29485144d03f60cd859906da52b2067c7a5019e0cf434281f304d5033e06782a1144e1ac43d284810ac228343f98b650e821de407e8781156e51e2240c7a500222d943c09479262e285c19a8b74819f1e940678a0d0d0a12020e9c52300521c9c219855e819f033c3d281d3144d033e06786b10f4a2db435d836b04f6294c1398b7325ae17d25b9c6bb06d609ec1c5833d013e0ef453890bd28552db65138a0d019e1ac43d2801116ca15843a087f30f021de44c28a41156f2bec19a906a95270e2c12540cf819e289a3f9c2b706c20e2c4ad92250fe5283619e87a48beb0cf410f40cf8f4a033c0e9c33d264d033e3d280cf0ed22e5c19e83bf03a628342b640cf95261ac43d286290c4e1c9438b85f516da033c1b5824b04e5033e2b6808d1526189c3d286b10c521c9438b85f516da2dcc00880f3019e2adc19e805504124e525b9ca930d62189c38b858d1b3a05e42b680d18b1a360a067c71701a217040674b6d86c20e2c5b98b6d040e0eda549c01124d62a4c1b685990336517c0bd93e695272a4c35d8b94972f0e2c19e8a7e95272a4c2b64b73856e4dea549cd6127721ac43d28b6516e61da430d8b9704922a4a5cbc2b70f952dce35887a50dba3584008924d27720cf45c38249141a4ff43bc878125ca4a6c97b8a1716e62fa42428c4504aa3e12506c58d14192a4e3c4929a8d631ac4513499986da47da358c6b30eaa1cac2f883cb0f4a2a4c2ca93d10eda365ca3d833d0d6226ec4cc8b970f4a0cf4a3f46b18d66) (ReplayFast.packedGroup 6 0x15ba48ec2031289040e50b81030d9624a2447c06908e65262063c011018d221e0bc8173167d108660686dd252e4b4c16692e52196228a125c377007503463958166818f0344210824b0d7651743448c651906188c38b80c718a1108651380d10646092c210859904ae3142210c0d1049610841918c510c171aec1b582a11ea22e745468df514e224745494421944e092c19180d10b2e095c19bc3350ef6281a19ac337111d095e35d81d50e563d44a31929924ad092e12b88870235031e7a880c70495046e08d8c0481a3182c068411b866a28b2068cc51144e0c8c08d84210aca26c42b0892d01e603449698979252e01e44b1cb6116fd03464d8883d0ac203cc496872b0b2e1ae46cb80d112ea303436e8cdd0eda258c7ee88a325a604a416649758b2e1cac35c8d970be226ec2a4482b9a8a25d208dca270646046c41589ef8ace144c4d8850b925a03cc34489750a1627944c38b8300f225e604680028a171a244ba8bad12f21fcc3bd8bc9147e30445d18af90a16305a4bcc92d01e62cec00192970ef62bbc96940e1a67a0e2c1b0817901c125d627e8f750d7210046729240910f1dec443495b8eaa1acc938442184ae42b208dc56d0646289c15592df144e0c8c4158249011a1654499883d102e30745b389e5179a30544c38b830842035c279807900062b6421c8fa70bb6413c7be811b1d1524ce3958d970d661fca40bc249011a20f43bd8b6313c22f244c18a9518222dfc210807900062b6421c8f41102e303436e8fa8902f17c435993b50281092641e86b9081224cc51b93b50872256c60686dd0492205c3bd8b67179a305493a84212319205e5b189e11792304457c8c170842205a4adc6b908124ed449985f10281142e6f4850b0bd22cc2415c257145e30143bd882a926716543968d970d6a1fca289c7490a264f1a490c5f126e9221e4158a30907b1d24342939b03e61b8c2a48c5512f520ae19a8c08902f08c48c6481383c2521c9bf41678b3e059a26bd40909ad1e9e3a493948e9749ec0a846fd92fe03745cf4113937a0374490411182223b7408990368bc3000c7e682551ff115261c78105062d0f5e19191f48223044408d8eb6869b2b641eb434981ae248212bcc51144e0c8c008899d04ae066c993899f13fe2a04148837706da16640cd92df252e0b340e082a9069a3cfc069943302d201cc091825b107a0d221a6c82d104e0f2441b825b2992273a12bcc51144e0c8c5558256854b04a44e7425786463144008899d04ae1fcc96f82a525be4a5c0e092e5069a0b3479f8231105a209c1e48853106e50949f989330dea1dc460e42cd859a2bf21a6d2df252e070497285e3069a299c166c77b15f1095e008899d25be095c152ca950ef6035c4c3425780220c8c6288a2725be267494b8755054a4c5c12b874903e64ab42fb82cd0d0e197c34381f30e92119422e89ef044a523c3898199071e4eac24487690ed652ea166c1c124be0f9c9998e3b19d22b1212bd31700224b7c4ce929703820c8c2a485e10716256c99e836113fe08ac09183b7030e0a4412b8813102e20ac44387e5059a3d3c38289790c19178698b92df252e07043018a0b03ae1dec57c8c111e7e0aa42f0873b10621c24285866b8aca2f222a4c011133a180c19186c90cd6282c202c74b14090a9600892df252e070430185950ac228743a481f30bee10149ca8727054a0b34416882710921e9c44085490cca25c432f8975272d15263aa874903e617dc9ca87270e5a40ac2b0892b0c06165420280110c2218341f086fd0e06231c56c88ad1ae6087c14884350cc61b040cc838f147a286c1dc848901f61da4a5d84f10df62f247e28548943b159c00886030d922e1c505d2df252e0704505877b15f230442f08a1c94172bf45058c1495570a844a242bb83e6004415d8c35293e0892540c36b1e5929d656c843894ab2b943bd8ae6946f2b645e544058d0e50343a4892b03e60044202921b0052078415d822508e2150250eca3f0af6299a50dc1f3147a122445f81790b0d275e0f987490ace22fc42281990dc60ee4331876913ee229c95088c6869b279460d898714860d3457e49b186da0e3ca5244678e4e4e521b4cb2301d2038c2338368880b1a1c0f9874900ce10149ca82250e4e4dfa15dc2bb017e26c2447c88f147d19ae30186c925be497c4eb81c10cd649a4a1b434d83820d324ebc9b5138a33544eb4a11947e199c51b4a0b8bc2299a335cb67179a3054335926893ef1f749b384d893d327a460a49ef8d0e3f3a4d8c1f326a9269602781e0867f1d242fb892b067d1e963aa87a4933b0044305497d82061dec50b49758ff60f5a4b8d435044a510c02188c692af1c843898fc8928b0664a3f492f87ce0f94580492b857207bc9ca491f826a374a041c417232a020a483c82910721f8a481c08506e6167c5d8890702d523fe7a2877e8e0307840d589028bfb125c6264593a626125e008832e885b164c5a0940287ef125c1fb85fd085919de33184630cb50cbe513832f0cee31642b2856712e10cbe505832906da0cbc380872d11fe1af4513819b1276159c4a248ff865223fc0cd8a2691ff1c043968329065e167c1b68603144e159c48f83e107f6158470b8733286605a43a984cf0246235c938936311fd131e26384c917ba49c248fc701144e1584194832f06da)))) (q (q (ReplayFast.packedGroup 6 0x14de5088a2e882f14dc20b45e18bc2226a0dfc01f037d225682581151f8d211629284970681181630288450896111c7734845a226114c772481795620cbc54f47e1871e1f84008875500691f860cc833d151a0ee43b48105067a101498d9439147a26ea202c75500220cf420280348fab1ad49524113822626323bfc38b06c20cf41dc817126791d0664388948c334a244f643658d7617c452e823f07960d9444888ca8c1708c450989ec8c0b1f8477544b5896a14d22f6c77913f20dfc4f845c5835a3d22066c72924960334a3845a78c7213b46ee451d84fe3a6a285c62b0b4912260b7816b0182527a21cc3fb07be10cc2b741d183a2169c5de42498492110c2288ee4884306ac00881e0876f1b1455a43b398de24e21b7c0dd02523cfc96e8a86867f070419f43498382252a0b3c72b02cd0cfe00889f0865b190c21d431588823ba2188c0b3254e049c12684a7161507462d381d0855712e43024257969e1dec5a94249a20e112c77141ef803a14720e1c3db0939059e35c922082973f94773810b208903861a68438810f015c02e8f0e80cf13bc27691c480ab395c0878445211100d6063833d00de01545be8035087e1a245138567010e019c29280e10282083499380f3076505067a980ce81c30cf4063915b0e560b9411382251e2e31cc8bc87ff25961eac3ca8f9d25f2099c1b68166810f0cf4a628f550c15019e19e89ee806b15b42b7806f00ce01540708c6d067a031c02a80670a4a01bc5be856f0b2a095c41e80e10282456c0ed82e5044e3c5c63991790ffe4b2c3d58087055602347ce8795006a413453a877e806b1654395861f006a276c88040878e561ae40438afe81c316540e1934101c105063a08525067a031c0de81db0c3a4134069875311ae20a4167947881c31cac19e821f019e1ae457180879f222112033c33d00aa119c2b7856d00ce021c6368970810f0cf402a84670ade019c2ca888e80cf0cf4037805508ce2df4063856f0b2a095c0708227044a076c41e82ab010e0924969806715b2050421c836f0dba30342518f1922ba476c7cf91c923a218c466640678b2a1cac23380c7118e187c03340e1867a01bc02a856f0b2a095c155824925a60384107894481c30cf434282ab011a16542338b7d043e03840a08247062905062f886b3028236a40df40e18b2a1cac23380c7118e186c033cf9113b60c5c0bc814a80ab01bc19e81ef03e60154100820903f603840338f53019e0c442b593270c16142a188cf53019e4a8c19e80c70ace100c90d85c5266a31a424480c111cd038610481fb254608040f98dcd173a48942b6833d25462e743f980c7067e1b74606917b065a4a5493a4055867a015407094c7125103862b6833d00de0c442b780e1067e07dc4a2433f819e10244d64311867a15bc155833d00de15bc2ca82571266488c02a81f301c20c440fb92a304920c561b7949d08410c4619e89450add0c26359892081c30cf448e856e80ab01bc19e80c700aa1a242f683090622149480689b1018e0cf434485250ad6245441580cf03ee038463793511a990c4619e89ef0ad50c26a6380558ada07bc037833d018e15bc56e859500aa14940e181db03fa4cd45d78619062a0cfa0e1cf11019d015619e856f05560cf4037856f0b2a095c499922303e62b7421c81ef018e0d240e183090622015411481db0c324cd202ac5950e5607f4788808d00aa184c20794a080ab015499a4349840607dc7d792a3011a1b746068f1923b644dc8e48f9f22f6112c12989b483870cf4037856f0b2a095c499922303e62b7421c81ef072a031c53f83b7077a1f540e1822903b64cbc99a8e950bb638e40a08a950dca26d462e832c838707f449091cd0dba30344708f19233a44dc196917b0692070a3eac1f3067a15bc56e8439018e401c4f4859504ae24cc40b406f867a225c494838f00dd0ece2af929e80df01bc19e87d516fa225c5138395133e2a3444c821b12fa0c5c0bc88bf018e32f4806892b04863ee40c081d70dca402a037c7d5112e289c037838f067a0e544cf831702f222641d9897d1257031c1728ff320063f440c88ffa87670cf418b8b7d18e608946cc8181076625623eac897144e0cf43ea8929936203ca45dc10f19ed1f5619e87d5040225123eac38f0faa149419e899f018e2e3a3eac33d133e07cc063892d1132080c80681d703321b943ea81812015226619e8944912f289c2b3806e8b8b226465d44678e32119a244c6dd0b8a0b7460691d888170cf4546433f9e2e4244085900c80df0e3c0374117822e4b4a130c023003a0782037c56f067a2a344cf8395018e15b42ca892913fe0ef4037862b0e9207cc2448a3d12562d3418c88450bba05e41218503146e275c230833f086a50f4346802b08163acc9e4820f1ee622ec7bc8261013a23fc44b917709d645ca44bc0c705ca1ffc0d288970ffa4cac11e8d37068a3e4c129913091ff454c27591589177031c1728ef31e163b4c0c88efc84c3031c1728261116222ec8db917084c33564779914f236e331a037c33d077a0ee44ff856d151a031c34586c9220223fc0378c6d040222fc4b8406f818e0cf48d9839505ca01bc18b822522b605e413090d5032245e247fc43b0dca471c27691da80df488c8bc828700de3c5c0fb9135006202a4663843b022a23fc80649298332) (q (ReplayFast.packedGroup 6 0x5c82f81091fe61e7405e8043209e454c8a8806922ae0f0c22084df08f60044058915b025e431405d81451f12051c257884b1262040461482b70b921f0455d9149102a1f420a2c01720be04247f980151de6010c05e9151209e455c3ce91530786110400880b1025e431405d806d00d211ec26f805900360adc0a282af11a10ade00b905f02123fcc00a8ef3008602f48a8904f22ae1e748a983c3088202c4034847b22b6137c1069123241e214443785cd09e9006e8ad84a701160934157820d18ee006c891914507d20fac0d1879a855f456c8a482210dee0c4413194568037083463b9123228a00fc30481a300350516036915b2292088437b831109ee09f44369145259206ac13188f9048504be06080ef01ea050c0ab852d1f1204062578eba802f05e400a8ef3002e0604080801d00d211948a9805d08ee455c26f80b108f6456c21f8025004602f48a890c51fe602e40a291590b92212c7c4812f00da0ddc8f688652292451412f8edb208e090a080c0bd22a243147f980b9028a01b40c3818122b2040421f847708f611948ab915b22a623fc05885c900ba212c7c48041055e041c0bf8467229e47b44329149228a083476d8c77224631a480b859f0c1217740e842af887e05142a181e910b64c343f7886f05e22d12080c18122b23fcc05e9151007a43140a2818718da3734034801122463e240b2802101461edc8aa810122b6086c8a488b9025f05fc8a74101a24606048a886090202041c3ee846722a604fc22183cb12a1040601e85430ab6454c47f83c30886250449290a4817b11cc2388047288608344334017830200547798011017e527c8ac9245017e005477980430022527c0348563020e11ec2b3915b0a4a0b7200ac18700be045479d8ff3017e20f48ac8017002a156c4d781790f4e431447e949b087645448aa845d0aee12348ab4015802e017c0c3883d22b204547f98f3b017e02a48a982af218a005405e852d0a7e49148a88d5900660f0c00880ef15b201247c481470f6e3aec8aa84a7093902f600880f2802b00440bf9455028643148ac80bf0152017c0c3889722a235640198015020e0b9445f8319202e1cc405e930b27c215ac2b68f89167e29bc3db849d22a902f68a983c30066050c0bf914f218a23fc8ac80a900ae061c296853d017a3e240b582c50f6e3aec1b9812f22aa129ca5440bd8a5a050c0bf914f22a602a402b805f020215140978939078600cc0bf914f00da02a402b82b7084a02f43d68064817b06ac891819f004e0f0c8a7806d030e200c3c883ed07e202f425386070c12127463f863b22aa45241de89d8856f215c986880326220fb414084a718fe4522080d153006602a415b401580be35648a8914f218a23fc8a980bf00ae367c6d085430aa215741628f890092005459581b902010ade53189408563129c07642af80be061c0bc8f3a802f017c0c3883d22b204547f98f3b017e02a4393871b0e4a005c7c4802d07120b9418582b705720abc8a7889722a20fdc21c915311fe0ac40bc90c4856300b48ac80a9028e1edc8aa8123229e00b48ac80570562124c097d145236e04ba249c06b04860ba4126915d00f60a3c9904439817e367c6d0855b02f243140a387b722aa0f54a4d87dd115a19dc89182e9221245121fbc0bf112e4544016805f087e35642ad87dd086a05e48aa8ad9218a050c3db4389802e3e2402f8187107a04547f98f3b017e02a40bf8179292226bc862854322a623fc0a382b11ab2014429f82d5802203d2158d0c5229e4564162915100a214fc07a82d5056242fc89183c1079e44242119155228a215c2bb890110c61a3424942c58786108c42f87b50f2906de392871b0a7e475a00bc7250e36017c0c3883d022a3fcc79d80bf0152015c6cf8da1009205fc0bc90c5058a52444d780171bda14fc2b18d5924bd005e47f91530a8601b48a780490e4a1c9c0a18015036e00a41e0801708464c349888281051e45248ae8c7f04be0a8c122899f0d4a0fdc2b884390dc9005e21f8b371ab213242814015a2a601b48a291b710ca48ac5578017002a4c3440788af0846093459b8e8f1ab10b160bc90c500da05fc8a7804922b202fc17282b705720abc5d7810501de03d41e081430bf214fc49c9145236e0d140978ad30aee45541ea915311fe3564655412f868a01b4162834500da04bc1c487df0b6524e6121825f04c6087a425c4af109624c2464c46522a521ee4538f4d25d521361968226907b060479d46bb99b2335c3b6445b88b64d0a327c33d107905b60b6822b1191188e1fe94c3158d0e4e7aa800d18a20dac0b392bf0ae102463c0895e801b1c7c3aa87150e3a1c8441081d50c461b7448e8ac10e421c543ac8a1f01220e4c006821925b5176635d872b06e6167c04285d91f9248b44ab87e70e3a2f740ea891c8bb3167c1b9872b05be193c2ec8027004a00842ed8fbe8bb3193c1b986bb0e5621342ec817527dd213604286bb1a52193c1b986bb0e5647dc535464f909a02143958fc902ea2b7c32783fd10f6141a426c84d14a2100428349338e56256a495c33d150124a69e98a60924f30543bd8c1092432d547a5491d8e56189c3ad872891cf249c2fe892c91c348649ba48cb8c3a104244dc7430e762ad242cc0c710b122662c1849c8f6f0f142568c390f6e01f244bc53f1769) (ReplayFast.packedGroup 6 0x249a244d0411dc6042c7f143d787ae4812239c5391159119e33e87b2887328e40738d06882f0044244439d804e47ec122426d84da0584950434180220d02124c24907390f461e88416885310143f9432581920c920e9c74703a508d621f851e846700c49b2851c80ef07541c980ce80eb121409489ed105a209c4178853110a20dc3f2921f0afa2a3c0a787030a2a145c119823500ee01d434884ef0f31100e15481c1268620b44138853106e33fc3b8941287ef0a841b5838b15d10fd61538cc31a390fc623a868a87df2a9c4b443ed98be0fae72c84451c8d029e053884a8707031406d8525173101ae79b8f2b1e123ce47498f031df213ac0358382878b00b40198fa2873b445488684451dd50ade15b899a87230dac5e343898806296a1b2c51b0b0e2c8c9c09318867f165c54e42398472069a19bc17302fe0eea197cb5700f2279a193c32709ce13bc9004327a3fa13a4905432585fe041a18cc1091d850c5e225845123d10c3e88d8f33021e42ba185c96d25d201e443442f5a22e0e6c8f142f1858a0dd2177d2450ad90ba61c68dfc85ab429c88a810f1e550b161c8937885730e348f942b7867e2a82157c01125bd0ab6079810c851f004451242798a7a0352134d49127b63c0211cc0c7092e27aa110cd491bd1077657f840904d5071e49694b6836f00444ce81b7064e28fc4ce81b7064e4bea0dbc0c7133a2d72020c16b1ba601020d3c011066d06766e6848882db028c05290f482bf07541b2415d8e565302097c0c7065e0c92092c0490182055c07741018b3e0dcc042816d04f103c6013802103c103165148536817b02ac11c80310739026e5258f1880e32e245c5406d82f206049ed858680bb4144776810f21c501464788794808b1cd444d404398c2249a020c4cd127e022a01ec6a5048d006e1b98bc6803301c426e84a92479005e05f804305a9005600c8f8900363bcc00b9157002a439c0bb817322b2417c01e843f08ba11a48a988ff22a2151c162403d802a439c00b809522ad006e00b9157002a439c23b809480330054873803d02b63fcc00d8018807b006c7798057002e455c5849151002a439c6d0817102ee05d40b990c522b2453c82f806d02163fcc13490bd2292129c25e80ab050245541e284e7175630e200dc017138e455a00bc03d0036005c00a90e702ea05cc18b80411b9a294c98e85671eaa004447380f31fe501060229153002a439c0b9905f02ee45642a3801b002e13c46d08ef3166e042c7f990bd139224dc07985670ac214ba01ec01b008a454c02e8017002a439c0ce817102ee05d41ca90c522b2453c036803d263a25dc1268fad229100f60229153002a439c00d817320be05dc8ac854702e243140368175229e067426f805d002e13c46d08ef3166e02b40858ff3217a280c253914915da0a048ae93110dca4c34214401b802e0054873815b1fe6006c00cc0191de5006e022915300ba005c00a90e702b63fcc0e3905f017a45441e1804102aa43140368dcd087e137c23d80b9003600f48ad815d02be050c5a3817522b2453c2a381e910ae216c96488030f22494c612812d1292483c1f785e7055a24242ba81a705ea1c22022c017008a11946e64045802e13c400a90e71b3e3684779804500a23fcc85e89c90d7a026c260912081372724024815b217a29e4187853d113e4be44a340519de6005400c90e6808b005c00a90e71b3e368402283cd02b6272422b88a70a7e06dc8ca854f01e649440ee4017802a439c6cf8da1002e45440e3905f02ea0adc779810b1fe6014429f809b079a115c453919524aa10dc2a785ef17f2030c44b409b802e45440e382b71de6417c0858ff30a7e00548738171218a02ec0ba914f02ee45640808f89014e01ac2789153166e151c1579155079e03142379195288214bc3098c9919361a3409291450d4a4574991828f0eea2d6c04d8b49167a18dc31982ef0aea34ca062cf89002a439c0b890c502ee45648a982b709e22cdc0e3905f0a8e0abc8aa801722a23bcc0858ff30a7e014405d8175229e04bc0808059014e01ac8ad8221018a050c0ca886505464bd48a240c5a29e431407980f11c0a461494280c5027e0ba4346812522890ade00b87db22a10abe2558af28443457431786eb11dd071e00a817321cd052605f8896825f005c8a887db025d05160538eb500f904be00b9151044e087c30e8ef30022005487386c71e8a01167f980198216071a00bcf89014e12bc00b843f0882113c22691531de6456c10a80690436448c010914904aa3cbc91d87bf22ba208c141927e802f3e2400b8ef3095e00e4053801521ce04043268dc90f6a205471540179f12005c01080450086448c7f9814522b618242578039025e1fdc428920f00320fd2097c01521ce1eec4988149025d071e0b9905e828b12bc01c80a708f6086c8a48f2f0f761f049868851102a34ac8ae923b22a6137c1f681e909ea14b42a185c70ad1005e034847b002a439c8ad8069002e04047c4820d224612bc0a28851241e0f0c4644145895e029c43786f309ed006600c80db038d005e8ad80111f12005487391490442005c097c1712189005e37b84af014e0054873801709ee0406270817722b1005e2578039014e21bc43688510f7224c403f8143029209341288ff3228a03cc210852d0c060fd200ac0151de6))) (q (ReplayFast.packedGroup 6 0x8243248ecd089242a20ecc6870646078ca4a41af836e069c84286872126081c109821d20ce416c766890502c1069e10c81b72125058e319863109be39120b0d0b902c2138427384eb216a42c48548475168618ac2d28eb31ee1058631990b904fe02ac0188057155e21cc66389c30fd210fc28e82e5068200441ca92a90f2e09347b88163254227240928143209606140b08b452169058e44a8199032a15bc2b88cd11ef602320b0c3a702fe345400581430a763dc40b18041297904d65c88bd7145e4a04550410186da0e3409a82e902d205aca368c7f1e6101860cd836d0b324abc0308af90b464b540d3856710d604d4020406180c2069c33940618ac230749578061020205840b6c5670a0505860cd836d0b32058457c838d026a061499e949102d105860db8bc903360db42cc81a725aa058436a81691562048c1bf946682c3066c1b6859901a6055c0d7899f067209a40c241019792066c1b6859902de101c06981af133e0c8c080816d02c2285496a887528ea20cc3fc8ab08203159c0804061983a4abc0cd836d0b3213f4030856d25aa06dc49d806903b205bc06a80d302465214570837f1561076675984cd154a3e6c7e287cc834f2e8c06d816d97460b0c0cd836d03b2267c191816d15f252144f68df11562209c5f38837034e48bc60e416d974607640b68bc90586066c1b6823517ce4a1c3ec8249111a2ac499e8fc5024649e2124c99f06464a0211ac13d034d07660d7838d15f106be1bb816d179206bc96a8347036e058443a88331eb20e3c55841af86ee05b45e4819b06da1664a428ab1036e15a20d3cb410b324f9a0b6c561174615940b68af90aaa2f9c943887f10624ebc03092d5036e3474558416d8aca018496a81b70ac22e8c6f885c317cd05865e48b71174505664c1897f0d8a261a080c19b0b321d4406a40e1941e182a04dc33d0851021e069810080d70d849c640678426019c16d8a0112f603cc2b38ad90bde07e49d2406785b603cc2ca81d5037e013c90d806716a2159c07780c115b208441098323037a034c500856112f603842c784a324be01ac49380870cde278460b8be716fe260c2428079062e3a32043c0d3037a0c8c16d8067140203cc2b0821312f6013c07780c115b2163c0ea806b0b2a159c070821124be29cc2e781bf24362d441b886dd181a0c2c7d5406b94b61e0496a8ca128360b3a033c2db01e6159c2ca821104261ae4261840900ce08d492f406785b6013c2e784fd2682165c10981f900aa019c03580f3146e06fc50083650e5a14e426188130b6e09bc35e83410f4a4e9a035c06709fa4d0410981f900aa0b6c2e785db0b2e01ac0b08085099a059c04392ce80d707e4109809b0d6a01aa04dc21305b6021c04d88f717a1026e16d804f0eca0db41b9834103c21d2433b85ef018630d2043c21305b6013c0118027035a06bc07a851911ee50f416c406b85b61da435c86bd17a203c47c193a480cf13f49a0821303f2015410582db009e176c2cb8067010e059c7a2808903c203c428f84210046067c0a180f50a5a1cb447b81d905561334443830f09fa4d042ed809b086e173c25386dd05aa01ac1e38159021e3dfc88682491d75056631990652176169c8414089859603cc0428bd0810f28643b2876909fa4d0410981f900aa0b6c2e78597010e0d0493884830cee147a043c4fd04260b6c1368769009e173c2cb80871e8a0784078851f0842008c0d7815901ea491404493a68137181c0b68f7e810f0ff433b84370ada4bb461a40678b9e13f42cb86c907260ff431181670cee10dc241856d25da0d0202ac7550e2a1c742dd8e5b01ce196c60687d2800b165c27e93410022173c2ed84c3072619dc33280050ebe1e3c40893ab034d001631985970b9e13f49a08011072619dc10781fd0c2a1584261843b0d7210249da804f0a72176c39585c7212a09b4178814324e221ac0718159034e00a423080151a261b7404382e500aa0c4c142800516aa019c04d8f07191622c2002cf9f233a45ec8da9103000a435a04dcb550c723c1c1598e4f122246ba02ac633002a184c78382b31aba322c13f80671162015404d40878c660f040d380150ac213f421d9341010e102429685cf0bb6180c2539491189a249c04d83d713563d2c7bc803309de0a341f98803270d0bc635c840904da4f5c1c9867703fa1854261804f0e5628dc06f836501de4e9c06080bf0cfa1a943a6803505e119f63559087275919de20486b90c5225ec0ee83fd06ca254a267c769099e2cfc0b780c1112d19b607387528c6719b495b86328ce7004496a466d8f0218ca31dd1b121fa0e6c8cc4637897a022a293c4a1093e149c5ac4633921a1dec489462f999e32e43788cda8c271b74490414b936e052a303c0a9015e3c22163c2c725a917e624e86ae8beb1adc3aa8e348be70b1c51142578c12095a2f3c5f31571173665e8cbf0ed916ce39e86e7179915d69ed83250e5115a67ac8907106915169f78dfd17fd14f61b0817f06b514de3bd8bc0869b0d3421a452f94e60864719427184e24b5c111451fa7ea492228bc8d710520b3c97044f5802200d2274d09f1e46043c88744c18796084c4bd43638022031406d86c9298e0d8a249c4c10ce6124c7c044c1898217d407f8bb6898319a433685f5092703fc5dc436386c62e345cc448d8ce6) (q (ReplayFast.packedGroup 6 0x1954328862b0ab60c940bc817f08ae118c21f8097013a16840b08b7b264a04fc2c8924500da032c0b982e305ca18ac0f592cb0f560bc47c5825685c745ac8b090eb0a4a04547fa8a15224a182423382f082c31384273800b06161954328862b0ab60c940bc817f012e1a940b093db05ca095c8b0915f228e431c01993e511da210212bc2e504ae43648648033123636ba12bc2e5291e0a8c12b916d22fe463c3be918284af36bc40092cb273a1eac9f291a123ce29848ee41618ab60c9427084e706161684515872d0ec615ac0b985dc816f002c27384eb09c213bc2d08e7723aa4844903830b0ab60f542318179064a095c09f80b7290252440b9902d022a447a049c00b09ce13ac27084ef0b420e5404981611cee42d48ea9211240e0c2c2ad83d5056605e4192846304ae04fc05b94810681095e38c872327b60c1432d4161812605841ca84eb09de025c04e817304ae10fc22e8469239247bc01980650f564b2c0bf82f5235207fc8b3834105ca3a6c16cc20b22810b5627584ef017e045481242578016139c27584ef0b42095c8e883271cda0a162ad83811491095e27584ef0566095c7598fa884af13bc27582b323920e540b9817f04ae0bd410591a884af09348a08255054646a20b0c0930016139c27584ef049a033684990b11a2a42a422e8b43019a416c0b082571d1e218443d8f71256a09540ff908484af42ec82d909f2796095a0b0c1611685033627584ef2152139c858845d0fba153c1ea9255168609340b09093019a082c84240cda17609341878f7104a241dc06684210bde2d7c89340cd80a60c4c84f409389ce13ac27085a105c603340498097049a0b5416c907d20f611741ea8b431ec218ac32a908320ba0c7c7c590691cf24b2c3d5828520f200cc52f4285a0f641f422e87dd07aa12dc0298bd505090c7e83d907d1686195402f822285b3093416c90a108ba0c7c7b48e8f0672415412790710d460e641a3d055212e1894857825788a2095a19cce8f212e11741098313215d0c7e22e8d05049a0954128905520e206ac351824304260ce4029831e867342bc1899096863f0f34504925516090b6612682d9062f0c5c83786a51f161b5c82982551ecd0c5e1268251049e3d9c187905285b311741ea84351ec20c7c3528eb312320c5c18982d9096e014c1d0431f87aa10dc32a805f049a1b5c43082231f160b641898317a0ea09447b742d99eca094483642d580be4224845845d07aa10dc7b08655044d024e06682e30016017c27384eb01260c5c16c82d5232d0b6612682d90d4a3e2c912821e862f05cc0bf863a85b30b641658e4e85b305cc126863702fe008416382d921f50c3e02586368127033417184e709d616840b98093061e05e40bf81df234a477c1cd9110861f1174325855b17f5024e0b9800b09ce0c3c049845d0ab610ec3ee83250ca2356c7094093872a05cc27384eb222243cc18b817302fe13ac88284e7222209340bc834121820b94182926321d243bc12880931efa050c353431782e60d04182943108ea3acc7be821328c2095412890e0861f002c1ca817f09ce13ac04b830f062e0b648d2817f233e0d04182943108ea05e4867862b05ca0c148a589231d66140c3fe8f8f094e1ee452242d987360b648ef4317872a05fc22e82d50ca2156c21a839b063e1f7471689f2861f23040bf84e709d60c3c8d2839b23bd0c3e0bf84eb05b20e7c8cf4093868a024c3ff85b125fe1ff216cc39b049a0b647d086370dae012c3529139049e45f216cc24d04aa094489c8f8b22f9033617184e709d6138404e85a1019a0c3c16c800b03da0c2c8e5430f812e027418791ab02fe47940b9839b22310c3e18782d9a34e05fc8f0839b05b10c3e31583950016017c2ad86550ca2190c32588a70fba10fc187803300ca1eac3d992cb10120c5c18f8226862f0b9418b81eb052a453218fc8eb0ae90c5e17281eb22d6149433f430fa34605fc8ee81730736442a066c395049a41fc84690ab21460a541ea8f6121660c3c315865520c6079c96587ab019a29844539098819b192c328865507aa3d84859800b00be153c21883132132088c684824d1f16033432b8b2d248a30c20f3c1e71cf206848398f8b20ad0c4e228925e861f0f547b090b31a1241fc005824d25d62d0ca4d9099087e15642a78a6106821ecc29288090d02180c30490571f1623d4025865685c70e54171419f80ca1eac96581e71cf2067c3f691748617156ca4d843d1cc200944f989ae85e30194523803322750b8e12682a285b305cc88942d588ba156c3ee8435233237cc0128a4885970f54163c45d132d0ace2ad87dc850b41fc248907a84db0b8c40b406f802233e40374249925a149447342359df23cac31c8f3883b30a1c11e831f070906be5118a4f0be5069e40682c682c318ac0d790b5034e424c10c820704260874842906720b63b3413f81a1161a079c85492cb0f56193484f92bb02c1069e0d790b50d0a1a1c68a8d170022497c0ec8f71034e416c10a8ecd089e112484f90a900a62cd41e886472495069e343925f046a419c31581a1034e421413f81e70ffa27543dc881f1e5e13cc98f41d98d0e497c12481a703b109260d790b50d0a1a1c68a8d170022085402592cf1d9a06b42278449213e42a41e8924e83b306bc85a868724be08d40ec9066846b) (ReplayFast.packedGroup 6 0x90c6bf8ab90d3a0d4423490950a02131416f4097804239341268251049e3e9489e8e8f0bce23d204ac021004e05fc8ef817902e6041c86d911105ca0c148b18115032240748c380f5250a090a036c45d0ab60b1c0128ecf1491004e01e80510016139c27584ef0b42025404c801309d613bc16591c9235201b41a084ef09d60b2c8e4824d02e6445c8d482d50016017c18282ff060e0f6c04b8fa91d660c3c066c4750445025e27784eb2392002c08a8255204a45042398a1480db05cc27782cb09d6472488b8179049a0b5408a902512de3ea412a9141142a09e44624013807a13bc275806d23920144009868d0b42139c00580950132024c04b809d049a0a8c1da83b10756445c15591e30a06141423a84690b8e159484a920d12f605e4192869f21be03f41af918d068a1a9c5648fa900f20de40c9406d89de13ac028803d0b42139c00582cb0129004e27784eb00a200f42d084e7001602541658051007a004c12685a109de13ac273800b012a1b5c8e48fa9231a094412982d92351004e2d084ef09d6139c0058095002609340f6806d019a12940bc8c9b05dd033627784eb0dae3ea40168097087e01943d687b9093e129c03e8173222e051c0bc90de812b47441938e6d08ba0a12009c24d012a004c04cc2cb1cb9025638c8179027e01b60138244802709349128095094a01b439185210026196a036c00b037201b204ac3d507ba198a036c24d048900f6028800b09ce13ac277824d019a0144273824d0b4200f484590a108ba01b483e80950132415412a824f1ed241c474786a307960d1c05bc6430d15026612685a12142139c8458d0504261174283903f0a061ad416f82d70132192c4c886ad06a60d3c3de4099a47210dc4bd80f0812b093422e806d20fa025410990af24ce41c41288f691d1e425c9ec8a610dc241843d5862b1da1025622e824d20aa09541278f6920e23a3c3518245068e009c7b0406d9a0a002c15183b1207e140c10c820b05be2b0c370864b068d00f6028800b09d6093401e8d01211201b483d82a30762086410582ab1b4a140c2828469212a1894735406d849a0c5a01ec0510db2014422e87dd0a9e025402885a1001600f405b86550ca218ac1ea925900da0454824406d805e0144005824d0b420454671903900da026481d406d99c6002c04b824d1cf24b2c3d5806508a241047478f5b00da094481e40b79532270201ec64b0ca20f54126803d19ee3edc22e80c312de1f742a788ad01323d8a036c24d05460ec41d583b504160aac0c286e328c212742c0869b016d00f6126845d007a328c759800300da3ed415183b10556140a036c24d04a209547d98f8b1f6100f622e87dd0c9600f42b08506807b09344b7845d0fba0f5492c806d225612e425d8f1502c202dc352803d24662dec09e824482c3285416d93f4816f093448c82a313262624677406d896e5102028c0930016139c27584e109de025c04e824d0b42014484690ab216a428c1ea806d1f82058405b802d00663dac84c84bf08ae14fca20416187aa3d84684824d29362d0c97585590a9e158c0b080c31eba22b4169905727c203d47b5801f04a61fb48394161a13242cc68486a31b4a1a840ef930720e6039c06088ad20ae26b430486010c7e04f609e8e04816f0f547b090b31a12002c31586510c961954061906303ce4b2c3d58065087e11443ee90991eba0b4c44b406d89c213bc85a84eb2146139c85583d51ec242cc684800b012e027412685a1005e01b408a9045016e18ac32586551eba418c3ee81e7087e246a05bc3d51ec2526c5a192eb1eba369435081df06c639fc30b881b1bad01b606984e109de42d427590a309ce42ac02f809d0b4201b40b8814a80db1c9c1ea9035027e1a948398115208a01b41ea8f6121664bac4bd836280db1a34315865520c6069473c87fd265608f41a28c7a80a3002c27384e1049a0144036855b056610ec21a921123963984328864b13e615d2036c24d00a2002c27584e109de025c2d091c3240e28cc728806d02f2077c0b085510aba35fc04c91c302f243740bf91e123120d140b9911300be0d040088115203e052479885c5227e0cac92f852f234d02663528bc280db394400582e5060a0c0c17f830722ca47841ed8099016e05e403691890d4a0bbc25240b785ca3944005824d0aa24bb46bf8fb917be18f43518da5005646244798ffd097e0f4c7d38253227d02668f0916505ca498c8c4806d82f2064486e405189d613842d080b700da470c519809900a205fc0bc91e121ba0584172830524c645940c8918880a328cc27084eb1ca2002c04b85a10aca01440bc834121ba077c6bf817f23c206cc8b286df0d1a1a948c48f31034a0d1452a85ab03b10146728843f00160b9418282ff24c645946bf91891b4a014423791eb006623ca028c43f00be11f425f80511f4d02660cf8e510132002c0bc81df107635fa04cc5510016017c0bc8305013219141a080c908fa2dcc1e792330a79067e728800b02f2077c0cf9165060a194c2ba419f8d0e078ca188161a92205cc80f8115222501b605b843f09ce138404b809d0ab6115c03691cb23760f54a4d803313be18ac0cf801480db115c2ad843f0016139c2708097013a0c2c31586510c9619540368e6123e245a42ba803305ca2f84032406d89c2139c005830b085e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c32f82d105421d8c396872f033217042ee855b0a0604041d5820b0f7a018c07988e70147083c611810f1951018e371868d0e56497c3b187650e5a1d843978143010604cc11293e109b25184051806308a236047128c8d1b960b1c6d340a3986630dc60f8c2f188e30ec05182c78516234a112c22508a20b1a112c4891896045466241018ec61d9439687610e5e0adc112810117a20c3c35642d198a200dc3878201042e086c9e19341056e43dc6e69432856f1d8c39587650e5a1d8439780f305a50a3e70e8e1508a6310a11cc2491951083e395872d0e5e34441248ca2806f083c58c872b006e1594345420f806e1cac10d8219041e1a2c2a1872f051e08e46bc8c43006211d42378463056d0a3e01b820f04320a84395868b036e35e42b293450aca0a3c0e089cc856f383470a84591c150a3e2b2828e806f0a44395872d0ec21cbc01b8927036e314415b86c9018a0a841b192c105aa0b3c41688490792096c03982d10cce0d241f085a914de289a168c2b7006e0b4216ac72f0e560adc062803718a20a8496081c105a31cac60286c90aca1e1a15bcc51036e00dc3b1872b0eca1cb43b0872f1c3a0eac1da8e371ace0a8419e82d103fe085c15b8db918be0bcc151c1151a221aec05f817902790a3636e8c0d1d010976621810f1a9500de630872b291219a401b81e58dca3a0201bc72d05aa4c5c0f286690e6a2c9433481e51c3a1d8438786c10d524dd4146825f04ba327401b8d90851b19a415141e58e5e031c09784970d96281a01bc0370cd2085c0ff8c5f1b7202841468639034239645a1843f00ca1eac3d692cb0f72079403e82e502860ca2151c2a3092e0cf40638e1c85ab1cb407386dd1d020fe463080e70e5a1d8c39587650ec21cbc97286cf0bd21b0c6038a41025e17f470e81df11ae22744598eb91b1a3bfc5bc89e307c22e040de83a51e863a6435d42d391ce1732168cd9104163872165ce7318be497c51a9237089e391a163cc27271e30ba162ceef21ca043c82c42bd9b9a4d0452c42b38b3e2b8c20481db039a520ca6140a5814a095414b42ab89360af47174285910220cc1538fc301fe0bf431a854a84f301e43a54267a59e2694001423b842608ea12bc75311ae20a43c081a684971acc4bd820f0c4d03560bd80d4847b1a1c9e141a7834e4b8211dc20f077908d677a823483db14dc5e240f98166138407c41eb84ce329431441e7829603943028453088e0c6475441e1a12a38ca0aec82913da034c2cf883906da059ca19819b097e092c3f1400d801a05720efca270f02149406381df19421d4a0efc525018e1de43c0875300224b840ef85611749077e06d8d8883b326a43c089a683871c3c3958ec480eb18cc03a41bb8c660c420dcc633270906d631987a0836718cc4d041af8c662bd20d2c633198d067e319878c832318cc80a41898c6639120b2c6331b7d051e3198c8e824f18cc093413f8c6608ea07cc633155d033631992a6813346f478e91c6812f2c3c0c4896c812b125ca4440938f0606ba028c02d1765012e49e8bea807b036c97e4025804a13bc2709206804b480c271920a803b15449ed40138026094c12a8dc0802735c41288d748017017c27384eb049a16840498051007a004c00e8011001600948e0845d0ab60b1c281832d004e00841fe81e1192a0892012c24d00220a8c165817302fe05e487d89fd022a401c05f896f1f2e035456c80f301de491402784a522661a94129917280170934151821903fe0cf40bc83b1076a002c036841f0e321c2c2ae81072922009402580992221012e155813f0baa141200ec4e709d609342d0804b0596518400e8dcf1bde025c127830f1b09007627585a109ce012c165809501f20bfc182800b28c21b8c3508147003a1a6c3948d7f02f205cc16280cd212a17fc2b740cd849a0cf4005805f00220dd406681651d1e18dc25e830f003e070c111836908ea15b2066c0110a7230d4066856c81f313ac2d084e700960b2c04a800b28c21b8c3508147003a05fc08381730aa2032c39481910ed60b441a08179020e168407c9231028e05fc0b980cb0aa2002c02f824d0a7a1f1416085c50d4e06fc0da83cb0bc206ec473419187760d02065c765077623aa00ec24d003a03240658637012e1ca20a3c719060e15741a08179020e5244012813f0ed60cda09fc4d50b0e15042b58a210ad9025e6488dcf04a237ba04ac24d232e02543528f8b0dae262c8994095a32e09348b98e4f049e0c3c899404b80be012c8e0845d0ab63254426404b801601b402580bf203a05cc08a91108097002c03691a51c9a09340bf91df012a025c0258179064a05cc08390db22220b94182830722c604540c8901d230e2854351913d0e5209542958fa509961622025c00b00da4694726824d0aa2157409f918704a2093c7d2913d00964a2a09fc55d0aa205fc005806d1c9a1a8c0b986cd03720d5494281051c9a15141a0413da7ce03ca04cc1152039025e005806d049a025c2b085630a0d025e0bf91df1c9a002c0bc832502e6041c86d911105ca0c141839163022a064480e91870a724e8a04ac00b00da39340138021012a486c04b8325020e0c1c5ef8b2b0dbd025e0108027243601b4126855d0ac2158c04b91870d462ae41fd8500812b009c005806d1c9a093404a85510aba025c8c386a3048a) (q (ReplayFast.packedGroup 6 0x18c449341938cca0c8c395872d0e5e064c47581d103f20d8c0628201124e083c50a8161018209340f6420f999218c465842018e5e1cac422948883db0e5400c87130eca249ca0281ed1bde18c46cd41ed8e5602ac53087b310460a7c14b8667050209f430c8aea83271494332870f0e1607e432f89270dca3f62036c45d00d902b6036845d00da10fc00780ad032607e400c8dff01563964387870b0cbe36e43f581e483a31c3c38593cc8327084c00740ad801e084c62f406d801e497c10980ad001e084c0c98c5f04261c34396806d1a2215c42ed810f1acd064e007870d00da497c00787630e561d94386872d0e5e15c42ed822502c20224281400f836e003a095c72b0e5a0f3c25b8418801f003c6218e0b00a604ac0fe8e1d02ea3834225846924bd05d6395872d08aa2372095c00f1c16310c02b80191bc602ac395872d0e5e005413f822708d62394465936f1c1a129c25b812b01e23844016824d09ca22da0b5c27f17c2516a007c72b0e5a1cbc100800f03260742007c16b0032378c6218e21001e387453084510f56497c95e8f8708ba3832007cc4302d61cac39681fd002a07b422f868b0ada18ac62180191bc602ac71085430aa6156c70c8cf709de003c703817501b108060b580190eca0e541df81b71bc6310c710818f1c3a07f400a8c9303db00646f180ab1c421cac387870b26ba383421f87ea831f02ac49486da82d706dc00c818f044e05ac6218e0d088a11d492f4193866221641f3894f24bd063e0b5872b0e1e1d8439781fd0352063c967820104c607b435781930dc107b625e946f03a2176c09e418f835207f40b58019031e07b47c581b71bc6310c70e8c851b8a094413e86f51c35080600c8765232107b600c87650ec2518413b41d18e561cb439781d0831f063c0fa81938c5606540db819283a30cc442c83e913f506560db8e1c832700646f18c431c1a38440198fda831f0f843b1876109b21cac06381f31c3a321470884ad159905ae00c872b016e089c32a81a9185a031c70e845d0d9102de395845f016d055e0db8e148257382c2648c848177017c05383ea816300cc0188d80815b0fb4053c0a71fbe313a053c4430896312a050c451089a315a041c1b71c1501ee0db8c42806f497c3b1872b0e5a1d847398c5f0882391c20881ef1596011c26b4019803200dc767401980f606dc00c821903a101ee00c81b70432086c09e4019887e00dc3b1872b0e5a1cbc0ca820103fe082c10b8083003203cc1248cad196232a461180310152043c032820f0f5605fc2b592cb19820a2c8108181199211742ee4019832a080410b808303fe10fc01b87630e5a1d84397814300f630bc00c8179184e4e3c06081570ad6225c60f8a6f0b8e02b4625847d18ae17740538db309ba314a00cc201042e07fc03d8c3700b60654617820b1866020c21f80370ec61cac387870b0e261d94396872f0e2225340b58dd301a64c2c1018c270ad6171c05080ad18ae17742d080b10cbe115c0c18c4b0642311c3048d3105e60a2c53d8a8900322aea058c72b0e5e10f46278631124e07b4292884501fe2a6a056cc370e561c3c385845d0176313a050cc370e561c3c385818f0162315c22e84fd08d2022c627865f18960a843188609163901ee0a181950402085c041820b03fe10fc01b87630e561c3c38587650e5a1cbc0c98d3b1a7e097c1018ce300f634649f3816b004602840568d5f08ba355c05dc65f0c62124c49340a1817600c40d08a470f5608dc965812b05ce0d0c6a783ab06820b94479825d1a8501ee1018ce3006206840a1843f02ae31c43ca80a10f561eb496587b905ce01ec6a7824d1329097e3b18765195205a4085817919c5064e0ca87630eca043c08a819302d205e46514193832a080408780a90286085c041820b03fe10fc01b87650e5a1d84397930b0406339c2b58031148e171c3d587ad0f6208dc3dc87ef032603040ab889701ea31ac5378cfd003e01ec30489310f9e09344c48d091a0a33bc2e7849f14420904121419399d602a40a187630eca1cb439793e702d6337c01180b50256064c1a1839506820b944798cef04bb097c12142038ec61d94396872f02f21ce2041c7630eca1cb43b0872f1ace317c04182a2840306540db8201027b310c6a587630eca1cb43b0872f01b204540bc85cd017e04f2100c1b71c3a00dc387870b0402083400a8d7908ca3834318865f0ec61cac3b2892703da149415b826908e233dc70580ff0c122a6a0cac1b7032a074601b87630e161c4c388817502ee05cc0b8831b1c32161c15b819700c506560ff83b506821c2c389817302ea0c82082c7630eca1d843978c5f1ace045408786bb02923442031c72b05ba164c0e84037836e018c082819500c6314401b870b0e260c741d58e70832b018c0f9803681b3097467b4083821e085c62f406398a200dc39587650e5a0b4403181f703fe080c6bc8c431c3a00c414780d9086610c4283925f0a06066422882b70106382a06cc06318a207fc38587650e220adc0ca80d907710a3e621862b0a860a3c70a925f187a10c470640638e1e00dc11e82d118a21d9403190f703320b4c10c8c430772352c0bf88ba85a70b4401b870f0e16317c32f8d67058f156c080c10f1a21018e01b870f0e5a19949e18571006e314438786650a9a1b8c39593c321a2) (ReplayFast.packedGroup 6 0x210c32a92bd0f6a383481780090511025e315806d001e020421f81b703e207cc39792d500323afc332872b012e028c0538229015621f4421881f0f6a0a648178795049a00bc13340ab887e18ac33d867f0652164c0cb813c814f10fc00c8ebf014e02a633f867b0e5e2112053c87d103e0a741ca83408147362c0fc8e14812f00c4a2d948d0f66070468d40818e561cb492f80a10896114c7288e4111ba1954208895d00a639dc2538c970102362a036c00f0e561cb462b86f700da497c05084471896313c208895d11ba19542538c1f00a6318c619808185062a12036c1f3001e315c37b862b0e5601b4a44872f092e04bc4758c4280db10fc0078c570dee006439587650ec21cbc33f8c0511524af40db8c4303f230cc082857b08ae09ec6278e9f1366314a031c70f0ec2149447080e68053199c246402181da1a34332872b0e161cb439780bd04aa044c9608de11969003e0558665001e0064395870b0e5a1cbc388802124be1b240958229044607cc191802900c6029c32a8571019623ac11285cf01a603cc281838d1a624d7c1ae80e7026a19d40304063801e006405586650e56008411186c903e608a409580cb0e560084055812b0cca003c00c822904461b240f980290ec200643b2872b0e5a1044264827b096e1b240f9925f0ec61c3c39785710ada080471388eb149a19549a5838d0d52092412380e70bc20972014c01902910086055800f00321cac387870b0e261d9439687610e5e1c4422e846900da02b405b80bb0dca18ac010827b04e606c4a308b6d07be036403184fd0aca176c05483bb005205e404080ed1b76025c11c40818ec6080c5a540298ec200643b2827b014606140408133005102a600c87650ec2003c139946102fe003c055872b015252245dd40a980da04140548d53026f182469d41059866182462540a9821e02a46808a691a09028e332872b0e5a1cbc6dd82490145008622e80ad016e02ec372862b001e11a403680ab0cca1d8c387870b0e261d843888021244a37845b680d9020a136409b8504829305fc0654137815a008491180bb0dca02ac332800f0032176c174822903e623aa082d22308ba1d8c3b2806309fa176c045891f0119018e332871100c614945f182dc80c700643b280630452430c19b834081b3006462d8e551bf63f6c73240218176003c3b187650ec2250c94e80130d4e51bc31b85db0042374c09b8a20802700640098c8118ea093c63e40bb816e117405680ab0cca003c00c872b0e1e1c2c3b2872d0ec21cbc32c81d7045202ec13d827324320c041c1830525c603cc092815b030902ee00780ab08ba02b4332870b0e1e196400c872b045202dc0eb87130eca1cb43b0872f0e2202ec35586a92432488c1808383060a0d649718b1302e24c2c079856b0482288205dc0190e56039c91292c1181a380c6ca824f1bbd02de2e78a26815b02ac332800f0032088a055c00f003202ac21f845d08d211d40368e4718be37fc72c945b0f564af40568543084e250431584ed03c902b6055843f08ea317c007846900da00646ff945b0f564af4056872d016e173c2b540b788ba11d472c84691c8e0f0c21f8e7b09d6108c2a3817f1a2102ae0a4925f015a003c00c872b0e5a02ac3458301044607d40138acb086e02ea055c0b703a202b40a481b70256003c3158105015605fc06c40ab825600640f6820702ea02ac151cd47021e33ca055c0ab1a760a3e0878ce6815702ac27784e71b7a39b42d28eb3193d02ae055828f031234fa147c0ab0312097e0878cea820b359c9b58175020102de05681490256003c00c80b70602041205bc0b702fe080212ec72b0e5a27744f089cb137a4fec4e84105a4be0064111825d020a02ea12ec655185a009c21b41d1815a07440a441ed8e16081c0e141d1825607446b1810f02fe34320e8c72d0b9e15c20a4c12b18be30bc87b85cf18b605240dcc20700f505263958c5f0d1618ac0078c33003230fc61b85a50372307c2738eb318a504ae3968e96815b1cb40568c5f08ea0742056c0ad0c560064387870b029207b421f845d08d211d432f8e591c8e37fc1e180ab148e1eac3d992bd104610942758e7b02ee04ac6b342018e5a15c42b685cf218507b639681d18ae2176c00c8765077631420a4c00f0e5e364423a925f03a236142228d8103da339c0a48cad0e5a15c42ed81151a7507b6395872f02163d1465641d188ea1cb40ba8ce7021e3a5c69d41758e5a156c2b640b186662e7a056ca27015a38dc0ba84fd18be176c6b380b1058e10ea058cd6718be003c6c88031016105d60078a27015a317c6c880311c6e00646ff87650bb60eec6b3839b02ea02c608280b082eb1cb4583872b24721174723925f07c624bc581412b803237fc71b87130eca49941be8ddb049a488c0be8358816300646ff82810156396405d8065034a1ecc27684e510463a04734926524c6376a056c72b07e101b60588c4b007e30ca007c70f0e161d84007806d00a605d4095821303f2197c7a3800f00da07e438582130e1e014c0ba865f015a249c36e81939fb24042056c00f00da07e438582130e1e014c0ba865f025602b407386dd1cb236e4740863918c102b638787611e8d01b600780ad00da1994387870b0326313c0fc865f03a230da0c9c1931c7a1994387870b03f2197c6d381d18402))) (q (ReplayFast.packedGroup 6 0x1b6224844f00fa243c10980830e5a2394036407d8092113c21f8009001e0064395872d04461a2c03e80a91b020f340ba919519ce042c656407d8c5609fc224844f00323afc21f8eab0ffa27544e187b900fa3a0c32181751c9233f4271816480fb1cac396872f0822389c2538f2f00fa3324648810b1d3e3404726817f09ba051c714407d8e5a1cbc3958e2708221d8c3b0895d13ee000c2ad810b18d5012600780191bee30fc75f80090092366a02bc72d0e5e03ca024c0490f5a1ee43d58057003201f465c810b19e605fc6f3828b036606046fd407d80321cac396872f261603cc0a18081190200b4498807d1bd6129c19d40818e5a1cbc079801927c2056c05f82a280930064395872d0e5e19346f58049148e1e540328d75190200bc0db8cb91bc6058498580f3010a0cea024c0190c9a37ac3b1872b0e5a1d8421f8449082237bc1e6895d232a27dc65c855b021633ca010c009001e006462b8db11bee362c75f83d91d550026004800f00321cac39780491bee025c73980c500c6020419180a3004207041278c051baa0a5490c833d1641008600c800f00423afc004872b0092025c73986c9087e020419180a3148e1ecc41181f91bee1d9439687610e5e02b413d827324320c041c18e31199e0df404ec0f302b6357a040c00f0092025c00c82291c2a031c0404097840e055a024c0190042002438987650e5e025c0538207013a0934024921924460cf4180830506b202ac6ff8d9104aa3274092817101c902ae00c872b0e5a1cbc0318383015633cc65c810f01e6054c6a340ab8e561cb439786f7180a2cbc2bd8d7d195a0e6c07981531a7501261268207002602ac05b872b0e5a1cbc1b18cad1392012407a8d3b017e0a3a05bc0630e5e1cac062872d0382301437b80b7060a0e0c05d40b780c61cac39780c50382301437b81f500460064395872d0e5e0d8c9f08cb8815700646ff8d91049e376a04ec0a7040e025c00c800f00423afc00487650ec202741ca833d243209cc0568dff1b22376c018827d0346122c757868d103e1fdc0e28497051902760538207012e006400780211d7e002439587650e5a1d8439780ab24320c0418280b700c602b41c1827b01761bdc04e8b2f195a35f41cd8f4302b634ea05dc0190e5a32e46798f4302b6043c6a3409da1fe1ed440a87b3104600c422986f7291a0a7c04e878b204d02de00c800f1d7e015c6ff8d911c6e00c414081911d02498c1658e69087e13740d240ab814e081c04b8019001e00243b2876104e602b4055843f059502ae0538207003200243b28761012e09cc05680ab004102b63958063258102ae00c8dff1b2202ac0f240a7812e006400780211d7e002439582290d1610fc0539219036e378c6bc8dc5015602f4710868d0db9029e395868b087e00640638de31af2029c056824d049e37149119225080a3142056ca470f66208c00c8de3015a1e1414f40a78e561a2c0638d790032378c21f80a7018e02b600c86f91bc5029e52387b5102a1ecc41180310e561cbc96a8c050382523414f809d157d025e0108009001e00640fc8081018e378c0fc81fd018e3874031890f0352006475f86f7014e0934397872b018a06f4387876103ae025c9ba823f0456098c57c8c8506f644a43ca40a78e5630143b1872d0ec21cbca4392cf1c16136c2d440978dba3034710408183f206a40fe800900324b12010c009003206e401081a903f2310c06392c4804300240dc8c5f00c61cac00c8c3f001e315c37b8c0512161cbc06280b30eca1d8461981050af6070413d82731d3e4864629830109ba311c14080cc8013002401081b918bd008600780210c921a1c103925f02ae1124036c1b71c19008600c800f012e0084004862b0eca1d8473980a71d02195472c8a35010206540fc806c814f1c3c38586c10cb202b46c881f90329025e0f880210012003c3b1872b0eca1cb43b0872f014e025c32486551ce63a0414184e30de202b46c8890f03f2521c96789a51c3a0f147238c9d09b61aec08d948d095e0514097832e815b1bc4141872b0e5a02ac21f844f1c8e10444ae84a7150a3272055c0310e5e1bc496a82830e565234a2d81c10f6a301440a87831c1d025e00c800f014e3afc0f88021001218ac395872f012e39cc72c936b146a020426f86c107c2521c5328d910062516c3d587ad257a1fd44d98e691d3e202c6ed8789017a106c0e240978c8a1a1c10381fd24be02a404b8e5d089239da054ced71b15025e92f81570e561cbc22486f1012e3832053c0210012003c395872f18be315c322820703fa318c6218c330de2025e08d812f0af5020651a847d24bd01b613d8d911d3e00c4a2d8e69194e062a010c009001e00646ff8df7187e19246f784490d0e497a004c021003200240fc81b71bc500860108019001230fc0078df708a619943158d7521fe1ecc11488090151008600c8009001e1bcc6fb40098c56003c03680090dda1bdc73b865502ae0c8c00786651ca2112c92f847d00323afc39587650ec207e40518031148e29a43d68e610f720f3c74f8c9704f63cbc0c684a7028636b401093a0801301b4315800f010210fc0db80970506029c0fc80a900323afc31588a910864af43da8065148e00240518d95051219546c240a7812e0a0c315806d001e020421f81b703e638540558e211152) (q (ReplayFast.packedGroup 6 0x43da004c0010e561cb474e400780021cac39680071c2a002c92f8009089a111c7058e9d1c19002600580191bc6000439580091c39002e000800b08f63872005c43f0032378c0038e150166171c000872b0dee11942388e0d1c16137c18684f9002a21bc0fd930d1af209d4304862b00c63012003c00108ee000400c8de30e56001c004c2150d1635e4104862b002a16946e68c84800f000400387c91c15001e3958e1d0d92497c00c84431c1a19544334001800e003c00080490016002437c81151abd0026005802b000e003c00080490012084c01086f51ce500863b187650e5a1d8439786f71ace1aec61a80bf02010026005802b000e003c00080270092002437c80191b62357c6c5823305ca032c0bf810f1a11002e0158001004e0124004800f0e5a1cbc0168db10016333c07980330286056c6c5853b192d002e0188049001e00240168db104fe00ac191801900023afc013872b0e5a1cbc017836300ca39cc3d587b3042608dc96588231b16008411982e50e860d044738395075a050c14b80a51c62325c40382ed02aa34bc05c819f034a04b42f58487001614544dc4031801e00240168db100560004013925f00921c3c396862b047a00840198ccf006215aa019c0191d7e1cac396872f01e605840a1815b049a014464b40318e561cb4397802f02d60b941a0819b11cd00b602486f9000d00ae00780090092009c0038019044e497c34381b71c2a1bc43728e20800f00e4003801916663142003c0390e5e4b5400c800f00023afc013804900121cac3b2872d064600ac13f802d072a0cf41dd829d102e0ddc40f82a70f5e27545238065000e00bc0198ea5273e1d0c413883305f6043c69d8ca91aa64c2c079816112063fc2016c049001e00240138001007200ac13f83230e5e4b5439688eb05ca08cc01683a3165e2c1c0ef80db0cc100b63b1872b0eca1c34396872f1a76084c6b385251db232a49858161049a022470d8ff11aa500ae00c8ebf1b6234fc016802b00ca1ecc41188a11b4623ac181825e805b34fc00c8765077600ac03287b5102a22ac0c18db480571cac396872f005600bc019802d006232c46d38c791ada03d4079812502c2519414940398032003c0008ebf004e0124004872b0e5e00e46288395067a0eb440b807d1b460a0414e881f0f5e1e54032802f00f501f613f829d103e1ebc4ea879500ca001c017807d19820bcc0b98ca280fb1cb439780f302e6056c63582e7191101ee396872f18f201f4658406d8f160a7a028c02d18421e5201cc72f0032003c00080270092002410f8039066a005439792d50ec61d94396876100a201b42e640518e561cb4397804f01ea03cc130815b049a0144642403980323afc92f8395036e385400a827f053a207c3d7864d0d8e382a000c07b1846020c0008c4b0092002461b827f00b6003c62b80b3004e1cb4397930b01e6050c01c8c5b0102318c271807f094e12a42578c53183e127444c93e10ae630ac05a92b881030204013800f000206dc621925f0e1e1c2c3f886e48103009c0078c57001230dc02d804904fe0004625808300f6308c396872f01e600e462d8143036e310c92f80190e56118c2a982230ad605842e385d1049a30bc4888183188d01fe0db8c4300f6308c0418049001230dc13f800f18ae02cc013872b0e5a51ac27b824d10de21c40b089d5104630cc14e851d072a0b944754039828613840d78c2f02b6307c2578039028901ee397808325aa1cb4036ced90ef2014e06d8ba48003003c62b804900021bdc0408c5e80030124036805300f6307c04b8009186e09fc0078c570166009c395872d0532209440a809d0392000425384ab052651c462940018eca00643b0807b004e003c62b8049016601b460f8053012e002461b827f053220743dc8825102a027413b946b00fe34ac26e800118c6314c3159262813b1cbc395872d08da2784253878309f5025e395824d04a2108461d4081804e11bc92f407b80da01ec040800f18ae3a7c62984dd00da01240048c3704fe02cc013872b0e5a1bdca358299094e207c7f8930d079a313c31889b28107003c02486f918ad020674f806d00a61cac3b0872f049a1c04130800f18ae0124396872f036e30d46218c230426317c37b80e71db101b6004802724be0064a1040278092002400780190e561cb421f802718ae30dc0368c4b0106088c619868b034218ac75285a5100a307c42f895d1d3e313c62984df078e0202041c43f0e561cb4013806d1896003c62b936f079a313c223807b80f6317a036c00f004e315c2268c5f00da01ee109807a80db003c0138c570882313c2268c5f0e5610fc345864318c6138c31580490166002461b81891865009e21f80490012003c395872d0e5e01b46d880271c8211140508e511ce61a2c3158157042605d46c58d090b4a325c085810f013a333a03ec15b01e5009e007806d087e1cac396872f082207bc03e8e51089639cc041821326de014c70a802701e23efc07b8119199d020e395800f1ce61a2c315807d1ca200246d880490e5a362c75585a5100a325c42f8e9f1cc20f1c27280818ada150c215407d8e561cb400780091b6201241e6895d26de10dc64b850b1b1501b621f804900121cac396844f0892114c0368db91b4e36ac208895d11ca0e5c2538c791ada36f414186f11509) (ReplayFast.packedGroup 6 0x22d45594047800200f45f280330d7217643bc87812726011c6268c19267e3e6c4cc929d15f608c420680690ddd011e35c8755008e3e6c58c404780021d54204826b03ba176435c925f0ac21304636803f03c20d9c24a82b2807f1a0c21d403d989a00cc01e8be500220db4067859f0d722d943bc878125be289c9c980d10fce489c9148c4915f61c8448e875302ba235a01ecb6f006500e62c88006806f0004938836d133e066c4cc80d5030605ec003934b0bba4d043a04033812a3132018c00124e2066c267402f8002066c474836b0d7a003c7e4808528ca4fc40bd93ab26d100b63628a38805719bc92f402786ce07342ce921b25de4cd458f8139298500962f886b318de17e2003c007114500862b3925e803313cc92f401787ce497a009c0df2669003e000833e80170cf4289864e80130fa43078532800f1de4025400180021cac0108009001600040038211001d001e003800108ca4dac0db87630e561d9439687611c3a0d8c00b85cc801f00042328471087e001c009800f1d01004e003800108ca4dac238847700321cac3968363040a005c0c9862f195a23ec662400f800239647238d91040a22f46dc400b8012001c000805f0ec61cac3b2872d0ec21cbc0db8dcd0ada156c9b586c91d02396470e8211006e413c09586bb02de040a004c009000e0004007800b26d6004c012843f08e206dc51385c70aca1744017802d00621bb4013802b1aa500c600c872b19e637bc249862d124d009e0db802d0002009c67b8d011a1208141868cea804f1cac1b18493004e249c3168e3c805f001c00c8e811a2237fc7398e5900b20a0c70780b309be205409f402d800e000400c8e031cee388472e80b309be08144498dbc805700046af8d571a96137c1e1862d042204dc5ed402780b21bb414180010ec61d94396872f015e06d47288cc909c606ec20b80f2804b001c9b580010e56497c3648e731cb211043ed8e468027173c4e9400b8016003e00480010e5a11942a9856c8013001c000870f0e5a0024007801308ee08042b682050a9a04c2009c761001200043b18765036e33dc23b904f025617340848d4a801f0004004872b08f21a2c31580010012085423c821d0412004a004c0010e56003c004802188f61a2c10e8209042a18ac009c001003206dc6e68d791bc600542d28c848013001c00087630e1e1c2c39680131d9e430c004865b036e15c42ee81f3040a065c15b40098012497c00380190ec21d8c395872d0d922d0c7408dff1ce6391c26886f10395004e0038019000210fc23884651c7a39646f78e5d1a02394401286ed050601640598127095e06ec648400f800210748618ecf08e2003c0db8013083a001c9b58001040a064c0214013800e00647108e151c3a382c6f18283016606d2007c41d0017001c000870b08f608240e140078002001c1088013000211ec00c8477001e1cac003870f08e21c2c23287f106c637fc0058ed90df239ca007c021000e00ac39780010e5a527c0608013002e081400c847708ca11c40078e471bfe36447398db91a2234d472c803f016609fc0d083c309be404a007c70f000e1c2c000801308ee11c423287f1004200ac397872d002e0c8c3958e87018a00b42b590c3004e003a016c70f000e1c2c000801308ee11c423287f1004200ac397872b018a3a1c396801701e60c8c0168027804e00f43eb402d801e361a015c001000e0814009800b0ec61c3c38587650ec21aec23b846508e21fc410789268043001c10e80008027004c92f800b000e000400c87630e561d9439687610e5e08446e6819d04f624b402b81c7195a32e412a821d12e61aea009c00b000e00043b187650e5a1cbc108934100d23734023821d002624b40b8931480271d8400c876504f61d8c39586bb195a32e466280030c1209544e8400b800e000400c87630eca1cb43b0872f0016061c1088779005600849a08dcd043a09ec64e8dff1b221aec12a801280571cb4191800100be1cac3978525108a2e4c5188aa301b604843eb882927f10086000800700161de410e80211cf600ac2328e371cb205fc1d690c31a22151c3c28b10805700041088019043a08146ff8d911b7211dc140805b1ce603e44e1880702e63442013c0010fb600040c3832300be1cac387870b08ee11943f88363024100860bb800a802726fc06d898e8017002c0c0800f800e000400c870b0e26060c90e80ca8017001c00080190ec61d9439687610016003c87b847708ca11ec2b590c30422081400b8cad196232e46548ccf19921aec0578162801f002c87b800f0eca050c005872d000e000400c872b0e1e1c2c23b846508e211ec2b590c30fe205fc1b183bb1c6e37fc6b38dd1073608b43bd8b1a801f0004007847700ae003c005800100321d8c3b2872d0ec21cbc232847b0ad6430c07d8013197232a46698ccf19921aec2e4830d0dee149451188cf152d004e395872d0e5e09246e8807101b6288a007d0f700171cb4003800100321d8c3b287610e5e177423b9341042208741028dcd057a1f6c13d80ed05621364a308013122a32e466286bb195a32c40018609045d001e0db800100321cb46f18007001610fc0078e1d08ee11942388e151c1a382c05986f709be15ac2a181e910ba4c34411886f062a13e425384af190a2c2c126806c801f11ec000400b800e)))) (q (q (ReplayFast.packedGroup 6 0x314404d803d156631240de88b48083004c98b800d162e2674359878118a2010402c809b01ba16345599281000d01063c08c5112662612009c781008200f40de8b17133a31245598db71062236c336800d15f6278c020803d03b606f498b8b170eaa1acc1d9847f189a24cc4c280dd06de001c00980811702023c2418b1480832c5c4ce81df11ae20a43c08afb00a627b201dc99f030605ec95784fd01f9003600694888067165c02c402197da0036020807b0076015c301803301da17f4006807b007600cc076859d00ae0dcc0ef88d7113a0224032807b1652289c6708020806706f4019805700f617d40de806500f60ca429281df11ae227430883e524be159c194852503be235c44e860d0e0a20a400885f28067004407385fd03be235c44e882900650036006806e80f717f498b81df11ae2274292803b00ae313403286b1037a03b40008a2680cb4bdc01dcc5100761d6403d403b807616443ab80570d7a028201dc085162e17f40ef88d7111620e441488d505ca129c02b8007012a021c032803b0a1e178c2f287790f0a26040949279151e273c2bf85ad050e0e1c2478863107d019658b85fd03be235c41480951072015c043806519f21e044b38b170bfa077c46b882901ae27b2032c5fd03be235c4148b17012a27b441c8057010e21dc032925f000e4dcc06b8090812b1de43c08afa810b31443aa807b80ae028c513406580ae021458b85fd03be235c41c8829010e1de43c2807b00ca003455e4085962e17f40ef88d71052015c513808513da1e043bc800f15f50216a638b170586157a041c36d0b3e01fa02bc0572535016e2c2800680af313424b8525018e077c46b8eb9162d011e9228006808300443c0812e80771cdc24040339d4210e2017c3e324bd006e08985d7147603743e386fc801b00341b682a126be00bc00d9260805f0db4150875514da0eea00dc7570eaa0eb4a55400d86da003410682112321003600682a106da4bc2006c7570eaa0db40ea800d00762dec150801b24be00bc95884150f8500be150836d2585006e3ab875509421d743aa8759298e02146b4930f142a4d82006c3ab1ce90006000859900190006000856703360db42cc82a128be0af43b9801a80030db42cc819b0542517c4958011005e00040198411033a0bdc3c9801b81d6016a000c2a128be060c2cc819b002224ac15080010ee6015c041802f06da517c0bf8b690e9e1594371838d04e201cc0bd934b27c6034c003801b012a42b40308869262e0fa402090cd0aee12d200dc02f01060a84a2f819b12560e340008b690b3200443b9805702f6149c02d827104ca1b8c00d80e70ef2125c7298c0280370a84a2f80830dc60e545b4874f0002066c0bf804712561594030877b0f450006a628205042208740cd82a128be05fc495802f01061b8c50f87db002210fc0cd856508ca19743a68001014a42b44938c0d003600a41b1826d0b523eea00dc01b21da042485d40a581ce1de424b801b29662e4a000c001293d010628886ed09d100de4cf8599030605ec01b8041255d028e35e859700b5028650c804e813b0704167405786e6015c5e84087a68627b40de80868003000493b40998002384a04bc001098d02260008bc681070004474408180020ad203fc00105bd01f6000927080f700046e3407180023e42036c0010c7901ae0008ac280cf0004366406580023f22031c0010185017e000899280b7000492b40598002365a02bc00104dd014600089da809f00043b6404b80021ca2024c0010721009660e802515f9011e76490b9216e426c0c79080804b290c60489e5004a306a01fc1c11e79009e78290f1021e41da012c5e313da20b41e482a9038203849f5401ba0363fdc8118fef117a40c2009c0010be22bdc4488a9106a606ac2949492800b0014636803c800b000400d803d002200cc00987550be2289c0ed800501be158429f874d0d0a25ea002c001006600f40028013144e1654008801b007e31340ea86b31b2e0ecc0ed847f0be206f45f2925f0ac21f7401383e10c3a009435f80470b0605c42ee84f101ca19e40d3882d109e1de42588b80808f49142e7817703cd00fe56c8adc804f4cd459181ab0bf1004e5138001007a00cc0e681db00362f940088595004e187430a82130d0a15843c7874d0025009e2ca803d006607340ed80e700362f9400880270ac200fc0339334807f497c1a68098804f1584000803d006631342ca861f1b2e00445f280e7037a1ccc12b4005803600f45f28011006600140e7804f037e1fec07780c1189a102452d81bd03aa130c0358aa904ad001651b859b0812497c4bd821303b607342619335086e38cc0028506803700cc02486b3008e00f4008801b00960db401f861d2716103c1ff859d294e038c0138adb0276009201fc001008e00cc024804b126613fc35985f10eaa167401e8be50022497c4bd9445042603a407182151c6600fc2ad85531eba15640d682c10556074c92e8f4680972c641a0801b00660124023803d17ca004402583ff081e187402894a701c6158401386b30be2497c12184350bf204ec21685cf02ee155c71c4051806600f430e8fd4809700cc01e93dd00661584024897b14b600f40de8be50022255406986850a2e148a00dc0010092167400d404980222f9401e80e7037a1de43c092df1892) (q (ReplayFast.packedGroup 6 0xa9ca0088270f3e02dc045850d0201014633280430542004401885950ace00ac96a80a5012a1cec01f86b30d724b9405e80ab0bd2182c043809b00de3474153882d104e1e7c42985090d22340c23f810300b500fe15080a500224b54021803100b24e2c043824306124b9405e85e90c15005601482a1002200542ca86e5007e02f43aa893310321f8435980f10612017c028942f00b215840118242807f06dc01f8071012e476c8ea86890436186c78c811b237d025e018833d04320ed410b90311e7248542b38561023614fca4884e880e31ae40b6403f854200fc2ca81b700620164123809700fa017c028807123b6403c8bd823b254202ec89b877b1f3e094c052403f8b2a06dc01887551266206435980f100be10244b5900e802b00a40218011036e00c401f89330fc21acc2f880f1061203cc7f09219201a00543449237200e18e4372900e807f00a40db86dd017a00fc3ad80978e3a3f84711403f817a1b7415092e5008600a415781b7007e025c94e80bf80864b942f480bd0062182c06a804325ca02f4150803106c2026c0b380d901d2347441688531a06040a04cc77b011d00fe97285e9054200fa04bc5e9055e0a841488011036e00c4461929d0c1603541b0816701161dec37d809309e20064957868901e640c2045c2a1253a004403080ab022e023403c80da807f20a44598693007e013601889ed05421dec06a8d1d013601ba01fc0310176347404d808e8053010c1508291002206dc075802925be0a8400881b7006200fc026882d013a4a72026c84916f21dec067402992ca03ac0218031009a022c07380c503ae00a40e0809d025a033441683e109fa0f24429825b00e60bac269934725c9022e01892df01d64a740e08ba9013900fe050803f0129013607586c9009a005c98b404d81d64b7c73e929c806300c4008804d12f9019607d805a809b034ca198599033601342ee836d02d2022c03e8065099a1594281408b990e4aaa032c0d3286616640cd804d0bba01f4266836d02d205ec2cc80d3000250cc585819b06da05a40bc804d0bba21e47478031133e0eec0ff82190ada039403287170c4a03ac045809702123b8c3048edc812f3adc3048ec08117034c08a810b0912182481b40658b32066c02685dd08ba034c072943300023a3c018841f25b2010c1b18235126a0454085802120950136069819b0b320db40be81688063034c2b3803101ae1654a19819b06da37340b48179021900c6018801103360192018c03101a6159c008804d00ca231c2ca85dd0e3e50cc7bb8f9a809b00c42ca85dd0022013404b8064809b16540b685dc8063060406985cf0ace158401888c70e321c7c3938099009a052c04584890236049c772408b822a042476081271d8501362b380d30062231c38f85610e4e1c6404c87230b9e00441088dcd286602fc10e8625009a03ac0848113213a42cc09390a6809b18940758113223a443409391148063034c2b3801100623734a1980648063034c00880d7286600c436981090da100c602680010b2a00c4045406580ca02fa06bc2af01ae045a032c77b00f6035c03241338226033a098c1c1253904be07a817b28bd04b604e8d21069100e60828039022205f402d412b801a016a093c44124bd0496222925e8237113c92f411988a6497a089c67524bd001e2c380068223162c00341058932001a081c5bf000d04062de800681fb163400340fb8a42001a07cc757000d0176088805c81ef0b6c28f40978336025a07ac00101f903c62f8824a81df531c92f86650cea2bfc07540a988fe12ca011c023037e3faa040cbf301520dfc04040ed87ca497a042c2a9054e0212058c5e32829001600280b081d700148564025800a0092074c00516b9039e00292c080c3001403040e3800a2582070c00502b1037e00285b281bb00141f740db800a071a06cc00512c5035600282cc819f00142bd40cd800a16a2065c00505ed031e00285d6818700143d140c1800a2b1205fc005152902f60028c0c8177001493a40b9800a2e1205bc005179102d60028a828167001456a40af800a2daa056c00514ed02ae0028b7e8153001453e40a7800a26f2052c00513c1028600289e4812b001460e4093800a2e0a048c0051799023e0028ab4811300145674087800a2be2042c00514ad02060028ad080f700145214077800a266a037c00515610196002898680af00144e24053a11e3472020c005057e4e4c856402d800a2ab41db8ab08043001400880210542014c0588a27005a42b40e081b701b6364c04e925f105a20bc972884910aa341c6f486e90cd500b600280b1005a0a840db804080a700144f089dd0d8a2792020c005181a1b049cd85ef0d0a02c4008802125ca00f401a8d7b15e2153499481f703fe489473182e10d7251047fd93250d1e402201ec00528022d7201ac00525a100b600880db00430014521802d25a9006e3428e630bde076c0fb92f90c4219744fb8916802700148bd801b201d00160028c4c801b146c003400580260034010877f00090086a63800c8027289c0068011002615842b38035001a165419e8525133a1c7c70f888f0f1d004e00680050ace003400280130ac60032009c99d0e660034002802107121d4c46b8829028206f40088092801b004c03b800c8027289c3bc804101ce004c58b899d0f02) (ReplayFast.packedGroup 6 0x9c00880eb003a002c0db803128be37f40c392df01b24a7408b82790139009e075801d005e0cf40058011036e00c401c8027009e17b403d404f805620b441780d9253a045c06a83c90fca01e412c8345029d009e00881b7001600bc19e801d007203ac01892df0056009c416882f01b24a7408b83c90fca01e412c81510306061c0468cb3114a342a01cc03128be0ddc07a812325be009e57080d4803b002c00e818328bd0076017833d01d20074017833d001600440db803100720dac00792df004e00ac1dd882f030e045c92380d48073004400e802f067a16840db8031007200cc96f802b104e20dc0db8031022e03547cc81290a1a143c99d93170ac2024201cc01125be1ad497286b901d6178c0088769003a002c0db8031054e347409888271aaa007c04a873f00721e7c2b0804d8a1a4c5a00fc1130de61bd4a6384fd01e63ffa00ec02f067a16840058011036e03e408080a301be00743b486b90d6a03ac972801f00f6028404a808f01860244153822127d62fcca638112803f4b9407c80a302024b7c00f80398bc606dc018803706ee0eec0c385d31a3a00e4416877108fe2f4a01ccd1d026220bc08b93890fca05441f09406806f06dc3bd92df07ea02da00ec02f067a04042d08011006200cc01b92df01d206dc01588270072012c00e403981be030c0488221262e003401c404b90661fe401dc77b016d00de01b8033002203e42cb804f014604040db80310b9e00ec53c856d080200fa01dc033002200c4937803e806f00bc19e80f90066028c08085a1006211fc08282af25ca037c0db802b105a209c429883711024a7406a8231006e1a5c0618f5f012100de972877b253a0a6c037402f8016060c0bb83bc8057021416440278b2e028c02489f4804300c468e8013071603a200dc82f0fca054400bd29d00f2036200ac02b03b1004e01889ed01a9002e00892df0016168400b82a10026005414881b70062006c68e8827110a06642e0817d0306040c07a83b9011a045c1b08caf01aa04a41bf92790121006e94e80e9255a1f8406a92e50dc6116c9cd81c101d5002e00d8561262e004c06c8031002a006c008856100161594011887f106206dc96f80311a3a0134047400b854200440db8031255a1f84005929d25ca008496f80eb0bc601c2011c02f0a69007e3bd806e803b1dec043401b802e066400d83611105006e00b8013002a0a84008801d03360ebc011801f0ace006a011c1f30e9250a427a401f803a15b400881b70336061c0188171008e4b7c08b943f01a90076009801d0ada16542dc401d802e00540db80310ace1a1c00e82bb197e13d200ec01700260a84008803b0035005e1508013002a0a4400881b7067a07fc10c820b07560ed410b83b1002e00743b3801f0dc61a6434d869d254603ac01185dd0a06159c22e883b0cbe0d5c38c929d00b6006c13492df010a07047e982c517e616bc05c401b811a006a011c0310b4205f408180f506b64b7c04282c9105a209c94e811701aa0f2444281c1025249e406e825a803f00540ff8219076a00743b38017067a004c15080110cba007c0be80f5011a006c2b3834c803f177496c8502803b005c10b81ff043201541d8833d0542004c008807d009e02342ca801b855e036c06e803d01c5005e1d88217041608640ff8013002a0a8400881b7006215842e080170bee4a8c11e84110a06506406580f320363a9c08c9018802f00c4371854d256a17ec2f787cb007d004e00a82a10062165c0cc801b0ac215942e085dd002607fc10c82170762015403f816700d61b8c01080eb0a9a197495a85fb0ab609143e584e9004e005c0634013836e004c03f83b90dc600840bf8f4b209e403a009c0230e8e0a8400881b70ebe0db41b083a90906400c04080130bee00744c885cb2412401400b80ea803b090c033801f003a01a415640138542004437182470042004a011c1f30a91006e0cc80150046006c19e838f09ea1d7c1dc40238332165c1508361071a01fc1dc92830dc607fc10c817d0cba4ad42ee82b909fa0e7421a401b806e06642cb8015054206dc018801b00fe1ad41d883a900a2008ca6384fd262e1f542ee847f020a168455d40238bee1d54008856d00ba086c01182430d56190402f810d27b6041c064804a80bf190403182c10a7201b202ec0eb036e017ca4888a526820d2c099805c80bf400c8068113018202541bf806e80a3130c342882b0ad9006e00885970dc600fc26186850d7220ac00d4037854200440db803106da020c020803703fe086410b805502ce00fa01bc36d033200ec01b403f81d6009496f92e5253a100c06a402b80f20222014c50f0509005615081b70052005402f802b055e014494e402b8cca010c2cb803f00563d4c2008a6f11be4be2028c0d905420054332805f005207ac00881b700a2022c3ac807d01b601e408b408b85420054332805f00524e2c0db80430062090c18492e5017a17a4038405f802206dc0148043054200c435992e5017a17a402f929d25be01c630580d480bf0a8494e80430542026c0228015002206dc01480510d721acc97285e900be4b7c02182a10136011404c80430d664b942f480bd0d721d9c0188d1d054e20b4413879f10a61424348847f00e2016c2868d03015d01c6359875b017d017e00881b700624b5498b806f1a3a))) (q (ReplayFast.packedGroup 6 0x9e15780030002001401880fd005a026c01380d4805b007c00481170002005c00f800100120abc08b8011000a00a4091927d01d1003e1578003003e4b94004811700020014016809b001e008400f8009022e00440008005006220bc3f28017082600a2007c02101b2121441787e5105a213c01880170966054427881870bba1654007402d855e002408b81b700260abc00f80030012045c0088001000a00c407e8027002a05ec014c047011a036a013c0f925ca06dc4f682a915c218644138123046220dc0238007014e03ec67684f50031008e1578009022e06dc009c013104e20dc15280d4803f004496f80050b2e000c9728009022e004400081b70062008c0748d1d054e209c41b802d253a00cc00f80010012000c9728005036e00c401180e91a3a4a7408b8597105e1ea415386b9097603ac2ee85e3004e4ce40c3802f02421594189401f80520004004800325ca001400881b70062008c0748d1d105a214c94e81170b2e00b400580350d7203ac2f18131004e2224545801f0d8208ac04a876f2286400407b902880530004004800325ca001400881b70062008c0748d1d253a045c2cb802d104e0a9c005847f006a1ae407585e3004e007c04a873f0f3e142402d850f005100d69728011036e00c40748d1d253a209c41b82a7006700cc01f80d509864824a09808107c219c2016c0311a3a209c97280430bd24d6c284882d10a602f4348847f00b63f0c014c50d009e00d2011c59700064b9400481170022000400281b700620cf400e80bd0dba403c71180f30ac213d200ec1f301360cf4018929d002603544138231106e18645478377024604a445f80068007004496f80030fc2165c03f83610012045c0008005036e00c40158085105a209c4178849106622043d480e9003a037c01180430bee00d467680ff119a0204a6384c301d6047c098929d01aa0dfc04a80ef1c761834092947c8047008c01a401d8062165c03f83610ac20074082806480470114419808519da23340408029020a04aa001c7e1004603a40008009011a0abc08b81b70062347441787e501b2005c0a88011036e00240188d1d105a213c2788117000a49f406d80030966048c2b085672922011c9a085771d22043c7b6402380224b7c002802d0fc2158400481170046061c074802f823a030c07f803a805b00040048117011a004400b80da804b01dc03c80ac80471f8400885dd0b2a03f496f800f0043347c074401d836e00ac007d317105e21542984009801e020c004400f80160014957836d0336000400881b700620184004804109fa0af43b980d10ef60092004c00b025d00060048001022d002600892df036e00c4004800f00560084205400f9a3a0fdc0744009801e129c0118a0d25ca165400892df00020dac002800b036e00c44168827105e214c41987e5001203543ac89a301d60034242801d11120ddc1c5802d0ac20a9c01b400d8b2a00140088031008e0034091805b26a63e542a04009905e1f9441388370012011c0918ae11a1e0532007c01125be002c017802300224b7c0db803113da3474164800f010a022401e833d0146531c9a0878e8047004496f8001001606dc01880f3004600e44f68d1d059200f4007c00f07ee02b201ec01125be00c40428089067a32fc051403980224b7c017c82f0fca209c41b836b00620364051800f01f2002406a402380160014000801101e64b7c1b581b70062008c19e840b125632fc0c3803d004220bc01c87e501fa05344d1812301d6001c284802e8043004401092de807b004496f88270041008e00892df036e00c401188270079008e005801125be0dac0db8031007a20bc01c885501f203f44d180eb005e4c5c3838ced0046159401a403d9a3a03a201cc847106e0dac41787e50012035401c80eb009a00ba01ccf5102be208411592e5017a1a52017c82f10aa14cc98b401d86d60eec0c38151029a01cc0918b9d11b20d6c07580b125c900261528d0f251d001600892df003a0364008800b005e0cf400480e9054e0dac0188005020200e44138833006e0ddc3a24039836e3472002c1b7005e0cf407480311a3a002400881b7005e0cf4074803925ca121400082a706d61684018882d104e214c442883319f615f42bc81230e061bfc6788691292e08ac070800500ea03541ad83770ac200da01cc1b70062283402480fd1a3a20bc42a93170a1a008c299945d01d5009e0e08d230139006605a805701220a6c059400980224b7c00e802701b2045c0048027036e002c017833d003a03a40188d1d104e238c00c803d1bfa0ddc94e8833054e23344428079007200443598b3b00b2165406d403986ee168497286e30072014201ec1b71a3a20bc3f2818701b24a749b68116806f06dc01b88cd012100660db80311a3a20b44278827067a036494e811701aa01e4a29927d01fa0404091804b012a024401e93170ace003400c80a90221009e004801d005e0cf400581b7004e03a4153945f12661b8c97283770b4200c468e882711c62214419803901260146048810119f6013e2b0931680731cfc3bb877b05f202f405b81e30bde1a142a64027a8be0ddc0db803107ea03a2004c01125be009c1bb801101d60074017833d036e00c406c929d03820274416882f1092215400493170ace03b473e8113012a01bc2b08036804f) (q (ReplayFast.packedGroup 3 0x2408b8003003e0abc0078377002a004c07e92e5036e00c40158827105e20dc3f28855001a02046f4801901f6001c0918017029d005697281b7067a027c046801d017a1b7400b8f9e8027001401880010012045c00f81b70016000c97282af001e004c015882f0fca00540c3837707761dac2ee876910aa209c41b8831010a14c404085610ace037c00c850f0e12177c2f485e3008603ac34285b50c410056947801502a1004e1bb8dfd030e03a4018801b1a39003e157801f0012045c000800b036e00c4007802700260084413882f10661f940118dfd030e054401282a7119a03742b0928101c5004e0db809b0025) (ReplayFast.packedGroup 1 0x144e31440188011036e002c00280010012045c001801f055e003c1bb80150026001c6fe8187002e00a4091805301d1001e00580050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42538 : (runProg 6 (evenMask 217) (s42538,get4 s42538 0) p42538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h79 h84 h108 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s42538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,Z7127,(R u1 Z3 1)⟩,⟨(R u84 Z1002 84),Z5346,Z7822,(R u84 Z1002 84)⟩,⟨Z1750,(R Z5858 u124 124),Z1750,Z1750⟩,⟨Z2556,Z6528,Z2556,Z2556⟩⟩,⟨⟨Z290,Z3716,Z7245,Z290⟩,⟨(R u7 Z1137 7),Z5475,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1873,Z6058,Z1873,Z1873⟩,⟨(R Z2692 u20 20),Z6710,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4457 u120 120),Z7451,(R Z519 u15 15)⟩,⟨Z1372,Z5598,Z1372,Z1372⟩,⟨(R (R Z2078 u72 72) u103 103),Z6206,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u57 Z2941 57),Z6826,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5053 u127 127),Z7659,(R u79 (R u71 Z749 71) 79)⟩,⟨Z1568,(R (R Z5751 u120 120) u127 127),Z1568,Z1568⟩,⟨Z2330,Z6370,Z2330,Z2330⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6949,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3548,Z7155,(R u65 Z23 65)⟩,⟨(R u84 Z1018 84),(R Z5395 u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1773,Z5956,Z1773,Z1773⟩,⟨Z2607,Z6566,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z335 7),Z3780,Z7272,(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),(R Z5497 u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6100,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2757,Z6737,Z2757,Z2757⟩⟩,⟨⟨(R (R u12 Z572 12) u44 44),(R Z4935 u124 124),Z7488,(R (R u12 Z572 12) u44 44)⟩,⟨Z1393,(R Z5641 u124 124),Z1393,Z1393⟩,⟨(R u121 Z2121 121),Z6248,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2960 121),Z6861,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z814 1),Z5224,Z7700,(R u1 Z814 1)⟩,⟨Z1623,(R Z5785 u127 127),Z1623,Z1623⟩,⟨Z2401,Z6412,Z2401,Z2401⟩,⟨Z3328,Z7002,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3609,Z7194,(R u65 Z62 65)⟩,⟨Z1067,(R (R Z5416 u120 120) u127 127),Z1067,Z1067⟩,⟨Z1819,Z5988,Z1819,Z1819⟩,⟨Z2644,Z6610,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z418 65),Z3825,Z7300,(R u65 Z418 65)⟩,⟨Z1282,Z5524,Z1282,Z1282⟩,⟨Z1959,Z6134,Z1959,Z1959⟩,⟨Z2825,Z6756,Z2825,Z2825⟩⟩,⟨⟨(R Z650 u69 69),Z4971,Z7551,(R Z650 u69 69)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5679 u127 127),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2187,Z6300,Z2187,Z2187⟩,⟨(R u57 Z3032 57),Z6887,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z882,Z5277,Z7748,Z882⟩,⟨Z1659,(R Z5808 u120 120),Z1659,Z1659⟩,⟨(R u79 Z2434 79),Z6450,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3380,Z7048,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3661,Z7221,(R u12 Z152 12)⟩,⟨Z1107,Z5436,Z1107,Z1107⟩,⟨Z1851,Z6024,Z1851,Z1851⟩,⟨Z2664,Z6654,Z2664,Z2664⟩⟩,⟨⟨Z472,Z3875,Z7399,Z472⟩,⟨Z1339,(R Z5564 u124 124),Z1339,Z1339⟩,⟨(R u7 Z1986 7),Z6172,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),Z6783,(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z695,(R Z5019 u124 124),Z7607,Z695⟩,⟨(R u126 Z1530 126),(R Z5704 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 Z2269 108),Z6332,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z3204 126),Z6906,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z915,(R (R Z5310 u120 120) u124 124),Z7777,Z915⟩,⟨Z1712,(R Z5832 u120 120),Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z6492,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3447,Z7073,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3519,Z7131,(R u1 Z7 1)⟩,⟨(R u84 Z1006 84),(R Z5360 u120 120),Z7830,(R u84 Z1006 84)⟩,⟨Z1755,(R (R Z5862 u124 124) u127 127),Z1755,Z1755⟩,⟨Z2576,Z6536,Z2576,Z2576⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3733,Z7250,(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1145 7),Z5482,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1885,Z6066,Z1885,Z1885⟩,⟨(R u84 Z2708 84),Z6723,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4699 u120 120),Z7462,(R u12 Z547 12)⟩,⟨Z1378,(R Z5615 u124 124),Z1378,Z1378⟩,⟨Z2083,Z6214,Z2083,Z2083⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6837,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z770 12),Z5198,Z7668,(R u12 Z770 12)⟩,⟨(R Z1579 u15 15),(R Z5771 u120 120),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2345,Z6380,Z2345,Z2345⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6961,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3564,Z7160,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1022 84),Z5403,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1790,Z5964,Z1790,Z1790⟩,⟨Z2612,Z6574,Z2612,Z2612⟩⟩,⟨⟨(R u7 Z339 7),Z3793,Z7277,(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R Z5502 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1925,Z6110,Z1925,Z1925⟩,⟨Z2766,Z6741,Z2766,Z2766⟩⟩,⟨⟨Z609,Z4947,Z7510,Z609⟩,⟨Z1398,(R Z5647 u120 120),Z1398,Z1398⟩,⟨(R u121 Z2128 121),Z6264,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2964 121),Z6866,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5233 u124 124),Z7717,(R u65 Z840 65)⟩,⟨Z1634,Z5790,Z1634,Z1634⟩,⟨Z2407,Z6420,Z2407,Z2407⟩,⟨Z3337,Z7021,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,Z7200,(R u65 Z66 65)⟩,⟨(R Z1074 u69 69),Z5420,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1825,Z5996,Z1825,Z1825⟩,⟨Z2649,Z6626,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z427 65),Z3833,Z7338,(R u65 Z427 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5536,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z1963,Z6142,Z1963,Z1963⟩,⟨Z2829,Z6761,Z2829,Z2829⟩⟩,⟨⟨Z657,Z4983,Z7578,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5686 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2212 u44 44),Z6308,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3059 121),Z6891,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u84 Z891 84),Z5288,Z7753,(R u84 Z891 84)⟩,⟨(R u1 Z1677 1),(R (R Z5814 u120 120) u124 124),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2463,Z6460,Z2463,Z2463⟩,⟨Z3386,Z7054,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z3675,Z7227,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1116,(R Z5441 u124 124),Z1116,Z1116⟩,⟨(R u108 Z1855 108),Z6032,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2668,Z6666,Z2668,Z2668⟩⟩,⟨⟨Z484,Z4201,Z7416,Z484⟩,⟨Z1347,Z5573,Z1347,Z1347⟩,⟨(R u7 Z1993 7),Z6180,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z2883 64),Z6790,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z701,(R Z5027 u124 124),Z7618,Z701⟩,⟨(R u126 Z1539 126),(R Z5714 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6344,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u126 Z3208 126),Z6911,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z941 u20 20),Z5319,Z7797,(R Z941 u20 20)⟩,⟨Z1729,(R (R Z5836 u120 120) u127 127),Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z6500,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3469,Z7083,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3527,Z7138,(R u1 Z13 1)⟩,⟨(R u84 Z1010 84),(R Z5372 u127 127),Z7836,(R u84 Z1010 84)⟩,⟨Z1759,(R (R Z5866 u120 120) u124 124),Z1759,Z1759⟩,⟨(R (R Z2586 u54 54) u58 58),Z6546,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),Z3739,Z7255,(R u7 Z302 7)⟩,⟨Z1182,(R Z5486 u124 124),Z1182,Z1182⟩,⟨Z1895,Z6074,Z1895,Z1895⟩,⟨(R (R Z2740 u54 54) u61 61),Z6728,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z552 12),(R (R Z4727 u120 120) u127 127),Z7468,(R u12 Z552 12)⟩,⟨Z1385,(R Z5624 u127 127),Z1385,Z1385⟩,⟨(R u57 Z2097 57),Z6226,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2952 121),Z6842,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z777 12),Z5208,Z7685,(R u12 Z777 12)⟩,⟨(R u79 Z1591 79),(R Z5777 u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u126 Z2382 126),Z6394,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3319,Z6990,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,Z7172,(R u1 Z38 1)⟩,⟨Z1032,(R Z5407 u127 127),Z1032,Z1032⟩,⟨Z1799,Z5972,Z1799,Z1799⟩,⟨Z2623,Z6582,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z343 7),Z3801,Z7282,(R u7 Z343 7)⟩,⟨(R u121 Z1268 121),(R (R Z5506 u120 120) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6118,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2771,Z6746,Z2771,Z2771⟩⟩,⟨⟨(R Z625 u15 15),Z4952,Z7522,(R Z625 u15 15)⟩,⟨(R u12 Z1406 12),(R (R Z5651 u120 120) u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6276,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3018,Z6871,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z849 65),Z5248,Z7735,(R u65 Z849 65)⟩,⟨Z1643,(R Z5795 u127 127),Z1643,Z1643⟩,⟨Z2415,Z6430,Z2415,Z2415⟩,⟨Z3355,Z7039,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,Z7205,(R u65 Z70 65)⟩,⟨Z1079,Z5426,Z1079,Z1079⟩,⟨Z1834,Z6004,Z1834,Z1834⟩,⟨Z2656,Z6634,Z2656,Z2656⟩⟩,⟨⟨Z436,Z3841,Z7353,Z436⟩,⟨Z1315,(R Z5549 u124 124),Z1315,Z1315⟩,⟨Z1971,Z6152,Z1971,Z1971⟩,⟨Z2837,Z6767,Z2837,Z2837⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4996,Z7589,(R (R Z678 u30 30) u46 46)⟩,⟨Z1478,(R Z5696 u124 124),Z1478,Z1478⟩,⟨(R u108 Z2219 108),Z6316,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u64 Z3089 64),Z6895,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z899,(R Z5301 u124 124),Z7758,Z899⟩,⟨(R u65 Z1694 65),(R Z5821 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2487 108),Z6468,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3425,Z7058,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3694,Z7232,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,Z5456,Z1123,Z1123⟩,⟨(R u108 Z1859 108),Z6042,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2674,Z6680,Z2674,Z2674⟩⟩,⟨⟨(R Z488 u76 76),Z4369,Z7433,(R Z488 u76 76)⟩,⟨Z1355,(R Z5580 u127 127),Z1355,Z1355⟩,⟨Z2030,Z6188,Z2030,Z2030⟩,⟨Z2888,Z6806,Z2888,Z2888⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5044 u120 120),Z7643,(R u79 (R u71 Z733 71) 79)⟩,⟨(R u126 Z1545 126),(R Z5731 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6354,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨(R u64 Z3220 64),Z6916,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u84 Z947 84),(R Z5325 u124 124),Z7803,(R u84 Z947 84)⟩,⟨Z1736,(R Z5842 u127 127),Z1736,Z1736⟩,⟨(R u121 Z2538 121),Z6508,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3486,Z7096,Z3486,Z3486⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3534,Z7147,(R u1 Z17 1)⟩,⟨(R u84 Z1014 84),(R Z5380 u124 124),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1763,(R (R Z5870 u120 120) u127 127),Z1763,Z1763⟩,⟨Z2596,Z6558,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z309 7),Z3763,Z7267,(R u7 Z309 7)⟩,⟨(R Z1205 u20 20),(R Z5493 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1905,Z6084,Z1905,Z1905⟩,⟨Z2746,Z6733,Z2746,Z2746⟩⟩,⟨⟨(R u12 Z560 12),Z4927,Z7474,(R u12 Z560 12)⟩,⟨Z1389,(R Z5635 u120 120),Z1389,Z1389⟩,⟨(R u121 Z2112 121),Z6234,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2956 121),Z6847,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u79 Z794 79),(R Z5219 u120 120),Z7691,(R u79 Z794 79)⟩,⟨Z1612,(R Z5781 u124 124),Z1612,Z1612⟩,⟨(R u126 Z2390 126),Z6404,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3324,Z6995,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z7189,(R u1 Z42 1)⟩,⟨Z1046,(R Z5412 u120 120),Z1046,Z1046⟩,⟨(R Z1815 u67 67),Z5980,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2632,Z6596,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z392 1),Z3818,Z7291,(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z5517,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1952,Z6126,Z1952,Z1952⟩,⟨(R u126 Z2815 126),Z6752,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z631,Z4962,Z7532,Z631⟩,⟨Z1421,(R Z5669 u120 120),Z1421,Z1421⟩,⟨(R u108 Z2166 108),Z6292,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3022 57),Z6883,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z856 65),Z5260,Z7742,(R u65 Z856 65)⟩,⟨(R Z1655 u128 128),(R Z5804 u120 120),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2426 u15 15),Z6442,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3373,Z7044,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,Z7212,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5430 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1847,Z6012,Z1847,Z1847⟩,⟨Z2660,Z6646,Z2660,Z2660⟩⟩,⟨⟨(R u12 Z453 12),Z3861,Z7372,(R u12 Z453 12)⟩,⟨Z1326,Z5559,Z1326,Z1326⟩,⟨Z1975,Z6164,Z1975,Z1975⟩,⟨Z2850,Z6773,Z2850,Z2850⟩⟩,⟨⟨Z684,(R Z5010 u124 124),Z7594,Z684⟩,⟨Z1496,(R Z5700 u124 124),Z1496,Z1496⟩,⟨(R u108 Z2223 108),Z6324,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6900,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u84 Z905 84),(R Z5306 u127 127),Z7767,(R u84 Z905 84)⟩,⟨(R u65 Z1701 65),(R Z5827 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2495,Z6484,Z2495,Z2495⟩,⟨Z3437,Z7065,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z267,Z3710,Z7240,Z267⟩,⟨Z1127,(R Z5463 u127 127),Z1127,Z1127⟩,⟨Z1863,Z6050,Z1863,Z1863⟩,⟨Z2683,Z6688,Z2683,Z2683⟩⟩,⟨⟨(R Z492 u76 76),Z4405,Z7445,(R Z492 u76 76)⟩,⟨Z1363,(R (R Z5584 u120 120) u124 124),Z1363,Z1363⟩,⟨Z2055,Z6196,Z2055,Z2055⟩,⟨(R u64 Z2898 64),Z6816,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5049 u124 124),Z7650,(R u79 (R u71 Z742 71) 79)⟩,⟨Z1554,(R Z5744 u120 120),Z1554,Z1554⟩,⟨(R (R Z2316 u46 46) u61 61),Z6362,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6936,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u84 Z998 84),(R Z5338 u124 124),Z7817,(R u84 Z998 84)⟩,⟨Z1741,(R Z5854 u120 120),Z1741,Z1741⟩,⟨(R u121 Z2547 121),Z6516,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3495,Z7107,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,Z7128,(R u1 Z4 1)⟩,⟨(R u84 Z1003 84),Z5348,Z7824,(R u84 Z1003 84)⟩,⟨Z1752,(R Z5859 u127 127),Z1752,Z1752⟩,⟨Z2560,Z6530,Z2560,Z2560⟩⟩,⟨⟨Z291,Z3718,Z7246,Z291⟩,⟨(R u7 Z1139 7),(R Z5479 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1876,Z6060,Z1876,Z1876⟩,⟨Z2695,Z6712,Z2695,Z2695⟩⟩,⟨⟨Z535,(R Z4465 u127 127),Z7452,Z535⟩,⟨Z1373,Z5602,Z1373,Z1373⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6208,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2945 57),Z6827,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5054 u120 120) u124 124),Z7662,(R u79 (R u71 Z751 71) 79)⟩,⟨(R Z1574 u15 15),(R (R Z5752 u124 124) u127 127),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2336,Z6372,Z2336,Z2336⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6950,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,Z7156,(R u65 Z31 65)⟩,⟨(R u84 Z1019 84),(R Z5400 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1787,Z5958,Z1787,Z1787⟩,⟨Z2608,Z6568,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z336 7),Z3782,Z7273,(R u7 Z336 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),(R Z5498 u127 127),(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨(R Z1922 u69 69),Z6102,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2758,Z6738,Z2758,Z2758⟩⟩,⟨⟨Z599,Z4938,Z7491,Z599⟩,⟨Z1394,Z5643,Z1394,Z1394⟩,⟨(R u121 Z2123 121),Z6252,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),Z6862,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z817 1),Z5227,Z7707,(R u1 Z817 1)⟩,⟨(R u64 Z1626 64),(R (R Z5786 u120 120) u124 124),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2402,Z6414,Z2402,Z2402⟩,⟨Z3331,Z7014,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3610,Z7196,(R u65 Z63 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5417 u124 124) u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1821,Z5990,Z1821,Z1821⟩,⟨Z2645,Z6612,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z421 65),Z3827,Z7310,(R u65 Z421 65)⟩,⟨Z1288,(R Z5529 u120 120),Z1288,Z1288⟩,⟨Z1960,Z6136,Z1960,Z1960⟩,⟨Z2826,Z6757,Z2826,Z2826⟩⟩,⟨⟨Z652,Z4975,Z7554,Z652⟩,⟨Z1447,Z5683,Z1447,Z1447⟩,⟨Z2189,Z6302,Z2189,Z2189⟩,⟨(R u57 Z3033 57),Z6888,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z885 u20 20),Z5278,Z7749,(R Z885 u20 20)⟩,⟨(R u1 Z1663 1),(R Z5809 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2440 79),Z6452,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3382,Z7050,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3663,Z7222,(R u12 Z159 12)⟩,⟨Z1108,Z5437,Z1108,Z1108⟩,⟨(R u108 Z1852 108),Z6026,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2665,Z6656,Z2665,Z2665⟩⟩,⟨⟨Z473,Z3880,Z7401,Z473⟩,⟨Z1340,(R Z5565 u127 127),Z1340,Z1340⟩,⟨(R u7 Z1987 7),Z6174,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),Z6785,(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z696,(R Z5020 u127 127),Z7612,Z696⟩,⟨(R u126 Z1533 126),(R (R Z5705 u120 120) u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 Z2270 108),Z6338,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u126 Z3205 126),Z6907,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z917,(R (R Z5311 u120 120) u127 127),Z7781,Z917⟩,⟨Z1723,(R Z5833 u124 124),Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6494,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3454,Z7074,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3521,Z7134,(R u1 Z10 1)⟩,⟨(R u84 Z1007 84),(R Z5361 u124 124),Z7831,(R u84 Z1007 84)⟩,⟨Z1756,(R Z5863 u120 120),Z1756,Z1756⟩,⟨(R (R Z2581 u54 54) u58 58),Z6538,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3735,Z7251,(R (R Z296 u69 69) u72 72)⟩,⟨(R u7 Z1146 7),Z5483,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1888,Z6068,Z1888,Z1888⟩,⟨(R (R Z2713 u120 120) u124 124),Z6724,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4721 u120 120) u124 124),Z7463,(R u12 Z548 12)⟩,⟨Z1379,(R Z5616 u127 127),Z1379,Z1379⟩,⟨(R u57 Z2086 57),Z6216,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2949 121),Z6839,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z771 12),(R Z5205 u120 120),Z7671,(R u12 Z771 12)⟩,⟨Z1580,(R Z5773 u127 127),Z1580,Z1580⟩,⟨Z2346,Z6382,Z2346,Z2346⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6980,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z7161,Z35⟩,⟨Z1023,Z5404,Z1023,Z1023⟩,⟨Z1791,Z5966,Z1791,Z1791⟩,⟨Z2613,Z6576,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z340 7),Z3795,Z7278,(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5503 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1928,Z6112,Z1928,Z1928⟩,⟨Z2767,Z6742,Z2767,Z2767⟩⟩,⟨⟨(R Z620 u15 15),(R Z4949 u120 120),Z7513,(R Z620 u15 15)⟩,⟨(R u12 Z1400 12),(R Z5648 u124 124),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2131,Z6268,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6867,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z843 65),Z5239,Z7718,(R u65 Z843 65)⟩,⟨Z1637,Z5792,Z1637,Z1637⟩,⟨Z2409,Z6422,Z2409,Z2409⟩,⟨Z3351,Z7036,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,Z7201,(R u65 Z67 65)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5422,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1828,Z5998,Z1828,Z1828⟩,⟨Z2651,Z6628,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z428 65),Z3835,Z7342,(R u65 Z428 65)⟩,⟨(R Z1312 u58 58),Z5538,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z1965,Z6144,Z1965,Z1965⟩,⟨Z2830,Z6762,Z2830,Z2830⟩⟩,⟨⟨Z663,(R Z4990 u127 127),Z7581,Z663⟩,⟨(R (R Z1471 u30 30) u61 61),Z5693,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2213 u44 44),Z6310,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3060 121),Z6892,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u84 Z892 84),(R Z5290 u124 124),Z7754,(R u84 Z892 84)⟩,⟨(R u1 Z1678 1),(R (R Z5815 u120 120) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u64 Z2464 64),Z6462,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3388,Z7055,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3689,Z7228,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R Z5442 u127 127),Z1118,Z1118⟩,⟨Z1856,Z6034,Z1856,Z1856⟩,⟨Z2669,Z6668,Z2669,Z2669⟩⟩,⟨⟨Z485,Z4221,Z7418,Z485⟩,⟨Z1349,(R Z5575 u124 124),Z1349,Z1349⟩,⟨(R u7 Z1995 7),Z6182,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2884,Z6791,Z2884,Z2884⟩⟩,⟨⟨Z702,Z5031,Z7625,Z702⟩,⟨(R u126 Z1541 126),(R Z5715 u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6348,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R u126 Z3209 126),Z6912,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z942 u20 20),Z5321,Z7798,(R Z942 u20 20)⟩,⟨Z1730,(R (R Z5837 u124 124) u127 127),Z1730,Z1730⟩,⟨(R u57 Z2521 57),Z6502,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3470,Z7084,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3530,Z7139,(R u1 Z14 1)⟩,⟨(R u84 Z1011 84),Z5376,Z7840,(R u84 Z1011 84)⟩,⟨Z1760,(R (R Z5867 u120 120) u127 127),Z1760,Z1760⟩,⟨Z2589,Z6548,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z303 7),Z3750,Z7256,(R u7 Z303 7)⟩,⟨Z1196,(R Z5487 u127 127),Z1196,Z1196⟩,⟨Z1897,Z6076,Z1897,Z1897⟩,⟨(R (R Z2741 u54 54) u61 61),Z6729,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z4731 u124 124) u127 127),Z7469,(R u12 Z554 12)⟩,⟨Z1386,Z5628,Z1386,Z1386⟩,⟨(R u57 Z2099 57),Z6228,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2953 121),Z6843,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z782 u15 15),Z5209,Z7687,(R Z782 u15 15)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5778 u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u126 Z2384 126),Z6396,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3320,Z6992,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,Z7176,(R u1 Z39 1)⟩,⟨Z1038,Z5408,Z1038,Z1038⟩,⟨Z1805,Z5974,Z1805,Z1805⟩,⟨Z2625,Z6584,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z344 7),Z3803,Z7285,(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),(R (R Z5507 u120 120) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6120,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2803 126),Z6748,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u79 Z626 79),Z4953,Z7524,(R u79 Z626 79)⟩,⟨Z1407,(R (R Z5652 u124 124) u127 127),Z1407,Z1407⟩,⟨(R (R Z2161 u46 46) u58 58),Z6284,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z6872,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5255 u120 120),Z7739,(R u65 Z851 65)⟩,⟨Z1646,Z5796,Z1646,Z1646⟩,⟨Z2418,Z6432,Z2418,Z2418⟩,⟨Z3357,Z7041,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,Z7208,(R u65 Z71 65)⟩,⟨Z1082,Z5427,Z1082,Z1082⟩,⟨Z1837,Z6006,Z1837,Z1837⟩,⟨Z2657,Z6636,Z2657,Z2657⟩⟩,⟨⟨Z440,Z3854,Z7354,Z440⟩,⟨Z1317,Z5551,Z1317,Z1317⟩,⟨Z1972,Z6158,Z1972,Z1972⟩,⟨Z2839,Z6769,Z2839,Z2839⟩⟩,⟨⟨Z679,(R Z5000 u124 124),Z7590,Z679⟩,⟨Z1481,(R Z5697 u127 127),Z1481,Z1481⟩,⟨(R u108 Z2220 108),Z6318,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6896,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u84 Z901 84),Z5303,Z7761,(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),(R Z5822 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2489,Z6472,Z2489,Z2489⟩,⟨Z3427,Z7059,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z247,Z3696,Z7233,Z247⟩,⟨Z1124,Z5459,Z1124,Z1124⟩,⟨Z1860,Z6044,Z1860,Z1860⟩,⟨Z2677,Z6682,Z2677,Z2677⟩⟩,⟨⟨(R Z489 u76 76),Z4371,Z7437,(R Z489 u76 76)⟩,⟨Z1358,(R Z5581 u120 120),Z1358,Z1358⟩,⟨Z2042,Z6190,Z2042,Z2042⟩,⟨(R u64 Z2895 64),Z6808,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5045 u124 124),Z7645,(R u79 (R u71 Z736 71) 79)⟩,⟨(R u126 Z1546 126),Z5738,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2295,Z6356,Z2295,Z2295⟩,⟨(R u64 Z3221 64),Z6920,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u84 Z952 84),Z5332,Z7806,(R u84 Z952 84)⟩,⟨Z1737,(R (R Z5850 u120 120) u124 124),Z1737,Z1737⟩,⟨(R u121 Z2541 121),Z6510,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3488,Z7097,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,Z7150,(R u1 Z18 1)⟩,⟨(R u84 Z1015 84),(R Z5381 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1764,(R (R Z5871 u124 124) u127 127),Z1764,Z1764⟩,⟨Z2598,Z6560,Z2598,Z2598⟩⟩,⟨⟨(R u7 Z313 7),Z3775,Z7269,(R u7 Z313 7)⟩,⟨Z1206,Z5494,Z1206,Z1206⟩,⟨Z1914,Z6092,Z1914,Z1914⟩,⟨Z2748,Z6734,Z2748,Z2748⟩⟩,⟨⟨(R u12 Z563 12),Z4928,Z7477,(R u12 Z563 12)⟩,⟨Z1390,(R Z5637 u127 127),Z1390,Z1390⟩,⟨(R u121 Z2115 121),Z6236,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),Z6856,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z800,(R Z5220 u124 124),Z7695,Z800⟩,⟨Z1614,(R Z5782 u127 127),Z1614,Z1614⟩,⟨(R u126 Z2391 126),Z6406,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3325,Z6996,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,Z7190,(R u1 Z43 1)⟩,⟨Z1047,(R Z5413 u124 124),Z1047,Z1047⟩,⟨(R (R Z1816 u67 67) u103 103),Z5982,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2635,Z6600,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z398 1),Z3821,Z7292,(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5518 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1953,Z6128,Z1953,Z1953⟩,⟨(R u126 Z2816 126),Z6753,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z632,(R Z4963 u120 120),Z7541,Z632⟩,⟨(R u84 Z1422 84),(R Z5670 u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2173 108),Z6294,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z3029 57),Z6884,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z859,(R Z5266 u124 124),Z7743,Z859⟩,⟨(R Z1656 u128 128),(R Z5805 u124 124),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2427 u15 15),Z6444,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3375,Z7045,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3647,Z7214,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5432,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1848,Z6018,Z1848,Z1848⟩,⟨Z2661,Z6648,Z2661,Z2661⟩⟩,⟨⟨(R u12 Z456 12),Z3864,Z7377,(R u12 Z456 12)⟩,⟨Z1328,Z5561,Z1328,Z1328⟩,⟨Z1976,Z6166,Z1976,Z1976⟩,⟨Z2851,Z6776,Z2851,Z2851⟩⟩,⟨⟨Z689,Z5015,Z7595,Z689⟩,⟨Z1497,(R Z5701 u127 127),Z1497,Z1497⟩,⟨(R u108 Z2224 108),Z6326,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 Z3197 126),Z6902,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u84 Z906 84),(R Z5307 u120 120),Z7768,(R u84 Z906 84)⟩,⟨(R u65 Z1703 65),Z5828,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2498 108),Z6486,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3441,Z7066,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z268,Z3712,Z7241,Z268⟩,⟨Z1128,Z5467,Z1128,Z1128⟩,⟨(R u108 Z1864 108),Z6052,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2689 u20 20),Z6702,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z493,Z4437,Z7446,Z493⟩,⟨Z1364,(R (R Z5585 u120 120) u127 127),Z1364,Z1364⟩,⟨Z2056,Z6200,Z2056,Z2056⟩,⟨(R Z2901 u54 54),Z6817,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5050 u127 127),Z7651,(R u79 (R u71 Z745 71) 79)⟩,⟨Z1557,(R Z5745 u124 124),Z1557,Z1557⟩,⟨(R (R Z2318 u46 46) u61 61),Z6364,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6937,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u84 Z999 84),Z5341,Z7818,(R u84 Z999 84)⟩,⟨Z1743,(R Z5855 u124 124),Z1743,Z1743⟩,⟨(R u121 Z2548 121),Z6522,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3498,Z7108,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,Z7129,(R u1 Z5 1)⟩,⟨(R u84 Z1004 84),(R Z5349 u120 120),Z7825,(R u84 Z1004 84)⟩,⟨Z1753,(R (R Z5860 u120 120) u124 124),Z1753,Z1753⟩,⟨Z2563,Z6532,Z2563,Z2563⟩⟩,⟨⟨Z293,Z3719,Z7247,Z293⟩,⟨(R u7 Z1141 7),(R Z5480 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1879,Z6062,Z1879,Z1879⟩,⟨(R u84 Z2696 84),Z6713,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4467 u127 127),Z7454,(R u79 Z538 79)⟩,⟨Z1375,(R Z5606 u124 124),Z1375,Z1375⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6210,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2946 57),Z6828,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5055 u120 120) u127 127),Z7665,(R u79 Z754 79)⟩,⟨(R Z1577 u15 15),(R Z5759 u124 124),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2342,Z6374,Z2342,Z2342⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6953,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3551,Z7157,(R u65 Z32 65)⟩,⟨(R u84 Z1020 84),(R Z5401 u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1788,Z5960,Z1788,Z1788⟩,⟨Z2610,Z6570,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z337 7),Z3783,Z7275,(R u7 Z337 7)⟩,⟨Z1235,Z5499,Z1235,Z1235⟩,⟨(R (R Z1923 u69 69) u103 103),Z6104,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2761,Z6739,Z2761,Z2761⟩⟩,⟨⟨Z605,Z4940,Z7496,Z605⟩,⟨Z1395,(R Z5644 u120 120),Z1395,Z1395⟩,⟨(R u121 Z2125 121),Z6256,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z6863,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z823 1),Z5231,Z7712,(R u1 Z823 1)⟩,⟨(R Z1627 u30 30),(R (R Z5787 u120 120) u127 127),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2403,Z6416,Z2403,Z2403⟩,⟨Z3333,Z7016,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3611,Z7197,(R u65 Z64 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5418,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1822,Z5992,Z1822,Z1822⟩,⟨Z2646,Z6620,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z422 65),Z3829,Z7322,(R u65 Z422 65)⟩,⟨Z1302,(R Z5530 u124 124),Z1302,Z1302⟩,⟨Z1961,Z6138,Z1961,Z1961⟩,⟨Z2827,Z6758,Z2827,Z2827⟩⟩,⟨⟨Z653,(R Z4977 u124 124),Z7568,Z653⟩,⟨Z1461,(R Z5684 u120 120),Z1461,Z1461⟩,⟨Z2200,Z6304,Z2200,Z2200⟩,⟨(R u57 Z3034 57),Z6889,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z887 u20 20),(R Z5283 u124 124),Z7751,(R Z887 u20 20)⟩,⟨(R u1 Z1666 1),(R Z5810 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6454,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3384,Z7051,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3666,Z7225,(R Z164 u20 20)⟩,⟨Z1112,Z5439,Z1112,Z1112⟩,⟨(R u108 Z1853 108),Z6028,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2666,Z6662,Z2666,Z2666⟩⟩,⟨⟨Z476,Z3881,Z7408,Z476⟩,⟨Z1341,(R Z5569 u120 120),Z1341,Z1341⟩,⟨(R u7 Z1990 7),Z6176,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),Z6786,(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z699,Z5021,Z7613,Z699⟩,⟨(R u126 Z1535 126),(R (R Z5706 u120 120) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2273 108),Z6340,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 Z3206 126),Z6909,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5312 u124 124) u127 127),Z7782,(R Z938 u20 20)⟩,⟨Z1724,(R Z5834 u127 127),Z1724,Z1724⟩,⟨(R u57 Z2515 57),Z6496,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3456,Z7077,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3522,Z7135,(R u1 Z11 1)⟩,⟨(R u84 Z1008 84),(R Z5370 u120 120),Z7832,(R u84 Z1008 84)⟩,⟨Z1757,(R Z5864 u124 124),Z1757,Z1757⟩,⟨(R (R Z2582 u54 54) u58 58),Z6542,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3737,Z7252,(R (R Z297 u69 69) u72 72)⟩,⟨(R u7 Z1148 7),Z5484,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1893,Z6070,Z1893,Z1893⟩,⟨Z2719,Z6725,Z2719,Z2719⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z4723 u120 120) u124 124),Z7466,(R u12 Z549 12)⟩,⟨Z1381,Z5620,Z1381,Z1381⟩,⟨(R u57 Z2089 57),Z6222,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2950 121),Z6840,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z774,(R Z5206 u124 124),Z7672,Z774⟩,⟨(R u79 Z1582 79),Z5774,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R u126 Z2377 126),Z6384,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3317,Z6983,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3568,Z7166,(R u1 Z36 1)⟩,⟨Z1024,(R Z5405 u120 120),Z1024,Z1024⟩,⟨Z1793,Z5968,Z1793,Z1793⟩,⟨Z2619,Z6578,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z341 7),Z3799,Z7280,(R u7 Z341 7)⟩,⟨(R u57 Z1253 57),(R Z5504 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1931,Z6114,Z1931,Z1931⟩,⟨Z2769,Z6743,Z2769,Z2769⟩⟩,⟨⟨(R Z621 u15 15),(R Z4950 u124 124),Z7516,(R Z621 u15 15)⟩,⟨Z1401,(R Z5649 u127 127),Z1401,Z1401⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6868,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z845 65),Z5243,Z7732,(R u65 Z845 65)⟩,⟨Z1638,(R Z5793 u120 120),Z1638,Z1638⟩,⟨Z2412,Z6424,Z2412,Z2412⟩,⟨Z3352,Z7037,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,Z7203,(R u65 Z68 65)⟩,⟨Z1076,Z5423,Z1076,Z1076⟩,⟨Z1830,Z6000,Z1830,Z1830⟩,⟨Z2652,Z6630,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z430 65),Z3837,Z7345,(R u65 Z430 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5539 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z1966,Z6148,Z1966,Z1966⟩,⟨Z2833,Z6763,Z2833,Z2833⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4993,Z7583,(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5694,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2216 108),Z6312,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R (R Z3069 u124 124) u127 127),Z6893,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z894 84),(R Z5296 u124 124),Z7756,(R u84 Z894 84)⟩,⟨(R u65 Z1689 65),(R (R Z5816 u124 124) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2474 64),Z6464,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3390,Z7056,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3690,Z7230,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R Z5452 u124 124),Z1119,Z1119⟩,⟨Z1857,Z6036,Z1857,Z1857⟩,⟨Z2671,Z6670,Z2671,Z2671⟩⟩,⟨⟨Z486,Z4319,Z7421,Z486⟩,⟨Z1352,Z5577,Z1352,Z1352⟩,⟨(R u7 Z1996 7),Z6184,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2885,Z6796,Z2885,Z2885⟩⟩,⟨⟨Z703,(R Z5034 u124 124),Z7638,Z703⟩,⟨(R u126 Z1542 126),(R Z5723 u124 124),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6350,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6914,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z943,Z5323,Z7801,Z943⟩,⟨Z1734,(R Z5840 u120 120),Z1734,Z1734⟩,⟨(R u57 Z2524 57),Z6504,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3471,Z7085,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3531,Z7142,(R u1 Z15 1)⟩,⟨(R u84 Z1012 84),Z5377,Z7848,(R u84 Z1012 84)⟩,⟨Z1761,(R (R Z5868 u124 124) u127 127),Z1761,Z1761⟩,⟨Z2590,Z6550,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z305 7),Z3754,Z7260,(R u7 Z305 7)⟩,⟨Z1197,Z5490,Z1197,Z1197⟩,⟨Z1902,Z6080,Z1902,Z1902⟩,⟨(R (R Z2743 u54 54) u61 61),Z6731,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z557 12),Z4921,Z7472,(R u12 Z557 12)⟩,⟨Z1387,(R Z5630 u124 124),Z1387,Z1387⟩,⟨(R u57 Z2100 57),Z6230,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2954 121),Z6845,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u79 Z787 79),Z5214,Z7689,(R u79 Z787 79)⟩,⟨Z1606,Z5779,Z1606,Z1606⟩,⟨(R u126 Z2386 126),Z6398,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3321,Z6993,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,Z7183,(R u1 Z40 1)⟩,⟨Z1041,(R Z5409 u120 120),Z1041,Z1041⟩,⟨(R (R Z1813 u67 67) u103 103),Z5976,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2629,Z6592,Z2629,Z2629⟩⟩,⟨⟨Z387,Z3805,Z7286,Z387⟩,⟨(R u121 Z1271 121),(R (R Z5508 u124 124) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6122,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z6749,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u79 Z628 79),Z4958,Z7529,(R u79 Z628 79)⟩,⟨(R u12 Z1410 12),(R Z5660 u120 120),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6286,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z6876,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5256 u124 124),Z7740,(R u65 Z853 65)⟩,⟨Z1649,(R Z5800 u124 124),Z1649,Z1649⟩,⟨(R Z2423 u15 15),Z6438,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3359,Z7042,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3642,Z7209,Z87⟩,⟨Z1088,(R Z5428 u120 120),Z1088,Z1088⟩,⟨Z1845,Z6008,Z1845,Z1845⟩,⟨Z2658,Z6642,Z2658,Z2658⟩⟩,⟨⟨(R u12 Z443 12),Z3858,Z7360,(R u12 Z443 12)⟩,⟨Z1322,(R Z5557 u124 124),Z1322,Z1322⟩,⟨Z1973,Z6160,Z1973,Z1973⟩,⟨Z2840,Z6770,Z2840,Z2840⟩⟩,⟨⟨Z680,(R Z5001 u127 127),Z7591,Z680⟩,⟨Z1490,Z5698,Z1490,Z1490⟩,⟨(R u108 Z2221 108),Z6320,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6898,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u84 Z903 84),(R Z5304 u120 120),Z7762,(R u84 Z903 84)⟩,⟨(R u65 Z1698 65),Z5824,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2491 108),Z6474,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3428,Z7061,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z262,Z3707,Z7236,Z262⟩,⟨Z1125,(R Z5461 u120 120),Z1125,Z1125⟩,⟨(R u108 Z1861 108),Z6046,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2678,Z6684,Z2678,Z2678⟩⟩,⟨⟨(R Z490 u76 76),Z4377,Z7442,(R Z490 u76 76)⟩,⟨Z1360,(R Z5582 u124 124),Z1360,Z1360⟩,⟨Z2052,Z6192,Z2052,Z2052⟩,⟨(R u64 Z2896 64),Z6811,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5046 u127 127),Z7647,(R u79 (R u71 Z739 71) 79)⟩,⟨Z1547,(R Z5740 u120 120),Z1547,Z1547⟩,⟨Z2308,Z6358,Z2308,Z2308⟩,⟨Z3231,Z6922,Z3231,Z3231⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5336,Z7810,(R (R Z969 u67 67) u87 87)⟩,⟨Z1738,(R (R Z5851 u120 120) u127 127),Z1738,Z1738⟩,⟨(R u121 Z2542 121),Z6512,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3489,Z7102,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z7152,(R u65 Z21 65)⟩,⟨(R u84 Z1016 84),(R Z5387 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1765,(R (R (R Z5872 u120 120) u124 124) u127 127),Z1765,Z1765⟩,⟨Z2602,Z6562,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z316 7),Z3776,Z7270,(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),Z5495,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6094,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2749,Z6735,Z2749,Z2749⟩⟩,⟨⟨(R (R u12 Z569 12) u44 44),Z4929,Z7481,(R (R u12 Z569 12) u44 44)⟩,⟨Z1391,Z5638,Z1391,Z1391⟩,⟨(R u121 Z2117 121),Z6240,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2958 121),Z6857,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5221 u127 127),Z7696,(R (R Z810 u72 72) u76 76)⟩,⟨(R u64 Z1615 64),(R Z5783 u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u126 Z2393 126),Z6408,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3326,Z6999,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,Z7191,(R u1 Z44 1)⟩,⟨Z1049,(R Z5414 u127 127),Z1049,Z1049⟩,⟨(R (R Z1817 u67 67) u103 103),Z5984,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2640,Z6602,Z2640,Z2640⟩⟩,⟨⟨(R u1 Z404 1),Z3823,Z7297,(R u1 Z404 1)⟩,⟨(R u121 Z1279 121),(R Z5520 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1954,Z6130,Z1954,Z1954⟩,⟨(R u126 Z2818 126),Z6754,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z635,(R Z4965 u127 127),Z7546,Z635⟩,⟨(R u84 Z1425 84),(R Z5671 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2175 108),Z6296,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u57 Z3030 57),Z6885,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z864,(R Z5275 u124 124),Z7746,Z864⟩,⟨(R Z1657 u128 128),(R Z5806 u127 127),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2428,Z6446,Z2428,Z2428⟩,⟨Z3376,Z7046,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3649,Z7216,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z5433,Z1103,Z1103⟩,⟨(R u108 Z1849 108),Z6020,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2662,Z6650,Z2662,Z2662⟩⟩,⟨⟨Z459,Z3866,Z7378,Z459⟩,⟨Z1336,Z5562,Z1336,Z1336⟩,⟨(R u7 Z1981 7),Z6168,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),Z6779,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z692,Z5016,Z7596,Z692⟩,⟨Z1498,(R Z5702 u120 120),Z1498,Z1498⟩,⟨(R u108 Z2225 108),Z6328,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u126 Z3198 126),Z6903,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z908,(R Z5308 u124 124),Z7771,Z908⟩,⟨(R u65 Z1704 65),(R Z5829 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2504 u128 128),Z6488,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3443,Z7067,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z269,Z3713,Z7242,Z269⟩,⟨(R u7 Z1132 7),(R Z5471 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1867,Z6054,Z1867,Z1867⟩,⟨(R Z2690 u20 20),Z6704,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u12 Z497 12),Z4453,Z7447,(R u12 Z497 12)⟩,⟨Z1365,(R (R Z5586 u124 124) u127 127),Z1365,Z1365⟩,⟨Z2067,Z6202,Z2067,Z2067⟩,⟨(R u57 Z2939 57),Z6819,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5051 u120 120),Z7653,(R u79 (R u71 Z746 71) 79)⟩,⟨Z1560,(R Z5748 u124 124),Z1560,Z1560⟩,⟨(R (R Z2319 u46 46) u61 61),Z6366,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6939,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u84 Z1000 84),Z5342,Z7820,(R u84 Z1000 84)⟩,⟨Z1744,(R Z5856 u127 127),Z1744,Z1744⟩,⟨(R u121 Z2550 121),Z6524,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3500,Z7122,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,Z7130,(R u1 Z6 1)⟩,⟨(R u84 Z1005 84),(R Z5351 u127 127),Z7826,(R u84 Z1005 84)⟩,⟨Z1754,(R (R Z5861 u120 120) u127 127),Z1754,Z1754⟩,⟨Z2570,Z6534,Z2570,Z2570⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3722,Z7249,(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1143 7),Z5481,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1882,Z6064,Z1882,Z1882⟩,⟨(R u84 Z2702 84),Z6716,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4595,Z7461,(R (R Z543 u67 67) u76 76)⟩,⟨Z1377,(R Z5614 u120 120),Z1377,Z1377⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6212,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2947 57),Z6829,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z758,(R (R Z5056 u124 124) u127 127),Z7667,Z758⟩,⟨(R Z1578 u15 15),(R Z5766 u124 124),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2344,Z6376,Z2344,Z2344⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6957,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,Z7158,(R u65 Z33 65)⟩,⟨(R u84 Z1021 84),(R Z5402 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1789,Z5962,Z1789,Z1789⟩,⟨Z2611,Z6572,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z338 7),Z3786,Z7276,(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R Z5500 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1924,Z6108,Z1924,Z1924⟩,⟨Z2764,Z6740,Z2764,Z2764⟩⟩,⟨⟨Z606,Z4946,Z7506,Z606⟩,⟨(R u12 Z1397 12),(R Z5646 u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u121 Z2126 121),Z6260,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),Z6864,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z833,(R Z5232 u120 120),Z7713,Z833⟩,⟨Z1633,(R (R Z5788 u124 124) u127 127),Z1633,Z1633⟩,⟨Z2404,Z6418,Z2404,Z2404⟩,⟨Z3335,Z7017,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,Z7199,(R u65 Z65 65)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5419,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1824,Z5994,Z1824,Z1824⟩,⟨Z2647,Z6622,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z424 65),Z3830,Z7327,(R u65 Z424 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5534,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z1962,Z6140,Z1962,Z1962⟩,⟨Z2828,Z6759,Z2828,Z2828⟩⟩,⟨⟨Z654,(R Z4978 u127 127),Z7573,Z654⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5685 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2207,Z6306,Z2207,Z2207⟩,⟨(R u121 Z3058 121),Z6890,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z888 u20 20),(R Z5284 u127 127),Z7752,(R Z888 u20 20)⟩,⟨(R u1 Z1672 1),(R Z5812 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6456,Z2454,Z2454⟩,⟨Z3385,Z7052,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3674,Z7226,(R u84 Z183 84)⟩,⟨Z1114,(R Z5440 u120 120),Z1114,Z1114⟩,⟨Z1854,Z6030,Z1854,Z1854⟩,⟨Z2667,Z6664,Z2667,Z2667⟩⟩,⟨⟨Z483,Z4197,Z7413,Z483⟩,⟨Z1346,(R Z5571 u127 127),Z1346,Z1346⟩,⟨(R u7 Z1992 7),Z6178,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6788,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z700,(R Z5026 u120 120),Z7617,Z700⟩,⟨(R u126 Z1536 126),(R (R Z5707 u124 124) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 Z2279 108),Z6342,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3207 126),Z6910,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z940 u20 20),Z5317,Z7789,(R Z940 u20 20)⟩,⟨Z1726,(R (R Z5835 u120 120) u124 124),Z1726,Z1726⟩,⟨(R u57 Z2516 57),Z6498,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3458,Z7080,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,Z7136,(R u1 Z12 1)⟩,⟨(R u84 Z1009 84),(R Z5371 u124 124),Z7834,(R u84 Z1009 84)⟩,⟨Z1758,(R Z5865 u127 127),Z1758,Z1758⟩,⟨(R (R Z2585 u54 54) u58 58),Z6544,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z298 u69 69),Z3738,Z7254,(R Z298 u69 69)⟩,⟨(R u7 Z1149 7),(R Z5485 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1894,Z6072,Z1894,Z1894⟩,⟨Z2735,Z6726,Z2735,Z2735⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4725 u120 120) u127 127),Z7467,(R u12 Z551 12)⟩,⟨Z1384,(R Z5623 u124 124),Z1384,Z1384⟩,⟨(R u57 Z2095 57),Z6224,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2951 121),Z6841,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z775 12),(R Z5207 u127 127),Z7680,(R u12 Z775 12)⟩,⟨(R u79 Z1585 79),(R Z5776 u120 120),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u126 Z2380 126),Z6392,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3318,Z6985,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,Z7170,(R u1 Z37 1)⟩,⟨Z1025,(R Z5406 u124 124),Z1025,Z1025⟩,⟨Z1794,Z5970,Z1794,Z1794⟩,⟨Z2620,Z6580,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z342 7),Z3800,Z7281,(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),(R Z5505 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1937,Z6116,Z1937,Z1937⟩,⟨Z2770,Z6745,Z2770,Z2770⟩⟩,⟨⟨(R Z623 u15 15),(R Z4951 u127 127),Z7520,(R Z623 u15 15)⟩,⟨(R u12 Z1404 12),(R (R Z5650 u120 120) u124 124),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6274,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6869,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5246 u127 127),Z7734,(R u65 Z847 65)⟩,⟨Z1640,(R Z5794 u124 124),Z1640,Z1640⟩,⟨Z2413,Z6428,Z2413,Z2413⟩,⟨Z3353,Z7038,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,Z7204,(R u65 Z69 65)⟩,⟨Z1077,Z5424,Z1077,Z1077⟩,⟨Z1831,Z6002,Z1831,Z1831⟩,⟨Z2655,Z6632,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z431 65),Z3840,Z7346,(R u65 Z431 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5540 u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z1969,Z6150,Z1969,Z1969⟩,⟨Z2836,Z6765,Z2836,Z2836⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4994,Z7588,(R (R Z677 u30 30) u46 46)⟩,⟨Z1475,(R Z5695 u120 120),Z1475,Z1475⟩,⟨(R u108 Z2217 108),Z6314,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u64 Z3076 64),Z6894,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z897,Z5299,Z7757,Z897⟩,⟨(R u65 Z1692 65),Z5817,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2485 108),Z6466,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3415,Z7057,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3691,Z7231,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z5453 u127 127),Z1121,Z1121⟩,⟨(R u108 Z1858 108),Z6040,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2672,Z6672,Z2672,Z2672⟩⟩,⟨⟨(R Z487 u76 76),(R Z4367 u127 127),Z7427,(R Z487 u76 76)⟩,⟨Z1353,(R Z5578 u120 120),Z1353,Z1353⟩,⟨(R u7 Z1997 7),Z6186,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 Z2887 64),Z6803,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z704,(R Z5035 u127 127),Z7641,Z704⟩,⟨(R u126 Z1544 126),(R Z5730 u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6352,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨(R u64 Z3219 64),Z6915,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u84 Z945 84),(R Z5324 u120 120),Z7802,(R u84 Z945 84)⟩,⟨Z1735,(R Z5841 u124 124),Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z6506,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3472,Z7093,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3533,Z7143,(R u1 Z16 1)⟩,⟨(R u84 Z1013 84),(R Z5379 u120 120),Z7852,(R u84 Z1013 84)⟩,⟨Z1762,(R (R Z5869 u120 120) u124 124),Z1762,Z1762⟩,⟨Z2593,Z6552,Z2593,Z2593⟩⟩,⟨⟨(R u7 Z306 7),Z3756,Z7266,(R u7 Z306 7)⟩,⟨(R Z1203 u20 20),(R Z5491 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1903,Z6082,Z1903,Z1903⟩,⟨(R (R Z2744 u54 54) u61 61),Z6732,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z558 12),Z4924,Z7473,(R u12 Z558 12)⟩,⟨Z1388,(R Z5631 u127 127),Z1388,Z1388⟩,⟨(R u57 Z2102 57),Z6232,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2955 121),Z6846,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u79 Z788 79),Z5218,Z7690,(R u79 Z788 79)⟩,⟨Z1611,(R Z5780 u120 120),Z1611,Z1611⟩,⟨(R u126 Z2388 126),Z6400,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3322,Z6994,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z7188,(R u1 Z41 1)⟩,⟨Z1044,(R Z5410 u124 124),Z1044,Z1044⟩,⟨(R (R Z1814 u67 67) u103 103),Z5978,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2630,Z6594,Z2630,Z2630⟩⟩,⟨⟨(R u1 Z389 1),Z3806,Z7290,(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),Z5513,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1951,Z6124,Z1951,Z1951⟩,⟨(R u126 Z2807 126),Z6750,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u79 Z629 79),Z4961,Z7530,(R u79 Z629 79)⟩,⟨(R u12 Z1413 12),(R Z5661 u124 124),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u108 Z2164 108),Z6288,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3021 57),Z6881,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z854 65),Z5258,Z7741,(R u65 Z854 65)⟩,⟨(R Z1654 u128 128),Z5802,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2425 u15 15),Z6440,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3372,Z7043,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3644,Z7210,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5429 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z1846 108),Z6010,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2659,Z6644,Z2659,Z2659⟩⟩,⟨⟨(R u12 Z452 12),Z3859,Z7361,(R u12 Z452 12)⟩,⟨Z1325,(R Z5558 u127 127),Z1325,Z1325⟩,⟨Z1974,Z6162,Z1974,Z1974⟩,⟨Z2848,Z6772,Z2848,Z2848⟩⟩,⟨⟨Z683,(R Z5009 u120 120),Z7592,Z683⟩,⟨Z1495,(R Z5699 u120 120),Z1495,Z1495⟩,⟨(R u108 Z2222 108),Z6322,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6899,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u84 Z904 84),(R Z5305 u124 124),Z7766,(R u84 Z904 84)⟩,⟨(R u65 Z1700 65),(R Z5826 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2493 108),Z6476,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3433,Z7063,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z265,Z3708,Z7237,Z265⟩,⟨Z1126,(R Z5462 u124 124),Z1126,Z1126⟩,⟨(R u108 Z1862 108),Z6048,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2680,Z6686,Z2680,Z2680⟩⟩,⟨⟨Z491,Z4389,Z7444,Z491⟩,⟨Z1361,(R Z5583 u127 127),Z1361,Z1361⟩,⟨Z2053,Z6194,Z2053,Z2053⟩,⟨Z2897,Z6812,Z2897,Z2897⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5048 u120 120),Z7649,(R u79 (R u71 Z740 71) 79)⟩,⟨Z1553,(R Z5741 u124 124),Z1553,Z1553⟩,⟨Z2310,Z6360,Z2310,Z2310⟩,⟨(R Z3237 u61 61),Z6923,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u84 Z997 84),(R Z5337 u120 120),Z7815,(R u84 Z997 84)⟩,⟨Z1739,(R (R Z5852 u124 124) u127 127),Z1739,Z1739⟩,⟨(R u121 Z2544 121),Z6514,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3491,Z7105,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,Z7153,(R u65 Z22 65)⟩,⟨(R u84 Z1017 84),(R Z5394 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1770,Z5954,Z1770,Z1770⟩,⟨Z2605,Z6564,Z2605,Z2605⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z3778,Z7271,(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1208 u20 20),(R Z5496 u120 120),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6098,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2755,Z6736,Z2755,Z2755⟩⟩,⟨⟨(R (R u12 Z570 12) u44 44),(R Z4934 u120 120),Z7482,(R (R u12 Z570 12) u44 44)⟩,⟨Z1392,Z5639,Z1392,Z1392⟩,⟨(R u121 Z2119 121),Z6244,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2959 121),Z6858,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z811,Z5222,Z7698,Z811⟩,⟨(R u64 Z1616 64),(R Z5784 u124 124),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u126 Z2394 126),Z6410,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3327,Z7000,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3608,Z7192,(R u1 Z45 1)⟩,⟨Z1058,(R (R Z5415 u120 120) u124 124),Z1058,Z1058⟩,⟨Z1818,Z5986,Z1818,Z1818⟩,⟨Z2642,Z6608,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z415 65),Z3824,Z7298,(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5521,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1957,Z6132,Z1957,Z1957⟩,⟨(R Z2821 u120 120),Z6755,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u79 Z641 79),Z4968,Z7547,(R u79 Z641 79)⟩,⟨(R u84 Z1431 84),(R Z5677 u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2177 108),Z6298,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3031 57),Z6886,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z869,(R Z5276 u127 127),Z7747,Z869⟩,⟨(R Z1658 u128 128),Z5807,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u79 Z2431 79),Z6448,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3378,Z7047,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3651,Z7217,Z141⟩,⟨Z1105,Z5435,Z1105,Z1105⟩,⟨Z1850,Z6022,Z1850,Z1850⟩,⟨Z2663,Z6652,Z2663,Z2663⟩⟩,⟨⟨Z465,Z3868,Z7382,Z465⟩,⟨Z1337,(R Z5563 u120 120),Z1337,Z1337⟩,⟨(R u7 Z1984 7),Z6170,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z6780,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z693,(R Z5018 u120 120),Z7600,Z693⟩,⟨Z1499,(R Z5703 u124 124),Z1499,Z1499⟩,⟨Z2241,Z6330,Z2241,Z2241⟩,⟨(R u126 Z3199 126),Z6905,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z910,(R Z5309 u127 127),Z7776,Z910⟩,⟨Z1706,(R Z5831 u127 127),Z1706,Z1706⟩,⟨Z2507,Z6490,Z2507,Z2507⟩,⟨Z3446,Z7072,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z270,Z3715,Z7243,Z270⟩,⟨(R u7 Z1135 7),Z5473,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1871,Z6056,Z1871,Z1871⟩,⟨(R Z2691 u20 20),Z6708,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u12 Z503 12),Z4455,Z7450,(R u12 Z503 12)⟩,⟨Z1370,Z5592,Z1370,Z1370⟩,⟨(R (R Z2077 u103 103) u120 120),Z6204,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z2940 57),Z6823,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5052 u124 124),Z7655,(R u79 (R u71 Z748 71) 79)⟩,⟨Z1566,(R (R Z5750 u120 120) u124 124),Z1566,Z1566⟩,⟨(R (R Z2320 u46 46) u61 61),Z6368,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6944,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u84 Z1001 84),Z5344,Z7821,(R u84 Z1001 84)⟩,⟨Z1746,(R Z5857 u120 120),Z1746,Z1746⟩,⟨(R u121 Z2551 121),Z6526,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3501,Z7123,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42538 ok42538)
