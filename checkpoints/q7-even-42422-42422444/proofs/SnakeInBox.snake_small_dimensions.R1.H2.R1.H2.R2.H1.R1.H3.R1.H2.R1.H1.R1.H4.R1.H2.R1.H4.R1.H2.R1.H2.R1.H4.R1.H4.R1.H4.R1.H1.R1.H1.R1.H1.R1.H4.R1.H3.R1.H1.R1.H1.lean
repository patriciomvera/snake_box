import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s25489 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053968765970890854) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 954863182198259764) (lf 14966841503) (lf 14966841503)) (node (lf 1044953874296258696) (lf 6494001586253917896712) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1657386792662138928) (lf 8781650087062056714310) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1400971) (lf 8043555121041219354652) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 8633977046484216512566) (lf 1400875) (lf 1400875)) (node (lf 118761551708308) (lf 8559964871516177481748) (lf 118761551708308) (lf 118761551708308)) (lf 3293463)) (node (node (lf 29138736029715) (lf 1035913684658733084) (lf 29138736029715) (lf 29138736029715)) (node (lf 12550824099) (lf 13422805064) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 1044936278955327514) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 101715094446217) (lf 126451354222632) (lf 101715094446217) (lf 101715094446217)) (node (lf 860289795624386718) (lf 117655798153302) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8781695141208057757862) (lf 891813893100847152) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 94566456066059))) (node (node (node (lf 1335443) (lf 774702701744554008) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 13422362676) (lf 2886000675) (lf 2886000675)) (node (lf 8634004080183119200394) (lf 999900281473581064) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023543)) (node (node (lf 7527046280383705464964) (lf 1035913683047710748) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695816810634) (lf 12214845494) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 135804653084887) (lf 7010555462912068419604) (lf 135804653084887) (lf 135804653084887)) (lf 3309863)) (node (node (lf 117108525670533) (lf 126450682724392) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091735) (lf 954875278705459276) (lf 105015777091735) (lf 105015777091735)) (node (lf 6778806307) (lf 122056528871456) (lf 6778806307) (lf 6778806307)) (lf 3375473)) (node (node (lf 85232590957989897410068490) (lf 94565516607532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 15301853284) (lf 15235375299) (lf 15235375299)) (node (lf 62129454227529) (lf 8781623053369664536624) (lf 62129454227529) (lf 62129454227529)) (lf 1035927979182309430))) (node (node (node (lf 11074117765) (lf 83570937200664) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 14362001460) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 8191327221019652587528) (lf 7449731147) (lf 7449731147)) (lf 206716307161192)) (node (node (lf 1433759) (lf 8043681221830785957916) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 981886980865081402) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 130851816718356) (lf 66526426882133) (lf 66526426882133)) (lf 3309887)) (node (node (lf 100615985504407) (lf 1035937872303685672) (lf 100615985504407) (lf 100615985504407)) (node (lf 1531963) (lf 112158642733132) (lf 1531963) (lf 1531963)) (node (lf 1603338648727339076) (lf 108862657576996) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3219847)) (node (node (lf 18143888236565) (lf 837764097147093036) (lf 18143888236565) (lf 18143888236565)) (node (lf 127007083520195) (lf 126452293894246) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076801067) (lf 14899675230) (lf 61030076801067) (lf 61030076801067)) (lf 963880280480464968))) (node (node (node (lf 79791760605864921497911300) (lf 10201464856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 1035953265466703924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916739) (lf 7305703363693911605260) (lf 14295916739) (lf 14295916739)) (lf 3293449)) (node (node (lf 11879587985) (lf 117658213859356) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 8043735289215570313288) (lf 12819226791) (lf 12819226791)) (node (lf 119311240331416) (lf 1071957876451164182) (lf 119311240331416) (lf 119311240331416)) (lf 3391821)) (node (node (lf 18143619751945) (lf 1053958868151468072) (lf 18143619751945) (lf 18143619751945)) (node (lf 483373) (lf 1035944470044786772) (lf 483373) (lf 483373)) (node (lf 108203214782563847118798886) (lf 118758396592166) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3489988619)) (node (node (lf 6375612447) (lf 981879284820557868) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745223) (lf 7969660047360073564168) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856929895) (lf 13288128580) (lf 62129856929895) (lf 62129856929895)) (lf 15436144742)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128652189565034) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625473221738958618640) (lf 100063074762804) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99740291179273090748661770) (lf 8560036922513145774088) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 122060286967896) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 8633850931400998748188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 7896161326730020814902) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1761367) (lf 720657308803399700) (lf 1761367) (lf 1761367)) (lf 3522841)) (node (node (lf 29138736029701) (lf 94561490010152) (lf 29138736029701) (lf 29138736029701)) (node (lf 3557072917) (lf 1026930674659786824) (lf 3557072917) (lf 3557072917)) (node (lf 122610245099727) (lf 7305703374689027883040) (lf 122610245099727) (lf 122610245099727)) (lf 3457381)) (node (node (lf 119307817394313) (lf 8053981224) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564833) (lf 126458467762266) (lf 1564833) (lf 1564833)) (node (lf 1908841) (lf 999900284157935664) (lf 1908841) (lf 1908841)) (lf 102263909990452))) (node (node (node (lf 1089541) (lf 1026904284635398168) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 109959216431156) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 7305766411889671651336) (lf 1679437) (lf 1679437)) (lf 8121147447)) (node (node (lf 81605370723245044590002182) (lf 85770363109404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 1053942376819408950) (lf 26941055131685) (lf 26941055131685)) (node (lf 135804250415255) (lf 8560081965106489327636) (lf 135804250415255) (lf 135804250415255)) (lf 3260715)) (node (node (lf 954848892909928580) (lf 8456142888) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841239) (lf 119860458373196) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504023779) (lf 8781623044573571514400) (lf 15504023779) (lf 15504023779)) (lf 3359091)) (node (node (lf 102814874558611) (lf 7822239236948668891180) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042054213) (lf 15436071014) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139051561) (lf 1071961177267748926) (lf 57731139051561) (lf 57731139051561)) (lf 100064014286859))) (node (node (node (lf 73735) (lf 112160387203096) (lf 73735) (lf 73735)) (node (lf 125355869642914) (lf 14630469684) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893198023) (lf 8781650052977196253192) (lf 13893198023) (lf 13893198023)) (lf 1720444884563640414)) (node (node (lf 1187857) (lf 900805694897848348) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 12483166266) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882073) (lf 8560289130689348747284) (lf 66526426882073) (lf 66526426882073)) (lf 3195205)) (node (node (lf 118209782210711) (lf 109959619084328) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576050203) (lf 119860995244116) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474425509) (lf 828755801064947750) (lf 128108474425509) (lf 128108474425509)) (lf 3408255)) (node (node (lf 2214830101) (lf 900814491930394668) (lf 2214830101) (lf 2214830101)) (node (lf 118211393151171) (lf 5460866824533992112136) (lf 118211393151171) (lf 118211393151171)) (node (lf 1630363545428901930) (lf 1044953873154637912) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 13690830855))) (node (node (node (lf 684626317392527492) (lf 774704900767809564) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 22542605918217) (lf 1053968763756265524) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 12349177868) (lf 14430134419) (lf 14430134419)) (lf 3260685)) (node (node (lf 1812127763) (lf 119857237147676) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688745) (lf 954873079682203720) (lf 62125695688745) (lf 62125695688745)) (node (lf 1558297154224275530) (lf 108861718052886) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424597)) (node (node (lf 10330573011789929414664) (lf 14362001448) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 368669) (lf 116556286525524) (lf 368669) (lf 368669)) (node (lf 128108608643239) (lf 8560262118987189125158) (lf 128108608643239) (lf 128108608643239)) (lf 1105960)) (node (node (lf 4228112407) (lf 11543642156) (lf 4228112407) (lf 4228112407)) (node (lf 48933166948361) (lf 7969669054559328321544) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324327) (lf 15570108484) (lf 69826438324327) (lf 69826438324327)) (lf 15704342539)))) (node (node (node (node (lf 1335429) (lf 6346382606463792283672) (lf 1335429) (lf 1335429)) (node (lf 10805829789) (lf 1035930175722176564) (lf 10805829789) (lf 10805829789)) (node (lf 120410282221763) (lf 828759097586614280) (lf 120410282221763) (lf 120410282221763)) (node (lf 1666396739890462770) (lf 130856782774366) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112710479126669) (lf 819740897712701468) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204227498147) (lf 117659958689846) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232641470487) (lf 8560009907512451268628) (lf 52232641470487) (lf 52232641470487)) (lf 3293467)) (node (node (lf 83417800140907063963435012) (lf 1035922479140667432) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 1035937873914544200) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610177982622) (lf 1044936279357980704) (lf 122610177982622) (lf 122610177982622)) (lf 3408231)) (node (node (lf 7969714099905612644488) (lf 837764092583641132) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104465954111648) (lf 14630764634) (lf 104465954111648) (lf 104465954111648)) (node (lf 57731273498665) (lf 7969849220534656024624) (lf 57731273498665) (lf 57731273498665)) (lf 126453166161972))) (node (node (node (lf 4630585349) (lf 7822194189957278826520) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 112158239719476) (lf 15235080355) (lf 15235080355)) (node (lf 182524098150412) (lf 108860778528776) (lf 182524098150412) (lf 182524098150412)) (lf 7986798679)) (node (node (lf 1433745) (lf 819740902544556060) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 109963645616186) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061571270) (lf 104463537258516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3473717)) (node (node (lf 47832446984211) (lf 1035930175722176552) (lf 47832446984211) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 128656551526476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772475619) (lf 828753601907441700) (lf 15772475619) (lf 15772475619)) (lf 3375481)) (node (node (lf 120409073901723) (lf 7379535393577343860780) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926681079912863791333380) (lf 983152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500509225) (lf 972886383511928902) (lf 66527500509225) (lf 66527500509225)) (lf 12482723851))) (node (node (node (lf 1122439) (lf 954846691403137048) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 119854821228596) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714439) (lf 7305604284502109274124) (lf 16040714439) (lf 16040714439)) (lf 3195139)) (node (node (lf 2214731785) (lf 8633995046589074866204) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 102262635364410) (lf 7449468967) (lf 7449468967)) (node (lf 66526426767385) (lf 7305703369191469744150) (lf 66526426767385) (lf 66526426767385)) (lf 3227975)) (node (node (lf 7896026205551489900678) (lf 1026932871938015272) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015911211163) (lf 126458065109076) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369781412) (lf 891813892429758502) (lf 15369781412) (lf 15369781412)) (lf 9060024331)) (node (node (lf 88521223348365) (lf 8412670155297269645356) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486430125394151096454) (lf 76974940848136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411765419) (lf 891817184522174526) (lf 131407411765419) (lf 131407411765419)) (lf 14362402902))) (node (node (node (lf 900803498022609030) (lf 85769423487004) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57727112241161) (lf 128650914381876) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 8781541968785162420236) (lf 1744981) (lf 1744981)) (lf 3260687)) (node (node (lf 14161191059) (lf 10469900316) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 963880279876485192) (lf 11879686289) (lf 11879686289)) (node (lf 12765570287405265141786) (lf 130851950936086) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3359067)) (node (node (lf 88520954929289) (lf 15435874344) (lf 88520954929289) (lf 88520954929289)) (node (lf 11732696719070564040734) (lf 125358687682646) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 135805324288199) (lf 8781695105466144456742) (lf 135805324288199) (lf 135805324288199)) (lf 9329049640)) (node (node (lf 10805829783) (lf 1026915280557473836) (lf 10805829783) (lf 10805829783)) (node (lf 128107668906183) (lf 828750301493461000) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407344877742) (lf 1071975465952673860) (lf 131407344877742) (lf 131407344877742)) (lf 983051)))) (node (node (node (node (lf 1597575) (lf 8633778871607937433624) (lf 1597575) (lf 1597575)) (node (lf 10805813393) (lf 102263037575220) (lf 10805813393) (lf 10805813393)) (node (lf 129206509461699) (lf 101164197117960) (lf 129206509461699) (lf 129206509461699)) (lf 1859795)) (node (node (lf 112711552835717) (lf 963856087936040988) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167055019) (lf 126456051843126) (lf 129205167055019) (lf 129205167055019)) (node (lf 103367511405016791359471638) (lf 6494001592850987663380) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3277089)) (node (node (lf 117108525670547) (lf 102258474123304) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091763) (lf 109959619412040) (lf 105015777091763) (lf 105015777091763)) (node (lf 1859683) (lf 1044923081460056096) (lf 1859683) (lf 1859683)) (lf 3391851)) (node (node (lf 7969822190145161560200) (lf 11543150636) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 13624729795) (lf 126459138850916) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 7969885249331675054128) (lf 66527500755017) (lf 66527500755017)) (lf 9060728884))) (node (node (node (lf 9463472261) (lf 10200973336) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 1053958868151468084) (lf 1351717) (lf 1351717)) (node (lf 1679500) (lf 118756383326216) (lf 1679500) (lf 1679500)) (lf 16577781943)) (node (node (lf 1695883) (lf 8633913981795782049820) (lf 1695883) (lf 1695883)) (node (lf 96768634470564) (lf 116560715481146) (lf 96768634470564) (lf 96768634470564)) (node (lf 9076798002144061472918) (lf 7969885233938512265236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522871)) (node (node (lf 84023517546408279848181766) (lf 918844280247222312) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651826838) (lf 1026932873280389196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772442787) (lf 7969786163542802956324) (lf 15772442787) (lf 15772442787)) (lf 3473785)) (node (node (lf 8043618172539944263818) (lf 8486340038001930223660) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 98531217785703672605851654) (lf 1035953266674679908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 13557497930) (lf 128108541542600) (lf 128108541542600)) (lf 102263910498362))) (node (node (node (lf 1122313) (lf 119856968712216) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 15704342580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107603027) (lf 828753600296828940) (lf 6107603027) (lf 6107603027)) (lf 3383707)) (node (node (lf 10805715085) (lf 8634031075386093895708) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 8633995070778330677320) (lf 16040468655) (lf 16040468655)) (node (lf 119311307448473) (lf 12349259798) (lf 119311307448473) (lf 119311307448473)) (lf 3490121)) (node (node (lf 13745439023113) (lf 112158642372648) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155389082) (lf 14228111444) (lf 104466155389082) (lf 104466155389082)) (node (lf 61029942616103) (lf 1044936279760633894) (lf 61029942616103) (lf 61029942616103)) (lf 83571339624459)) (node (node (lf 86321998758028) (lf 117659287601196) (lf 86321998758028) (lf 86321998758028)) (node (lf 1646665) (lf 6124985639985762959368) (lf 1646665) (lf 1646665)) (node (lf 130857655943338) (lf 7969885257028256448574) (lf 130857655943338) (lf 130857655943338)) (lf 119855223881739))) (node (node (node (lf 352267) (lf 6862963500321660567580) (lf 352267) (lf 352267)) (node (lf 57727649128457) (lf 8456699956) (lf 57727649128457) (lf 57727649128457)) (node (lf 1531270608053633044) (lf 8560262104693537964044) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162391)) (node (node (lf 12013756563) (lf 1026906485001322524) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 126457259802696) (lf 3959873587) (lf 3959873587)) (node (lf 122060489244874) (lf 8781650060673777647638) (lf 122060489244874) (lf 122060489244874)) (lf 3490139)) (node (node (lf 119307280507017) (lf 1032232) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292335) (lf 14362280022) (lf 12819292335) (lf 12819292335)) (node (lf 127008828350631) (lf 1044936280029069354) (lf 127008828350631) (lf 127008828350631)) (lf 837764098019508268)) (node (node (lf 12819095707) (lf 1035922480751755308) (lf 12819095707) (lf 12819095707)) (node (lf 127557845983430) (lf 828752500516749320) (lf 127557845983430) (lf 127557845983430)) (node (lf 1076488969238724782) (lf 127556637229126) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1035953267949748324))))) (node (node (node (node (node (lf 286725) (lf 126453166243942) (lf 286725) (lf 286725)) (node (lf 8191210140627843104918) (lf 12214255668) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127557845983368) (lf 828753600028393480) (lf 127557845983368) (lf 127557845983368)) (node (lf 202317723664432) (lf 122059347443786) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 1663115) (lf 94568469331996) (lf 1663115) (lf 1663115)) (node (lf 58827831877675) (lf 900819988549009462) (lf 58827831877675) (lf 58827831877675)) (node (lf 118761551708308) (lf 693635711039127572) (lf 118761551708308) (lf 118761551708308)) (lf 3326231)) (node (node (lf 46732801122323) (lf 1053928082228723740) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824083) (lf 8486529204579442917448) (lf 12550824083) (lf 12550824083)) (node (lf 69825364451415) (lf 108861986488346) (lf 69825364451415) (lf 69825364451415)) (lf 3375461)) (node (node (lf 119307280490633) (lf 126451891093544) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819308721) (lf 117656200806486) (lf 12819308721) (lf 12819308721)) (node (lf 9076843046387410583718) (lf 909828291610361904) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 100059182432267))) (node (node (node (lf 1597587) (lf 900803493189976088) (lf 1597587) (lf 1597587)) (node (lf 3422904355) (lf 1026930672914726964) (lf 3422904355) (lf 3422904355)) (node (lf 8634058124478226456714) (lf 1044936277747367944) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8523817079)) (node (node (lf 7527046286980775231620) (lf 1053928081825628188) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913990596238000266) (lf 1026920778115612726) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 122610110881943) (lf 7305703368091958116372) (lf 122610110881943) (lf 122610110881943)) (lf 3457321)) (node (node (lf 702645114753925252) (lf 128649974415400) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107859607) (lf 954875279242330188) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181492323) (lf 127554087092256) (lf 7181492323) (lf 7181492323)) (lf 3441009)) (node (node (lf 87421711769747) (lf 94566053478444) (lf 87421711769747) (lf 87421711769747)) (node (lf 1017928978064261315) (lf 128658296356966) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 62129454227497) (lf 8560289146082511536176) (lf 62129454227497) (lf 62129454227497)) (lf 1053942377691824182))) (node (node (node (lf 11074183301) (lf 83571339853848) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 1035945568885194804) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 8560262102494514708488) (lf 6375989319) (lf 6375989319)) (lf 206716307161176)) (node (node (lf 1695903) (lf 109961632350236) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603545) (lf 8191327227616722354196) (lf 48934106603545) (lf 48934106603545)) (lf 3350935)) (node (node (lf 118208171548823) (lf 1053952271081603112) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341803) (lf 117661971955796) (lf 4228341803) (lf 4228341803)) (node (lf 1603338648727339044) (lf 127554355527716) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3416479)) (node (node (lf 18143888236557) (lf 7896107278036934131756) (lf 18143888236557) (lf 18143888236557)) (node (lf 118211393167559) (lf 128650914431082) (lf 118211393167559) (lf 118211393167559)) (node (lf 61030076604459) (lf 15570763880) (lf 61030076604459) (lf 61030076604459)) (lf 13422878792))) (node (node (node (lf 79791760605869319544422404) (lf 10201530392) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035927981061849222) (lf 125351842578484) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916691) (lf 96766418878476) (lf 14295916691) (lf 14295916691)) (lf 3178765)) (node (node (lf 792721505079361672) (lf 8634040082585348653084) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040452263) (lf 116561655005256) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 7305766419586253045782) (lf 1794139) (lf 1794139)) (lf 3457357)) (node (node (lf 48929945329673) (lf 116556286296104) (lf 48929945329673) (lf 48929945329673)) (node (lf 483357) (lf 1035944470984310868) (lf 483357) (lf 483357)) (node (lf 108203214782563847118569510) (lf 122056931524646) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 9328558120)) (node (node (lf 2080595991) (lf 125355869110316) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 828744803935240200) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574827) (lf 13556596804) (lf 69826572574827) (lf 69826572574827)) (lf 15435874315)))) (node (node (node (node (lf 1106053) (lf 128651317035019) (lf 1106053) (lf 1106053)) (node (lf 1297054836638056464) (lf 100063611633716) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 99740291233317385788735498) (lf 8781397851398063046664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 127557845188696) (lf 811091) (lf 811091))) (node (node (lf 86321394720901) (lf 774704905331245084) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816082665643) (lf 116560447045686) (lf 102816082665643) (lf 102816082665643)) (node (lf 52232775721031) (lf 7305631310497920057364) (lf 52232775721031) (lf 52232775721031)) (lf 3162395)) (node (node (lf 46732801155093) (lf 837764092583575592) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 8634112164368642523208) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245099679) (lf 12349341728) (lf 122610245099679) (lf 122610245099679)) (lf 3506533)) (node (node (lf 119309428072601) (lf 8456634408) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515697) (lf 128657491050586) (lf 1515697) (lf 1515697)) (node (lf 62129454243941) (lf 1044936280431722544) (lf 62129454243941) (lf 62129454243941)) (lf 1105972))) (node (node (node (lf 872488965) (lf 83570400231448) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 109959619084340) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 104462731952136) (lf 42336231399437) (lf 42336231399437)) (lf 8523800679)) (node (node (lf 1187979) (lf 100066027552796) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 100063612108854) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609976631495) (lf 12349243412) (lf 122609976631495) (lf 122609976631495)) (lf 3309867)) (node (node (lf 954848893111279748) (lf 12214255656) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 100617327796375) (lf 8634058123372137234508) (lf 100617327796375) (lf 100617327796375)) (node (lf 15772459235) (lf 8560289137286418513952) (lf 15772459235) (lf 15772459235)) (lf 3391859)) (node (node (lf 120407060603027) (lf 100067101294636) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042086981) (lf 15704391786) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 1507396) (lf 66528037642313) (lf 66528037642313)) (lf 963872580610506763))) (node (node (node (lf 188423) (lf 116558433779736) (lf 188423) (lf 188423)) (node (lf 125355399856260) (lf 1026940568519524404) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972619) (lf 7305577262904345001996) (lf 14966972619) (lf 14966972619)) (lf 1720444884563640382)) (node (node (lf 1140957193) (lf 900805695837372444) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 12483231802) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865737) (lf 828750302432985110) (lf 66526426865737) (lf 66526426865737)) (lf 3227973)) (node (node (lf 6715326495144419672198) (lf 954875276826345512) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11584834533905444192282) (lf 8486484175180238897236) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15571132642) (lf 828759099599880230) (lf 15571132642) (lf 15571132642)) (lf 3441023)) (node (node (lf 88521223397525) (lf 112161729380396) (lf 88521223397525) (lf 88521223397525)) (node (lf 127008023044291) (lf 5682227753418909384712) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630361895557480490) (lf 1044957171689521246) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 14228185172))) (node (node (node (lf 7379382255801213173892) (lf 85765396955164) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112241189) (lf 126451354222644) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698569923) (lf 1044936278015803404) (lf 14698569923) (lf 14698569923)) (lf 3293453)) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 954873080219074632) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558297154224275482) (lf 8781541974282720559126) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490133)) (node (node (lf 84122774184073) (lf 117655797940264) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 116556689178708) (lf 1564735) (lf 1564735)) (node (lf 135805726957799) (lf 8781623047872106397734) (lf 135805726957799) (lf 135805726957799)) (lf 125353654517800)) (node (node (lf 6375596055) (lf 11543707692) (lf 6375596055) (lf 6375596055)) (node (lf 57729259970569) (lf 8191029983444245594120) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411994831) (lf 15972810820) (lf 131407411994831) (lf 131407411994831)) (lf 1106032)))) (node (node (node (node (lf 1597573) (lf 702645108243398680) (lf 1597573) (lf 1597573)) (node (lf 10805829785) (lf 1053944574500094004) (lf 10805829785) (lf 10805829785)) (node (lf 129206375243971) (lf 96766150443016) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023651) (lf 130857453863016) (lf 2023651) (lf 2023651))) (node (node (lf 112711552868493) (lf 837755296490618908) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167038635) (lf 963870383869182006) (lf 129205167038635) (lf 129205167038635)) (node (lf 52232641372183) (lf 6125057704176870785044) (lf 52232641372183) (lf 52232641372183)) (lf 3178785)) (node (node (lf 83418980732527781374738436) (lf 94565516541992) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503578662) (lf 1053952271484534856) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610177917086) (lf 1071957877122252832) (lf 122610177917086) (lf 122610177917086)) (lf 3424615)) (node (node (lf 7969822190145161576596) (lf 900814488306352172) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4765294659) (lf 1035947768579670106) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642343) (lf 11811717168) (lf 66528037642343) (lf 66528037642343)) (lf 9329049652))) (node (node (node (lf 1409392645) (lf 94568200896536) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 14227767348) (lf 12013887651) (lf 12013887651)) (node (lf 1679562) (lf 7969885227341442498568) (lf 1679562) (lf 1679562)) (lf 7986798647)) (node (node (lf 1695889) (lf 7822257242551085383708) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 900822188511789114) (lf 97318390292621) (lf 97318390292621)) (node (lf 8191327264458147414166) (lf 7969849205141493235732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3522869)) (node (node (lf 47832447049751) (lf 1053944574500093992) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 13691125836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007363) (lf 7969741127546529169444) (lf 15504007363) (lf 15504007363)) (lf 3408249)) (node (node (lf 120409073868947) (lf 7896044227642150830124) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630279) (lf 1032304) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 999907981276201030) (lf 128108608659657) (lf 128108608659657)) (lf 12483387450))) (node (node (node (lf 1237127) (lf 954846691940007960) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 119855223881780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845519) (lf 720652910756888588) (lf 16040845519) (lf 16040845519)) (lf 3482023)) (node (node (lf 3288473609) (lf 918820093407363100) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 102263038083130) (lf 7449600047) (lf 7449600047)) (node (lf 119311441764553) (lf 96767089967126) (lf 119311441764553) (lf 119311441764553)) (lf 3260743)) (node (node (lf 7896026205551422750854) (lf 1053954470104891432) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 102816351084699) (lf 128657088397396) (lf 102816351084699) (lf 102816351084699)) (node (lf 15571132580) (lf 909828290939273254) (lf 15571132580) (lf 15571132580)) (lf 963853892201398296)) (node (node (lf 720662262378037388) (lf 8486457131592242069548) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466154191170060422) (lf 5682263782215928414216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 129207851638955) (lf 12751241278) (lf 129207851638955) (lf 129207851638955)) (lf 14362001419))) (node (node (node (lf 1138699) (lf 85770363011100) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 128651317035060) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933972254741) (lf 118756651761676) (lf 48933972254741) (lf 48933972254741)) (lf 3293455)) (node (node (lf 10403111059) (lf 10469965852) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409680) (lf 119860189937736) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245066907) (lf 8560262110191096102934) (lf 122610245066907) (lf 122610245066907)) (lf 3391835)) (node (node (lf 101715631349911) (lf 15704342568) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819325111) (lf 126458199326806) (lf 12819325111) (lf 12819325111)) (node (lf 135805324288167) (lf 7305703380186586021930) (lf 135805324288167) (lf 135805324288167)) (lf 9329115176)) (node (node (lf 12819112095) (lf 1026915281094344748) (lf 12819112095) (lf 12819112095)) (node (lf 119310502125705) (lf 87970057289736) (lf 119310502125705) (lf 119310502125705)) (node (lf 1076488969238724782) (lf 111063962566726) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1138808)))) (node (node (node (node (lf 1204363) (lf 702645112269930520) (lf 1204363) (lf 1204363)) (node (lf 10805780625) (lf 918844280247222324) (lf 10805780625) (lf 10805780625)) (node (lf 129207314800843) (lf 891813890416492552) (lf 129207314800843) (lf 129207314800843)) (lf 1859763)) (node (node (lf 112711552966797) (lf 981870486713958428) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167022243) (lf 128655075131446) (lf 129205167022243) (lf 129205167022243)) (node (lf 119311441748167) (lf 7969741118750436147220) (lf 119311441748167) (lf 119311441748167)) (lf 3293473)) (node (node (lf 86321931657349) (lf 112155286732840) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 109959619477576) (lf 101717107957927) (lf 101717107957927)) (node (lf 6913040483) (lf 108862389141536) (lf 6913040483) (lf 6913040483)) (lf 3441003)) (node (node (lf 1269787) (lf 1026915279751774252) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 128658162139236) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 8781541988576371720240) (lf 66527500754985) (lf 66527500754985)) (lf 8456142859))) (node (node (node (lf 10000343173) (lf 1035911484024455192) (lf 10000343173) (lf 10000343173)) (node (lf 29140078370853) (lf 116555749425204) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695823) (lf 122054918258696) (lf 1695823) (lf 1695823)) (lf 16577650871)) (node (node (lf 1302663) (lf 837755300114546716) (lf 1302663) (lf 1302663)) (node (lf 96768634470540) (lf 954865384040333370) (lf 96768634470540) (lf 96768634470540)) (node (lf 9076798001593970114710) (lf 8781541973183208931348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391803)) (node (node (lf 84023517546408279781031942) (lf 954873077803057192) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 1035940072937799756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8634112179769926238370) (lf 8560081973902582349860) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506553)) (node (node (lf 8043618171440365453450) (lf 8633913990591875072044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768226848774) (lf 125352379547748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638249672) (lf 999910180299456586) (lf 15638249672) (lf 15638249672)) (lf 102263642112058))) (node (node (node (lf 40134926082057) (lf 125354526933016) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 917556) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107619411) (lf 91268860657676) (lf 6107619411) (lf 6107619411)) (lf 3178761)) (node (node (lf 11879456909) (lf 954848890426392604) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 918844282663174216) (lf 11745452199) (lf 11745452199)) (node (lf 119311374647496) (lf 972878684648833046) (lf 119311374647496) (lf 119311374647496)) (lf 3195211)) (node (node (lf 18143619768329) (lf 963886874261880872) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816283967642) (lf 1026937271326900308) (lf 102816283967642) (lf 102816283967642)) (node (lf 57731273252903) (lf 1071957877524906022) (lf 57731273252903) (lf 57731273252903)) (lf 10470088732)) (node (node (lf 87971467526284) (lf 963864886713696300) (lf 87971467526284) (lf 87971467526284)) (node (lf 48933166964805) (lf 6493920521460625080328) (lf 48933166964805) (lf 48933166964805)) (node (lf 129207784521898) (lf 118760007204926) (lf 129207784521898) (lf 129207784521898)) (lf 15301927012))) (node (node (node (lf 614411) (lf 7379472334386467536924) (lf 614411) (lf 614411)) (node (lf 10920940892388331929636) (lf 102266795671606) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1531272257522401300) (lf 828744804740546580) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211543)) (node (node (lf 14161240211) (lf 1026906485403975708) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 128656283091016) (lf 12550856883) (lf 12550856883)) (node (lf 122060489244826) (lf 720660607338283034) (lf 122060489244826) (lf 122060489244826)) (lf 3162463)) (node (node (lf 119309428007063) (lf 1035953265466703912) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292319) (lf 14362329174) (lf 12819292319) (lf 12819292319)) (node (lf 131407143297191) (lf 1071957877793341482) (lf 131407143297191) (lf 131407143297191)) (lf 11543830572)) (node (node (lf 14966579355) (lf 1053936878321745964) (lf 14966579355) (lf 14966579355)) (node (lf 118760746303624) (lf 90169080578056) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129856913457) (lf 130855172161606) (lf 62129856913457) (lf 62129856913457)) (lf 1053967664244621323))))) (node (node (node (node (node (lf 286739) (lf 126453166309478) (lf 286739) (lf 286739)) (node (lf 1318945) (lf 1026920777309929524) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 91268592222216) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 127556905664586) (lf 974947) (lf 974947))) (node (node (lf 1155085) (lf 8412490002516081475612) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 900819989488533558) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295908500) (lf 7305604288900155785236) (lf 14295908500) (lf 14295908500)) (lf 3408153)) (node (node (lf 29139004497941) (lf 1053928083168247836) (lf 29139004497941) (lf 29139004497941)) (node (lf 837769598262853778) (lf 1026930673720262728) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12913148743045081579550) (lf 8560027928508030550048) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3391845)) (node (node (lf 119309428007061) (lf 126452293746728) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564857) (lf 117656200872022) (lf 1564857) (lf 1564857)) (node (lf 9076870068535266164902) (lf 12349472816) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 100064886702132))) (node (node (node (lf 1597603) (lf 954846689523728408) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 1035937872303685684) (lf 11208532131) (lf 11208532131)) (node (lf 8634058123378647646346) (lf 1071957875511640072) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8121147495)) (node (node (lf 385055) (lf 85769423585308) (lf 385055) (lf 385055)) (node (lf 8633913991695749628042) (lf 1035927978309894198) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804250415303) (lf 96766955749396) (lf 135804250415303) (lf 135804250415303)) (lf 3162411)) (node (node (lf 954848893111279762) (lf 7516618792) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 135802102669463) (lf 117661435084876) (lf 135802102669463) (lf 135802102669463)) (node (lf 7181459523) (lf 130852622024736) (lf 7181459523) (lf 7181459523)) (lf 3457393)) (node (node (lf 102815008792731) (lf 94566456131628) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734412161093) (lf 15435956326) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500738633) (lf 8781650074967428808752) (lf 66527500738633) (lf 66527500738633)) (lf 100064887177270))) (node (node (node (lf 738671712145571973) (lf 102264782405656) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 125905692565637) (lf 117655261069364) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 8781623031379431981064) (lf 7449731143) (lf 7449731143)) (lf 206716307046488)) (node (node (lf 1695919) (lf 8486403079600620503068) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882121) (lf 8560262109091584475156) (lf 66526426882121) (lf 66526426882121)) (lf 3547567)) (node (node (lf 118209782161559) (lf 109958679560232) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341787) (lf 8486466160781729382484) (lf 4228341787) (lf 4228341787)) (node (lf 1603336999258325028) (lf 8560262117887677497380) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359103)) (node (node (lf 15944730714125) (lf 8043681230626878980140) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007486189767) (lf 128651317149802) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545429098570) (lf 15973417070) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 109960491827272))) (node (node (node (lf 110511187370117) (lf 10201579544) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035927981531652230) (lf 125352379449396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698602707) (lf 101164465553420) (lf 14698602707) (lf 14698602707)) (lf 3195149)) (node (node (lf 1204243) (lf 963856089681149980) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 8486457146985404858440) (lf 16040583343) (lf 16040583343)) (node (lf 52232909905995) (lf 10066886678) (lf 52232909905995) (lf 52232909905995)) (lf 3375445)) (node (node (lf 48930482233353) (lf 116556688949288) (lf 48930482233353) (lf 48930482233353)) (node (lf 434221) (lf 1053958868554301524) (lf 434221) (lf 434221)) (node (lf 131407277777123) (lf 127554489745446) (lf 131407277777123) (lf 131407277777123)) (lf 109960491499560)) (node (node (lf 4228112411) (lf 126455380754476) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 7305586267904576503816) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856929871) (lf 14496235588) (lf 62129856929871) (lf 62129856929871)) (lf 15436177510)))) (node (node (node (node (lf 1138821) (lf 9329115248) (lf 1138821) (lf 1138821)) (node (lf 1297054836638023696) (lf 100064014286900) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 120410416455883) (lf 828755799051681800) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 130856380121176) (lf 811059) (lf 811059))) (node (node (lf 112709673787525) (lf 774704905868115996) (lf 112709673787525) (lf 112709673787525)) (node (lf 129204361732267) (lf 8634031089679745056822) (lf 129204361732267) (lf 129204361732267)) (node (lf 52232775720983) (lf 87970862596116) (lf 52232775720983) (lf 52232775720983)) (lf 3195163)) (node (node (lf 46732801187861) (lf 11543085096) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 1035937872975020104) (lf 1499191) (lf 1499191)) (node (lf 122610177982670) (lf 972878685319921696) (lf 122610177982670) (lf 122610177982670)) (lf 3539301)) (node (node (lf 119309428007049) (lf 8456699944) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515681) (lf 14630649946) (lf 1515681) (lf 1515681)) (node (lf 66527500755045) (lf 1071957878195994672) (lf 66527500755045) (lf 66527500755045)) (lf 1138740))) (node (node (node (lf 1409359877) (lf 83570937102360) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 13690830900) (lf 11476983971) (lf 11476983971)) (node (lf 182524098199620) (lf 7969849198544423469064) (lf 182524098199620) (lf 182524098199620)) (lf 8523800663)) (node (node (lf 1187975) (lf 8486322014807327686684) (lf 1187975) (lf 1187975)) (node (lf 3288703013) (lf 100064014762038) (lf 3288703013) (lf 3288703013)) (node (lf 118211661586583) (lf 999900282278887444) (lf 118211661586583) (lf 118211661586583)) (lf 3391789)) (node (node (lf 1237015) (lf 100063611633704) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 125358016593996) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789635) (lf 8781650066171335786528) (lf 15369789635) (lf 15369789635)) (lf 3424627)) (node (node (lf 120409073885339) (lf 8412535047308448284716) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042021381) (lf 15704457322) (lf 55531042021381) (lf 55531042021381)) (node (lf 66528037642281) (lf 127555697705028) (lf 66528037642281) (lf 66528037642281)) (lf 12482723847))) (node (node (node (lf 319495) (lf 8486457120597125791768) (lf 319495) (lf 319495)) (node (lf 125355869642884) (lf 1035947767908483124) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040714443) (lf 81373255860236) (lf 16040714443) (lf 16040714443)) (lf 1720444884563509310)) (node (node (lf 2214731789) (lf 112160655638556) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 12483280954) (lf 7449468971) (lf 7449468971)) (node (lf 48933972287513) (lf 87970996813846) (lf 48933972287513) (lf 48933972287513)) (lf 3162439)) (node (node (lf 7895918115861830975622) (lf 981896874993221672) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911276715) (lf 981901274516242516) (lf 105015911276715) (lf 105015911276715)) (node (lf 127558718603428) (lf 7969786164642314584102) (lf 127558718603428) (lf 127558718603428)) (lf 3473791)) (node (node (lf 88521223397517) (lf 918828890037256236) (lf 88521223397517) (lf 88521223397517)) (node (lf 127008023109831) (lf 5903588682303826657288) (lf 127008023109831) (lf 127008023109831)) (node (lf 13355938164155175485482) (lf 1071978769453793374) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 14228217940))) (node (node (node (lf 900799099506311300) (lf 10469310492) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786663433) (lf 126452293746740) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569875) (lf 1071957875780075532) (lf 14698569875) (lf 14698569875)) (lf 3211535)) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (node (lf 62125695639569) (lf 954873080621727816) (lf 62125695639569) (lf 62125695639569)) (node (lf 1558297154224209946) (lf 122055857782806) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359063)) (node (node (lf 101715094462613) (lf 14630469672) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823216705591) (lf 116556689244244) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777095) (lf 8560289140584953397286) (lf 131407277777095) (lf 131407277777095)) (lf 126453166161960)) (node (node (lf 6375858207) (lf 11543756844) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745161) (lf 5903651732698609958920) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411994799) (lf 999917870841004100) (lf 131407411994799) (lf 131407411994799)) (lf 917515)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (node (lf 88521223381137) (lf 102262098051124) (lf 88521223381137) (lf 88521223381137)) (node (lf 129207314784459) (lf 7969786148149640167432) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023635) (lf 8560289168072744091736) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 900805692213329948) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082649251) (lf 119858981978166) (lf 102816082649251) (lf 102816082649251)) (node (lf 103367511432038939215151174) (lf 6493992585651732906004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211553)) (node (node (lf 86321931657363) (lf 94566053412904) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437512784544503578646) (lf 1053952272424058952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609909481630) (lf 104464342564896) (lf 122609909481630) (lf 122609909481630)) (lf 3457383)) (node (node (lf 7969822186296669536392) (lf 954857684640104492) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 5033730115) (lf 1053962167089184858) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243913) (lf 1044931877553078320) (lf 62129454243913) (lf 62129454243913)) (lf 9060679732))) (node (node (node (lf 4630683653) (lf 774702707247513624) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 1026937269984591924) (lf 15235113123) (lf 15235113123)) (node (lf 13758972044) (lf 8191246156226359771144) (lf 13758972044) (lf 13758972044)) (lf 7986667575)) (node (node (lf 1302667) (lf 102265050841116) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 112162668904506) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061571222) (lf 9932668948) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359031)) (node (node (lf 84022336846697872777953286) (lf 102262098051112) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 13691191372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007331) (lf 8560036937906308562980) (lf 15504007331) (lf 15504007331)) (lf 3424633)) (node (node (lf 6862900449933387776138) (lf 8043618180232095678508) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 47834058006599) (lf 1032312) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541542600) (lf 1044943977549987910) (lf 128108541542600) (lf 128108541542600)) (lf 1026922976333217803))) (node (node (node (lf 1368199) (lf 954846692342661144) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 15301640244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 7305631306099873546252) (lf 1728595) (lf 1728595)) (lf 3514795)) (node (node (lf 3288604689) (lf 116558702215196) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 112163608428616) (lf 11879702699) (lf 11879702699)) (node (lf 119311441764505) (lf 8781442895090918227990) (lf 119311441764505) (lf 119311441764505)) (lf 3293511)) (node (node (lf 1253401) (lf 112157702848552) (lf 1253401) (lf 1253401)) (node (lf 104466155454634) (lf 14227996756) (lf 104466155454634) (lf 104466155454634)) (node (lf 1892455) (lf 12349390886) (lf 1892455) (lf 1892455)) (lf 10201653272)) (node (node (lf 87971467575444) (lf 954857687056285740) (lf 87971467575444) (lf 87971467575444)) (node (lf 8486466157489772093574) (lf 5903624711100845686792) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130857656139978) (lf 972881979022803006) (lf 130857656139978) (lf 130857656139978)) (lf 14362435670))) (node (node (node (lf 106507) (lf 774704901304713244) (lf 106507) (lf 106507)) (node (lf 57727649128485) (lf 8053981236) (lf 57727649128485) (lf 57727649128485)) (node (lf 1531272257522516036) (lf 122055186694156) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3178773)) (node (node (lf 12013723795) (lf 10470015004) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 981894678385999944) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 8781623039076013375510) (lf 122610245001371) (lf 122610245001371)) (lf 3440987)) (node (node (lf 119307817394327) (lf 917544) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819325103) (lf 128657222615126) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 12349423658) (lf 128108608413863) (lf 128108608413863)) (lf 8456044555)) (node (node (lf 14966595743) (lf 1026915281496997932) (lf 14966595743) (lf 14966595743)) (node (lf 128106595147913) (lf 6125057697579801018376) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407344681134) (lf 118760544075846) (lf 131407344681134) (lf 131407344681134)) (lf 1106046)))) (node (node (node (node (lf 1335435) (lf 702645112806801432) (lf 1335435) (lf 1335435)) (node (lf 725166411895472272) (lf 954873077803057204) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129207314768067) (lf 12349145096) (lf 129207314768067) (lf 129207314768067)) (lf 1728691)) (node (node (lf 6346382602072256233604) (lf 10469408796) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6862972516324592599178) (lf 12214730806) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311441748119) (lf 828755799856988180) (lf 119311441748119) (lf 119311441748119)) (lf 3162407)) (node (node (lf 117108525703317) (lf 426024) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957911) (lf 116561923440716) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181475939) (lf 8781541979780278698016) (lf 7181475939) (lf 7181475939)) (lf 3457387)) (node (node (lf 85231410240267290920763402) (lf 1035922479140732972) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 15301738596) (lf 15235342531) (lf 15235342531)) (node (lf 57731273269289) (lf 118759067680816) (lf 57731273269289) (lf 57731273269289)) (lf 12214919222))) (node (node (node (lf 11074084997) (lf 1053925882802372632) (lf 11074084997) (lf 11074084997)) (node (lf 55528357437477) (lf 116556286296116) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302214727) (lf 127552476479496) (lf 5302214727) (lf 5302214727)) (lf 135805122822326)) (node (node (lf 1433735) (lf 837755300651417628) (lf 1433735) (lf 1433735)) (node (lf 95119165653132) (lf 117660227125306) (lf 95119165653132) (lf 95119165653132)) (node (lf 1777753) (lf 7969903248337021779988) (lf 1777753) (lf 1777753)) (lf 3244351)) (node (node (lf 100615582834835) (lf 13422362664) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 1053954470507790412) (lf 12416639129) (lf 12416639129)) (node (lf 1876069) (lf 1044936279626416164) (lf 1876069) (lf 1876069)) (lf 3539321)) (node (node (lf 8043618172539877081226) (lf 837764096207568940) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 98531217821735768159698950) (lf 1053968764695822438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638233288) (lf 1044946176573243466) (lf 15638233288) (lf 15638233288)) (lf 102263037575179))) (node (node (node (lf 79790579942186610048679940) (lf 126454038577176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 983092) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430150867) (lf 828755799320117260) (lf 14430150867) (lf 14430150867)) (lf 3211529)) (node (node (lf 10805715081) (lf 954848890963263516) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 918844283200045128) (lf 12819226795) (lf 12819226795)) (node (lf 119311374647448) (lf 999900282413105174) (lf 119311374647448) (lf 119311374647448)) (lf 3244363)) (node (node (lf 48930482233367) (lf 14227767336) (lf 48930482233367) (lf 48930482233367)) (node (lf 855786745484361882) (lf 1026937271729553492) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 61029808136231) (lf 11140628518) (lf 61029808136231) (lf 61029808136231)) (lf 10470121500)) (node (node (lf 2214846487) (lf 119858310889516) (lf 2214846487) (lf 2214846487)) (node (lf 57729259987013) (lf 828743704423596040) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071985919098699946) (lf 8560262132181328658494) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 15301640203))) (node (node (node (lf 1155211) (lf 7822194192156302082076) (lf 1155211) (lf 1155211)) (node (lf 10920940888539839889416) (lf 109963377180726) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 119311307530389) (lf 7305586274501646270484) (lf 119311307530389) (lf 119311307530389)) (lf 3227927)) (node (node (lf 7748434236364146507923) (lf 8634112140179386712092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 13422690376) (lf 12282388643) (lf 12282388643)) (node (lf 122060489179290) (lf 7305631313796454940698) (lf 122060489179290) (lf 122060489179290)) (lf 3277151)) (node (node (lf 88520954912905) (lf 125351842578472) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911309487) (lf 1035945570495938646) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076870068535266394310) (lf 108863060230186) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 11543085067)) (node (node (lf 12819095703) (lf 94566053969964) (lf 12819095703) (lf 12819095703)) (node (lf 127556839325832) (lf 7969732104954111623176) (lf 127556839325832) (lf 127556839325832)) (node (lf 202317723713640) (lf 8191327255104513048646) (lf 202317723713640) (lf 202317723713640)) (lf 125353654616164))))) (node (node (node (node (node (lf 548899) (lf 128652189499498) (lf 548899) (lf 548899)) (node (lf 10625473221738958618640) (lf 1035927976698888244) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 58829979623499) (lf 7969741112153366380552) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 130855440597066) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 8486276978811053899804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 918834387595395126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14497259668) (lf 828750302298767380) (lf 14497259668) (lf 14497259668)) (lf 3490073)) (node (node (lf 46731190542357) (lf 85770363600924) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187605) (lf 1026930674257133640) (lf 3557187605) (lf 3557187605)) (node (lf 105785658223678075989245982) (lf 7010555469509138186272) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3424613)) (node (node (lf 101715631349897) (lf 128650377510952) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564849) (lf 125358956118106) (lf 1564849) (lf 1564849)) (node (lf 9076870067985174806694) (lf 972878686393663536) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 102258474123275))) (node (node (node (lf 7158066364012550996100) (lf 10200875032) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 109958679560244) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478159274122) (lf 855758700554993672) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147479)) (node (node (lf 647215) (lf 85769960456220) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 1053942376416755766) (lf 1417261) (lf 1417261)) (node (lf 119311441649815) (lf 7969786154746709934100) (lf 119311441649815) (lf 119311441649815)) (lf 3244331)) (node (node (lf 954846693886673028) (lf 8053489704) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 8634040108973627719756) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181459491) (lf 8560262115688654241824) (lf 7181459491) (lf 7181459491)) (lf 3482023)) (node (node (lf 120407194837147) (lf 6863008545114027376684) (lf 120407194837147) (lf 120407194837147)) (node (lf 55530505183301) (lf 15436021862) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738601) (lf 1044939579503476798) (lf 66527500738601) (lf 66527500738601)) (lf 100064887242806))) (node (node (node (lf 1105927) (lf 109961363914776) (lf 1105927) (lf 1105927)) (node (lf 94569074278532) (lf 117656200593460) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449862223) (lf 8560289124092278980616) (lf 7449862223) (lf 7449862223)) (lf 69826438225983)) (node (node (lf 7600842271574581133446) (lf 8633977032190565351452) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 128655343566906) (lf 7449485359) (lf 7449485359)) (node (lf 48934106505241) (lf 8781623037976501747732) (lf 48934106505241) (lf 48934106505241)) (lf 3178821)) (node (node (lf 118209782145171) (lf 109959216431144) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576115755) (lf 963886876543598676) (lf 34638576115755) (lf 34638576115755)) (node (lf 1603338648727093284) (lf 8560289139485441769508) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3383707)) (node (node (lf 18143888187405) (lf 109962706092076) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023060679) (lf 8456700016) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630363545429098538) (lf 999917876880851032) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 109960223506504))) (node (node (node (lf 110511187435657) (lf 83570937692184) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786663461) (lf 125352782102580) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430134467) (lf 891813890684928012) (lf 14430134467) (lf 14430134467)) (lf 3244301)) (node (node (lf 1543675923) (lf 963856090620674076) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 8634031099575349706824) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 1044917583901917206) (lf 52232909840411) (lf 52232909840411)) (lf 3391829)) (node (node (lf 10330573015638421454868) (lf 981902372551442472) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 434205) (lf 1053958869493825620) (lf 434205) (lf 434205)) (node (lf 128108608643271) (lf 8191327237512327004198) (lf 128108608643271) (lf 128108608643271)) (lf 117656804573224)) (node (node (lf 6375596059) (lf 128654404042796) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745221) (lf 82472499068936) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826572574823) (lf 14898937924) (lf 69826572574823) (lf 69826572574823)) (lf 15704580202)))) (node (node (node (node (lf 1204357) (lf 9329164408) (lf 1204357) (lf 1204357)) (node (lf 88521357631641) (lf 12482723892) (lf 88521357631641) (lf 88521357631641)) (node (lf 129206509478091) (lf 93467615510536) (lf 129206509478091) (lf 129206509478091)) (node (lf 679987) (lf 127558247841886) (lf 679987) (lf 679987))) (node (node (lf 95118293082253) (lf 774704906270769180) (lf 95118293082253) (lf 95118293082253)) (node (lf 102815948431523) (lf 954863185017077814) (lf 102815948431523) (lf 102815948431523)) (node (lf 48934106488855) (lf 7969714097152671875092) (lf 48934106488855) (lf 48934106488855)) (lf 3277083)) (node (node (lf 46732801122309) (lf 1026915279751708712) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307680279) (lf 1035937873511891016) (lf 34638307680279) (lf 34638307680279)) (node (lf 1004422578034032798) (lf 999900283084193824) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359079)) (node (node (lf 6789122479188201341064) (lf 819749693805723692) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1450145) (lf 14630715482) (lf 1450145) (lf 1450145)) (node (lf 57731273498697) (lf 7305766433879904206896) (lf 57731273498697) (lf 57731273498697)) (lf 125351036878859))) (node (node (node (lf 2483101701) (lf 774702702281457688) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 112157702848564) (lf 12013854883) (lf 12013854883)) (node (lf 182524098199564) (lf 9127362568) (lf 182524098199564) (lf 182524098199564)) (lf 8523800631)) (node (node (lf 1302673) (lf 819740901605031964) (lf 1302673) (lf 1302673)) (node (lf 11068262641749675245580) (lf 100064014827574) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 122609976533143) (lf 1044936278552674324) (lf 122609976533143) (lf 122609976533143)) (lf 3391797)) (node (node (lf 47832447000599) (lf 12482723880) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 126457528238156) (lf 135802505322647) (lf 135802505322647)) (node (lf 15369789603) (lf 6494001601647080685604) (lf 15369789603) (lf 15369789603)) (lf 3252619)) (node (node (lf 102815008776339) (lf 819749698637578284) (lf 102815008776339) (lf 102815008776339)) (node (lf 97926090784102505085681668) (lf 15704506474) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129453998121) (lf 13289062470) (lf 62129453998121) (lf 62129453998121)) (lf 12483354682))) (node (node (node (lf 581639) (lf 8634031073187070640152) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 119854284357684) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 693631312992616460) (lf 14966972615) (lf 14966972615)) (lf 3162371)) (node (node (lf 3288473613) (lf 8486421093999130017820) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 1053944575440011322) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865689) (lf 828759098526138390) (lf 66526426865689) (lf 66526426865689)) (lf 3211591)) (node (node (lf 7896026202252887867526) (lf 13690830888) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911276699) (lf 125358553464916) (lf 105015911276699) (lf 105015911276699)) (node (lf 127558718603428) (lf 8560081975002093977638) (lf 127558718603428) (lf 127558718603428)) (lf 3506559)) (node (node (lf 86322065875085) (lf 116559775957036) (lf 86322065875085) (lf 86322065875085)) (node (lf 7896134315035445444742) (lf 828739306377019400) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407411962027) (lf 1071984267011932264) (lf 131407411962027) (lf 131407411962027)) (lf 116556688949259))) (node (node (node (lf 900803497552822404) (lf 1053928081825529884) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57727649128487) (lf 128650377510964) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043744303020015894674) (lf 108861046964236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244303)) (node (node (lf 12013707411) (lf 128653330300956) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 117661166649416) (lf 11879702701) (lf 11879702701)) (node (lf 1558295504352788506) (lf 127553416003606) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490135)) (node (node (lf 119307280507029) (lf 15301640232) (lf 119307280507029) (lf 119307280507029)) (node (lf 11732412989545260630046) (lf 119861129461846) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407277777063) (lf 8781650069469870669862) (lf 131407277777063) (lf 131407277777063)) (lf 128652189450280)) (node (node (lf 10805829787) (lf 8486529189186280128556) (lf 10805829787) (lf 10805829787)) (node (lf 12101532535098123534404) (lf 84671522357256) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 131407344877774) (lf 1044953867785797700) (lf 131407344877774) (lf 131407344877774)) (lf 1106040)))) (node (node (node (node (lf 1335431) (lf 8486204919017992585240) (lf 1335431) (lf 1335431)) (node (lf 10805813401) (lf 102262634922036) (lf 10805813401) (lf 10805813401)) (node (lf 120410416439491) (lf 8560081958509419560968) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023603) (lf 8781695132953935151192) (lf 2023603) (lf 2023603))) (node (node (lf 112710479093893) (lf 954848888547082268) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204361715875) (lf 125356540198966) (lf 129204361715875) (lf 129204361715875)) (node (lf 103367511432038939215151126) (lf 8560027921910960783380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244321)) (node (node (lf 117108257235091) (lf 94566456066088) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512780695877238806) (lf 109959216758856) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1004422578034032798) (lf 10737975328) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359083)) (node (node (lf 7969822190145161576584) (lf 981879282806980652) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5033746499) (lf 119855224062042) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243881) (lf 108863462883376) (lf 62129454243881) (lf 62129454243881)) (lf 9329115188))) (node (node (node (lf 4630814725) (lf 837753097467363352) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 1035944469373550644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758972044) (lf 111059801817096) (lf 13758972044) (lf 13758972044)) (lf 16577781975)) (node (node (lf 1433739) (lf 8486340029205837201436) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 8633995063081749282874) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076770979996205891734) (lf 108861583835156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424567)) (node (node (lf 84023517438318590189256710) (lf 102263037575208) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076626847213796245654) (lf 13691240524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772442819) (lf 828759099465662500) (lf 15772442819) (lf 15772442819)) (lf 3449251)) (node (node (lf 8043492070650799079562) (lf 102266124582956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98530627489893313900199942) (lf 1035953266137808996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638249700) (lf 1071965575314260038) (lf 15638249700) (lf 15638249700)) (lf 102263642062906))) (node (node (node (lf 1630343) (lf 117657945423896) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 15435874356) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5839167571) (lf 87970325725196) (lf 5839167571) (lf 5839167571)) (lf 3547567)) (node (node (lf 9731940489) (lf 8486457122796149047324) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 8486421118188385828936) (lf 11879702695) (lf 11879702695)) (node (lf 119311441666201) (lf 101165136642070) (lf 119311441666201) (lf 119311441666201)) (lf 3342663)) (node (node (lf 18143619768341) (lf 112158239719464) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466155454618) (lf 14228062292) (lf 104466155454618) (lf 104466155454618)) (node (lf 61029942616135) (lf 972878685722574886) (lf 61029942616135) (lf 61029942616135)) (lf 10201686040)) (node (node (lf 87971467575436) (lf 954857687458938924) (lf 87971467575436) (lf 87971467575436)) (node (lf 8486466157489704943750) (lf 6051198663690790535176) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130857656139946) (lf 108864402407486) (lf 130857656139946) (lf 130857656139946)) (lf 14630838362))) (node (node (node (lf 221195) (lf 6715389547731715719196) (lf 221195) (lf 221195)) (node (lf 57727112224777) (lf 8456634420) (lf 57727112224777) (lf 57727112224777)) (node (lf 1531272257522515988) (lf 130851279847436) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195157)) (node (node (lf 14161207443) (lf 1026906484464451612) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 125357748158536) (lf 3691421747) (lf 3691421747)) (node (lf 120410684874907) (lf 8560289131788860375062) (lf 120410684874907) (lf 120410684874907)) (lf 3473755)) (node (node (lf 101715094462601) (lf 983080) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325087) (lf 14362214486) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526567) (lf 999900283755282474) (lf 131407143526567) (lf 131407143526567)) (lf 94567328546860)) (node (node (lf 10671579287) (lf 1035922479812231212) (lf 10671579287) (lf 10671579287)) (node (lf 128107668906121) (lf 6493992579054663139336) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407076245678) (lf 122059079008326) (lf 131407076245678) (lf 131407076245678)) (lf 1032203)))) (node (node (node (node (lf 1597579) (lf 702645113209454616) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 981894675969933364) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 972878683709308936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 135255098540210)) (node (node (lf 7526974222789667537028) (lf 1026906483658752028) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 12214796342) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122610110881991) (lf 828759098391920660) (lf 122610110881991) (lf 122610110881991)) (lf 3227943)) (node (node (lf 117108257235077) (lf 125351036878888) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091751) (lf 8486457149184428113996) (lf 105015777091751) (lf 105015777091751)) (node (lf 6778806339) (lf 118757993938976) (lf 6778806339) (lf 6778806339)) (lf 3285391)) (node (node (lf 85232590831888008332066826) (lf 1053936877918650412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 15301804132) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 8560262124484747264048) (lf 66528037642341) (lf 66528037642341)) (lf 1026920779927552054))) (node (node (node (lf 10000375941) (lf 83570400329752) (lf 10000375941) (lf 10000375941)) (node (lf 55528894308389) (lf 116556688949300) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989323) (lf 130851011411976) (lf 6375989323) (lf 6375989323)) (lf 1693419988264484952)) (node (node (lf 1695879) (lf 837755301054070812) (lf 1695879) (lf 1695879)) (node (lf 96768634421388) (lf 119859250413626) (lf 96768634421388) (lf 96768634421388)) (node (lf 48934106603593) (lf 118757188632596) (lf 48934106603593) (lf 48934106603593)) (lf 3277119)) (node (node (lf 118207768879251) (lf 1026930672914726952) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416630936) (lf 1053954471447314508) (lf 12416630936) (lf 12416630936)) (node (lf 55531981545509) (lf 8560145024297365651492) (lf 55531981545509) (lf 55531981545509)) (lf 3187075)) (node (node (lf 1286173) (lf 837764096744439852) (lf 1286173) (lf 1286173)) (node (lf 113812943986883) (lf 126451891175526) (lf 113812943986883) (lf 113812943986883)) (node (lf 1925227) (lf 14497022040) (lf 1925227) (lf 1925227)) (lf 918844284475113544))) (node (node (node (lf 79791760533807327459983364) (lf 128653061865496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 819750800901554310) (lf 1032244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698586323) (lf 7010555458514021908492) (lf 14698586323) (lf 14698586323)) (lf 3227913)) (node (node (lf 11879456905) (lf 954848891365916700) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 918844283602698312) (lf 16040452267) (lf 16040452267)) (node (lf 119311374549144) (lf 1044936278686892054) (lf 119311374549144) (lf 119311374549144)) (lf 3375437)) (node (node (lf 48929945346057) (lf 1026937269984591912) (lf 48929945346057) (lf 48929945346057)) (node (lf 483381) (lf 8634112170965712289876) (lf 483381) (lf 483381)) (node (lf 65427854647335) (lf 108862791794726) (lf 65427854647335) (lf 65427854647335)) (lf 85770362912779)) (node (node (lf 4228128799) (lf 8412697176895033917484) (lf 4228128799) (lf 4228128799)) (node (lf 40136939708425) (lf 81372987424776) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 8781623061066245931070) (lf 1957999) (lf 1957999)) (lf 15301959780))) (node (node (node (lf 1269899) (lf 7895981168451274506268) (lf 1269899) (lf 1269899)) (node (lf 10920940892388331913224) (lf 8486403093894271664182) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14497259730) (lf 7969669061156398088212) (lf 14497259730) (lf 14497259730)) (lf 3277079)) (node (node (lf 1220629) (lf 1035913683719208988) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 13422755912) (lf 12282388627) (lf 12282388627)) (node (lf 120410617757850) (lf 828759098794573850) (lf 120410617757850) (lf 120410617757850)) (lf 3318163)) (node (node (lf 119307817394325) (lf 125352379449384) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911309471) (lf 1053959969005453398) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870068535266394278) (lf 8781541985277836836906) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1053936877918584843)) (node (node (lf 14966579351) (lf 837769590141796404) (lf 14966579351) (lf 14966579351)) (node (lf 1044953874296258696) (lf 8560027915313891016712) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1657386792662138928) (lf 8781623065464292442182) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 125352782102539))))))
set_option maxRecDepth 524288 in
private def p25489 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1a362c7430dc11ab63a186ac8d671b1435946898d8a1a2237cc7010df11bbe38086ee8dd71c0437546d98e021b6238ec7270e391c5639387148dc71c9c37147098e4e1c22308c7470c211c5e3a387168e1f1d1c38746fd8e3e1bf234cc71f0d311b263a086c88c231ca4308498b809a262a75ec0d700721b32737c0551da101a602880689cd3020473746c781021b1a72dc0811cd139660218e58883f020c20f40a380fa028a050c07d0141097e02a825e8843020c210442581061092131c05504c5098602a826084cb015413242a581020a9214ec08105390a7e040829e854302041504e3b810238ea151c08105450f4602b83d08297014c0a5415180a605420a9c05302a501ae028806a80e30144038409f80fa027a04ec07d0139053e029814e829b014c0a6406d80a201b2711c07f1c4506de03f81b6836b01fc0da41bb80fe06ea1e9c05707a50f5602b83d4879f015c1e74e498732392271fc03d1c7d22e629683a28e5f14dc013468f894e11fa069c0d31d790a2603c81e506920a240ce43d780ae0f5a144c68f05111bfe28985150d83119427f468f91721a3a35ec6ff0d811a7e34f872f0d791cfe01e8e5a8d171cfc3454ee381ce055c09a4ee1847e38da1f9c3f30af93ad60a184b69c830f1c25b467180a200f403640a98ce202a2367c03d1c811a4e349865a8d1b1a343674ead9cae161a74dca390419262e1648e9a8db71b3c3a086da8847020c21145078c8e141a213c083084d261e4c089870bd2262a330c3110cc11a9e32f86a69d47089415b8eac8e5701240ad81368d7f1d0c395861080bb0124134802f00b91a860ad80d104da0b0c330c0490cc21bfc3508253000a000c7514661809219843408eb48cdb191c1b846518e3e1afa004c009015219b432846ab8dfe1aaa36bc05303fe128c0a646cb8e5e1b2a361c6c30dad3b7e02082b51dbb089c1234ea9844a3aa276dc0431d8d199e02480cb010e017c32f8666850b0d241424ab394560d7c5594ed988b211d276bc07905093b567678ed384f61a8c39c4ebb86be26ea35dc7430d7528e633e869691731c7c354466b8d561bfc335484f86be22e241ec07d01b60adc75d4819903220f451c81071145206640c81050216236240cc84f021a2062768c2d704bd1a8e39386a29d6702bc05d8eb29d1b11642678e8c8cab19543754ecf8c461902766c7490de71d0c3794ecb8bbe15fa39ac7370e6919ce33980a88dcf1d0c373492392660d7c4914eab83f20e023a2c58d1c6d036606c8eaa82e31d1c3a28e8480d303740b880689d93114c2894eb981ae3ae2763c225048d21e61af88789d3302bc05a8e988643014c0fe832102951a9639f86a49d8b0d7c4d24ec38e5e1a7a760c6970cbf1cbc32f4ebd809a09b475e4eaf82b6081a09dc04b01523abc09d4ebf81860e02727c03b1c9d3af6016805c8ccb1d043324ebb8082027275cc07d007202724fbc5e313ed19be33780a88da31cbc36846d58d421bfc36a4eb7872e124c1de4eb580ba000409a4eb3807601a2758ceaf015119fe33f80a88cfb1cbc33e4eaf8cfa1cbc337467f8ce219fc09a4ead8082091a755c07d03a23a6233cc73f0cf13aa61708055063e097a750c71f0d1d1a76750869c9d4f16cc1254ea58e7e1a72366c05100d11a363a0868c8d271cfc366466d8e8219b2104c693041106e603f81b89d4704d402e86791d431cfc32d4e9f840e044434a86778e8219da126c08104993a763a487198e861c62126c2dd05410926124801104993a6e11082529d3300fc04e4e97815e02c41c04e9580aa0b84112825e80df0144037472580aa0b8411282608ca7194c3924e938c46192c714ce290c7d3a460098025048d06f603f81bc9c5b188c7164e8f897a190a35cc63b067a051417e83348caf195c35c422f845e08c430f4e8d88ee3a2e37586430cab195439d46598cb21d12744c145066d3a1e04884389d0b188c3264e838e661abe3a186ae8cb3196439886429d03188c3214e7f9c96009a73ec62f0c991ad63a386b49cf7117426a8e79823a120273bc45908ed39d609783148e5b1cb430846e98e6e1ba2343c6550d0d2fa602d84c717d11b9637286f18e8e1bc2376c7470dd939ce1ab835906020a7a738c021004614ea737c23505be0a7a736c2190122075a735c12f092d39a616e829c8d8f0b6c14f464f875e0024363873f0c9d399e20a84329ccb12fc731c45708e93986114822706b5397e1ab835b1cbb020411382dd053d396e02880df00d1396607781228a230e642884e57810611241cc84269cab03ac0914e53824600841254e5180ae0f4431b83ce9c9f014406e817d00d51b4e369867f8e3e19fa2b3c5670ae2187a726c0b9017e009a725c2290456187a259c6370966015c22483d09c93015c22483ce9c8f062c2704e4588a6031a721c6130c3212d210ec0dd03e205c410e4e4181ba01440c380688df71cfc37d4e3f80a2037c0364e3d85b217da288c0830892107a25cc4b90c2a12ca286c5110186143271dc22d053938e620385c89c6f19042a18e358e661c163a187049c67187430a81f703f20cd2718c40709dd38be31185830b0e16242ef8e2d8c8238ae3258e298e62389e3a387449c4b189c26486429c4703ec0db4e2196aa13045bb4e1f8c52190a70ec46108c6009a70dca91098a29f270cc25104f5) (q (ReplayFast.packedGroup 6 0x35246a985c31ab51d8e05b801d04be1d8c40287a70ee6202412885e11ab51d8e3d086410e721a8c1af87850f2238643b1476f8f2602dc00e825f1fa21dbc3d287711fd6200a3b7c7930eee3f44041807d01023fb43cf876f1dce176c3b582bb057a176428c82e70472177c2ff87230a851dbe3b680b9016e1dbc2f985e11b9d1e7e3d087930eee3f4405c80b7010602043cf8d791b7a190439987050f4617cc40085c31b9d1e8e041807d01023b9c2ed87f9057a146411c85428f3f1e4c05b801d04be1ddc7e880b91fd61e8c3cf85f28f4702dc00e825f1fd61e8c6e7479f8f46020c03e80811dce1e7c15d82bd05ce08e42ff8f650e471b8439147a3810602042ef85e10bb21e8a7f6c793016e007412f8fd1100a1e9c3b98feb84a235623cbc5ad0b261db23c9c7b30f261ecc3cb85ad06be1d8a3c4c0ff06151de628c8e368d3b1a7402447778eee1e243bc4fe99af231ac1558d8a9fcf1bb424b4fe58b66152a7f1c23d0a8d3f86041807f09f91dde1b087769fbf389c3254fdd80fa006c006807f024e07627edc5df0c953f467e887b31fae1dde1af87769fb301f40068081003a092c15e4fd787163f523c9c35f0f253f5603e808105753f4e03e807f03b13f461b0878986ca1e227e7c6371c813f361b68e2c8f4318a431287a09f9714742a14fc98b5a19027e3c4070b893f162d185429ceb020c03f8fc28c6b18d473a47b988ae130c23b47978f2e1ee27e1c45f09fd3f0603e808105793efe0068fbd803a091a2b2c5650c3d3eee006801d04953ee62d3859f0ee13ed63148fb49f6f195c18a4fb5862a3ece32186578cae1cf2360c08300fe1b023cbc35f0f2d3ec603e8faf80fe075a7d6c65508ed3eae03e807f042e074a4afc7070e95252e05b80ab05e51b6e16d822d04c110f616b83bc846b257c4a583a7127508ce11982350c3d102e180861f046a0d6a1dec22504c10e5e21e8397077a1b6c2054fa988820e5c2ae83bc9f4f00fc06d82b301413e960fc835103693e8e315864a9f4307d406343d588a20f527cfc22705393e762d2859f16193e6e2c985990b1a2c120b8c1710e613e6628e8e369f2f167c2a38f959c6a19027c6c0531f19151628e85449f273c9c2e34f918bfe3e3e32987389d9b3b342754f8d80ae12e2335c2ab0cd53e2e02181268cd7021c3358ed69f13175c72b4f8785c2097a7c2c0f903791a9e3538ed69f07088476b469f8a660dc631c861e84b30b2c110831104b21a7c1b84f8185e2024c15d4f7f818a02cc130801100d93df60fb80f302a53dee24f8f79889e0f527adc4491eb53ac60ee8eb102713dde2e3836b05020d527bac6f90e9e1bdc38e85e30b8a18143244f7381b602827b8c37305f60d527b7c09b03b53db67b68f6f124e168c5324f6f8b5a167c48f4f6d94ea24942d38a629ed7389c3244f6994320d944e04f6786ca26da7b2c51b0a853d8e23284fa825703b40da41258256003c0924f618bc6192a7afc71d0b913d7622f847e9eb70e641e84f598dc21c6a7abc45f09013d5637387050a82182c23a4f5388ae1b9c23a4f5188be12127a7c1ad03b13d26311852b082a13e47a485d49e9b18ec25d4f4b8c760cd27a4c5df0a0219227a3c45d09013d1631d814506693d0e149835a8b93178c2e44f418a56175279fc41509f13cf60d684fa9e771cec3214f398e66190a79bc12109093cd6297852d004d3cce22f84f89e630a4c2eb4f2f830a0752796c52b0a993cae14983548dc71b8c37b4f2980f601e47914f278e6a1c6a792c7350c853c8e28e85ca9e430be41b6834a9e3f11642774eab85ba0d447554f1d801e091a78dce6d018e01f40eb4f178086092a62fc2c705a6317a38fc0330096033478b871f1e3319e43314f17838e021a1b7c2c506dd3c5629885d48ce70b1433986bd06dd1a4e01883df07721a4c02f4f138072027a788c50908ca13e2787c1f701e606d2786c4f31c453c2e05980b11da214c42fa47418e82021a784c49d09f13c1e0f4831102693c1607681ef039606d239bc2c904421cda781c1b5037203ec27c4f01807a0fdc036472f8a721cba77fc3d707f90e761ce839b0c3d1a7634e82549dfb11642744efb808603ac0b6812283ff07fc0a54e5381be394a104c67904113be6295854a9ca700ec7294ef787ee064a77ac2fb06b53bce1bb80c69c8b08047224ef18bee17d4777c5310bb53bb62698eeb88ba11fa774c4531da10cbe19783290c3d39161728e449dcf14ac2ed4ee58a62160a771c56d07ad28e651c81369da30b942fb4eb79cc2091a729c1810d991d1e34e898a8e87146c71b47418cd21a641034737810e19ac143472d81ba05f401d86cc86730ce40a6472b88b21aa61d28474867318ec19943318662185c19c46518d5219441b744b3896612d2144c2cb05110a1603c82848a0f111c2834729887e3ada333c0750ccd1c9e0218e528e3f0774771471383ba1caa350c1dd0d41018602182468093012403040638092018a02fc04900bd067603b819c84a70134129428780f20a1a0cfc077033d068603b81a08773013c1dc408780ea021a204c07b08110ede02783b6877b013c1de43bb809e0eea12cc04d04b10956026825484af013412b4137809604da09cc04b027104d60258134811301d4044440b80f6102a383c7370e591c0639b87128d6f1cdc35b46e18e6e) (ReplayFast.packedGroup 6 0xd040df81c1036a2fba33bc051070a30aa337c1c70cbf03343a043b58716044a069c05500a23012023c02d07be088433081130316055402a86771aba077406883df01ce011c1c58d9301a609b4161865b0cbe1d443378679076a1c4a33bc3df1a2d19863308d6100591986016822101fe198424787d11e8e1f2c26587ee8cc3014461c41618c2a187419d411380a233f460e40ad9b9a36ec2e18d76805b31441c6802c80bb37841f58df8805b00b402b8d1a805b01743aa9017044205841ec805700aa014c6af8ce91b2e039c069865b0cf21c4c3b38df501ce0584016865b0cba19e433b87130226122423884da80bb405c110816101a202ec056805700aa014c00a800b037e071c0e08d5f19d231bc68181dd013a06d415383410cc220f41598d411afa017410f82c90d4d198600a80bb036a0d04029805719d201546af8d970dde034c13686610cb6375c3528fa51f0635f23aac38b0ea91bbe02b801505860b3c1648d8f1f4a35ca24ac627092a1bbc79d4755a02e08840b080ff00a601440c787548113071c0668088a01b18ec19d4c3f8a962fee30c84848ecf13143f7455f89c22f5426f42218abe014460e855f202e157c5fd8767030a0f64110850100ae014c26f84e108fa12ec31b900500aa01446028c3f0aba1f82802c0bf017a17da7fdc05117e53dae029805117cd30ce7c785fc8abf30cc1f5855f0ece088428083d900ae36bc65b8f6b1bf13e3618886a09ed7061402b8053002a002c093847d09be16ec31b84ba9867157c02b8de08ea714a42a546018e7219122afc55f07be014c67e860102b63392300c38d1a2d157e02b90050ece0f7c2af81851969157e1ef8cb507be0f9411087671866124c6f485010ea6180402b80530c6e12ec23e855e9867014c67246d980ae014c30c861309750fbe36c83ee97d7187430b84ba97cb189c3214767844201445f5876718722f942808f8d09161f425f2c05700a214047c6805318662f9424687d08ecf14047c6805700a635848088f6b19d2365c24687669ed7015c6fa4d6187be0f8c6f2476784da1d9a5f5c38b00ae2fac6d783e31b7d30de0b88ece97d7014460e47c182ba077410647b7986e10ac5e8475b835a1a422c2c35f0f6d157e0c28ffa8443403c2af858504421f843f7859900a230f4110860187b216ea110d00f0abe16140288c1d0abe0f64807818509be015c31b875b0f8216242c284bd0fde015402887eb180a191439c8653203214a43b485870bbe088413386008f8316143f78051202a30f22c2c057200a0614806455f8eb60f6405f80bb20362fac1f283e30abe1f842c285150f81157e02a855f1ac12fae80d87ef00a23dac5f587e10b32404c6214beb817e02ec2c287d10a2a2faa7b5d01b0eb602fc05d805500a216248098c41180e157c3f085850a29157e3f7855f0aba18fc3988f6b0fe9406e3f780510f96132c61c87ef0f96132c3ad83df1bc91d6e3f7900f00ae1d6c3e584cb1bea0f64270818518a11d6e80b900f0eb6403280cc3d90b79405e02b8051186140562d587eaa0271fbc80784d10eaa1d6e08e875b06ce1e2a808c05700aa357a807c057196e2fec1ef8cb4a01b1d5402d876897f701445ef42898c221cc2110c3d9017e02f405d805500a6014400a800b002e30ec6028be717f630e461f8f8b09be11f40918c2f091212840df83dd187a092c19f85bb0a92155430f85130bea0c6427185bf18560e5c61b84f50ba22fbc60780e904420a22805c3dd185d305e30c8613096d302660b8c088db31b6439d50098b7a16ec803c5290aa130d627a85128b0b18dc61a45818b0a184c2c0500598aa36ba67ecc5118ab0f7c6d54c5180ae36ba5f6cbed19fa071462a4bed838e07046284bd588ba12125e9c6230c912f3620a85d49797026c21c4bc997962f545e481c317a52f2e5e58bcd038a2fb25e5c1c703822f2a801c3b10d921972800c51b0a813ffe085847a8d270e4c3494c1584ce09a460a4ffd817e02ec02b80530a2a3ff42894c3580ae014c22e84b697d7015c029805118822fac2478c348f83014c02b84b91c1233b46fb83e3091e1f027fec465096d321e60f815d17c531ee643815b02c231ea643cc8702b2332a7fdc0150016049a687c15b1a1d32b66108cdd02b232b260bc267182d3fe60d681d49fef015c02a8ff58a52160a750c3f700e11b76008825e86df077c1b746cb8c32187411b46ab854a1a4617d8356876f0e4c1ed83b684ab0b4412a466b88fe049a334c03901ae01aa279c0130032007c0128e1d09050d2636586dc850b39341e8419d8bd614c42be400589e606f2001c22f04bd00061a482ab0006067400080050cd5000e3488ea10d5619a41428003010d068627381a08cd70b043354ff38742187a7f8c01102453fbe06b806c9fdb010c2a84feb83ae076c07681bc9fcb1c7437b4eef8e661c142a04e838c4a18fa70cc45d1aa718ec30f4d49807601ba403c60d0615201628e85408ff3167c3fc87090a86181430686411d060c2a3fcc6b10e720c2c30486408f4b188c31f47a387523d523d0c1d703aa00fc050479f882a10da3c9c5291fc91e462f085230b891e1604d82ba8ee7020c0408eee8edf0b9c2ff47638f2602dc00e825f0f661ddc7e880b9010601f4040876f0b6e3b9c2f982bb057a0b9c11c87630f4a1dc4401880704a2))) (q (q (ReplayFast.packedGroup 6 0x445a88fc0970871447621c81cf0909446e1ad835705ba0a7a88cc2fb1c31445e12d8586a22b030c0db4e8f8e6a3a3a1f0c3e707c23782889c50316e1444630d8354a21f13145b84d779aee229a446c3671119443611e8928a21738d431f51098c6e187a883c23b12dd441607f84848903136424051038e361c042b0510188be43fe0218484a0e341c474250fd86ca274a74ec5e921963a747d15047a08e0a7a4d4c365135143ee7ca88049e4f432c2c68f26a1e7432c74e90f2910b0d9c44250f986ca2762444c36506ce22224f7c36513dd43de10b81daa1d3185c12f858695b30eac1d48ad8a08f14bc823470786ca279a2e6c4590a4617a431590cb0b9a1c6c3a4870721d2192a871c71721c543d628e823f0a85276e1b288808b9b148c22c86f30e321afc78f89db0b9943ce2f4862b0c913ce617b86bf1e7143c61b289dca1df0eac7aa49df86ca277a876c23d1c6d43ae1b289eca1d30dac17a8354a1cf0a0415e50e5818a009414f49db8502439241ac9af13b604bc41a4843820e210a872c19b05ea0d6a871d0cb14ad225e4ca8369112d438611f891691230da444850df86d2228286ec369113d1c3e38787308e8b146c3128744a1b70bdc3198610a1b3169c4ae50d7835a13ec30c861d1cbe154286ac639066d434e27b861ea1a31b1c80950cf8c76051425a488d86ca22327f9c39f1fe543362608b70a197148c2f485c4a1930d9443e488586ca2212863c44d018d431617d837306ad267e1b4899ea187010404f50c185ce0ae285fc2e7057542f61d0853aa177184c2a550b9847e3d9285bc3ab1cc542d626b84b0a16718dc2be50b18732112421050af8c3a0d5a856c4c111c142ae22c8220a15313045ba50a786aa07e40db50a581320aea851c39f01f63934213507d8c6e161a539c08314e3387423f4a6fa0b63a4a534ca6f14e229cc83e8a68a143048c242509f95ee134442d47c7802a1f1a84ed0090aa5426e061814aa133085c7b74e839d0629b284bc0210379425617b830aa11300648444e8d82163a32849c145202142460cd8f1ea11f1c5c390508d841e031a845c1a503ad422605f8426a0770e8421342218a461894110470b8a4618ac81d46eb8dd61c2a842c44d05be4212843cfe509dd42161528025084d3dae3128f6b0f21420e2c9906d207b40f43a5508189962bea83fc4cb15f941f62f385931d2541ee19a907983ee03cc0db460f8c1e11da83bc59f0bfd41d622685f4a0e71ccc322507186d6066c1ab506f83360dac38382f506ad41b631585e70c9141ae1b388caa0d314747e25067a03e17fc1338560a0c7418c5b2506586fe0cd2831c5e716bd41862f185e91619417e2f185e917492fa65bd897916022a84432812f17d141762f185e916c1207e086810b103d416e2f185e914d54166013830320af11a430f46e588b23c7c3728474a0ab140c5b950538a3a3b862d38ee0a0a3004c125504f9592407c5624acf86be2b3a826c2f1057d40ee81d85cca09717845b1504982e2190a2e6c5230bd21732823c2270aa1284e4278a12a08b33f458950438bc63a4a820c71d0e9a192a81fc2450aa140f639a8ecea0771c1c38d50398bce3e8a758c04b1d6140de085810d10293c9e7938e82a06b188c71b50338e6618fa818cf270b9140be11682db054940b650a8363114940a6814902b86ce0d7c45a5029941e409e1b1889c91670d7c1b388b2909f0d9c427502585be17d2811c6230c522832509ca1306c6228a000c2c500010a262c6828884b307a412c44998c4e1262805c3e5201506860f381a09f3b16347ce502183ea1452283c1ed0a0d1ca602787288ccf00ac33346ef83121bba353c1fb0d4d044e0fd8112811300cc044501f8b163d92002c1fb000919de2b486769fdf00e47f74f0d83f63c32734c5cf1cd138ee16d8e3aa03b06b427e501b89f61ee630e835a8cab1ee432a8e24a033164c3205017835a1d9a80ac22504bd404e17d83328f73042c3dc4fc5847e3f12808c4d70971403e2c8823d1ec93fee16b82649f4b0084007824a9f3708941314f83883e3b9a7b5cf270c853cee30d85829e27180c7c786449e0f187419b4ec7807a3b1a777c44d05be17442f94ea188a638a610085129b77010c09445c39b7a373c2e18d789afb0eac2a244998982115c24c4d7786ce0da44d14c7b98f6307a318c6310c4e18b45e04be398f62f8c63d815d17e116be2d085ae9ac316842ca85ab1771350667e8b110bc22c5267ec5e70bc62c2a587c6390a5215f24a0cb0f0b2616b44a04b0f928e165c5874c518b5e2c1c2d6893e8b5f16bc2d5897e92730eac1d48938986b162c2d0859f161d2c0e5838f9b16052fbe2a387230bfd001607d8004907b035c789476788be13ea3aac1fb02551d4629a80268e83188c71486488e270d6c1c046c7845a1b1a377c0dd1d411a9e2258c348be314dc20985d48bdf17bc06285f08cf30a4c15c46778c261864117866185ae0982261c4c309922d5a144c6250a363bbc32042558f9613043e8422185121902016c55d04a9005600a802d00a63dac1ef8ce4802b0054330822107b2137c270865981fe2f521dac6590c91044e27a81b681a712ec26d4047848e154200ac04700a20ed4609866102260884069818b1ff603540ee815501ce02ec02880150cee3c1c18886810cfa1af434b836f040e) (ReplayFast.packedGroup 6 0x296c52c90d70d6e297a537ca6f22912fa62f1862f0c9129be2e690d70a020d944f689e713d2188c8a9874b0e6a3c923dcc2390a9f16cc2a7470b8896108237bc3a51cc91ade28091528b9b1adc52486b70b9a2972372c5290e1517360a986e50d6e102c519845914b228b42038a5f2146296c2f191370dee2fa453785cd06d63a743dc8a571d421c2a2e6ca590f1a0d6473983570d8e0b7c17a86170afe173452b47b98c46296474e864b14ae1d2c74787b894df188c2c485b321c61cc432046f794b2066c0d281a914de1bdc37c8f750e3a1d3c28090cb225e172452b836b050218dc1e383550c3a12c425d84d7029544de52c90c51ee2066c1408a6f1fca1722745c6371d151ade35b9148a16742cc896c2e304bd1ade35b90f0a01b089c8ab46b782a61b9435b913a9ebf0cf47a24f259f922432385c3c721651ade22c870706ca272c4f684070c463a344198f5f13560bdc2e689e50a5216cc38586f50df21adc792874f098227641e386370b0642cc12785df062e2f4c096850120211c2e2038e3109d2066c280850313b2135c3dc45cd88b21734140870a8f732fa42d983c70c6e160c25886c70f713d7e8628f7103360a0478f86f71ebe27a2745c3c70b051b960a9900d08161b9453e8a2d1442280c52e8a331d162922806c15320193a2e1d286291d154036205913906ca27ac4e589ed138e277431184cb074a3a2e7458ed88dcb102c8068a7d02a644dc5168a211492296420383a5225a1b9289bc40b146540368a48153201a44ea89ac5e30bf940367b886c7218a066c1b982fb081640341b289cb138e277489b89e6a01b065489a900ca277102c89c5137880e0e943725135832a132c2678145108d0dc62948370a2532cdc1d28b00a1cb4394431504789963e4e267884698f73e4c320415382a62fa42a88eb7012e010c0ec4153a23e054a36cc9710b2625d20a9cc7b02a61b6482350e5899a2bfa844c2eb227d411e2a88edd048e3a56180835498f7054c63d86d9835206940d6807f0a5e14b472686d922c531ee1b98375034a01fc0a98551048e3a5400b84390122031c63d9047079a41f2823c433080a0d440d6840b226a28cc52b8a4914be173452c4c7ba0ea10ca5f4c61b0a5e446a5f1c61f1ffa457253eca5d1442132c51947d79516132c53e415382a606b486b87d70f971f2c28a47d7816a44ea3e5c40d086512fe2258514852b020c21a4221a2ba0d520cac221032a12fa110cb4316ae131457141958982132c577415382a6011c21c807d012e0a543c9822108163dc431e878b032912fe57f84bf16f1088620581530f26011c21c807d012e0a547b8863d032a1fbc3f587cb0fae1f9c3ce87e108b20bdc2c98220832b10e40ca807d012e45448b14aa58c4618a43128aa482a7011c0a9840b09b610e403e80970cd2065414a8f7118f6458c8ae802117d20d540a7866b22c20e141c48be310c531ee844843297d33dc401083010a5e053c33583550a960dac1c283890b1231ec5f4886110c6410c42f4295a08e02f414a9162832b186430e846f0aa206a472f415382a6011e01280130a5a011a0a9c40b09b610cc21c9143012e01f4844842722c6457406280c30042411c0a9835506b60e140e78fef0329157e29185e10b8d128623f91290909102e25091470816117423f84bd09a629742af8a5914be296c7d1c5e31f451b6628986d88817451c20590a3949229045168a5914be296c741c407226d379e41c84c9148129be5248a2d1c6229620f9c1f303a929a616a8a5381b60bca2afca210b56296a205d16b0abe294c23f84df0f260484219843921ca379c0e7863d0aa2102c1234a538c3218742a88e5f133f073c21c455fa28e121c242855f097a115430c861d0f2615442a58e5f087216240cd809708661014851822706aa0dac5348a5d1d0629bc399899f14a545ae08e8217090e12140ed81d50c32187404885510a963c048a18f7d031e3b7c1c28354a2870cf48a151698bc61d02741c7a51d05459e1ab8359010245728b2c07f01020d628b1d15d004e06a488d5161a2c213242688aeea2c3211c2628856a2bf02cc287515d86020c0c013515b818a02cc179515980fa10e284dce570846426c25d515785aa0a7a548c6270c522a428aac3a3004d128622f81ad09fe405c2258485024239d489d851508fe12848a8911b0c36011a8a9c5e317a54546180852f0c3d3e8e61987a49eef148c2f48f771f45453e08e914d89b2121a87bc11d21ed451e8a390eaa2970dcc17d833b20260cf40a642858a5e14a414251478e0e451c8a4c36513d5451e1b289e9226616b448651458b121d4a8a1d0c51ee20dcc0e6904705aa0e428a0c50317a544fe7c88ecea27b179c2c985fca27703041008e72a2730d944e751358e0e0d944f489ed226a27aa89bc45b0a063dd42745135a26616ac2c989c70f262792899c5e318663b3a88ece4b048d43967b8911d084643942124de78c32379a88ed0c51ee2411c0628427073e4472898c19b09dd44be2f185c50c0a192a868cf7106e64342896c19b21892aa631186291551379e242861b0a5e0e8488d842701da030c88e81b6933f1bcc27748a39bce37dc1ef8c3a911322244cf88a2a257090411f890ca253047426f51278c7214d430f5125848208fc48a51238a062de2890c9a506d222a288bc6190c2a)) (q (ReplayFast.packedGroup 6 0x7e40de4f1d80423c728e0cab109962ae28dfc52d0aa146f61b28e169d8b0d84762413781ce04da16ec2dd054946ee1af836113312d165a28a5ca3730e7c20f51878c3215426c3c61d0c36461a6abcc1f1b0e09b46ab515f815e457a6d2c2e104c135be25f84fe9a5b113c1e84cf99a4e310c6cf8cf30d4235a2624cda51a5a35bc62486a119f146de20884329b2f10747a0433986720cc2609cc131b260f7c6cb51b5804e46c623681ab236246ce38584fea36313e427d8421035639328d7c0c7235b142c0d384fa8d2715743494fb78c463edc74051ab8c72467430f51a99466469e1af8ab881ef03dc30f51a58c76415a8cec2fd2339468e18e861ea34312a424e861e9c2f0d7c4db4e159c2e37743238e14a33b0bfc0134f9385c60982571cf9315c538ae3118e2a876b188c1da519b8c0e11d2872d0e516ad466659b84071721083e6118d8b04da35620d1c1a3022a083c0e951978c7611a417f861ea32b14040e6501b976a406c5ac51918286080a744c20f04052b4e31d8e8894f32b4c1af8a78a16b026c21a508d828a0cc281ec61d0665406e2658b0096932d0c2818b489e9b2164281885681e305247a640ef81de03c430f4a938c462a4a779c0fb0c3d085610a908c8c9319246a58271182105fe0eb817f03b12f8e4a08945161a166c58b4b4586be2b2a594c0f5096d2b461af8ab4952b25dc1288ba692b7023c0eb47c788da13ea3a7c62516f91be61af8ad08c9309bc13c8c02885f116c27741cda07a2f4a00cc52b0526175c2ed844d0106464c8ca8617003206b480d919d06b239143f784bd0f8d00665e582930a56176c2eb844d2326465430b861d1ee2020c20285df085e144420f80191512152c1ac819b034a1a9c06385ed05de0aec0e681cf072212142dd833f216a2e3c5a384ef0df21d3c5da8a93224619223e3d1930bbe06b480d83590a0239147748ff70b6616243a087c6885f2f8c149852b0bb6175c2269193232a0c0c30b861d1ee2020c2028511083e00642a8854b04722a241ac81a5018e0bbc15d81cd039e0e4419f848505263dc48c98a8906b2069406385ed154a162417782bb0c7e1ccc37980850b76066c4ad84d723322a9431f87330d8a10bc594495b85263dc48c98a8906b2069406385ed154a162431f87390d4616ec8cb83fb12b601644b68b8923222a52544c3751de5256e2c4829323263dc41ac819b034a031c2f685bb154a0fec31f80590e661ce437986a309de3c7c22d8a8912b62d148c8c25104f92f8e149852b0bb6175c2269193232a185c30e8083097a46448ce919b207e104c8ae8be300a612d412a519da32606b480d83591ffa39128cdd191097a0a4c29585db0bae11348c991950606185c30e8f71080a14448cb854b032a16243c9919d2335467e0d28358a33b3dc45528ed106b2066c32087330de646628cdcb6f09822d228ccc4ef1e3e116c5a15197896207fc25b81430a254656041835b06aa06940d68375018e006420f83870f09464e04782f10575464625e852b0526175c2ed844d2322187423f519186b60d540d683870f0a0aec20f81cf09e5463e2d38912a31b18dc2bf41ff896e07fc2584aad8c4618a45565189850246228c5c1ad09fd38c630a847e8a8b15147185189880a172a8c3c3a322b9461628e85c48b1f163c5df51838b4a169c2cf8944a303140c8c0496788ae259a8c0c45b1cd52b761d58adc97df0ea45f74a938c5a18bc549509b848229da766c62d0a06116c766864895bb0ea456e4fe3874e16a47f14b4788b2116c5a34fe59fca2dc473d8eed213d3f9626284c915ee453c42d47079fca38c20a9c70702a63f7a848d091213545c625e847ea1db17147f284eca1d718dc30f87518a661d42383d0ed0e0e14748b890ed21d6188c7708365121943ae87590eca2ff13045bd50ed94b2266452e8a5f0c4643b448e517d939e133c419517b8a0627628bcc45922ef140c8385175899221928a9c59f207a454a8b9c6230c8641c639987310de6389c83884eaa1db147487650498c464122300c6010a853f9e7f387309253134c7a3491792520d9448b50ed8b4e43b251ac40509d127464e8836514691806384860092e316342d38970a2e327ac1b28a5ca2df0d945194f398c523ce271ac63f1c6a3f2a89bc4cf0982215a2a2d1370a892b6e1d583a915b52b561d583a915a93f7e4f1836514a91c867ef872093cf279c37ec36514b1141605486fd0a0945b64ec8365148143c68788a48a0bf0d9452f4a4b812e076a205d05f08162eca4efc9df149544364fa836514cd438687083652219438687089a497df16845f75041a08245ae28e85c693ef17a44fb516381ba076a8abc5230c6617842b0c2510ac105ce0b6817303a945462268ff3084d451e78f91439fca171289dc02508dd3f0e0d68fc2a273101c21651378de21c0a375c3ab1db21bac2a3512f896a12dc2278512a1c707540eb803f024d000e1718002a1af02cc28a4e2b9c56190a851c0f7029d424622584229e5f0bac2ff4f2588ce187a747c5e3227d39ce2028f1e9ccb10148484a6f8d8e1ade18f83548b9b062c797440b8bc22ea20a9ca6f14ba17340d6840b02a629bc51986b7097a29f426784c11072290410b846503aa075c27f811b2162028406b83fa8d6f17340d686b70e961cd453790c51c3e280a35bc5cd14de) (ReplayFast.packedGroup 6 0x20c03f84fd010602e405a807f0dfd0686394868d034148962f18254a44700940118304a34b14a48d2510b804611ac833c4ff20ce13e2402d10b1009488610b811d1edd487e90f828f0441487e01381b322cd4876295802305260c0c7988ee706b611340d9841ea43702040418ee6a4330a4c33c80db857a036c04f52178a5e090c2a847238b421c8a90ac40f0865484e2268ed090e723ec11f8872a257247452a823d1331441e895910713c548460d690c489d70d14275474386121d0a907c2931ee1436e28d90daa41b132c5a7520b899e217246ec8dd0216229a904c4cf10c1481e28d86251dc10e4e01a8392a40b3d3443250ed8c720cea843d0ed080e38e43059086a1db101c876518da31a41f41e385bc8c6714c42eb45618c661582901cd5919be0c446d34c7b8a4617842c98c7aa3970a04860401785ce005a8d2c2db0b0d40f607780269a9f0d7c41c475589fe1d5427c4d379a6e132c6a74f878c3e161c1178f86a03b16fc20384251bc5400e147835a9f0f0b84193825e9d97093c7654ee586ca20e26a7c47f1095352e8d280269a6f0f64265916108ba212a3c5c4152039195e1b686290b361e2c32b8ece9a6b114c2258f14981307ec8e54bff88ca46e23c5c2510f1510262048c0917fd1026204826d04d234ea204cd3504e6353a1cac2251e2d0d2622e863b028a12da050c39508120d241d840398072028267dc5b70b16368a643c5e30b8d3216869835a822718a47e440f985260d641aa861b01f2044c2ed4c5388a6321a627c4110745312e30a903c865b08941968f86806300c41ca842b20060126065804897732ee469e8d8b04ce35625dccbb904ea09ac6a54bb99a6e09bc6984a05940a07140e08c52940b313c0e38cfa92f725ec62549838bea3b942fb497b9916070c642458b92f62ee44bf89890b16260a3a5c97f124e090448a423b847608f453246038e96180a4bdd203240a25f42c9897a935b481c502823b1359481e11f823d131d48162c6859f1301480e2cd85a70b5a2eda5dcd2031776165c5dc52038b22168c5df45a98b522eea643c2e50be90596643816502b6336a900cf1d024547fe0108122810f00ac04351fd81de048a8fdc5ed052e175a8fcc23305393c0e0fc83511e0547260ee815b00bd42be1198e5aa11326841af89bca0cf07ec0da4e9b865a0c8c1c8413583ba3a6c09a5025807a152c12542db845a0b6c12f5005a02a00f405886cc9fef03cc8e44e55807639527d9c03b024d3eb6224839907ad19de33b843d0aa13e3e20a84fe9ea703ac0a741fd85c609920a8c1fd02a1065e0a281968e8718943a14ed78a660f2c2c14ec18c3213ec27f83a10e15257e4af864c97d3178c5e98be9153d1c8e1d385fd0e46150254bcac306da2a5a6dac2131a1f0dec1c843ef87de18fa5fdc41d09f11fd623484b68e3b15ec1ff4651867a085c1c8434797f63b3a111c3470446194476b40178a3a1c2438e80170a85005626080148fdf15742ac8db48fd71c143738547061211e21d7c2990516054a1c9c39307b611cc1d747e18ba240923edc52b0bad1f0e2988f308f7706b485747af99ba343c6104481823a12023cec35f0f751e2e17c831280bf03441038ec100bd1dee1ef8de88ed3136423f474b9f1e190218bc4d91eb902fe30d8613066d02f617b8fb3062d002e005876881773eb431f405385f63caa00bd16b04720a0415c40159d023d4c399400b817e02f405d85f50f161d2c00a87c30f3a014c2d987eb002e002c12587ef0b5a02ec2ef87f504aa44fc3bd835f05ce19e43d7479d8fd61fbc2d6874b0176177c05f80bd0c2e18e43ce85f50fea3f3471682550f5e0dac795877a80a71fac3f785ad0f161d2c02b80550b063fdc28c87db047e014c300474ba00a02ee05d87ee8e03146c3a4874b0e9a1c14380865320cd02ee3f580bb0fc21fd4842c6251f922fee39c865322791f9e5fd85508fa33cc4149911084ab16b484440bb8fea1fac02a80570b5a188c76787311c4e1ad412a907d0fa2161c31c90850fce02ec39c86530c0502ee3ce87f5017a02ec02b805105d61dec2eb829307021ebc17c836d0626193418a826d092630a2842c5ad2265302e39c86532269095631180150f86015402b85810b661f6c2d680510a3214c471b87e70bc644fc13982671815014e30c805700a612f460b847f04a9055e0ab91f89f531744842467f809619fa339c1df0ce51b562ae8fa90daa095a8fcc1dd026d47de01e8e7ea3eb0bc417780c6a3e71c142a350818c4e132431f47a5a1022d4a0b8c1710f4947c615f82bd05de0a928f7c2b107060d62826c08f209947b606080c30be947ae2eb8e3b0b0d47a616a82f2a3cf051c19b51a5a33a4692050c0d701414796296854a8003033c00051e38c36184c19a51e188b211e2788c4f909fe3c440fd80c68faf1f5c54f51df88be118c0de51dd8a5e090c2a651db83de06f28ecc1db03ae03b47c551d785fe06f28ead123171d46d636091b4a3a7009c0d491669e4b119c1d1474f8c763c92318c6310e9d47466a28c4304d235a28e7c4610909415e31b9056a39b01fc040835a9bdb37b46ea5097a12e0a728e5c20106ad37c68ce8d529bdb37b43238df08f8f16048c68e48835706ac3e34d5388ca354a16ac2d505b2175a8e4c1f70299471e30d854aa38b07dc079814aa387)))) (q (q (ReplayFast.packedGroup 6 0x195233acac306c2278a32ac6150c2e18dc3dc8fd1026200542b98311062a12fc0cf85891d9e46ec3988e270e661b9c4db8ab115922ae437b9225156a3d2456343118c6e138c28683108ae718dc0ca84c10b662d3a188c5891d9e1cc471385031d0a116c37685730c42125c1888d62862b43c40cfc7b90b123b3c39886ed0c2e18542b28573026200547e886370c72188408884bf0f86143409985b3032a136c18a8b8b171a410c2f1836b033e3df41ab431588b6140c82484970622359a099cb4f22f22e1a088c7b90b123b3c39886b51c4e04c400a8fd10c4204cc17c836d02223edc61b8493062a0eb61af8a54862b15c431b85b309b637641c28db082671ee42c48ecf0e661b9c098801515722b0c2d98ab10dee2f2c55a41318c6e25a431b8655157a00545b88fd10c72185c099813106d60d5c1aa8f7d05b6067c3c98aef032a136c2d8830f9ad20a1e1888cf2833f18dc30b86150aca16cc0ca84db1ad60c4467a41338c6e195455e801516e21ee45bb85e316ea00648b641318c6e00545b887b91c561e4c0ca40158c6e188400a87330c82169c4b486210c8613044ae4111862a123473e40159fa21ee40df86370c421aec37391a316920c3c17c836d10b2130422b91ef1d023edc8248e2b0d7e1cc409981310a06147429086b506260b441af87fd002a0eb408886750d4a1a2c143819f0695216618786558c6e14fe1af8a40861f18dc3dc8fd123462d2437986e70e0a188432a8859061e276455e8b6f08b214fc84c8b25075611e470f8b751afa0c245204e1f8c26185c1498f9d1cca0d6a29fc6e70d5e03fc23c8a4105ee1afc29f830a861f1b9c42c87b90c2e130422b8e81061e27748bb89b6861f115c26086e7216e1bcc7e887b90c2e387c8be830f0a062e2c28e8f3914910c3e2608e810e621bb422b86210c2e412424b830f0d7e14748388b8a9c3f115c55f8ab50a0613a420290b490b33f4431b86170c2a436485b84c108ae12fc55a8e1f158e147479c8a0e8cab18dc3dc8fd123462d2430b861510b2436431b86170c2a12fc4228655141d436625f8abc90b318dc310885910ae2dbc7468a4090b31ee431b91371d023f4442c8503240a1954524485988ae1cc437686210c2e125c097885920e221125a4c9cf24562d249168ab90c2e43641b5835505262d4c8a98b54a45b0db486cd0d9186d48ae30b8615097e46a28f7c36d05f204bc2648fb6a3470d9451991a306ca1ee431b8617148228b426084571d0247bc524850306c241c450751ef854e387c1b08153141d468e373863706ca290451990b7898242da8bec7c30526177c1aa836b1c551dbe31982b90bbe1dba872c5df0bf93f463dc8fd11d9e1ce43298639153a43942fe85e31536177c31c86131e6229ec1af8a02a1cb18e44d5836514053f4631c8a9d0b5a24aa70fc6370c2a3e3c79f81a71c3d398e1b08a0e8f73297c30a86170c6e1ee41af8acd097f3cf425f918a9c3f34d428a44bf981212fa3dcc6391542297c17b86370c2a387c39986af0c2643945d08e63090a11fc07f811d06161ee426f4e63a1ca2e8452f8b911c3e1ccc37386150c6e2dec7e8862116b23a3473187fd10ca03fc1b289ed042e3dbc3c99128a1cb2ecc5c8863716f6188470f8a5f0c2a3f4439986e706ca167c4f690e516b23a3473187fd10ca0eac07f82171ede2cda872ca5f0c2a18dc5bd863915420d944f68b9108b6188470f873105ee184428e8baf0e661abc309848501fe046408e835f0616053c4328acd0a7e04bc798856b19cd411e2d285469fa3130426284c916b22c0424088649c3f18dc5bd8639154218547e88e1f097a130473c8b589fa338944324fb9840214527cec2930bb53dfe20a85da9d8702740588e67053d3abe04b8436986b186c309833296072c0c7ce8c35162d34c62f785f7089a176a686c07d012e474a665c40f1e293006058825e97f305d40a64bf7845e098240bc06d1efe205a254c52b0aa112760bd814d0296127425491a297eb118c24246d389f6109a368c23305491a6619e819287771a0c36183ba87af00f4125852920490836369813882bb124c1dd40f788a20f5a07ac0f501ed02a6054869902ba08321e8c3f50aea3dfc1e845f580a2037c06343b988a617d2016c55d088a1b4476183b9000e00b22b2c56b0ac92fc604781da97db37941ef8c3895c74394571904709a2212a13cc27904e63512498c4a50936187a454cd0d17e2057c665485581a23aba421d17d13d520c63f98854903f207c418887d021621d2418c105020e265240fc83110220434417481780260f42094c03f025109de490835f126109ae1358d3d1ab209a4611426b84ee09c41358bf884ef34c413b8c0290070d6c0fc83548c93205c46b810b1141083e324820e8fe7207c42188a88ee308e433c44098a261a340634275881209d45f68771081209d45f68bf684eb102413a827704d630023b8c26f17e91dae22e91088ecb1fcc3b587650f261dc23cbc07f23de3f423b8c7f30f2e1dc42cd88028ecb1fcc7dc87c50b5a1d927dcc7f30b6216ac3b847fd88ae130423b476b9f721dac2d687fc9f733ee43f95143880e450c27452299faa091a913c6170c3615f2697cef10bb101762c483e500b92fb6138827904ee34ba4bdcbed12f53cee30b8f3a9deb020403f8ef48e53020c04085da8d1b) (q (ReplayFast.packedGroup 6 0x39562678b1c9c83185c25b4e2586ce240a45dd02d06be0d9c45d4e1f86da39f26f0c9c706ca28821f7c5ab07dd358608b811f004d19b60f6866c936718dc4d9473b85fe1cea0aec44302b92fe6208910a90ab077442a41e580423582000c1e5000129a61598a6883e307c45fc4db582d639526d8c53523f501260158048869313541a447e1889a1f826b3c33d1b6907be0e581ee9ac701448fb46d588ca3c42339c0d50ce50b4616886d49ac3003c8d8462d8c5a4602318c6230c610a1629682849a9f0bf48934ce1811a10e264dc0431cfd31fe7ae812494a70adc52940878556021a336c2d30cd92fc61a880af0162470c84b80ed17e131f630a8f0697db31f45f683e307b630ba63ecdf51bc20fa46184c53824204643a84c4185c209925fbc2e717792fbe1a990a522b92f8661a8550978b09741dc4bc384b608da380c5e70e0241b217cc2f90c692f067f3863e977f41e41ab4bbd9f2219025ddc5e71c592ede8ec82be8e57132c3954b858a3615825c1cb83177e17a45e14b838bc6179c5de4b7f97822f1c2f08bc482b7344c670815b18492c8631b84b6963707840ef817095b73c4420d91ae937f176c4c1c5d505be17da390c7210bf924d678e8dba905714a488441ff896e03ac0ff48298b2e455a412c29b046d1c1e19a833705c22fda2e2c4070e0e1712411c37305f63d12410c35f137d1e761138e5a8f3314643028fdb0bad1e560bd85a189463fda2c2c22f06090016172820103ae00141c081ad1d410ca62d0859f1635059656d8ae9074e2c82002c453000a3ee202ac35f1269001610081d703b603b41b991c300aa2dfc03f84530bbe18ec0028ee918a63c2c6a98329064e3cec18c8ed702ca0f1c6f8811b0076010c09081331e5a2b8c70580e304d63db417391f5104a20ac4148821104609045f7400583ae076c0768373238613d4002805516fe01fc7748f0b0ada159417e80bb0b0a046c8aa46f98df229d22c2cfb3070e038a05dc12122a90156172820103ae0dac22980551d9214540d683810c763ff425e85890bbe02ec74985850f2902ee3ce879880af115c31380ba80ab015c02a820105ca114c7648515035a0e0431d898296ff3ebc7224b6f8d0e14ec7388ff0944714ac7bf84a90f3e089c02082b51d8525462b781fc909b32cc6538c7f17c2323c7c68c9a846b213411a895094370e741e7493f9446286c1d58a1c846b08d442683a5127d213649c82348c9319244268107021a20ea426c84d020a28da5a4c5e322d52d0e28883fa964b075c01f81d49607010c02081d885070a0c2af49c181da06da0f7c0ed03de06da04fc03f013d26d61ce83d29367135c72049698b0e160c2ef85890e8122a61af8365138226d476689b290b347545da458f960635842c785a50b322eda2c7cd610b1e2eea425c1ad1ff23e9c0eb458f8a7a35842c74807804a0a7415182df0be11ff601e806e8f8f0a4c15e47b98e0a1abc40385428e7743147b8837301e61b6c19d46a582820bec8324607875615022a7c5290a9d11de30384768d3b0f1c7fa468b8d8e43b2343c0230026048a2e0c5c1020e042c45245c191b6041451d44c3898617042678b4285c7020c02a82e3218d19d69058b508cab020c2258fa0809f012c0278c7c8b83130c5bc457399b232ac0ac8c1c8a7f2dfc5be8b831ed62e121d6c3ad10c512fe0fd81bc89230bec8eb43ada26e212a1a5c6150c3a0cd218acf930bad0c46865852322050b3e2708ae31b7d087e6208c450c8e30b20b4c4071eea13b20b2c49f089e3ee2099c165115102f626a8f46802b185430b86370f72005405e8133043e05a415384bf21e105a60b484bd099239e4772421f8266185430b8637017a12fc00a87b9043e277416784bd099239e441942cf8c2e05a210fc1330c2a185c05e80150f7245c4740819f0f72185430b8637002a02f425f91711d021cc471387330e3245f45c58b8d0c2a185c31b84bf239a002c31086131ec2178c1b5835505020a3c8b58b87207e474c8f285b30941067e22d917682d3140c22d9172826718dc52086370c2a185c05e84bf16de00543dc862102d21ccc398871902660dac1aa90f905020a4c5ba8b770bc638e45e58b2482d345c43214133817a1ee471386210c96177c31b836513b21f0c5ba8f6116ed02f631b80bd022314fc55e40bd802a3f443dc86370c4218542aa81110266211409784c91c4a1ccc39d86af0d0e121425080ff07b2059c0b48a0f01a20bdc05e830b1f6e0b3c10f8269005e1a72099c0150c6e185424084a0826310742ea4111802a3f443dc861506da47bc0888d4f1cf212f4824850306be2922088cfd10f720db400a86370c2a044409890488223005431b8615022204c625e8e7906be379a088c0150a02185427c87b91fa204448f7836d05f218847408e2b0e62177c35a835f0626093c0988481107104c630985bd0f8d04461b682f90c4218548b88e811f6a38ac82487330922177c28086bb0d7e1d9c0cd835f033d005609886150c2e18dc00a84bf022204ca0cfc34b050217043ed8a5882670eb45614131826200543dc86370c72185c0888b4f170e43342818e81209204cc54b4111a17604c400a8fd10f7215cc188819f12da185430b8637097e067c4978361022224320cfc7b91fa204c400a8573062218dc30b8615033e0c5425f86750b66) (ReplayFast.packedGroup 6 0x333468b83db02ba145469040a7815612f41c98155061a032405980af0a2a029c245844315de1f4c1ed8eb119c9029e6768e1118ea123c22280751d61012e01e806700da37ec06e8d1b00a202c41de87fd015608946008b0f014a0eec67484bd0726055418680c9016602bc0258447088237dc6f9850f09ea04d40748d02809700f4033806d01620ef41128c01161e02941dd8ce901ba346c0ee8fef18de01d40258069019202a2052c0a7014a00f403387fd044a300418680dd1fde31bc6fa8d1b030632dc79c871e814f029401e80671fde089460087fd061a037408880a7031a347c6398cbf048e0a9c38f40a780ce3fbc634803d00ce01b405883bd00a21ff4055822518022c3c06e80c9061a18e42b48069014a04440aa8075014e323469280e7088a19fc0f581e91a420c9c6c083ad22bd029e03a80670ffa03740aa8225007a3004186806d01923fbc09c84451e72029a09cc1dd0cfe039c65541118302060c6df40a580ce1ff4052818d1c7e03741c88051007a019c03680b1077a02ac1128c01161e15a431c8490814b029401e8067044a300406e87fd0d32060466d40a5807a019c1128c011c7e037474d4069807a019c3fe822518020c3471f80dd1fde029476382a700d20444166832d02f237641628d98822304441638c711bfe347438f8183197504466cc8d0918c2060c651406980ce38fc05282c1007a01b405883bd00a202ac1128c01161e15a47638639016602bc7f784bd041a04b41c9816b205e01a40d08139233a1074287811105a60b1c6c7411182223802166cceb058e3342106c4bd00ce38fc052803d00da02c41de8051015608946008b0f0ad23b1c31c8fef02d601a40d08139065633ac1698ce28343089401e8067180201b405883bd0c7203743fe832d1d520c9c246819282d702ac17d81398c3e0eb416640a59d8e00f403387fd044a300418680dd1fde0a9c0b581a1014a029e7068d2518ee060c38f8cc0814b029c0528155061a123c09c86830d860edc6f541a182d600f4033806d01620ef43fe8225180202942aa8155061a38fc16381a1091e08341ed8d9283430b1c0b5803d00ce1ff41128c01054e0c3471f80dd1fde124c6ce803d00ce01b4055822500a202c41de87fd18022c3c2b486391f0e0c9c1d68d811d520b1c0b5812d0aaa02cc0578e3f01ba3fbc0c181db0872388c8dc80690682145c65280e70341124e16382d318be341c6c8871f03063282248c3271f0e0eb470e84da82d712441638067054e38fc66982c705a6029403387fd02aa38fc06e8fef065a05ac62f8d07194200cc337449180ce38fc2488cd51e223632248c2c519e20cb47888da8877700f4033806d01620ef42b48225180218e405587fd00a20cac0a2861f059b38740ca42c18582366c1668d7285830b041638d7e841b0eec09c415d83d6124c106815c83d307740f48d14891b020c30f839f19cd0fd62488355037901a62ea8d8280cf019c01e82251d4e01a41fa82251b4a1984396406780d20fd40c08067025a08946678f9b1b4a15e21c9c63b096e305c30e83ac80d308940348f930db63e6c01e826101621b3412587db02aa0314060830d1b4a1984033812d067a194412383910af21bbc1e882bb0a0a20f428a84290866101429f83931b8904462468110872737040f5848d027219ec34086c90d7a19b46588dd30726375a29fce0d1bea376c7048647092614fa261ce1d09090eb63a78d4a827b130c1d64069844a00f47538cce80cf08941fa806700d20f5c112803d00a23e6c130813d049602dc79a902480d3019c1fa80691f3608946d2833d0af3478c8124069999e019e11285791f36198401e806700d23a6a033c3f50af23e6c6c480671e023cb410286989e5b33643678ccc9b1308942bc8da50cc20fd4396c72d1e5915e601e85789b0740bc15d4d818c3e33fe236846b004d333e11283d68af3089475343f5807a1b3405883bd044a0fd42bbc56f0aee40921fac3f507a215e21fad005007a1b3405883bd044a0fd41254579807a1b3405883bd044a15e4812467380f619ca651c71f194506866678d8119fe360c0d08d88961f0894587824a877711141dd4f39854e3b1a796c18107213c460bb832320092076295881d137d3c2e6dd855088ef1b9c23b42a98c821ccc38c8bbd0552171a63dc62518f53c1e7ce844d1e613b96020824a8ee30b9c3b848a786c60d7c4534ed78a720a442eb481785260aea2bac40b17550fd62d98b0e87a30fd41e88575004a205c05882609d87297c2818a409d0b444c5d04e439eb61762420c8411c853006600806c99cf014401d903c990332042398ce690f30d9c1b28878934b08f411f89a483a704540e94d599b9e1fbc6ac481b8b82206c086883e8bf738342fd8d9c9d0302e420d84fd09fe391430c85dc9cff030405782f29707458457f4b7f97062dfa73ec2930fb539c650d85869ccb118c0914d2da30e11fa11bc2910a7208da55dc45d09aa11fa06ec0dd0ce128fe8ce80270a72386246fc6250b361902418c5230ac11fce226841e820b1fcc41888df020a28fa46ec01b0245214e0a380fc8a0b18ec28248419a5a305a40ec5ed1e29141625b834b05c231f2273ca19117e043455d443f80ee139c21f85048277110409d4107903a2374083810514792076429881d021a210272dc61b0e0d))) (q (q (ReplayFast.packedGroup 6 0x43121dbc3b711ef169c2cf897491932ddc2648860918f2efc19d477b8ef60d5a3e2c2fb06ae3fdc19d47719e6e0464013472f8232002a396c8f706ce298a261c37b018d0ede5ce85ad12dd059603481648653119c600416582ca3782144c36b0f3105960b288c906522bdc637873902ca0a2400b88c706ce2962144caf702ca0ca463787390ca631c414483b70e5a0a4c7c087c30ee6177c2f585ed1de241dc4cd841305ce0d545f78358876f31c41498af702ca0ca463787390ca60edc3e187730ede177c83b8e2d039a0b9c1b58501102e0d541ac90c300820c0418180af0a1e06da1dbcc7106522bdc63781650e5a0a2639c86530e661c142f3901f0ee241da0b2c32918de1ce432987330e321cc457b862318e227240b283b70f8a0a24589851d1796289c17b861108aa1214250811d0242046426186371802256c1e58a89080a424479181ad082e0a0433dc359058e266a261c5b50bde418470942898c460a245868a270a363b844a243b782ca0edc25e84c3023a121a261ceeb22c10ede0b28c7106522bdc1db82890986085c08e8e7b1ff22bcc8a98afa898731c41948af718de1ce40b283b7051216f419f8dc909be117400b8a59128608fc88287f8876f059463883290b6a0edc67e85ef039a373c280901715e639ec19f43b7846a085c08e8e7b1f623fe40ea81db15e606a404a872f039908d619f8dc282cb0ca4637873315ee31c411a8ae920fe2ba438c87051eaa059485a809b080a0edc586828916263f2c791823921cd0ede3a28f2704721f1c5894235865231bc39c87330e0a2bdc638823517960edc14480170f490ede261893b076e2b9211acc7106522bdc63787330e72194c3828235051224e45e5867a9273287449d906915cd19ee3828f5512722b64834893e885f0cfc6e442898ee610ba11ac7050c4629fc173867b05122f2c51583b7046929fe83b85e7145519ee14986790f0a08e43a2867a94572f2c33dcae50cf62b5a4e4ca8314fe17f24a4c99b044110be14987c3232610ba465c7c3085f17ac2f6899b233e031a194cc7116120ca45158b19150a31bc399870512922c44379862906ce232c5408aed18ea2c641b289c90ff23f2c07f8b15090a187422f842f15e92a0663a836513923e5c1d58bcb15bd252628d8fc5129110be3e182930a623d0c2f585ed1de21dac0cd8405085e2bc2397c5df0e5d29fe2ef85e70bc629fc3e18a8098eb08fc4a44af395e6140c57744b3897212cc1e58f5a98e7026c0eb4c7195620d7c51040178bc6005a34cc0ff0d310ca65848329163131be3208ecf0c522a12630c5eb0bda031a0cec5eb033a112478a471f8e3e3c52585c2bb1c963b92464c8c906ce289a57cc45b21b52b5622e8c008ef308e43bc4993834a2c123dbc7b7185d24f66348db9085636aa249c49303b12016242848708ba137a39bcc6b0056032c39b42898512201458548958c32187473841f383f207ca43dc87b06ce0da44c9487b912a0d9443d43b78b220edc7b2823f127d130e49e8ad5076e2be2005c00b0985317e0058d8098af002c67f43ad80160eb251fc00b147d314e0058c9a98a3002c6b04c1780163a02603c00b18a52b6e0058ada97df002c5f740bb801602ea32ac00b0ca91d4600587509803002c8754bfb801634325edc00b243d2c5e00591aa961f002c79a440980161022583c00b20b129c60058a708443002c1104b05801647d2575c00b23692b7600591d2842b002c10a4a898016361a36ac00b0da929ce0058df09337002c544497d801646724adc00b22b9251e0059166918b002c539488b80163c6a442c00b1c89031e00580c6804f002c01347d3801638723ddc7190e211dee7fb83348e5f13d4798472d944a0d9c462471f9c92161a33dc59f0cf51bbe30586068d8743bc8194699813642d40ec840522611a0e29891ea8d03030405782f31acd17fe04d82bc802f194c00b85fe8cff008489d467ba1de41ca337c29322223e72336c00b035a3f0c20e91668bcb3fb424245af807e1212051c0a3008212a22d4c7bb231515e62bc83511f1d160e22986fe8af310547bf85d90a623ba229fcf3f0f16186429f45778c6e137a29fc4151efe3c0c27e451795d62b74583450f801633fc5fd80268a0b187c27ac00b0e5d12de0d481d28927476c0ed4129801601f4538812883730d440dc449181d6053207ac0f50299123e1ef8d5c891b1874720448b871609d2220c38506750f7619f839087af00bc8e443d199322f6c1348c9487770f7c68d43b78b2240021c9c5b704e90cb62f085fc85a72f3430c8f3e859b09cc60342c78432256a162c29b06b50b0644290dd1335083622f8e2283d73c3c0798f7d03ee452a0f4c88b06ce26820e2cc3d0ef637e2001c61b0c2e18742c18003244d07062ea85db05be47e20d0c5e50bf905ae29782250a9905764ec84c1139d04e601d806c826b441c8954111822207140e18c8c822331340e08c56815323a4470850311e9029e7618a48814b370c034c0692306314458285b112f901a60348b170b522622034c5af18a2168c4a34067976241fc5aa404b807a0894033806d01620ef402583d107ad01461ee8df4809700f4112806700da02c41de8577044a00f40338c0100da02c41de87fd01ba3fbc0288b0f00d202941dd804b015612f41c9855502aa0c3405980af014e) (ReplayFast.packedGroup 6 0x175a6afcb7f1b99356e06189be8bbb11242ee49198a1a24626a8c5370bb239342fb4d4d8826176a6a0c4cf10c92e0e6b784fa923321646e346d592322e0c36a4d39871e075a699c86b175133e6552864285a3384c6b28e0505a237e2674c4f517f9339625683368f7f020c03e893d0f7d32de5a783a5165932d61d383a9163932262098ee692f71dcc4bd4c83a2b213d2615c5ef038a373a602c5bd18090fb631b87510b0d0fae848802308490f9e67283eb07da0f9c6174bc99ba6281661583df1bad25ee2988328838725ec5e483df140a313464481c319050ca682b8329004d322e65a83df196d322664483df19152f66298876a97af2f5c1338bd899cb0fac6f483e9187930e62198f5b00b925ae0e2815a87d7379461c83eb1c1524b6416896b12590c3e6ee830f19f130567fb833087ab39241ea8f4097cf0b6c4a887da9707105c0634b1599ca33a45f344c7898e2e0a0e2c1c5162930166b08c70898f458426345578aae15642ad8db68aaf35442ab8d5a97fb34c42eb42df9c9215b47a040e181c247a214ec2df053917662eb85d9010613d2166c2cd182a2ff41368d38859b35341668d329633039c74f448f891e3012584c2b12019286e1ce8e4d14350b961728b0895e72bcc580448f891e357a0e2cd411631017602e81c499d30f7c6744c558b92423c89a43e587ca370a390c5e30e4130766d78c551839131e43184c716f117ee2fd8e0a96fb178c2f08b7c9ae7186c1d1496b825e25aa58cd06116312dde5bb8bb30a062e322f9c0c51d7d08061008fb9018a0e0216cc2d90be5359e6db8d5b0ab6373a6b0cdc3183a0fac6d54b15a08a2c526aecb0f12fa38626a5c1211ea134de3f39159239e10e4020800b242e349604e80b3084e10ca5fcc2fb17f225f268fc69f0ea22c5a68ec6250c462ea2686cfad08651fae68687e68a831c1437385410c1611e2377c6ef0fd5346e26086c29a2b1f9c90b8d0d848a002a34cc6991ced17fe28e85ff1f952ca62d98b288bd3148c2f48560912322445194d09823a47346818c509393456490b89c89a0f3eb41fd4d0386020a3c4e0c35b1006270267fc36d208533f622f91b30ecd33c607f848699d714a43b54ca38b66328a60fc05b183d339e0f281ad21c5338e03886691a92458a66dc5b71b9133563f3855110a3048408c8b0e903728cc3618a2c8b83206c2e088508bff08e42ff4adb89a22b6a0d7c01b035d21062948840943b185c50e44ab8c6e12aa165c62b0595021e06580868dcb16cc372469d8b661a720dcc1f90371079601181e4817711f405d4cd389c64072188c5e906212b6e25e8d368e03119456d42cb8b461c02111c2cb04452f6e8b28bda8443459411045ff8bfe462485a4a619f32296244ac61511291d561e58f2482571d5421080c302562982668cecf002e1ce2667c097008933361e585868d831b042328c008e5f1cbc01346d982a61b646184c4f8a660f042358c4e8f4302bc3d04b298d3a44b43724991856e3dca449cb290c3d21d64c8889310e932fe4cc8cbb86d22272449c361112532c61b390c891231304520487786ce224443b4ca586ce22ba651c3c723ba14a4859869c9943010c2434c9b8fa61da4091800a993345fc5ac4c958362325427e861d181132560d884fe835f008c0078221128e0a2c0d780c698ef0f1c26b8c770c3a050c6049010921343345a7486ba0aa2e22434c90910d20d94435490986ce0da448441ff9cf607fa646cec51ed1269e4d3836113ff0d7c4c749a7934e0d944ff41ff8c6e0f1c269845d03fe24a263bc637078e3ad261fc4cf11a92b9655e84c9108926461b4836313211a7631b869c91230d944484599987e16624c3cae5057122864c388a098eb031412f4c6f897a39e45c14c3193420d8450a405d80ba402c61843e5983a0f946d740bd98a202f261fd14500d12c268f6838083d307a458483691149247e4878365123d2efe01c81da85af1b6c16b43ff87fe3fd2589c0410086076a10ac21503b52c460138b0f0e9d2c3633a859313012c261b281e895db0bec7bb48a1933a0d841b48a1102a622824c3c36506be0d9c4dc8153110d26069048b548db30d941af81e902a626f2307c6430e661b9c357860f0615192e7b089870c950ede1db86d90b5a166c5d249459dba3dc202ac05512492506011801315d90b5e16b82608b3316644a089450b362c322ccc5b10b5616644c043b7a28a0eda56fcadf0b1247943b2854b0c32184c4a14af582321212578c52b232d0c5636d831495db1d942c48a6d961e152a4fcc9f906ca29b2574c14706750b5e16b82b882830cf41bd814106612b9e85688d495cb430c15d4adf8b12154a56cd1e5187e152c2978c50908314b442043ff80960ffa56bc23305712a267428b8694c31d9c225875493df169c2cd89ef14c11e8610881a70f41246623291ac8eab117c3aa490b92320d7c1b2890a923324641b089088d170bec1b981530d152a1605790d68d1743147b890790d15083672f815304192a0e22f861e95033af421c4a7f8fa62c5a1bfc03f057d0df61be837f018d28ae04c8438943b187419584ba939311fc227c46118a2121a21ac44f0a1a14540fd84fe811b10d427c808d18ad1dee17d877a8afb0ae477282ba89571864255857c9287314c242493fa2ea2dea49dc35f158524e617d837320f6)) (q (ReplayFast.packedGroup 6 0x19c19e884f16f62b9c0ae8b63057105761b4815c909f42742a78b9300ce213c1c59029172f0bec7b886db1177404c31d8c14909f0edc03384a917262ecc15c86db050219145e187330e321b9c5cb84dd0c76154430c85190c360cec25185cb080a13e4463884f11752f0e52c836711dd2ece32287330e3221d47b881e911120a042af88a0972f2e5c15f82b9107a1b6c1668dae972f0edc32287330e3212a403388751ee20a042a8851903d222242af8c8717512e4e84e854f00ce2d948144b7b867a05148f1855096cb0cf47b88b638db62f8245bc5510a5e0b72427c84f116d2d861b9887483330cf408e821721ee00e40cc490b92162c025a6c00f0242124a5a5cb6314b103be0778f0a90f341e419846778aa2154c33b8c34825704ac7a8487590f221d2572c2fd17852a6e19480270c3a0f2c25d41eb83d643b254cc15314d506260c18188930b0dcc16e49379fee0cec3098550926705140c9490b898a2dea44bcae706c62fca414c2111a1d1f5e31c82fb06e64314809861f0ade13dc2ea464b867a225a033c82900ce2c7c325406780ce12a432583b7153a242c3eb8aa10a9e188c54c85e7177a0b9c15c8a9b050231ea485c06709522a741db86450e72194c54d91351541192e2548067105217860a989a680cf019c25485e100aa0edc31486410e72194c49945e1926e20a4033890b09520edc31486410e62389c2a8909d0a9e186c297852d239a178417382bf057202541408add06d625cc3258c7b130917865de89731d1e17844c2493780ce25d2499c93306be2472499c933226a24da485c8290952054c033890a94d746f44cb45c786be2b92033c8290952019c53585c7163f3f0466a45c786ca054c70b431186be2b22033ca6b05ee18a46cd84a900ce3f2439985510a3214a418886291b122e5a188c4a91b3636dc3148067076e0c442a78cb0862318a47e487330e320f845de82e716a60ae43878281163e38e45a540678952366c2e38a6b05ee18a41db8b3300ce153c5c98b65169a2d84203825106222eca5c9cbab171a42ac5d245c79b6e1544294851917260edc314863f0e721c543998719095236e42e383e1050243045de4db9876e18a431f873314d60bdc2a885190d7e14a46cd84a9172611645cbcb8b0e1e2e225c9c4a914d6366c1db86290c7e1ccc17b85510a3214a435f83b70c5218fc39c8715172611645aa4b93972e2e542f48b929b3736dc4148fc1095207946cd8551161f14bc587809523e136de53591bd105212a40a94b6386ca3aea535c62909522d8c52c8a6b1b721e4c6db4db9876e32c2535c3b70c5229ac3204d9b835a3b042a84b63895220a40a98a590db232349128998932f398c4cc48ff84a22d8a414c829132e20a447f8ca586ce296a535c7390e2a42742a78a6a91ff18a441484a9076e240c43886410e721c5480388ff0bd2241a414cca510520d9c5014ca5915620a66d78ca509520edc314864106ce1ce438a900711de20a44764ca5913a12a452c86291b5e1c3c652854f14ad32961b48daf200e0edc658899c932f3294504489b932e0da444d4a779b36280a535ca6b0bd229da6dbca5b0e1e295a437c36710dd36be43d891c9b3b037c15f4d9b86ce22aa658c60305ce0afc15c8fef05b6402413a487b86ce21b2409c81310f504ae343812a947728ec73b8a4e916f296463d8649146e39dc526484f86be0d9c4278c7b116d225e40884cf105f32c444b481389a22046409836706ca2042409c82f06d2204a6cccb5f1b27220c1b2889c96bf0da41b38998951b15b42888f4081a705ec069496181b6027c05882a48b8f0f842e38a8d16be15844b046b78db61ada6c8c4cb1db12d7626786c293af2d8c5ae8965201e275a5e0c627178109861188b0f016e098238ec56f0e39363e020809c8e3f14c438f4d8d881e031a157c2eb055d26460208990965f2d443618b2e9b13116435f4c3f899e211240acc3f10291e4620387908f770b6c31942df8b660b7a3c8c7910f7620a2387c1130e1e20a24b3c45912cd34de7a88d369aff42a45a94d2984c62f9c0b544c9906613244ec49719ad235148e882671ca6367a4a7c96f129e25744b886c2836b030c0da4d1796ea132442f4b2396ae0eac59a45179646145a616cc2d004d15161d585449a0f486401f87c699eb10e401f809d086602cc81d4c459a5235ac6228cf51b423e346ef4c15982a0d5a616cc571afd201e27a8807004d04c62ec808109ea04c4013445388a626fa614cd0708652fce55c84c115790eee5f983bb1a2d0a7e060829f10050b4e28085df05a52c363218b0d0c81309e29885d71c7615fa2e7c09509250fa625e8eeb098d0f8e29c85ce87b70f8c1ed8c2c87c7374461383e31ba90f6e1f483db18512e065c084848b9f13d42e780810bb1361e1e489be9b0706b4235841d09fd36065bb8d330bc240e45d743e187c241748314d738c3a35ca6a8c537100f201c6a64b6b816202cc2fb45cf8bde13d42e780b71aa1062601c818903b52d9e57b920d173d0f865b5904b16cd014602883e11b0237a2028ce0b00a237926c0c3db1bf135fe20e83a296b7102c5d743bf87320efc4df40db81b60ae259cc3a3077e0f044df4b2396462d6c1d283a916712c8e1d383a916452e0630c87290fa504be0978b8087d70fac1d14c2d985a0f7c6ec4d6f8ade) (ReplayFast.packedGroup 6 0x3f048268ecf0e72194c33c82b9057e0a341488095059a296c87287d3123a0db42aa853114fe18e478a82ad0c3e106418d8327018e08441c8436d8db616dc1b68bb9067a3af21b6c6db07250b3616d8a5b06da177c2f382ad94ae00542988587231a15fc78a8e4907e2231213ec2311d9e1ccc373862300aa07fc156827d14660cf410b83ab0d8642dc2a084bd148203fc49942ad9d9e1ccc38282cd0dce0db42ef8ed70a3639bc156451b85720b6c156436d9c5a283c1b68a02859b146c3038a32855b28cc52b90b70a624634520427d94662d7441c42319d9e1ce4329823114b209a689a8a5a846340a40ffc67905ce0a4c76787390ca6188c52d8bbd0ede179c52b419980aa2952017c02f046901661b28367111d01161d5919b0d8500be0ff802f046209a41b289cb06ca243415683b706ca3b3c39987050c460d7c11f8ee10f72151c28c860b01fe0e9c7a884850c3a11741668199136e121422e86151fa63d441db8ecf0e721a8c39986f306e63dc486281a502a61f140cd829b049e1b6c005827d00b201140458c610baa101427789dc859b270c4d8819f13890ab6434823f076e0d9476787330c4638dc43a87b90a320d9c17d911901fe21fc7a8819f110109a6118802f076e188c0ff8055133209a448d8a2f04f30bac3014269923a32ec1db8ecf0e661c14311823d201e3f8c71b851904d2066477683b71d9e1ccc382900f047a0d8413c82eb1daa295c4cb824f0c720dcc3e24279942a291417d9211033e293a134c3b7144a289c2de863905d609547658ed4833313640cc4231876e08c2132ca33075628b20ffc0551fbd00de2f385fc805f0154017803706ca3db201bc0370b3e463a01bc90f0b5a27c2017c037046a0154017826504d20d945168fdf1d9e1ccc38283650e621bb47f18a03144232ec0ff914f1bce290441c91ef0c5a283c13c8a4884d3272c02a826504d23f7a143c23f134109e622f87a1035a2e0a134cecf0e661abc3828135133226ac2a39095237a0e9c07f84871ea212144e384d313ba18740cf89d884cb08c411ad05f13d908c602a8fdf046a0d9451683651d9e1ccc3828231146508d602a8ecf0e661c144e789cb04630eac09a854683230eac37741898c820d9481140d18756151a017c0550b1600bc01bc90d06ca2472017c055006e00bc76787390e2a015419f8fdf0322034411e8188832308fc0c4c5b71a7903464ce898f170a179c4d0402f80aa00bc01bd10d134a1d144fc402f806e015401788751cf6047487b82170c7a075401c8f7d032213642dc8c71094218744da884e805f3b3c3998705006e055402a8231031206fc73d811d21ee085c7fc850d03aa00e47be8191097a13642dc8265188e351c6958cc919ee00bc068823f16362c620c4cecf0e721c5439986af031221dc1b2823f06ce42543a1888683131c140c4899d131e2e142f381e8846301541608e7b023a43dc10b8ff9151214340ea80391efa064426c85b9188e351c13982691b463fec6b64189a01e437a01bc055006e27bc48f858d0f7d00de5528055006e3e547ef817f826a151c7b28a5717523b3c39983650f7211cc4e9403780aa2a944a78055059a00dc33b85b703123fec64681ad046a085c143817f164a3dca0c4c05504f216dc0c4833f1a7a362c4d282ad13e906261188189177119de552863f0e661c144eb8677221a0eac45b427982a632320c4c21704ea063447d403780aa0b3401b85b7046a01542db8ffb050e06241c5826a84cb21ac54481351ec900de02a82cd0b6e2a6401b833f177208c616d826303fa08c42eb403780aa16dc16681bf02aa085c43c803709ae099401c818303b5099613a826504c603140128efe806f367c6a28def1a4e09e415680371636310c32f803918f121e602a82cd1532059448888790ced244610b85b71222136c42784651eb63dec27c49118b6e23ec02882db03fa390a143cdc91a8a35a48e88383135a05dc1438ddc91f737248e88971177d0b367ef8869197e481c16648b7934a3d9459d489791f60d9c5334879996a32da428d2231fe5213e02e818d1b8520561b289e28f7f24441b289208cef2a9431f87330e0a1b9c33b90011eaa1ae687e8a368cef277c76c89d08cc330743df4631828e1c1a2e3c03f12c1157e7ae8f5118a2137a166c36711d9027e07a833480ab42742a7809f00aa2c7c33042778b8e379a0aec61910a2121202ac055070e12a4330806700aa0dcc0ae405580aa019c1c5867680ab027c33082b91faa0afc04a855f09521b6c14082771d7a019c1db86b90c62137409e863f059a015235cc55f0aa218ec30d8ae9161d157e14791bf15b909de35c838700ce1ae41b986610952057202ac73312461c6413b855f00a91ae6033833d013e19dc3284661813e12a454c409f813e0e1c33046758c32396a330c067013e0dcc2548b6102bb22dc15c409f972642742a78067013e19dc5c9838b013f42740ae854f00ce027c3308b96813f05742548875057e0ae42a886190c261b44058809f0fcd19862a782fb218a1adc33084d3126d19867ae90791c620cea325cf71218a1b6c43c415da13a153c427815d0cea205403389810c962e5c1b18367125e421450c464b8952019c325838b1a3a2c343998719130219d415c82810abe2f0a0aec067109e05745b28897067a423435c866082bb))))) (q (q (q (ReplayFast.packedGroup 6 0xa243d140458c6a14f41698045002d19b600782390c8a1ccc31a87b9002e19b4424810b163919b629e804505a5146e8c9899a808b191439986e7008a2d6428d85430ef118d600782390c8a1ccc3828fcb0a7a0b4c00b8a590c02146440d8635023a43dc8a784871ea20ad40b285bd109e14442ed4635847218043068a2d002e08e432287330e0a3f2c52c87310dda1ad429e870902ca3bb452f8a03107229048f7862d0c6a283c524836b0cd9206e811881a8f9b39544244799987e2ae22a1cecf0e62389c399870503221f348998b530a820a4c11c9193203e150c3cc8b5106d61f0c8cf8c6090e72ccc0c88b548f473b3c39987050c46150414987d10472464c1ac901f034a31845974779966643bc5aa47698ef22b72336cd4b0cd9052e8e2814b06060d5a0ffc1ff14190b4e124800e82e33a4c1698170889f136422787688ef30a6c1104017876e005a2cfc29b13810c461b38872855b0ab452f40178b3e005c188465986ce22c22cfc01714bd09f64f289ab13b22be44ee41ff86ca26ba00bcecf0e72167c32c81ff002e32920ffc6591d9e167c39c801703fe09f4452465983fe29641b381ff11dd167e76787390ca6167c89a81e88b3f07fc44443479d9e1ce4329913513790aa676787330e0a0d9452c851d1f9630c431185e3055107fe2cf8d99068e0d9c3118a5b205207fc3c6877905261c5c4388f3112b6177c04c90bf227d0d1e1a38d99054e220476787390e2a1ccc37987050b3e2274814886d115623c43ae865906be0a4c43b8fc5047e23547c088ed0a32182c3fc87c3110e40dc63b8c60868f3664440859f0a7a05943d19159111e0d9c52d902903fe0d1c1498a570e2e14c4438861d0c2e0c0c4a1489b8bbe1f0a447c53d02ca1e8c15386599d9e1ccc3798705113a21b4478835f1f8a08fc28c860b0ff2196444347a39d9e1ccc447836714fa1e8c519488f8dce23a446a85a7118514fe20a8f9d0cde186429f48819cce167a43ec89b06ce276c44d487185263cac7838f8113351f2e20a845f1dda3ccc7c781fb0f951e865c487a112d9209622f8bcd1e7e177c8ca459f8a7a167a3a2ce370e4f18a455045a7875236422cfc5a70b3e0d9c46645a7945a167e2cf83671eda167c1b385a714bd1c261d390470e121ce481186408b4f167c00782390b4e188c1b38a608b4f188c2cf800f04720d9c76787451c6e1ccc382854707560e9c519816514ae22041248ecf0e62389c28c902914823cc42ef81cd2282029c41287271ea1167e47a8623001e08e42cf83b71c6e1474477459f90fa167c2d3887090fb003c11c86231d9e38dc39987390e621464305860d0e0a1abc3298e270a8e0eac1d3889d06be0d9418580ff10fa3d440b289291d9e1ccc3798887916a220c47480a9146a3e7243ec3650a3221f445982931e621e642ef88db06d641dc1aa82e7045215f2440cbd9125208a478b487f86021dba2e3c5c723e111e61d5847890f314c458b48778bce1e82412ca33062e2922264c4c906ca379a40ec8eb06ce295202cc05922411f1e17c8a148f7f29145048e6b107d1e862c88b848dab007c36a476f8a7220923a1ce7b094114d629a8ae48e2f14dc6a6470d88c211fa106c61d041902ee08c80ba887f31bc0ca43ff8b660ffa10acfd304290236055808c825300fc09441e783ce10fa36cc42919a515e636c81e88a1f3f84287453f8af214fa359c0c5103918260598c1683732fc40dc460380fe2fba007c3b7001d173e4cd819983620d62017c979047e2ebc28e8fcb0c0238dc38684bd0c121acc678830a801f173c017800f03321d0c30189790b9708fc5d7851d1f9638dc38186290e2e2a849088f71050246642e54743801e01545d0402f801e066401785cf0a82180e1af8acc8b9f003c0cc831186ce23d2156c36706be22fa007c19900aa0ab4007893b1d9e1ccc382831106be24bc8348ac6801f06641568603005e003c3a18ecf0e72194c399831106be3f04382892f047e1ee482780ff0ede3d44242829108c6173c3e94743855a0664301851b15a1180e156819900aa24ea156c00f1d9e1ccc3828199005e01542a086030d860ab4377cecf0e72194c31186ef1d9e1ccc3828973047e151c3dc83a701fe121457d89291ea218745ba819f17151bbe28e8ee1226a25d2361cecf0e72194c5cd91351739180e017800f0a82066430186799d9e1ccc3828327055b0ab411f86779f962cc2193cecf0e661c140c883268c07015459680550a822e6c5ce860323963a3a301cecf0e62389c39987190c462e6c5ce8f610bc617241b58e39080a16a45c345418cf21f1c826807d012a0b344cd8f070c3613d40d48f428a373b3c3998191234d0db659590f512990c9e5a990f512b9003e8148199005e0c9c1b683670a360a4c90c8d07001e004c7a883930c36429c7a14327864e066228dc27d1b5e0d9c76787330e0a41a447743939f3a3c1c20f436d9d9e1ce432987330e0a0d9c436823f1f961d142a383930756234c468836d119d0e4e46c88db11ae0db6149876e864f01541b388ea855b3b3c39c865312aa44d44a9427d8c4621c4829890283231c140c84269847e47ca0ccc19914bd08c66048514833301547b6819914b23b3c39c865304d10666516802f033208c402a827d055a0b9c311860314b50b36149866f06b21f442268992855b) (q (ReplayFast.packedGroup 6 0x10e401740918e0a13244f38c8d1f960aa41a3809119fe27fa048d0890552426a022c017005e049c0568fb10a7a0114776817f02ca06e47768e7b17aa024408c84f502e62f644ad84130ea906e60178127002e05fc0228eed0a7a059422e8e7b015a3ec45ea847f0232201c0488e87087210cc64681cf081e05cc31b8db10466031c2ec85df1c5a07341b585010406129c19f8c1c82e716d461c40919d0e01aa022c017005e049c0568fb1008a02440a985430ed211842098b39094104ce1e083be815b0484525409182e6024400b802f026607540cd81270a7a0d3c24284871ea2185405684df191a06e42ef868307e2309a0dcc1cd02a322a405340ad818635448a78c71079e16f44274091802e00bc09981d50336292c093817303fa1cc437687330de6354429e8b81069e12142438f510a72030c22a84bd012226fc2028c8d015a2a4405387bf210613c45264133805e05cc6a88127002e3ec40908119004e04cc6d8811d1ea601140dc845f0a1a07cc8ef8150837300bc0b98d51024e005c7d881210232009c0998db1023a3d4c02284a10f9614340dc81f3933e080a0dcc1bd02a348544454133805e05cc6a88127002e3ec40908119004e13d408e80450a7a04cc22f847d0a1a323413b81510182030c2fb85b71c2905460178127002e05cc08c81211f6213d46a880270266047402291df1cda10cc20780c705aa0f72099c63d03fa1cc40e08233082a176464685df039a029c056c36504f902468a78c710b6a0f4c4274045802e3ec4017836b012207cc02281531cce0ddc29886351cda06e42eb85df1c5a07fc49f8a5f05ee3ed41b28834808b07cc1b58127002e3ec401785f31d2e08041968c07015a01146468c37237a029a056c017024e0cb45488091099207cc09380171f622d2c71a8239002a301c090811905ca093410085f302a20be4170838103f2075c3b3836d08c211f4213833f1d7a02b4099920486db161430f42f98afe161c17c86cb0fa50be625083f108fd07ce09380171f6200bc31e81f302a60dd417c8a4b03aa3aac0d48ce885f3046409084f517fa0a6c1a682838fa614120f9c63d01220dac09380171f6214f42f981f3070a3b440fe82f905063aac85781d508fa336c49f8bbb11910a0e2eb86190c363cdc57a850483e70dac0488a91099218fc17c8a9109920a0c31f4091824e005c7d8802f023a43dc08d81d503e602441d7836d02a606a46418634869f0d3c0ea43af802e00bc093811d03aa3aac08d836d02a606a41ba8c8317f90db600b8127023a0cb60ea81f3069d0a0e39c865316960cb439886b50e6642241b2828314121f1c52242f98e621ad41b6883b140e290c17c8a1086db0d941af89b8869f477c24242cd8b7a16dc1e283fa85071c641b28a59106e20fc141883a83fb3b3c3938640834f1c246294189859a205a093c017005e2f2c093817f802e054c0b9cb4b02e61ccc767818913d905ce29e8705026a3f2a093c017005e14f45358127042e3f740a583890a85052e10b833f0432084412480e104ca18d40fe85b717720e24495814b2405049e535853d049200bc00b81270a62150c1c285b70b95049e3948017005e29ac0d3812702e60d3c0bf8e870c6905fe29e8aa51f2a05fa0b9c11b0182030c1bb81a50b060d5c0b985cd128e3a2430e85f10a1a17dc1e58b20869f005c0178127023629ac0d3853d04920db431a80911cda076c25b80ff0916177c1d782e70c020e441b581b9069e38b438b8917004e26943b789511a791806173818101c5122e2f886010bad0db6017801714d6049c08d866d06da005c0178a6b024e046c245866d816202445b58bfd096e17c4300c29b004d122e29e85b70c8a1cc400b802f024e046c53581a704ca177c0fe848b0c02456c71e46018a7a09243008275031a35146b482671b3d180629e8249122e07344ae892b0c02135c09a8d448c0321ac053896721b5122e29e85b704920594036848b0e721c5439986e712ba24ac2d387a0824f29ac01780170a7a0cfc2c186010b6e18d40488e6d19c2076c0d481268c6b318413246018492172e09a8d3c8b0739fc1bb83908237046c52545438a7214dc30d835517f6174c21b43af8c8a1ccc39c86e70ca641dc51d836513d10db61328c6106da0e44909843286db485471e432790860d94144c839099e28ca132c5d70baa0ebc6c641a7882a2f343c581ad192a160a0c8c3651cc5011620a8bcd008a31844df4045882a069c27e402f801e08e401784bd008a064413286050c821ccc67887b88323011400b835f03220a2455a86790b962562144c00f0472099428e8327175d0646022800f047200bc1af853d0e120b4c00b81910f9a2ccc55a82170ff203fc7fc83930a3214c45528e3683230114007823906be14f4169801704ca1814320873303222ae4439854316b1099681a8744808b00bc25e8017008a121c23f811d08ba379a022c00f0472408c32087330e0a09942a3402f8a7a003c3848fa504720b4c00b86450e661c147e586350f720d7c07f86010a3201147a884850c3a1174144802f167e0db455b819f164d00be01786ef158d0a261c98493056a176c2eb844d2371011600782390a7a0b4c32287330c6a1ee407f835f002e19b40228fab05111c2601290508513191439987051f961cc47138b37156a1de459886010526) (ReplayFast.packedGroup 6 0xeb424e84ad162603d40ed8a4b032903d67d984a90b6e09d44bb40719ee20a6c17d80390956013c045838d071643141b9863b0676038483c81490e764734038861f1c320eb424e84ad16263abc0ca864b01e9065675e80f587f612a41a34071a18a0dcc7b8829b05f600e4255863b067641e439d8489239a483c186852b0a8613d4734858b0b6e092411d8eed1dd6048403884a704ea0b42070c3731ee20a6c17d8039095618ec19d804f0116483c86292111aa6119429585d30b1616dc12484f90f2a11fc63f8107026a325a045c37305f622ea027cf7105320bec8e6920f06e60cf4340804f011619441c882870436106c063408ba18a0bec8e68373067a483c7b88299009e1a9c01c8f5f1f5a0a6c2558c3518960cc43408a6901c2456c2fa808b2422076c42c816f183a371c1fd843e8117483c38f404f86e63dc414d82fb007212ac19e8c351896483c05689bf09f2456c328828680733dc414c82fb239a483c86283730c7214c40278039067a3d7c352817312720cd40d48651042e29a48ad85f50c3e43dc0ed846f02de3b6c1cf839d086e12a41fd800f032900e6907808b0072013c07a82490866003a07ac6390a623dc414d82fb239a43141b98f411df215bc87681730f8a41e41c68329011b2c4c88f800e8117013c01c85310c723dc414d82fb239a483c86283731e2a187c04581ef011a073c21b809f23b212a411d91491ed9027e09087d2811b03ec31c9079036e049419d8eb31c3211f438e82e28117483c38f90c505f614c431c861f01f600e478a804f1ee20a6c8e681a518c208640ed8ebd0116009c1d687d3073a13741fd82e28073101402785310c7243140cd82fb241e187c22a80390e3e0edc04687330de613bc43e408d9d9e191449f876b005d00e686282fb0a6218e430f80fb1ee20a6c8e68ff3004e00a43538299241e02343f0804f037e069413280c7033a095470c809f024203d41c681db162600e4007880510b20f646908c3b239233b212ac5890fc211bc12a82491dbe4764372838d059d110e2708dbe84ab003c803823b8bba25dc11d825506ca27cc4ea89cd0dd6278212aca31147a29443758a6484771c8c11d9125134502367b8804f0a6218e414d82fb218a0dcc05780b30c3e3fcc8dc8e2317f610e2027c5310c720bec86290d3009e0cf417d8531239a3dc414d876f218a06c49088f0d241e3c543eb8c611df209240468744809f18e486281b303621dbc232914b05f6484478685311506483c1b98341061a049407a877b07160e3478a84dd027a177c2bd804f020e04142e0881f04aa21a2027ccc3197a323c6598ca7009e32e422186728edf18e417d85310c3d1d16007871e8bbb177452e47278a560f5407b8ef88e4725fc11d89f28e3f22346bb47018fb63d0428891a48ddf14ac81f82931912256c43846b7867a1ada365c239001d1ade17d86b70f8916362c680368d6718cc16d871e8cff0edc74746799d223c7488a841e8ceb09141218026805f00bc5da466d842646421aec95b06b909be13789888c97076c0eb80ed1f65053e253814e834f3eec0d34635a2a23ab2318cf430c363e72276c40509d905fe121817f18a23452300cee70d663e7a2f9c52b0f2648544df45dd86ca210a2e6c3b70c81172e8e284d71ef9161633f8e4a888f118c50d429f853e06dc88d40719d7a458c0384445888e11146d945838242333a2bfc5ef0a1a21646af451788fa0fea289c5c1020a179c324450f878e051459044f18c2619d2266c28f0a6904ce2f587da81ef16cc7d6813301ee3d02264c4671e4a12ec2258512898f485c08e87ea896f05742a544ab8db636941aa448b8c3214b41f844539dee063a1f8c63b12fa18c401343dd848a42720f9c24303e50f4e30c903f0fa50ce631d8338832f0bfc0cb439b9ef23eb41e9839b09f10f160a98058849b119412643c18a562ff2126c52b04990efe22f910122390c561128314875f14c471d8d6e8747107405680448703162c2db8d3a810b02140ed437b9d7230a21bbce3323bd0db61b982878c9618e449c42418a3a178c391423d847a0a1c489423d847a0904492436186f60524198434f8a62318406385dd0b0d0d1e57184e10a2e379219cc2ff23cd0cb66458bde85f31a1c8e742e5815a3cca171c50d10b2131c26f8e0885c314c41e5841307450aa62668ffe852f229c50b8367117909f613e89a306c2285a13ec365104109de10b811a832b136c0ca424d882a07020cac517032a379206dc23301b506be1be81ae846f3cfc20a80ac813f0bec1b98f71218a054c0d281a906721b6c31c8bd90a62027a116cc610bad085682d8a58832f11a44294139828a065c09c819284033fbc21c41ff828a0f1c4d9909308ca0d2c75084aa83fb1c0436a8aea822b045410a41f9812a2d320f9c53505fa08b411b41b9961219420c5c6330bb617ac8dc417f8e2e104c15a843682e70dcc809416588fe3994243414ba23e1da4093c413086502b622985d4812f104c0134091831606147b740458356143a017cd4116b1005e47b8017005e2f2c00b8045024e00bc29e809102a60e248b280970c3214dc79b8768812f0e248b2814a81231ddc0178017008a07f43998219042e0844093853d015a2f542428f5108c6124c04b800b012210cc20780c7052e176417182490d9502b6022801703a2))) (q (q (ReplayFast.packedGroup 6 0x91490e841d004d032e145837506b1023652c83b721f5021e692843880fb00fc07681cf0245018e22c8698809b22bc2f388ac8093025415d403187b6087c6f683df1bfa191c6ff401b80362d3c5ab8007002d006e5ab895d003616b45aa401ba2de273c5ab8007151628cc5ac86290c820d7c39c8ab906ce194c46a801916a644d45aa400796ae45bc4e78007241e46a2003cb53076e2d548998b588003000434e855300360f6418683391aaa01340188007076e25045d3855b011a021c493807d18ba2f3c633898b00923a94013865b0052010c0318929189a042c4b14087800e00046aa869d076e2e9c2ad85590036083c1388c1b184a0f0c043408d80020ce42a9804d000e250433a863b044e3be41518e5d202501f600083390aa6013400d869d000e250433a83b7122a35545d3855b0ab201f460d8c0d184a0f0c1558c11010f3be416c407d800e00046aa869d076e2e9c2ac830d07b2021c6bd8ef90bdd012631d822919ca392a003c03100023554186801b07b2308c03e800718d6021c6bc40318002154c0268339008229b2003c07d0036308c000869d0aa63554186853d07b23b7c6358ef91b5a00ac0248b090062196c32e8d8b1b7a3a9436482c304ae094c00383b1085242c4777808c80fb01f400d863b0aa6032c11582291c964684256840081970134000869d0aa6032c122848b0a95032e000869d1b5a3be403e8d550036083c2a9824722b6010c16c8929195e373c1f084731b92129c04688a080fb000431d91c7066d01360008d55061a006c244807f010201cc03e80830eca31ac6118d791b7a340406582c9009a058c66f8dcf03c603a409d40878e8e0122026c01b00021a740438d5501021d946bc82c9184601f463580cb00fe34040418dbd009a12240b1808d095e079c6e54163817202dc000869d0bed021e0418765243602e4040876d1002083c16c85c280031e4c2a98225003612241ec843d0db61c947cd83bd1f2602dc060816303f60cac0a38145162201040218245125200041db8927122a258c043882c83f7154c7cd84f10a95058e2a585531f36006c1de80b7018208947c987250db610f424483d90c36478c2458f45028e01040218245125200041db8ba70b2e07ec53a886713fa021e0858c4d193a0aac64f400198d6308c6d38d8b1af2373c6578fe9103e06fc04386670002198c0b18d010df637241fa86d709c6141c6e5401b8036154a0fbd0a71cc1006e0fb804b0d3a006c01e804b003a3ef47ea90250f2e186c5698219a39a1d8a00dc01b007a29b2104ca9910e907de00d803d0d9a02ac536413f9aca384c2ae8df8811b1fbc6b3401b8096006c77c869d011a03961db8dc2811b2dfc2f78dc48037023426b801b028e0cfa00dc08d09ae1cfc01e8ebd1df2008c00d804b067e18ec4be80e506750236011801b009600f4046863b028e25f419d833d1df23af439f80e58042261415d8f1c811b023409f833e811b11a40fb84b50a020fe41e186cf1df20394011801b0042012c34e803d091217bc78e833f204a055405e8181011a2c1410483b71c1608641f081cd1ae2259447f8a8e843308dc64082191b2a11cc65442379a3211cc648421981aa077451c87c0841317bc5d38b7f0416330410485fb1ad609bc6d0420b96fe17bc709420983f611cc6f541fb96d2165c4b141f78042184c812408d816a07ec046802683e30d4416e40f381e607c20f7c89114b907860e3820902ad05be0b7849082d705ac89641df8026008c01285f10c66175409886b305b6144483e41b188ca143a0cec095057d041e2e081070c9231ec40c419584da2f720a4c2d5130d04f679582930fa219bc38b8359089a38f4301413585261f44337844d16d638f44c340fd9e560a4c30d8bfc81c3162456f8f1d0aa503265708a1f021a2302056c8f906ce2992046c6190c3603f2038c01123fd0016442807d0009017e55580171545013e271850c8073054c016c04f076e3dc414d82fb007212ac90780710a56023430a86210c76190439387390d46038490882370146003c1238043007a44040148ef90b760f6402f82390059017e05684f8805b43140d892110c763dc414c82fb239a0dcc77786a70836031c0648135182a055410d839105ce32ac6e0802d1b52344c6128c6d03da071c02f402d9b82111409e8d0b03c2071c016413d98b2319c5e7869318c900b6103805f0d2e306c601827f005904d631d8373067a0e2c1c68325027a1374622851310990386038852b0aa203847b88edf087103867b8829b0072013c038852b011a18ec17d84ab241e43140078f1d01c206dc33c8d5a81c30dcc17d80f5071a085c60a408d85f612ac8e690c506e61cec0b9833b0d6e187c1c681f71622354c0468e2280e3013c1db8f7105360bec01c84ab241e43141b98341061a16dc124800f00e234f469f838b071a0e0468280d506de1af434d80e1067604d47339078826b34fc68281df037e082a070c3b70c2a184c310863b046e190428687331a8e1c146998a89203e2dda038d20f0269013e7b8829b05f600e4255920f06e6013c04580710d6e184c1c5838d0e3e4844286885901c2154407acb13048d03862c585b7049233ec6b68d4704ce1d2a038d0c506e63dc414d82fb007212ac31d833b01c241e40a4873b009e022c8e6838b071a01c42e9861f1c32) (ReplayFast.packedGroup 6 0x6457b41f9876e3b3a0f7c19101d106c654a8a9e83230d7c080413d86ce03a209ac5231f8d03a652d802381d2008c52b40e994ba03a439c8625203103a652e818b1406008c52b80e90202247432b8a5e81d329740118a570b26062c00b8a55140618a438a81f914b204c473e80190bbe247412888df0ac21cc430686b506260dac09e8134804707e452c8a5d0316005c52a852b140604c43c6891d0b5a044c3988e27032212a47ce8f070dde03a420f87930045064652f8101002e29540988a031f9a387c2ef85011dae40a45e5801500aa1c041228044831729740fc8a590262483c08081b114ae07bc52a818b06c6064444e41b1876e15540d841f994ba0edc8998a5e836318940d8405386fa014a031c6e70de6018a098c13114b9077e6298bd482630edc52f86231332296c13c891c8047296c52f8623144224742d886410e62389c39c8653140614cc0098023004a44d42fe8a590bbe39f409881df0202292431b8ec31c3d07be0809027076e297c76787390ca6296c0f7913514b107be5e58055048a090c1db8a5f1d9e1cc4713878d03de011462b850110f22f4c2ef8d9683df0edc52f8ecf0e62389c39986f302021e3452481ef17a630dc2ef834509da3d020f7c055048a090c31c85290a02029c578897b153619d4195831d079638bc2c3825506863ea46ba41b18c821ce43298a5b14ae44f452f41919796266401c8190831729741db8a2d14b6297c3118ecf03161ccc52c87050de609bc0fc827102020d8c151889d14ae0a240d881ef149109c652e8a410c4e062c1388a588317296c1db818b0bc6297a138ca5d076e290431386410e62389c52d8a2d1a36006c137810114be09c452480a708b613ac3264289945a29747768a21074e1b2c82341ef8dce29741db801b0b4e43bc1d591e1144207bc14480ff067a085c16441b194ba0edc767873314b609c400d9029055228b487784bd03de29f40d882888553105485a4271876e297c1518a570a62209413842a3876e3b3c39c86530b1909c622f853d1a9e003c880824a83f329741378a6a831730cc320417181d212a2033c52b1efe3b7c3cf4001959200040338a0e82130214565410195962b240008a0f010a019c5614085802e00065659029000200dc7768ac9000224bc01b8171108a11c41db8a0f07b21eb43d887b3157a42043998705010a03fc084810104e22b0c1b290691f8a08fc4db8ac70a32148428f91f3209e193c7a88485085207e40c5800f044e002a138c7b3239e0574242855108c619d45354085959a2b2455e8085076e2b24000803702e221146199080810b283c01b85e70bc62b145638271010905c619e8481023a043610b837703a900065648a0f006e006c00082a30552042c0868845116a085c56682c31b7e0b3c2ef85e70bc62b1456386390a6205c422983f3031d05c629886390bbe00dc10b82c9157a115c1db8acd1d9e1cc4376812d03b612645e083b30a062afc32381710b0e003c7518e9a859f0edc3118e2d06d62fdc32842c989ae24ca161c4bd12662fca154ccab0547006c1db8a0f067a21143cc810b0c8a29ac151902a8003006c1db8a0f01fe000419e81250f32191453582a38e6611dc30782391796003a000c3b7159203fc154800105450aa600d8abd17e6015a151c3b7158e44cc566400181fe2b2450780010952021656182a30ff1000631d80ff1592283c01b87b30472010c3fc8ac3000214ac57885b3062a3e2c6dd836109ae05145698c7d225e0bf41d1897c806f00dc00d808515622b2c8e08ac90b56191439986e7059229ec5078367116a29ac5e58ab5074a0aa4422833d05850b26507830d15962b24042806780ce24ba01bcacb156224bc2d882c9059e2b14312863f0e72194c566803715910b3e5658ab1125e16c416486450e661abc50780850a52154411c82cf0c721ecc535903f04861f4c30f800b05ea1e22167cacb125e0214507806715910b265658ab109a213144228abd1cf640a2042cac3141e02145658ab10b4a0b244229029059e03fc10b8f6f1ecd0b3e5668ecf0e660a8c3dc42c995962ac42688155158616945078ac90c8a1ccc37382c9125e08fc3fc80ff10090b2600d83a905510aae11982bc810b2b2c5618ab10b4a2ad41d38a0f159a3b3c39987050546151a033c2ab158a29ec08987330dce0d944db87930a521b143d98067108a021481f855104861f4c3a1902a810b2ac400d91c106ce22d410b8bcb156a0e9423d843101fe0212161cab50f662ac42638dab074a006a033ca7b1596044c39986af06ca26dc3d98367116a2f2c0338239048a090c84a80ff0216002c00d42ab95922b2c53d81130e72194c89e8acc854708fc497428788fe121c30e84610b3e314213ac27509b2218a13ac4d910c2136443284d904ea217c1db84bd1f4509d626c827510b620e41af826f108909d625e84d909a6215c5f287390ca61d5c1db84a90a5609c4413885d10ca420c2f385011e9a3cbc3b382e51ea2107441980ed0ce909c62d98ef884df00b400b4267836633f2132c01d001a48a212bc31d067d09566b9867484a70bec463423b9c7e2fb211bc0b7017217e2115ce911dba3e0a112ce91083d087e2ab8d5883f73fdc2d08f0883cf2aec17c41e3857e0ae404c828f004d058e7a990a3090904ee2a5915902b903a62958f9d0486)) (q (ReplayFast.packedGroup 6 0xcea02dc05b000a01bc01f8439001e079a02dc05b1f8201bc02180050c76117470c805d011e08bc013853b01da09742b48069014a3d2c355838b0571029618f8dc2811f016c31d8043067638641c280be80bb010c70c805b004a14cc02e80bf0c76010c055405d80863864299802505ad016e02e8147000a18ec22e808f00b628ac091405b80b6171a047c05d011e036c03780a481b7010c70c814700de001431d845d06460c84129869106aa3d740fd8233094e42f43f0858080bb023c0a38fc100de010c002845d08fe04842538d1f073a163c02e85ef038a384a047c5bd00df010c70c8eed011e01bc84e40ab85ae1102047c14509aa2102037c0431c3201bc055808f17a902ae7eb815c811f01bc77687fd008638642a4845d1056001431d8efb07160e1419d85ef077a1b6c0588987058607145f18e1280df3bb431d804308ba20ac38381471c3214bc29680050b760f741f88261050a1f9411b821e80b7004406d40438086186c2a88eed0a9616ec81f80ab00de162411c808f05fe0bec17a800508ba03c42428fb1055203fc6ae83cb0702101409f813900b60c2c35886530df244d4567405b85f6296441c8a2914b6249c50b805b183a315461783190686281209fc2fb05ea29e409cc6450e661abc18580e881e3010c30d903f01560bfc22e90a081573bb430d80430a9640fc047834909aa16ec1e5897d01560cf409c40439dda03c402181d108ba121417f863b034e39ec67181bf011e001409f831d0b7a01a402e8d231a8630f41eb8cee81e3010c0e8808f1f620bf417f845d090a0484013863b034e00141e585b90b1e003c105404385fe0bf417d8005008603c20e8c45d03a20bf40fad0ff0495074617d800505fa11742e38484808745640218abb17aa009c0918399216903c61a4808f05fe0bf417d861b000a11748ac804317aa009c0918f2518e61044078413f8b7a0f940fa813e811f001417d82fd011e0744021c45d0132121402191f083eb3cec9138bc51439079e5d68bb5166a2ec457f8241173d07461ca808e82cf16f46b0413f8b1e16d4615408f811e25f41c78fd4811f079c22e8485071a0e3c41482fd003e0e2417d861b000a18ec22e81d11e0a0aec368902f018a0cc45e5808f027e128c46286fe827f11747b18423017612c2047c45d0d1d001631d845d0666186c17e82ff17aa03fc1d883c90106009c20e8399069219ac77684bd027e08e400282051c9e023c25d81f50991023e17a812d063a307442381670d0a1a24357873d06160df45144005827e0ec419982fd05fe0f245ea8083004e0e641a4812308ba1074078861b03ae0ad415b808f0bae001412c850106fe2faa002c63b065e001425d4259866604fc22e83c907620bf417f8083004e0e6420e80f117aa0d2409181d7056e09641bfc31d07210966199861b027e11741e483b105fa0bfc0418027073210740788bd50692048c0eb82b50bae3bb415b866b097a0bec31d84bb1d92030412c831b0721096615a85d70bbe19a415b830d0e122b7c1e08b450aaa25a41bf83bb091e2f2458a8c130d420964607413f88ba0ec419982ff17aa0bf41e48083004e0e641a481231dda107407884190c360f0c25483d10bae0a341ed831b07da003c0348ba70b7604fa1edc3db057e023c41480c687b70acc69c43d18ba20ea415c43c987620ccc17e82ff0c36176c04080271e4a0f241e589828787025c2ed8081004e2aec85a8686812f020c04b43b197aa00fc21c8333072b0bec5ea804302420e521d4c06907160e9e2de8dc2837b175c3f985da81e30bfc17d84bf01e206f21cec6691b3a01aa1cac00f052d0dfe0e68ab286672f5470c85370a5614e45ec863b08ba0e541bf838b070e069c16b833286ff11747ea8c510a0a04841bf439597b2117470c81470a5614e431d839d06760e5416b439d870a1c1a1bfcfd50d0e314c1bf8122870314b4792437d876e191213cc63b078e09e21bbc03d07f507de114822703ed0dd624480a886df121c01d816486d3266c1ab436385b63fec15c43618c0e182c23c434788d2224a19bc42120cd043608683b71afe326476787390ca644d4710410d821a005c19b8fe5021a005c40e833786c603a41a3810d066e0bdc31384bd076e34b411c835f0c82040439986af061603fc7ab820d02a639e47d58360810f1c3469b811f1eba021a1b1c10d002e0d1c25e80e916e21f541b2836713b223841b08e78841b13cc241861d08c6473433a829f041a089c4014337866e386a1b0c46308c219d4696410d868e12f419e836106c640a40868e7886c73dc41b9836302a643dc159865086c73d5c19e836c86c30d1c19e811d20523dc41b082e50502222431c88a118f615e21b0c347023a12f4386902905f63d7468443479a2e23241db9133127d0d168878af686830d04054836922f627721a0c9ed06d202a2139c3d117ae09cc1368c9286730d940744337a29e29da0a4c52b0bae0f045b58148865729641db8fca864b34dc696804302c90c4e1478f7082e3486c0b8416b92a205aa170c45d05c10986294826085cb00b486842e3a2b2345216ed15915b10b6619e882285a3453c3a142cf8bd6332a164c6371535034e06984e085870f6461c4051909e014202bc4c100ad0aa61f48ae2854714c41f14289805a1a2a13cc3ff0a9d09c619e8dc884ab) (ReplayFast.packedGroup 6 0x3a3442d8063152e0d9c475809b173a062489a8b9a80c7051440e8063097a2d9c86784b902c20ecc1e3824f0ac62e62044c1571e320222130c4511dc509664848b9e84ab10a40444077814a01da129cde101d209641298aff06be0404137825484a7094c57d4259827a230a129cb0115fe2bf41db913284a316ec09d42418a5616ec2a5423786020b1211acd8312b6317a119c4cb0035074e0e98f851de508be76e81bc80c72e1c031801a843f063419f41b586ca227a042c45f1d223c7404281b519f907ee0fd8d54816b02d405c8514814f0d9c053420b97222ebc5d48135166d07fe5058251124d012e32c8a0c8063012c29482fb1dea00c481f83ac83f7228412889a683d7148c2e241d19cea157a0a4c461117104b60e88bec819318e401690c506e63dc490886c703d501ce0fd85290c720bec30f80c900e63bd407dc04b07a501ce0fd863900e5032631c81fb006201ce03982e4806318e4294903f03f63bd417d804b18be07fc3c980e9006203ea025c243099900c626d8bcb01de0bec01780c900620d9c47040318a1a2f2c07780310096371c661833d020900c62868bcb0062012e1b383748063189c17d861f08aa00bc39886ed1c4e125c24a864d17a604b41d9836b0bbe0cec2a8804b0061032628684db15de2bcc8358cc3033e032207dc6390a5207ec17d8ef5207e07fc3c980550486317c07d84db15e6143470440fb8c7214a481f81fb1dea0bec02a824318be1e4c30f8149218a1ff407d8a1b040b136c5f641ff821a00b40fdc79301d20d7c01b41f98c3a0bd43c4848480e70bec19e802d06e601ca0fbc7fd0aa107d61e28c8c80e729bc3e2405b85f63bd45ed802518bd00be1db86451d9e00bc64c85cd076e3b3c313802f0c8a291c02d893f06ce453c473405b805e0edc767890b0c8900be017805b076e3b3c11a40658b9a18947678ba8805f00bc0a2833d076e191425e85cd0c4a1884767901b17520f1c0ff8fcf04f2424c3fa846508ce0d2c63e8e2904b6393403282cc805f0edc3228ecf005d0026039800883e318e417241e789be016c27041d1830a30720e2cf9b06c506e61e9847e832f104c2f9416786be2b020a3c251028d052619e802d1ee20dcc0dc836c828f0bac7698112825f0e641d0858680bf04bc02f413f87f616ea09cc5510b6d02167488f1d066d01ee14988ca80f3164485c40758bd21c4438a87190e9a3dda039c7f100e617343f886230f361fc431186290f520d7c3f886250fc6188c3138073076e191403c807b010a0bec16c80750eb21ffc2678ceb0f9d02163f886230f7901ee3f88623005a1ef203cc7f10f5600b408640758eea202c11f813880e71fb403987f1002e1f7403a85df0e72194c3f883b70bf901de14986ef029101d603a873300f61aec042807700f229643c1879b1cfa3c843c3408586be1fa473e810080f71c6403d80790b921fda03ac73300ea1c6403c807b0b921e041b2879a80eb01d437e877e80eb1df41b287f1002e1ccc3c787610a561ab403a82390aa101ce399871900e63ca409f807301d20d7c04287f080e71ccc0a3807301d2064409fc02d0fd101ce37987f100e601dc03d807918f604fc3f1879b06be0d943de878105f63dc41b9828f06e20f4c3e783671e3e1d7c3ad87d8828f1e3c1af87b5005a1fec09f87fe80eb01d403c82ae827f1fc403d8079206207e209ccfcb1eb23ca2098c0130a6e1d541d141239e0e03c6149851a81db0d9409840bf801a237205bc379098502960408083016e02e4697407f814a092a035cbd508ba11fc05f811908ba01fc79b80ed179601aa076c2a31f3a0a4c78380830cf501ae05f811908ba01fc79b805b00d603c44a3808f06d61d94404880f0f4e03b440640f19dda01ac05f8e7b00fe117479b811900b603c409185ef0b762dfc7098adf0b1d048e00f86370ea20f2c1f540f1858e032c36a406b81d203c403f80bf02460d5c1b5806a82470edc25e86450e661abc07f82f50d960c2a078c0bf0232117403f8f3701e101ae03583b7097a016c32287330d5e007c09180171741048e08c80ff08ba3cdc7768cd502ba152c11c85bb06160bd456a406b80b602fc03f80cb1dda12f408c845d1e6e38ac2ef80f1003e01ac66a815d0a9616ec80a86371999035e1e585ba80d7016c7768e7b00fe117479b806b002e035c57b40f1928e023c1c48fb081db18bc39040d7867e059a05fc07f1dda39ec22e8f3700d6046402d80d701da1dac05f83050716485c60240ed8ea214a47ec40d79dda01fc73d845d1e6e01ac02d85bb18e20cfc6b040bf80b6117431b876b060a08a456b406b9c9e01ac06b81d680ff2f540e78119024201fc02d845d017e18dc3a8876b01da0c1411482aa81db01fc09081190ea218dc73d91c5035a06944ad83cb099102fe5ea8e7b1dda352406d80bf17aa072c73d805b238a3bb40768eed0b76036c6b040ed8bde25ac42340db9cf6016c19f40bf9cf6016c19f8bd5023201fc09084f5039e39ec02d91c51dda117405f82bb0bb60af42ec82ef0d4e34c425985771c960b2205fcbd503963bb402d8eab07220ac425483a881572c2c15c40a5804a14e414881bc811f009c4ad9002808707dc0134005957601bc02180051c322dbc5ea405b8c76016c22e8e4b00de07d202dcabb1dda117402d848480bb18ec0a3819703e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1364386847f022e453c77685d9017a3ae428b8261080502f605c914d022e047c219840f0872136423f86190e52185430e8283229e3bb404980bd185206046da80b7066902f604986190e5208b412d8140817313648a7847f0c3a186430a914d062e02e405e825b0c6a10ca05ec70d022e31440948294817302e426c914f1dda0dec21c40b989b21c3418b914d08fe187468481ee814f18742d7897c80db3bb4686406989222fd40a64037806600dc06e800d006e00cc0288dbf02f2060c65580ff1c7e05540c984db0912342c6c28cd901aa07747f781e118d100de6df800d003600cc11c86450e66007401b8d6104a500de1b380ff001a136c0288253006e063c2538c1c806f00cc1af8037004615240288253042e1d741b285bb110618dc1228243160e0f2c60e4051801a0cfc2218253001a08ca01dd095135100861d2872b0dee00841cb83ee80430e94216401d88ee183a006c033001a1ff400e8033001a38fc01e8023048e3f5401e87d30372060c242401d8066003401e803b0046094c00e8021004a089c114824302ce3fbc03680b1015e02cc02880a708be10e42108f33150a1354034816a814f06dc389835d10e901460198227004614bc012800d0fb6014410081bc80a3003401980231fde094c0b3822908be01441548dc3031a039a028c5650b75007e11381bc801b00cc00f8e911f7e3c74006833f0076094c07288130b7636fc60e84df0aee053c22e8c530ae6204200fc00d067e00ec019802304a60f7412180e50b76307400f80510c3a1212028c5710ace33ac223401f848602fc72c83d30acd003601d8033004600348ac82dd1576152400f8a2302fe01442dd8be7014e02f42438485097a185405c8058817b45640bf815700c102e60488968814f00cc01d802322b205fc43a40879392021a00fc023001a00ec69b8abb04a610cc724812c801b008c1db80330472003429680a71522190439986af0172152c2dd852d0a96118400f802504a612140dc8185183a159c0fc80e8817300347488032814f003412984d507ce035c5f6400d95760032034cfbf048e16ec1148c00801b008c006803b0066094c0538069048602f406683cf01723452066c50d0122228a05ec11718a2393413283cf0f2e1982053c25308be3d747a881d11c960614114863d183a159c6b0406980460edc54886410e62389c129850d00b2024403480a71c1d003601d80330046094c008800d0026091488080bd076e2a4428680590c821cc4713806901223be4053c0511145024605380a880d30d040f48be9111100ee0198023007601a42958091023a473c7a881bd1dbe43da048c03b004601a4295921b0066094c77c880515b60cfc09081191a9230746df8051094e126c24f8931094a08a4182823518a60b242888d8680d301a4035810d01220cfc26f8dbe8123008c0348217023a3ec468a406981d215e41db85e10c520d7c32083650e72194c0a981f5226a26ea01dc02322b204ec5e5803304a600ec90a8251027a3c740338e91040201a4048833f070a2aec168821704ee04743b4850d112a075445185df03360542048c023006600ec90a813b1796094c78e8e91183a01a68ac82df1ca211740ef405185be0f5201dcbcb153100ce84e8022805707d443a88891eee2282011c02b0046005c40a402b8056005c40e402b802e2e8412980170056003c019833f213e1ff4221806b12de137c60f885a8067005c0198e7b023a3d442868a8900d216f470740338056085c007825300d216f401983e71ac2014426d8185094a126c725824b0082076a015c253037e0a9c04d803b02aa085c9108f6f0466037c03485bd00560e2c1c2809102da1e1416d830e8057308c6358d1100562c6c32f403b802e427c03485bd085e138403584de806700cc0664023802e008c5314033806606341d3403381be00ec0aa8fef0b7a370c0bb81870065037e0c08069074d00ee00b8fef04a606d40c0803b02fa01b406f83911d2e08cc40b90f7058106d6129801704663d1c1a240cd9fde094c1db8dc3067e05dc0c08155030e06340da8233006731e46798cc51a4e00cc0e380cd03ba197c10382a70d2a0b4c3328254836b0edc6e1833f031a061c0aa818102ee005c7f790f71e8e043463c8cf3198a349c01981c703ba06d432f42a984a6166425e82331a5a1ff477c810d02d7370c0c08f4682cf16c42d5897481cf0cfc0bb8181030e0554073897514b616c46628d2719e631e401981c703ba0d9432f40e78b5633146938cf318f200cc0e380cd03ba039c32f83651d3d04f60b587ba8213165412940ed821203b45c782a9027a09bc0b3413d82122e3c0768017005e1ccc38283b7027a003c11c8fcb172904f68788109171e03b400b802f0e661c6438283b7027a17fc5ca42a9949e042615480e901da0d7c08442a9971e03b400b802f0e661c645c8802d1ee20a045a48b8a853f485414f40ed970e0aa44ee8b8701da0aa65c78b9105520edc76787390ca62e3489a8b8a855304f400c81ee845714ac77381bd0832004c11584a8854717b42eb42118422422a14fc99b0ed10a161138f1d053d09e690d8af10a5611742f28a3e849f3b5c04b413d827a23a20b0c79304a5055e29c802105360c0411b8f7f214d018e0e685011c5a0dac31186410e72194c38a873309c61f7c074801b1512) (ReplayFast.packedGroup 6 0x2bb45ba40b7811a054c17d8f7106260dcc255808b179619441588054813f1cac0b0409986ce0852042c5490b763efc7488a7300e500c602f803080df00fc006406d80da0234037803f001a021431d83bf0085021601f800d08be11fc03984df0b760b72037c03f001a485c037807307360744208814880db023402a80850486440473a845f01320c5c77687931a2a11fc066809f03ca057405d8675082e07bc9088f3d067e40847dc806d0721027e73a8c9b02561a1c1334099811a015404282431cea003403780730b7647942af4085810a023402a80810411021604680552202026400689450109026604680552202117c18b920109090246003881c811b0edc00386c3000e2e82021c043001d02060d6801680f301ac3c984a080b704e42a64043807e427200bcb031d6d002e074800706be25bc080836706ca24344ba886d003225e41db913312e5001e0058043000e016c22f84610c3202dc00b83932051005e00b83b7005e1ccc382800b0086003c11c8fcb000e016c22f80ed08ba187422a832b14260d9c04890711209010e02180171ee207ba021c0b7000e016c00b804301021174231845f08c2089c15a8027013e07642498b13090e0d44079838d0695016e00b802f0e661c141db80070016003c11c80bd090a0cac07f87b8800f005c003802f0e661b9c38283b7017a016c1b083ab0c0e034430283090119016e005800f00160edc01787330e0a02f411c86768087003c005c00b01b2016c1298017076e02dc29e823300862f2c05f404386e60bec7af84db0b7a09c2005c0b701b2005c03c80b7179602dc06c80171dea02e40178733076e002c11c87b901fe473c7a884850872118c04c8042801702dc06c801705f63bd402d83b70a7a0afc15c8099051e1f4c005847f019231440f340c98d0e1a7c0c285b51b8501e621c82b31ee1002e8ac800a80b7037c05b84390132032400b833d016e035405c802f0e661c1406b80e120d23f1403c83671426146447e837306da18e402d40e181aa02e400b802f0e661c141db80b70a7a21bc7e58cd10621037e13780d981aa40ac05c40d781aa02e400b802f0e661c141db8975047e3f2c71240d5979602da064c0b7179600fc05fc0b9076e02dc05f85c1020a0d7c668881904de040205fc0b9002e00bc39983b70f7208fc43d40b9802e062c52d40b7802e00bc3988e270e661c6438283b7061a0ce405c80bf0a3a3f2c87086230bc6454c5a48f61230a14040f68223080a184422a84e5016d02fe19c80bd14b20d7c4448153137502f605e801681730ce400b802f0e661c141db823d1f9627ec0169088816f13e407640ad805e33e200fc03f194229c40128539003d029e5af8882813b0e94129409396b6082a043c1ad1e7a462c03e80cb058e1954673407d835a0a4c1ac91930c12266a038c09b01da08440d680cb058e31cc0638389081a16a2036c1ad10960d62034c3b70399017e77a82fb01f60dc2023cbed07f6094a01fc1ef007e011c7439159239e447c21c809b053e054a023c03f22b204640908047004e10e404d812702a5011e21c809b039e08dc0a9403f9dda011c036807100d221640438863015a0be40b1850d067e337402f892d0b46372c04983f708721ebc656803f00fa0e244a3409390c62164286836f1232057c6104087a2b201a48a6844f1a061c7a036c06900e2456429e879300da1364143808680db01a40238eed00da0cfc2bf4071808e3bb45488017013a04341db863f0e62389c40e806900e2021e26c808680e31e4c2f78d3722b23bb4286804702c60c9403882f904ea10e401f807d12b6251c88d836b070a0e2404986cd0f5e36040ad409d808e005c0ab881d0f2612a403b8247008210e2036d159008e02b43c98d29067e2e9c3778d55111a07fa034c4391ea20c5c03e87671dda3d44219840d007e10447dc894703dd011e05c804708723af4034806d07fa16dc05f82e280d302740768793008e10e40498099086610148ac8bcb01723bb417c80a700d2103c43c805308aa024427486f50e6a00bc14b406982ca3af472b842707fa0314061844d00d2032403e90c5016d03262429117001502de23e8071054a02dc1c5857c816f43542b48b16813b18e43c980470872024c04c915908662f2c7338f5108be46dc2068bf91a9e009c07581af1f4a02dc19a833b071640bc15c40479dda011c73a8f5108be02746278d4f01921dc443a40c985f6032204ec09d008e399c22f8f511cea02e477680d5237e10e4219855100fa10340ae86d31d32145206ac0470b6e02e477680cd15020ff2066c45f1f5a10d4799409d808e44047a88f5d097a399c22f80b904923a441238793087210cc070807100fa10340a986d30a0209f40fa8741042a0d7c1b289f71375011e02380bd019a10e421980d5084e02cc0208a99013903568ac85510fce057467a40cd808e035405e84330106395c21383fd018a16dc124828910ea0a842c185350e5d011e02391cf08720364230801301aa033405e84331cae0e841fe85b70c7204bc12e80d70636187a06bc63901723e1c8fe83911d0e0bca06ac0b91501033605e80cd090a185430e91510865033605c8439017f01f486281ee817b00b40f740b989b2453c8a6811708fe047c30a86190c3a02e43948283017a0a6c1488874817b02e421c914d023e)) (q (ReplayFast.packedGroup 6 0x3a4484e400985c209e2002c7530002486c0028009001a1bbc814400d80120004002800d0ada39f4814401598b609b4631400d8f26000409e8033001a00540048005048a090c12982330a62007431b897b01de18740108047183a0cb4069850112d203a41af84e702e238a407c40219fde037471f8671102e3a5c1828391043e0d1a00ec253001a000426d820504763fbc40b9028802b094c29880b30bd619c47a0844920fa0812004c005000200cc12282430f2600340288019042e002476f8015018634d40228fea802b000400280330f2600345e58009051a3b7c02882170016094c2d88233002a2a340108637003900860028bcb00022a340198793001a002476f8051042e006412282430a6200844bd83050346074a010c051042e002c12985b1001a08cc00ec0e9040a00dc0c081da802b0914121921b0a62011408a81d70cea30b4353813105bd00265e58019048a090c90d87db1dce04cc8c985ed0ada15ac428841f03fa19c426d8046800b0004019800b0f26094c2d8800d0466191439986f300a20014167806701da002410b82771dba091c10087db1dce08a46d8856d0ad610142b2858508aa13a427785010336222c0a18203070a3072004c001000a0b3c3c98051243614c40048213043608b406382992051002600080330f26094c006800500ce03b46c9893508523c7400585b10466191439986f300a204f400a8edf1dba00f4004856d1e8210140888f1f105d00261298001038606ec0db8299015e002200ac793001a00040198935000a019c2148f1d0016094c2d88051027a1f6c2ef85ed0ada002405781b710ea0d641b58e2d00b10026129800b0ce20bcc60e8047065a123c1dd8c1309b605ec1368489162a02246c78bd0800b00040198e911e3a1e4c0068051027a486c298800500121f6c77381330bda15b42b58015004221d400e899b03320d3a010cf1d04a62c4c07a82291c961b0427b82051fde075a00ecee704a6486c0518875190a18746b18c1d0716038a00ac21304360d3a004c00500021e4c028921b0012085c109821b18c23d0420d80c7053221d2004c00100663b7401e822700c23b7c00287931e3a094c006823300a204f490d85310016076c00482df079a1194415830506a60d3414c801505ce038c063850b0cd900562d88f1303d10026129800d0466081460e80470c6e119483e80d30bbe14041da8058800b000401982390f26003412982331d22002c2d886450e721a8c02881550a622a340de82271dbe3b74030803d040a3074023832d0912391c0bd83bb162a07240ee81370cfa1a5c42a820704fe033c5e84001811a0014000805703dd00160f78009000a00040a980b72422036c5e580ed017200bc3998719012500160008009011a00140f78f71218a06cc0218e752202089c0138c9b0b764792002c005055a0014000802f0e661c64004808d1ee2010c76f8439012500160768001001207bc00a800501710056000808d05f63dc4862837306da29bc83c833b0c260a142a84001801202341db800b001a00fc02a8239002a007477680e90c7a01941af87330d5e00841b3804b00da00ac000404b920a24040258906805702a407683b700ca1cc437687330d5e0434006803f00aa08e4034804d212a03fc10682750c5a238c5be88e4804307e410c921702ba0f4c30f401d811a0024006803f00aa00547cd800b003a054c8a7833f03f5007600a805b0015005604680090f260032004c08d076e00ac02e808b006608e4074835f06ce040400d8009155a23c454e864117961ccc59986af0dce425407f810b01322182004c01b01d20d7c080836700160234015805d011600840198239076e027c5e58015021a2a44322860f0e661ce407f8307021e040c3738653010e11d435f85270a4a1e4c129912903420e9433f916920861f2417682e903da002200ac05d00160234015808b004203a41af83670036027c00a8bcb020200cc12182390a5240fc1db8b2904a601441198645006e1ccc373801d01fe021c7d58475160e44a423383cb22d2140406984b0813f0edc45588f51816044a04cc2171ff2027c07640338a9e00ca010c09914b20d7c01080008133043465187a4804329641b383b71552190439986e70d8a15543c98253006608e400d860f01fe029c0108098814f240c5e580870d522cf204ccb31179623ba045c9e70016022c0a981f50af24894053408b991a15e40468001076e178c005922500560d7c7e6898e80bb00ac005805d175600ac1db8065001601745d187390ca644f45d7405d876e019439c871500ba022a043c45508b203b43468ff9042e021a045cba50aea20c454e405d80ca1ce4329840b0bf9012e842870f0095016e0fa88a1210a07a2015c08d017a015c015801a80af0bec29480730062354c144402b817a3dc414082fb239a02ec046800b0db602fc0928107011600ac007805b0c2614b439d838b03c609cc75c843880570a040838125005e1cc471387330e3208e4113802b048a015c02e8b1080af0edc02b81250bde043426e801d198e291c04c8898817f3dc436d8373011a002c19e82d9186a0cc4086805b16120e440ba821d1aad02f681480bb811a07bc01787330e32054c90882fb1ee243148e68bcb006203b414781a900aa0914588809301730bec01787311c4e1ccc38c819f16e6) (ReplayFast.packedGroup 6 0x1e4c2a58033005e1624016863b001a0022016c033000e18f401690c5033607ac01140398c26185c00392170aa2152c12285bb065201b4011809d0035004e90b8039002600cc00c803d1ee243141b982fb1dea06a4803824516122c4450d865109b6338c023403d979600e400980330032001c011801b080e02746f1806918ea017201cc039002715540098f71218a0bec77a83130e761b6c0d2817322960e2c1c6833d162202545db401d8aaa16ec0308e12802700642aa802f000e2f2c011800d807a004c00e8791001900f601e801a80db008c016840722721b7c378806309d101a620386d91bc60174226812e80af0124013800300b2020c30c839f00d1009e02480568013009c0048075002101a633a855080cf112c02e4065800208fc0744061821201844ba40638056003a030c59d04a50176271842280b7138c212405989f603b202bc4fd01d9015627f80ec80a7106c0764051882e03b2026c50901d9012e28580ec809306b4076404588d603b2021c46d01d9010623280ec807f0dcc35b403d8a4618ac09a840708b21c6c8a3906f1d3900ee7ce866f0a620dac81c803280731e4c019403788b21512010c367004100060008b9e806b00040d8403380022e9a018c001164500be0008b7e805b00045a3402b8002448a014c00116f1009e0008a868047000459a4021800223ca00fc00112ed0076000898c802f00044f5401580022ec2009c001178d00460008b40801f00045da400d80022aba005c00116d900260008956800f00045d6400580022a9c55585e3155d000e0d580ec800307bc0008009001e12a400280192436002c0768007097a007c0018197242a3a1c4cd876904ee0c9a001c00b01da001c25e80010012003c2548005003214ac001822b1dba3be401e8b431e8226fc228813e8017000400784a9000a0064040400780060014000800f0032486c05687330dce001c73b84e30d5e004400484a9047214ac18a800b001a005c009806f1dda007c8a784b7045603dc31e83f7067e0d4c30f85171aaa065464f40138006002c35c859b007628ec50081471329001e0008007005a004a003c003000a00040078019015a1ccc3738011001212a4295831507b216fc0058007003a3b6420280351dce26fc76f8edd087600f405087b708560052009c0ff00060014000800f00320024254852b07b216fc0038023080a3b9c7a089bf1dbe3b74228843b005200f41bb80210026172c1c6893d0036028413a8cd702b23062010c0010012003c07f8023080a17cc01040238026008c0028001001e006490d84a90006066c748838900721da455286430e661bcc00d8f3708aa13ba011c0050002003c00c921b09523a4401081db149648547438edf1291008600284e30002003c254801904560a6c07a401d80060edc03287330de63c7c0cd8013801e000425480050032005a008c001001e12a4002801922b614ac16a8a53087202040018225137d003e0048003001a00442db8013003a252c8ad8e3d04920014000800b001e21fc01f85f107160e1c1c78bfb04d61da408d864a803b000c002800d002616dc00880010016092416980a517720e140a5401385b6098c6208e94802300041498005037e000c005858b0b6e029403e80650e721a8c2a080110f0a012403f401184720a4c15385bf05ce0bbc15b827b04fe03f41c187371af10036016800080130004004802d0045002600182410001001604880e90002366400180770321000e00280071fbe00140038009004600043b981ef0f860a4c2ef8003001a00fc29f8f8104b22a2403d83b5112d003600081ef0f8617b4004800f202a001400587730a621c241c9807d05261f0c783800d102e15f441e80410452088400e83850ad6083a006c2f10b9e2c12001c00103de1f0c2ef82930a623e747838005000e00240118637078e00340098bff00060c0c055858905ce003c0d3870913220e4c7a7872d227e225a006c00103de0a4c3b9800d01361e141c38188801b00040f7853f01da14c400280070012008c77687c30bbe055c0068e8b0b12018c44b400d8a620b6c151825e8013003400280090021004e30f8f071f3a00748dc40098002002429886390c3e11540178005002607bc00ecf9d05263212009c7311c4e1ccc379800701da2a2427484051e2a177c5e98ba0801300040048013059e14c4394801d015e014c0f7401d80020024009801d052607ba00ec001003a14c439482cf1f02031a00ec5310e5202c4060828d0459004e0028011800e3f7a004c009000a0b4a004c0010a62354c3a7839303dd00160008ef90002001403985310012354c006c2fb03dd00260048055001a00f412280130022000400280730f2618e42988a8d037a007488c829d0d0500760238253183a0cf4270400d8012015400080050f2614c400e800d010a08ba00ec03103dd0026000800500e62bc42988009207e00742b681f315e2486c01380971e4900761278f4080130004002807300120b3c3c98639003a07c412683af00422b4c84681450c3a38a48578beb0ada1f6a010c2530466110a00ec001000a01cc3c980090c7214c400e81f709c200b41268021095214c431c861f075e1804023856d095a3e243ce90ec804318e412680090f261384298861d04ae12340e0912f095215b47c480c11f3d007619e8004801b))) (q (q (ReplayFast.packedGroup 4 0x4614014871b00d61b843748031003635f48f0830901d1004600882931e8602941ac861b0245004600f8bcb0012003c0cd806501d200540008023002201ac031802902d20b2c7668007113600ca008c0230b4600c400d82690a8e00dc3a48703000e1bc4739803a801b032c163800b00f6431402a8059216241d4385844b004a14cc874823080170104005805880130024024805701960b1c00580b5001a112c02a861d008a010c1ab8675011e0e1c0ce400d80ae012406582c7001602d406383691336084430d8359056a1542005c04b009a1022004cbcb0032001c004840700450026004804f00d600645e580670a02002c7b890c505f63bd4189828b03520ee458882451c0e401c017400b800e0034019802f0a4643cc011914308b2002a006cca30046006c04e8efd0dc644e2004c019000e2f2c004806b001a004400980630046101c701805d00b60074062802504be04ba00ec44d00b9004e004806b001a004400c8033005e17bc0e2801d229e0cfc01a8d5480233dc402f86db007e05ca006c00900d600640038bcb0c2a185c30991cd001a00cc01785ef0c7a0c347b890c506260a0436d819b034a11fc3f5801d0a9615441fb81cb02de2c240098c4900560042009c063210d003630a80788013004c00c8bcb0c2e473401c8613000e) (ReplayFast.packedGroup 2 0xe00a836b0022012406582c7218a004c003800f080a020c85890751d3a266c01980510896003400186150c32023c36e8586802b004c00380110092003c8b283570c3a015402c800d080a140487980328027004402482930c620d64041805301e1004600a8bcb001e00240008011000e178c01184071d06)) (q (ReplayFast.packedGroup 1 0x34e47ea8070800300240008013000e14740088049001e032c86282c700162a4c00a836b0006009c02a850108aa18744af835b0502410407482f70009) (ReplayFast.packedGroup 0 0xe90042000c0008190800729ac1b280170003004402480010136))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25489 : (runProg 6 (evenMask 217) (s25489,get4 s25489 0) p25489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h48 h64 h84 h90 h96 h98 h104 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s25489 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R Z5317 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1869 u104 104),Z6807,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2903 u40 40) u64 64),Z7831,(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4929,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z5450,Z1023,Z1023⟩,⟨(R (R Z2185 u110 110) u122 122),Z7051,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3428⟩,⟨⟨Z443,(R Z5050 u127 127),Z443,Z443⟩,⟨(R u121 Z1279 121),(R (R (R Z5692 u48 48) u112 112) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,(R Z7360 u28 28),Z2401,Z2401⟩,Z3763⟩,⟨⟨Z586,(R (R Z5184 u84 84) u120 120),Z586,Z586⟩,⟨(R Z1605 u127 127),(R (R Z5814 u120 120) u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2662,(R Z7690 u28 28),Z2662,Z2662⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4751 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1920,(R Z6845 u28 28),Z1920,Z1920⟩,Z3018⟩,⟨⟨Z296,(R Z4947 u90 90),Z296,Z296⟩,⟨Z1073,(R (R (R Z5493 u48 48) u112 112) u127 127),Z1073,Z1073⟩,⟨Z2221,Z7119,Z2221,Z2221⟩,Z3505⟩,⟨⟨Z484,(R (R Z5083 u84 84) u90 90),Z484,Z484⟩,⟨Z1373,(R Z5714 u120 120),Z1373,Z1373⟩,⟨(R u57 Z2516 57),(R (R Z7480 u40 40) u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3826⟩,⟨⟨Z625,(R (R Z5205 u90 90) u120 120),Z625,Z625⟩,⟨(R u65 Z1704 65),(R (R (R Z5842 u48 48) u112 112) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2678,Z7729,Z2678,Z2678⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4797 u90 90) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,(R (R (R Z5383 u48 48) u90 90) u112 112),Z882,Z882⟩,⟨(R u7 Z1993 7),Z6878,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4994,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5563 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,(R (R Z7166 u40 40) u104 104),Z2245,Z2245⟩,Z3611⟩,⟨⟨Z525,(R Z5133 u84 84),Z525,Z525⟩,⟨Z1447,(R (R Z5752 u124 124) u127 127),Z1447,Z1447⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7547 u40 40) u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3868⟩,⟨⟨Z653,(R Z5234 u127 127),Z653,Z653⟩,⟨Z1794,(R (R Z5868 u124 124) u127 127),Z1794,Z1794⟩,⟨Z2732,(R (R (R Z7760 u28 28) u40 40) u104 104),Z2732,Z2732⟩,Z4478⟩⟩,⟨⟨⟨Z164,(R (R (R Z4886 u48 48) u112 112) u120 120),Z164,Z164⟩,⟨(R Z966 u84 84),(R Z5403 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2117 121),Z6985,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357⟩,⟨⟨(R u71 Z368 71),(R (R Z5022 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),Z5664,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7256 u28 28),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3672⟩,⟨⟨Z557,(R Z5153 u84 84),Z557,Z557⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5780 u120 120),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2635,(R (R Z7623 u40 40) u104 104),Z2635,Z2635⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5290 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1826,Z6744,Z1826,Z1826⟩,⟨Z2826,(R (R (R Z7798 u40 40) u98 98) u104 104),Z2826,Z2826⟩,(R (R Z4654 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4716 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z780 u48 48),(R (R Z5324 u90 90) u120 120),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1894,Z6816,Z1894,Z1894⟩,⟨(R u57 Z2941 57),(R (R Z7843 u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,Z4933,Z269,Z269⟩,⟨Z1049,Z5464,Z1049,Z1049⟩,⟨Z2189,(R Z7074 u98 98),Z2189,Z2189⟩,Z3439⟩,⟨⟨Z454,(R (R Z5057 u84 84) u90 90),Z454,Z454⟩,⟨(R u30 Z1305 30),(R Z5697 u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2438,Z7437,Z2438,Z2438⟩,Z3780⟩,⟨⟨Z590,(R (R (R Z5190 u84 84) u120 120) u124 124),Z590,Z590⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5818 u48 48) u112 112),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2666,(R Z7694 u28 28),Z2666,Z2666⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4762 u84 84),Z35,Z35⟩,⟨(R u65 Z845 65),(R (R Z5361 u90 90) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,Z6849,Z1924,Z1924⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z4951 u90 90) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R Z5505 u127 127),Z1077,Z1077⟩,⟨Z2225,Z7126,Z2225,Z2225⟩,Z3522⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1379,(R (R Z5725 u48 48) u112 112),Z1379,Z1379⟩,⟨(R u121 Z2535 121),Z7485,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3833⟩,⟨⟨Z631,Z5212,Z631,Z631⟩,⟨Z1726,(R (R (R Z5846 u48 48) u112 112) u127 127),Z1726,Z1726⟩,⟨Z2682,(R Z7740 u28 28),Z2682,Z2682⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4852 u48 48) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5390 u48 48) u90 90) u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z6882,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z334,(R Z4999 u120 120),Z334,Z334⟩,⟨(R u7 Z1141 7),(R (R (R Z5569 u48 48) u112 112) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2252,Z7170,Z2252,Z2252⟩,Z3633⟩,⟨⟨Z538,(R (R Z5137 u84 84) u127 127),Z538,Z538⟩,⟨Z1461,(R (R Z5761 u48 48) u112 112),Z1461,Z1461⟩,⟨Z2590,(R Z7568 u28 28),Z2590,Z2590⟩,Z3882⟩,⟨⟨(R u30 Z664 30),(R Z5257 u127 127),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1802,Z6713,Z1802,Z1802⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7764 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4525 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4904 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z973,(R Z5408 u90 90),Z973,Z973⟩,⟨(R u121 Z2125 121),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3376⟩,⟨⟨(R u1 Z398 1),(R (R Z5029 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1189,(R Z5669 u120 120),Z1189,Z1189⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7273 u40 40) u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3710⟩,⟨⟨(R Z570 u28 28),(R (R (R Z5158 u48 48) u84 84) u112 112),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5786 u120 120) u124 124),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2643,Z7628,Z2643,Z2643⟩,(R (R (R Z4162 u48 48) u84 84) u112 112)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5295 u48 48) u112 112) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1833,Z6760,Z1833,Z1833⟩,⟨Z2836,(R (R (R Z7810 u40 40) u98 98) u104 104),Z2836,Z2836⟩,(R (R Z4659 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4734,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z787 96),(R Z5335 u90 90),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1902,(R Z6829 u28 28),Z1902,Z1902⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7847 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z288,(R Z4937 u90 90),Z288,Z288⟩,⟨Z1056,(R (R Z5474 u48 48) u112 112),Z1056,Z1056⟩,⟨Z2202,Z7080,Z2202,Z2202⟩,Z3447⟩,⟨⟨Z461,(R Z5068 u84 84),Z461,Z461⟩,⟨Z1358,(R Z5701 u127 127),Z1358,Z1358⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7451 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3786⟩,⟨⟨Z594,(R Z5194 u90 90),Z594,Z594⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5822 u48 48) u112 112) u127 127),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2670,Z7701,Z2670,Z2670⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R (R Z5371 u90 90) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z6864 u40 40) u104 104),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z321 71),(R Z4965 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,(R (R Z5525 u48 48) u112 112),Z1103,Z1103⟩,⟨Z2236,(R (R Z7140 u40 40) u104 104),Z2236,Z2236⟩,Z3568⟩,⟨⟨Z509,(R Z5110 u84 84),Z509,Z509⟩,⟨Z1388,(R (R Z5734 u48 48) u112 112),Z1388,Z1388⟩,⟨(R u121 Z2544 121),(R Z7491 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3858⟩,⟨⟨Z641,Z5223,Z641,Z641⟩,⟨Z1735,(R (R (R (R Z5850 u48 48) u112 112) u120 120) u124 124),Z1735,Z1735⟩,⟨Z2686,(R Z7750 u28 28),Z2686,Z2686⟩,(R (R Z4395 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4865 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,(R (R Z5395 u90 90) u124 124),Z926,Z926⟩,⟨(R u71 Z2022 71),Z6925,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3319⟩,⟨⟨(R u7 Z339 7),Z5008,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R (R Z5584 u120 120) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2262,Z7241,Z2262,Z2262⟩,Z3645⟩,⟨⟨Z544,(R Z5142 u84 84),Z544,Z544⟩,⟨Z1487,(R (R Z5769 u48 48) u112 112),Z1487,Z1487⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7590 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,(R Z3903 u84 84)⟩,⟨⟨Z689,Z5271,Z689,Z689⟩,⟨Z1814,(R (R Z6726 u40 40) u104 104),Z1814,Z1814⟩,⟨Z2761,(R Z7769 u98 98),Z2761,Z2761⟩,(R (R Z4594 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4918 u84 84) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z980,(R (R Z5413 u90 90) u124 124),Z980,Z980⟩,⟨Z2136,Z7021,Z2136,Z2136⟩,Z3386⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5039 u48 48) u112 112) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1222 96),(R Z5679 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2321 u61 61),(R (R Z7286 u40 40) u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3733⟩,⟨⟨Z577,(R (R (R Z5173 u48 48) u84 84) u112 112),Z577,Z577⟩,⟨(R Z1578 u32 32),(R (R Z5796 u48 48) u112 112),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2647,Z7632,Z2647,Z2647⟩,(R (R Z4180 u84 84) u120 120)⟩,⟨⟨(R u71 Z736 71),(R Z5300 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1852,(R Z6783 u28 28),Z1852,Z1852⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7814 u98 98),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R (R (R Z4667 u48 48) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4747,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z798 96),(R (R Z5339 u90 90) u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1909,(R (R Z6840 u28 28) u98 98),Z1909,Z1909⟩,(R u121 Z2961 121)⟩,⟨⟨Z292,(R Z4943 u90 90),Z292,Z292⟩,⟨Z1064,(R (R Z5489 u48 48) u112 112),Z1064,Z1064⟩,⟨Z2213,Z7096,Z2213,Z2213⟩,Z3472⟩,⟨⟨Z473,(R (R Z5074 u84 84) u90 90),Z473,Z473⟩,⟨Z1368,(R (R Z5706 u120 120) u127 127),Z1368,Z1368⟩,⟨Z2507,(R Z7466 u98 98),Z2507,Z2507⟩,Z3803⟩,⟨⟨Z598,(R (R (R Z5201 u48 48) u90 90) u112 112),Z598,Z598⟩,⟨(R u65 Z1698 65),(R (R Z5838 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,Z7714,Z2674,Z2674⟩,(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4792 u48 48) u90 90) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,(R Z5378 u90 90),Z864,Z864⟩,⟨(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R Z6874 u40 40) u104 104),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z326 71),Z4975,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5544 u48 48) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2240,Z7154,Z2240,Z2240⟩,Z3579⟩,⟨⟨Z518,(R Z5127 u84 84),Z518,Z518⟩,⟨Z1392,(R Z5741 u124 124),Z1392,Z1392⟩,⟨(R u121 Z2551 121),Z7518,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3862⟩,⟨⟨Z649,Z5230,Z649,Z649⟩,⟨Z1788,(R Z5855 u124 124),Z1788,Z1788⟩,⟨(R (R Z2716 u84 84) u124 124),(R (R (R Z7754 u28 28) u40 40) u104 104),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,(R Z4416 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z4876 u48 48) u112 112),Z141,Z141⟩,⟨Z943,(R (R (R Z5399 u48 48) u90 90) u112 112),Z943,Z943⟩,⟨(R u57 Z2089 57),(R Z6961 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3341⟩,⟨⟨(R u71 Z362 71),Z5017,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z5659,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2283,(R (R (R Z7252 u28 28) u40 40) u104 104),Z2283,Z2283⟩,Z3658⟩,⟨⟨Z548,(R (R Z5147 u84 84) u127 127),Z548,Z548⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5773 u48 48) u112 112) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2620,(R Z7595 u28 28),Z2620,Z2620⟩,(R Z4047 u127 127)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5278 u48 48) u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1818,Z6735,Z1818,Z1818⟩,⟨(R (R Z2769 u118 118) u125 125),Z7778,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4923,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z989,(R (R (R Z5417 u90 90) u124 124) u127 127),Z989,Z989⟩,⟨(R (R Z2161 u46 46) u58 58),Z7032,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R u65 Z430 65),(R Z5045 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R Z5688 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7291,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3739⟩,⟨⟨Z581,(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),Z581,Z581⟩,⟨(R u96 Z1584 96),(R (R (R Z5800 u48 48) u112 112) u124 124),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2655,(R Z7650 u28 28),Z2655,Z2655⟩,Z4200⟩,⟨⟨(R u71 Z745 71),(R Z5306 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z6796 u28 28),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R Z2877 u127 127),(R (R Z7825 u40 40) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4700 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z754,(R (R (R Z5320 u48 48) u90 90) u112 112),Z754,Z754⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z6808 u28 28),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z7834 u40 40) u104 104),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4930 u48 48) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R Z5451 u120 120),Z1032,Z1032⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7060 u98 98),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3430⟩,⟨⟨Z450,(R Z5051 u120 120),Z450,Z450⟩,⟨(R u121 Z1280 121),Z5693,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2413,(R (R Z7378 u40 40) u104 104),Z2413,Z2413⟩,Z3775⟩,⟨⟨Z587,(R (R Z5185 u84 84) u124 124),Z587,Z587⟩,⟨(R u96 Z1637 96),(R (R Z5815 u120 120) u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2663,(R Z7691 u28 28),Z2663,Z2663⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4756 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z828 1),(R Z5357 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1921,(R Z6846 u28 28),Z1921,Z1921⟩,(R u57 Z3019 57)⟩,⟨⟨Z298,(R Z4948 u90 90),Z298,Z298⟩,⟨Z1074,(R Z5496 u120 120),Z1074,Z1074⟩,⟨Z2222,Z7121,Z2222,Z2222⟩,Z3512⟩,⟨⟨(R Z487 u90 90),(R (R Z5084 u84 84) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1375,(R Z5715 u124 124),Z1375,Z1375⟩,⟨(R u57 Z2518 57),(R (R Z7481 u40 40) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3828⟩,⟨⟨Z626,(R (R Z5206 u90 90) u124 124),Z626,Z626⟩,⟨(R Z1706 u98 98),(R (R Z5843 u48 48) u112 112),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2679,Z7730,Z2679,Z2679⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4798 u90 90) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,(R Z5385 u90 90),Z897,Z897⟩,⟨(R u7 Z1995 7),Z6879,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z331 71),(R (R Z4995 u48 48) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z5566 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2246,Z7167,Z2246,Z2246⟩,Z3613⟩,⟨⟨Z526,(R Z5134 u84 84),Z526,Z526⟩,⟨(R u30 Z1449 30),(R (R Z5754 u48 48) u112 112),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7559 u40 40) u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3875⟩,⟨⟨Z654,Z5249,Z654,Z654⟩,⟨Z1796,(R (R Z5869 u120 120) u124 124),Z1796,Z1796⟩,⟨Z2735,(R (R (R Z7761 u28 28) u40 40) u104 104),Z2735,Z2735⟩,(R (R Z4486 u48 48) u112 112)⟩⟩,⟨⟨⟨Z165,(R (R (R Z4887 u48 48) u112 112) u124 124),Z165,Z165⟩,⟨(R Z967 u84 84),(R (R Z5405 u90 90) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2119 121),(R (R Z6987 u40 40) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3372⟩,⟨⟨(R Z386 u104 104),Z5025,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1174 71),(R (R Z5665 u48 48) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,Z7258,Z2295,Z2295⟩,Z3675⟩,⟨⟨Z561,(R (R Z5155 u84 84) u124 124),Z561,Z561⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5782 u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2638,(R (R Z7624 u40 40) u104 104),Z2638,Z2638⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u7 Z716 7),(R (R Z5292 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,(R Z6754 u28 28),Z1827,Z1827⟩,⟨Z2827,(R (R (R Z7803 u40 40) u98 98) u104 104),Z2827,Z2827⟩,(R (R Z4655 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4719 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z782 u32 32) u48 48),(R (R Z5325 u90 90) u124 124),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1897,Z6817,Z1897,Z1897⟩,⟨(R u57 Z2945 57),(R (R Z7844 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z284,(R Z4934 u120 120),Z284,Z284⟩,⟨Z1051,(R (R Z5466 u48 48) u112 112),Z1051,Z1051⟩,⟨Z2194,Z7075,Z2194,Z2194⟩,Z3441⟩,⟨⟨Z456,(R Z5059 u84 84),Z456,Z456⟩,⟨(R (R Z1312 u28 28) u58 58),Z5698,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2440,(R (R (R Z7448 u28 28) u40 40) u104 104),Z2440,Z2440⟩,Z3782⟩,⟨⟨Z591,(R (R (R Z5191 u84 84) u120 120) u127 127),Z591,Z591⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5819 u48 48) u112 112),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2667,(R Z7695 u28 28),Z2667,Z2667⟩,(R (R (R Z4286 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4765 u84 84) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R (R Z5362 u90 90) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R (R Z6851 u40 40) u104 104),Z1931,Z1931⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z318 71),(R (R Z4959 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R (R Z5506 u120 120) u124 124),Z1079,Z1079⟩,⟨Z2226,(R (R (R Z7132 u28 28) u40 40) u104 104),Z2226,Z2226⟩,Z3524⟩,⟨⟨(R Z492 u90 90),(R (R (R Z5095 u48 48) u84 84) u112 112),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1381,Z5728,Z1381,Z1381⟩,⟨(R u121 Z2538 121),Z7486,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3835⟩,⟨⟨Z632,(R (R Z5215 u48 48) u112 112),Z632,Z632⟩,⟨Z1729,(R (R (R Z5847 u48 48) u112 112) u120 120),Z1729,Z1729⟩,⟨Z2683,(R (R (R (R Z7743 u28 28) u40 40) u98 98) u104 104),Z2683,Z2683⟩,Z4387⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4861 u48 48) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5391 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z6894,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z5001 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5570 u48 48) u112 112) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2256,(R Z7192 u28 28),Z2256,Z2256⟩,Z3635⟩,⟨⟨Z540,(R Z5138 u84 84),Z540,Z540⟩,⟨(R Z1473 u61 61),Z5763,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z7578 u28 28),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3883⟩,⟨⟨Z679,(R (R Z5261 u48 48) u112 112),Z679,Z679⟩,⟨Z1805,Z6715,Z1805,Z1805⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7766 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4562 u48 48) u112 112)⟩⟩,⟨⟨⟨Z189,(R (R Z4905 u84 84) u90 90),Z189,Z189⟩,⟨Z974,(R (R Z5409 u90 90) u120 120),Z974,Z974⟩,⟨(R u121 Z2126 121),(R Z6999 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3378⟩,⟨⟨(R u65 Z415 65),(R (R Z5036 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1195,(R Z5670 u124 124),Z1195,Z1195⟩,⟨(R (R Z2318 u46 46) u61 61),Z7277,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3713⟩,⟨⟨Z574,(R (R Z5163 u84 84) u124 124),Z574,Z574⟩,⟨Z1553,(R (R Z5787 u120 120) u127 127),Z1553,Z1553⟩,⟨Z2644,Z7629,Z2644,Z2644⟩,(R Z4168 u84 84)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5296 u48 48) u112 112) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1834,Z6761,Z1834,Z1834⟩,⟨Z2863,(R (R (R Z7811 u40 40) u98 98) u104 104),Z2863,Z2863⟩,(R (R (R Z4662 u48 48) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4735 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z790 96),(R Z5336 u90 90),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1903,(R (R Z6834 u40 40) u104 104),Z1903,Z1903⟩,⟨(R u121 Z2955 121),(R (R Z7848 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z289,(R Z4938 u90 90),Z289,Z289⟩,⟨Z1058,(R Z5479 u124 124),Z1058,Z1058⟩,⟨Z2207,Z7082,Z2207,Z2207⟩,Z3469⟩,⟨⟨Z462,(R (R Z5070 u84 84) u120 120),Z462,Z462⟩,⟨(R Z1363 u28 28),(R Z5702 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7452 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3787⟩,⟨⟨Z595,(R Z5196 u90 90),Z595,Z595⟩,⟨(R u1 Z1663 1),(R Z5829 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2671,(R (R (R Z7707 u40 40) u98 98) u104 104),Z2671,Z2671⟩,(R (R Z4304 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4777 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5375 u48 48) u90 90) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),Z6865,(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z322 71),Z4969,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R Z5531 u127 127),Z1105,Z1105⟩,⟨Z2237,Z7141,Z2237,Z2237⟩,Z3570⟩,⟨⟨Z512,(R Z5111 u84 84),Z512,Z512⟩,⟨Z1389,(R (R (R Z5735 u48 48) u112 112) u120 120),Z1389,Z1389⟩,⟨(R u121 Z2547 121),Z7497,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3859⟩,⟨⟨Z644,Z5226,Z644,Z644⟩,⟨Z1765,(R (R (R (R Z5851 u48 48) u112 112) u120 120) u127 127),Z1765,Z1765⟩,⟨Z2695,(R Z7751 u28 28),Z2695,Z2695⟩,(R (R Z4396 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4866 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,(R (R Z5396 u90 90) u127 127),Z938,Z938⟩,⟨(R u71 Z2023 71),(R Z6938 u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3335⟩,⟨⟨(R u7 Z340 7),(R Z5009 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R (R Z5586 u124 124) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2270,(R (R Z7243 u40 40) u104 104),Z2270,Z2270⟩,Z3647⟩,⟨⟨Z545,(R Z5144 u84 84),Z545,Z545⟩,⟨Z1490,(R (R Z5770 u48 48) u112 112),Z1490,Z1490⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z7591 u28 28),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z4014⟩,⟨⟨(R Z699 u94 94),Z5272,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1815,Z6732,Z1815,Z1815⟩,⟨Z2764,(R (R (R Z7771 u40 40) u98 98) u104 104),Z2764,Z2764⟩,(R (R Z4595 u48 48) u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z4920 u84 84) u127 127),Z194,Z194⟩,⟨Z982,(R (R Z5414 u90 90) u127 127),Z982,Z982⟩,⟨Z2151,(R (R Z7027 u40 40) u104 104),Z2151,Z2151⟩,Z3388⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5040 u48 48) u112 112) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5680 u48 48) u112 112),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2334,Z7288,Z2334,Z2334⟩,Z3735⟩,⟨⟨Z578,(R (R (R Z5174 u48 48) u84 84) u112 112),Z578,Z578⟩,⟨(R u96 Z1580 96),(R (R Z5797 u48 48) u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2648,Z7636,Z2648,Z2648⟩,(R (R Z4184 u84 84) u124 124)⟩,⟨⟨(R u71 Z739 71),(R Z5301 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1853,(R (R Z6788 u40 40) u104 104),Z1853,Z1853⟩,⟨(R Z2874 u120 120),(R (R Z7818 u40 40) u104 104),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R (R Z4668 u48 48) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4748 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z801 96),(R Z5352 u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1911,(R Z6841 u28 28),Z1911,Z1911⟩,(R u121 Z2962 121)⟩,⟨⟨Z293,(R Z4944 u90 90),Z293,Z293⟩,⟨Z1067,(R (R Z5490 u48 48) u112 112),Z1067,Z1067⟩,⟨Z2217,Z7103,Z2217,Z2217⟩,Z3473⟩,⟨⟨Z477,(R (R Z5077 u84 84) u90 90),Z477,Z477⟩,⟨Z1369,(R (R Z5707 u124 124) u127 127),Z1369,Z1369⟩,⟨(R u57 Z2509 57),(R (R Z7469 u40 40) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3805⟩,⟨⟨Z599,(R Z5202 u90 90),Z599,Z599⟩,⟨(R u65 Z1700 65),(R (R Z5839 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,Z7717,Z2675,Z2675⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4794 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z875,(R (R Z5379 u90 90) u120 120),Z875,Z875⟩,⟨Z1977,(R (R Z6875 u40 40) u104 104),Z1977,Z1977⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z327 71),(R Z4976 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5550 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2241,Z7157,Z2241,Z2241⟩,Z3591⟩,⟨⟨Z519,(R Z5128 u84 84),Z519,Z519⟩,⟨Z1393,(R Z5746 u127 127),Z1393,Z1393⟩,⟨Z2556,Z7520,Z2556,Z2556⟩,Z3863⟩,⟨⟨Z650,Z5231,Z650,Z650⟩,⟨Z1790,(R (R Z5860 u120 120) u124 124),Z1790,Z1790⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z7756 u28 28),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩,(R Z4418 u127 127)⟩⟩,⟨⟨⟨Z161,(R (R Z4883 u48 48) u112 112),Z161,Z161⟩,⟨Z958,(R (R (R (R Z5400 u48 48) u90 90) u112 112) u120 120),Z958,Z958⟩,⟨(R u57 Z2095 57),(R (R Z6966 u40 40) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3351⟩,⟨⟨(R u71 Z363 71),(R Z5018 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z5660 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z7253 u28 28),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3663⟩,⟨⟨Z551,(R Z5148 u84 84),Z551,Z551⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5777 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2623,(R Z7596 u28 28),Z2623,Z2623⟩,(R (R Z4094 u48 48) u112 112)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5284 u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1820,Z6737,Z1820,Z1820⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7787 u40 40) u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4650 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4925,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z5424 u48 48) u112 112),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7043 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R u65 Z431 65),(R Z5046 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R (R Z5689 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7299 u98 98),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3750⟩,⟨⟨Z582,(R Z5178 u84 84),Z582,Z582⟩,⟨(R u96 Z1585 96),(R (R (R Z5801 u48 48) u112 112) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2658,(R Z7651 u28 28),Z2658,Z2658⟩,(R (R Z4226 u48 48) u112 112)⟩,⟨⟨(R u71 Z746 71),(R Z5307 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z6801 u40 40) u104 104),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2885,(R (R Z7826 u40 40) u104 104),Z2885,Z2885⟩,Z4679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4704 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z758,(R Z5321 u90 90),Z758,Z758⟩,⟨Z1871,(R (R Z6813 u40 40) u104 104),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R (R Z7835 u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z247,Z4931,Z247,Z247⟩,⟨Z1044,(R Z5453 u127 127),Z1044,Z1044⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z7061,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3433⟩,⟨⟨Z452,(R Z5053 u127 127),Z452,Z452⟩,⟨(R Z1282 u90 90),(R Z5695 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2423 u48 48),Z7409,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3776⟩,⟨⟨Z588,(R (R Z5186 u84 84) u127 127),Z588,Z588⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5816 u124 124) u127 127),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2664,(R (R (R Z7692 u28 28) u40 40) u104 104),Z2664,Z2664⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4758 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R Z5358 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1922,(R Z6847 u28 28),Z1922,Z1922⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z314 7),(R (R Z4949 u90 90) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1075,(R Z5502 u127 127),Z1075,Z1075⟩,⟨Z2223,(R (R Z7123 u40 40) u104 104),Z2223,Z2223⟩,Z3517⟩,⟨⟨(R Z489 u90 90),(R (R (R Z5085 u84 84) u90 90) u120 120),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1377,(R (R Z5718 u48 48) u112 112),Z1377,Z1377⟩,⟨(R u57 Z2524 57),(R (R Z7482 u40 40) u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3829⟩,⟨⟨Z628,(R (R Z5207 u90 90) u127 127),Z628,Z628⟩,⟨Z1723,(R (R (R Z5844 u48 48) u112 112) u120 120),Z1723,Z1723⟩,⟨Z2680,Z7731,Z2680,Z2680⟩,(R Z4360 u120 120)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4819 u48 48) u112 112),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z909,(R (R Z5387 u90 90) u120 120),Z909,Z909⟩,⟨(R u7 Z1996 7),Z6880,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4997,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z5567 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2250,Z7168,Z2250,Z2250⟩,Z3620⟩,⟨⟨Z529,(R (R Z5135 u84 84) u120 120),Z529,Z529⟩,⟨(R u30 Z1450 30),Z5756,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7562,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3880⟩,⟨⟨Z657,Z5250,Z657,Z657⟩,⟨Z1797,(R (R Z5871 u124 124) u127 127),Z1797,Z1797⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z7762 u28 28) u40 40) u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4504 u120 120)⟩⟩,⟨⟨⟨Z182,(R (R (R Z4888 u48 48) u112 112) u127 127),Z182,Z182⟩,⟨(R Z968 u84 84),(R (R Z5406 u90 90) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2121 121),(R (R Z6993 u28 28) u98 98),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3373⟩,⟨⟨Z387,(R Z5026 u120 120),Z387,Z387⟩,⟨(R u71 Z1175 71),Z5667,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2306,(R (R (R Z7267 u40 40) u98 98) u104 104),Z2306,Z2306⟩,Z3707⟩,⟨⟨Z564,(R (R Z5156 u84 84) u127 127),Z564,Z564⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5783 u120 120),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2640,(R (R Z7625 u40 40) u104 104),Z2640,Z2640⟩,(R Z4144 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z5293 u48 48) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,Z6757,Z1828,Z1828⟩,⟨Z2828,(R (R (R Z7808 u40 40) u98 98) u104 104),Z2828,Z2828⟩,(R (R Z4656 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4724 u120 120) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z783 u32 32) u48 48),(R (R Z5326 u90 90) u127 127),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1899,(R Z6819 u28 28),Z1899,Z1899⟩,⟨(R u57 Z2946 57),(R (R Z7845 u40 40) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z286,(R Z4935 u124 124),Z286,Z286⟩,⟨Z1053,Z5469,Z1053,Z1053⟩,⟨Z2196,(R (R Z7077 u40 40) u104 104),Z2196,Z2196⟩,Z3443⟩,⟨⟨Z459,(R (R (R Z5066 u48 48) u84 84) u112 112),Z459,Z459⟩,⟨Z1341,(R Z5699 u120 120),Z1341,Z1341⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7449 u28 28),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3783⟩,⟨⟨Z592,(R (R (R Z5192 u84 84) u124 124) u127 127),Z592,Z592⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R Z5820 u48 48) u112 112) u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2668,(R Z7696 u28 28),Z2668,Z2668⟩,(R (R (R Z4288 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4766 u84 84) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5366 u48 48) u90 90) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6852,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z319 71),Z4961,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 Z1087 30),(R (R Z5507 u120 120) u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2230,(R Z7134 u28 28),Z2230,Z2230⟩,Z3528⟩,⟨⟨Z493,(R (R Z5100 u84 84) u124 124),Z493,Z493⟩,⟨Z1384,(R (R Z5732 u48 48) u112 112),Z1384,Z1384⟩,⟨(R u121 Z2541 121),Z7487,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3837⟩,⟨⟨Z635,Z5216,Z635,Z635⟩,⟨Z1732,(R (R (R Z5848 u48 48) u112 112) u124 124),Z1732,Z1732⟩,⟨Z2684,(R (R Z7746 u28 28) u98 98),Z2684,Z2684⟩,(R (R Z4393 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5392 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R (R Z6896 u40 40) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z336 7),(R (R Z5005 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5571 u48 48) u112 112) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2257,(R (R Z7197 u40 40) u104 104),Z2257,Z2257⟩,Z3642⟩,⟨⟨Z541,(R Z5140 u84 84),Z541,Z541⟩,⟨Z1484,(R Z5765 u120 120),Z1484,Z1484⟩,⟨(R (R Z2608 u118 118) u122 122),Z7584,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3884⟩,⟨⟨Z680,(R Z5266 u124 124),Z680,Z680⟩,⟨Z1808,Z6716,Z1808,Z1808⟩,⟨(R Z2745 u61 61),(R Z7767 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4564 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4914 u48 48) u84 84) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z976,(R (R Z5411 u90 90) u127 127),Z976,Z976⟩,⟨(R u121 Z2128 121),(R Z7000 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3384⟩,⟨⟨(R u65 Z418 65),(R (R Z5037 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1201,(R Z5671 u127 127),Z1201,Z1201⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7284 u40 40) u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3716⟩,⟨⟨Z575,(R (R (R Z5165 u48 48) u84 84) u112 112),Z575,Z575⟩,⟨Z1566,(R (R Z5788 u124 124) u127 127),Z1566,Z1566⟩,⟨Z2645,Z7630,Z2645,Z2645⟩,(R Z4172 u84 84)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5297 u48 48) u112 112) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1838,Z6764,Z1838,Z1838⟩,⟨Z2864,(R Z7812 u98 98),Z2864,Z2864⟩,(R (R (R Z4663 u48 48) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4744 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z795,(R (R Z5337 u90 90) u120 120),Z795,Z795⟩,⟨Z1905,Z6835,Z1905,Z1905⟩,⟨(R u121 Z2956 121),Z7849,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,(R Z4940 u90 90),Z290,Z290⟩,⟨Z1060,(R (R Z5481 u48 48) u112 112),Z1060,Z1060⟩,⟨Z2210,Z7084,Z2210,Z2210⟩,Z3470⟩,⟨⟨Z467,(R (R Z5071 u84 84) u124 124),Z467,Z467⟩,⟨(R Z1364 u28 28),(R Z5704 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R Z7456 u40 40) u104 104),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3789⟩,⟨⟨Z596,(R Z5198 u90 90),Z596,Z596⟩,⟨(R u1 Z1666 1),(R Z5832 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2672,(R Z7710 u98 98),Z2672,Z2672⟩,(R (R Z4306 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4783 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R Z5376 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6866,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z324 71),(R (R Z4972 u48 48) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,(R (R Z5535 u48 48) u112 112),Z1108,Z1108⟩,⟨Z2238,(R (R (R Z7147 u40 40) u98 98) u104 104),Z2238,Z2238⟩,Z3572⟩,⟨⟨Z514,(R (R Z5112 u84 84) u120 120),Z514,Z514⟩,⟨Z1390,(R (R (R Z5736 u48 48) u112 112) u124 124),Z1390,Z1390⟩,⟨(R u121 Z2548 121),Z7499,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3860⟩,⟨⟨Z646,Z5227,Z646,Z646⟩,⟨Z1770,(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),Z1770,Z1770⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7752 u28 28),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z4399⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4867 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,(R (R (R Z5397 u48 48) u90 90) u112 112),Z940,Z940⟩,⟨Z2083,Z6939,Z2083,Z2083⟩,Z3337⟩,⟨⟨(R u7 Z342 7),(R (R Z5014 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R (R Z5656 u48 48) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2272,Z7247,Z2272,Z2272⟩,Z3649⟩,⟨⟨Z546,(R (R Z5145 u84 84) u120 120),Z546,Z546⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5771 u48 48) u112 112) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2613,(R (R (R Z7592 u28 28) u40 40) u104 104),Z2613,Z2613⟩,(R (R Z4022 u48 48) u112 112)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5275 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1816,Z6733,Z1816,Z1816⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7772 u98 98),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z4596 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4921 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z983,(R (R (R Z5415 u90 90) u120 120) u124 124),Z983,Z983⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7028 u40 40) u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3412⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5041 u48 48) u112 112) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5686 u127 127),Z1235,Z1235⟩,⟨Z2336,Z7289,Z2336,Z2336⟩,Z3737⟩,⟨⟨Z579,(R (R (R (R Z5175 u48 48) u84 84) u112 112) u120 120),Z579,Z579⟩,⟨(R u96 Z1581 96),(R (R Z5798 u48 48) u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2649,(R (R (R Z7647 u28 28) u40 40) u104 104),Z2649,Z2649⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R u71 Z740 71),(R Z5302 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1854,Z6793,Z1854,Z1854⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z7823 u40 40) u104 104),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R (R (R Z4670 u48 48) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4749 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z806 u112 112),(R Z5353 u90 90),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1914,(R (R (R Z6843 u28 28) u40 40) u104 104),Z1914,Z1914⟩,(R u121 Z2963 121)⟩,⟨⟨Z294,(R (R (R Z4945 u48 48) u90 90) u112 112),Z294,Z294⟩,⟨Z1070,(R (R (R Z5491 u48 48) u112 112) u120 120),Z1070,Z1070⟩,⟨Z2219,(R Z7108 u28 28),Z2219,Z2219⟩,Z3498⟩,⟨⟨Z479,(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),Z479,Z479⟩,⟨Z1370,(R (R Z5710 u48 48) u112 112),Z1370,Z1370⟩,⟨(R u57 Z2512 57),Z7473,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3806⟩,⟨⟨Z620,(R Z5203 u90 90),Z620,Z620⟩,⟨(R u65 Z1701 65),(R (R (R Z5840 u48 48) u112 112) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2676,(R (R Z7723 u40 40) u104 104),Z2676,Z2676⟩,(R (R Z4342 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4795 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z877,(R (R Z5380 u90 90) u124 124),Z877,Z877⟩,⟨(R u7 Z1990 7),(R (R Z6876 u40 40) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨(R u71 Z328 71),(R Z4977 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5552 u48 48) u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2242,Z7159,Z2242,Z2242⟩,Z3609⟩,⟨⟨Z522,(R (R (R Z5131 u48 48) u84 84) u112 112),Z522,Z522⟩,⟨(R u96 Z1426 96),(R Z5747 u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2560,(R Z7529 u28 28),Z2560,Z2560⟩,Z3864⟩,⟨⟨Z651,(R Z5232 u120 120),Z651,Z651⟩,⟨Z1791,(R Z5864 u124 124),Z1791,Z1791⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z7757 u28 28),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩,(R Z4419 u127 127)⟩⟩,⟨⟨⟨Z162,(R (R Z4884 u48 48) u112 112),Z162,Z162⟩,⟨Z961,(R (R (R (R Z5401 u48 48) u90 90) u112 112) u124 124),Z961,Z961⟩,⟨(R u121 Z2112 121),(R Z6972 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3352⟩,⟨⟨(R u71 Z365 71),(R Z5019 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),(R Z5661 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7254 u28 28),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3665⟩,⟨⟨Z553,(R (R (R Z5150 u48 48) u84 84) u112 112),Z553,Z553⟩,⟨(R Z1499 u125 125),(R Z5778 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2632,(R (R (R Z7607 u40 40) u98 98) u104 104),Z2632,Z2632⟩,(R (R Z4096 u48 48) u112 112)⟩,⟨⟨(R u7 Z710 7),(R (R Z5285 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1821,(R Z6738 u28 28),Z1821,Z1821⟩,⟨(R Z2771 u125 125),Z7792,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4651 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4927,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z994 u28 28),(R (R Z5447 u48 48) u112 112),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2166,Z7046,Z2166,Z2166⟩,Z3425⟩,⟨⟨Z436,Z5047,Z436,Z436⟩,⟨(R u121 Z1276 121),(R (R (R Z5690 u48 48) u112 112) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7300,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3754⟩,⟨⟨Z583,(R (R Z5180 u84 84) u120 120),Z583,Z583⟩,⟨Z1590,(R Z5810 u127 127),Z1590,Z1590⟩,⟨Z2660,(R (R Z7668 u40 40) u104 104),Z2660,Z2660⟩,(R (R Z4227 u48 48) u112 112)⟩,⟨⟨(R u71 Z748 71),(R (R Z5310 u120 120) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6802,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7827,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,(R Z4684 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4712 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z779 u32 32),(R Z5322 u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1879,Z6814,Z1879,Z1879⟩,⟨(R u57 Z2940 57),(R (R Z7836 u40 40) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,Z4932,Z268,Z268⟩,⟨Z1046,(R Z5462 u124 124),Z1046,Z1046⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z7072 u28 28),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3437⟩,⟨⟨Z453,(R (R Z5055 u120 120) u127 127),Z453,Z453⟩,⟨(R u30 Z1294 30),(R Z5696 u124 124),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2427,Z7435,Z2427,Z2427⟩,Z3778⟩,⟨⟨Z589,(R (R Z5187 u84 84) u120 120),Z589,Z589⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5817 u48 48) u112 112),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2665,(R Z7693 u28 28),Z2665,Z2665⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4761 u48 48) u84 84) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R (R Z5360 u90 90) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1923,(R Z6848 u98 98),Z1923,Z1923⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z316 7),(R (R Z4950 u90 90) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z5504 u124 124),Z1076,Z1076⟩,⟨Z2224,Z7124,Z2224,Z2224⟩,Z3521⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5086 u84 84) u90 90) u124 124),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1378,Z5721,Z1378,Z1378⟩,⟨(R u57 Z2525 57),Z7484,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3830⟩,⟨⟨Z629,Z5208,Z629,Z629⟩,⟨Z1724,(R (R (R Z5845 u48 48) u112 112) u124 124),Z1724,Z1724⟩,⟨Z2681,(R Z7739 u28 28),Z2681,Z2681⟩,(R Z4364 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z4842 u48 48) u112 112),Z88,Z88⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5389 u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z6881,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3231⟩,⟨⟨(R u71 Z333 71),Z4998,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R (R Z5568 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2251,Z7169,Z2251,Z2251⟩,Z3632⟩,⟨⟨Z535,(R (R Z5136 u84 84) u124 124),Z535,Z535⟩,⟨Z1458,(R Z5759 u124 124),Z1458,Z1458⟩,⟨(R (R Z2586 u54 54) u58 58),Z7564,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3881⟩,⟨⟨Z663,(R (R Z5251 u48 48) u112 112),Z663,Z663⟩,⟨Z1799,(R (R (R Z5872 u120 120) u124 124) u127 127),Z1799,Z1799⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7763 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨Z185,(R (R Z4901 u120 120) u124 124),Z185,Z185⟩,⟨Z971,(R (R Z5407 u90 90) u127 127),Z971,Z971⟩,⟨(R u121 Z2123 121),(R Z6994 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3375⟩,⟨⟨(R u1 Z389 1),(R Z5028 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5668,Z1182,Z1182⟩,⟨Z2310,(R Z7270 u98 98),Z2310,Z2310⟩,Z3708⟩,⟨⟨(R Z569 u28 28),(R Z5157 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5785 u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2642,Z7627,Z2642,Z2642⟩,(R Z4154 u84 84)⟩,⟨⟨(R u7 Z720 7),(R (R Z5294 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1832,(R (R Z6759 u40 40) u104 104),Z1832,Z1832⟩,⟨Z2830,(R (R (R Z7809 u40 40) u98 98) u104 104),Z2830,Z2830⟩,(R (R Z4658 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4732 u124 124) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z785,(R (R (R Z5333 u48 48) u90 90) u112 112),Z785,Z785⟩,⟨Z1900,(R (R Z6824 u40 40) u104 104),Z1900,Z1900⟩,⟨(R u57 Z2947 57),(R (R Z7846 u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z287,(R Z4936 u127 127),Z287,Z287⟩,⟨Z1054,(R Z5472 u127 127),Z1054,Z1054⟩,⟨Z2198,Z7078,Z2198,Z2198⟩,Z3446⟩,⟨⟨Z460,(R Z5067 u84 84),Z460,Z460⟩,⟨Z1353,(R Z5700 u124 124),Z1353,Z1353⟩,⟨(R Z2449 u112 112),(R Z7450 u28 28),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3784⟩,⟨⟨Z593,(R Z5193 u90 90),Z593,Z593⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5821 u48 48) u112 112) u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2669,Z7698,Z2669,Z2669⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4768 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R (R Z5370 u90 90) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z6858 u40 40) u98 98) u104 104),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z320 71),(R Z4963 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1099 u54 54),(R (R Z5508 u124 124) u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2233,(R Z7135 u28 28),Z2233,Z2233⟩,Z3564⟩,⟨⟨Z503,(R (R (R Z5108 u48 48) u84 84) u112 112),Z503,Z503⟩,⟨Z1386,(R (R Z5733 u48 48) u112 112),Z1386,Z1386⟩,⟨(R u121 Z2542 121),Z7490,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3854⟩,⟨⟨Z637,(R Z5221 u127 127),Z637,Z637⟩,⟨Z1734,(R (R (R Z5849 u48 48) u112 112) u127 127),Z1734,Z1734⟩,⟨Z2685,(R (R (R Z7749 u28 28) u40 40) u104 104),Z2685,Z2685⟩,(R (R Z4394 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4864,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R (R Z5394 u90 90) u120 120),Z917,Z917⟩,⟨(R u71 Z2021 71),(R Z6924 u98 98),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3317⟩,⟨⟨(R u7 Z337 7),Z5007,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5582 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2258,(R Z7238 u28 28),Z2258,Z2258⟩,Z3644⟩,⟨⟨Z543,(R (R (R Z5141 u48 48) u84 84) u112 112),Z543,Z543⟩,⟨Z1485,(R (R Z5768 u48 48) u112 112),Z1485,Z1485⟩,⟨(R (R Z2610 u98 98) u122 122),Z7586,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3885⟩,⟨⟨Z683,(R (R Z5270 u48 48) u112 112),Z683,Z683⟩,⟨Z1813,(R Z6721 u28 28),Z1813,Z1813⟩,⟨Z2758,(R Z7768 u28 28),Z2758,Z2758⟩,(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4917 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z977,(R (R Z5412 u90 90) u120 120),Z977,Z977⟩,⟨Z2131,(R (R Z7017 u40 40) u104 104),Z2131,Z2131⟩,Z3385⟩,⟨⟨(R u65 Z421 65),(R (R Z5038 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1210 96),(R (R Z5673 u48 48) u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7285 u40 40) u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3722⟩,⟨⟨Z576,(R (R (R Z5172 u48 48) u84 84) u112 112),Z576,Z576⟩,⟨(R Z1574 u32 32),(R (R Z5789 u48 48) u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2646,Z7631,Z2646,Z2646⟩,(R Z4176 u84 84)⟩,⟨⟨(R u71 Z733 71),Z5298,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1839 u40 40),(R (R Z6774 u40 40) u104 104),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7813 u98 98),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R (R (R Z4666 u48 48) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4746,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z796 96),(R (R Z5338 u90 90) u124 124),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1908,Z6837,Z1908,Z1908⟩,⟨(R u121 Z2957 121),Z7851,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z291,(R Z4942 u90 90),Z291,Z291⟩,⟨Z1062,(R (R Z5488 u48 48) u112 112),Z1062,Z1062⟩,⟨Z2212,Z7093,Z2212,Z2212⟩,Z3471⟩,⟨⟨Z470,(R (R Z5072 u84 84) u127 127),Z470,Z470⟩,⟨(R Z1365 u28 28),(R (R Z5705 u120 120) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2453 u127 127),(R (R (R Z7463 u40 40) u98 98) u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3801⟩,⟨⟨Z597,(R Z5200 u90 90),Z597,Z597⟩,⟨(R u1 Z1672 1),(R (R Z5836 u120 120) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2673,(R (R Z7713 u40 40) u104 104),Z2673,Z2673⟩,(R (R Z4308 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4785 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,(R Z5377 u90 90),Z859,Z859⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R Z6869 u40 40) u104 104),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z325 71),Z4974,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,Z5538,Z1114,Z1114⟩,⟨Z2239,(R (R Z7153 u40 40) u104 104),Z2239,Z2239⟩,Z3575⟩,⟨⟨Z515,(R (R Z5114 u84 84) u127 127),Z515,Z515⟩,⟨Z1391,(R (R (R Z5737 u48 48) u112 112) u127 127),Z1391,Z1391⟩,⟨(R u121 Z2550 121),(R Z7512 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3861⟩,⟨⟨Z647,(R (R Z5228 u48 48) u112 112),Z647,Z647⟩,⟨Z1787,(R Z5854 u120 120),Z1787,Z1787⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z7753 u28 28),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4869 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,(R (R (R Z5398 u48 48) u90 90) u112 112),Z942,Z942⟩,⟨(R u57 Z2086 57),(R (R Z6941 u40 40) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3339⟩,⟨⟨(R u71 Z361 71),Z5016,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z5658,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2277,(R (R Z7249 u28 28) u98 98),Z2277,Z2277⟩,Z3651⟩,⟨⟨Z547,(R (R Z5146 u84 84) u124 124),Z547,Z547⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5772 u48 48) u112 112) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2619,(R Z7593 u28 28),Z2619,Z2619⟩,(R (R Z4024 u48 48) u112 112)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5276 u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1817,Z6734,Z1817,Z1817⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7777 u40 40) u104 104),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4622 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4922,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z986,(R (R (R Z5416 u90 90) u120 120) u127 127),Z986,Z986⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7030 u40 40) u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3413⟩,⟨⟨(R u65 Z428 65),(R Z5044 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R (R Z5687 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2339,Z7290,Z2339,Z2339⟩,Z3738⟩,⟨⟨Z580,(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),Z580,Z580⟩,⟨(R u96 Z1582 96),(R (R (R Z5799 u48 48) u112 112) u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2652,(R Z7649 u28 28),Z2652,Z2652⟩,(R Z4192 u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z5304 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1864,Z6795,Z1864,Z1864⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7824 u40 40) u104 104),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R (R Z4671 u48 48) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4750 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z5355 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R Z6844 u28 28),Z1919,Z1919⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z295,(R Z4946 u90 90),Z295,Z295⟩,⟨Z1072,(R (R (R Z5492 u48 48) u112 112) u124 124),Z1072,Z1072⟩,⟨Z2220,(R Z7118 u28 28),Z2220,Z2220⟩,Z3501⟩,⟨⟨Z481,(R (R Z5082 u84 84) u90 90),Z481,Z481⟩,⟨Z1372,Z5712,Z1372,Z1372⟩,⟨(R u57 Z2515 57),(R (R Z7479 u40 40) u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3823⟩,⟨⟨Z621,(R Z5204 u90 90),Z621,Z621⟩,⟨(R u65 Z1703 65),(R (R (R Z5841 u48 48) u112 112) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,Z7728,Z2677,Z2677⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4796 u90 90) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z879,(R (R Z5381 u90 90) u127 127),Z879,Z879⟩,⟨(R u7 Z1992 7),(R (R Z6877 u40 40) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z329 71),(R Z4978 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5559 u48 48) u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2244,(R (R Z7163 u40 40) u104 104),Z2244,Z2244⟩,Z3610⟩,⟨⟨Z523,(R Z5132 u84 84),Z523,Z523⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z5749 u127 127),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2570,Z7537,Z2570,Z2570⟩,Z3866⟩,⟨⟨Z652,(R Z5233 u124 124),Z652,Z652⟩,⟨Z1792,(R (R Z5866 u120 120) u124 124),Z1792,Z1792⟩,⟨Z2719,(R (R (R Z7759 u28 28) u40 40) u104 104),Z2719,Z2719⟩,Z4472⟩⟩,⟨⟨⟨Z163,(R (R Z4885 u48 48) u112 112),Z163,Z163⟩,⟨(R Z964 u84 84),(R (R (R (R Z5402 u48 48) u90 90) u112 112) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2115 121),Z6983,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3353⟩,⟨⟨(R u71 Z366 71),(R Z5020 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R Z5662 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7255 u28 28),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3671⟩,⟨⟨Z555,(R Z5151 u84 84),Z555,Z555⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5779,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2633,(R (R Z7613 u40 40) u104 104),Z2633,Z2633⟩,(R Z4119 u127 127)⟩,⟨⟨(R u7 Z713 7),Z5286,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1822,(R (R Z6743 u40 40) u104 104),Z1822,Z1822⟩,⟨Z2825,Z7793,Z2825,Z2825⟩,(R (R Z4652 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4928,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z996 u28 28),Z5449,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z7049,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3427⟩,⟨⟨Z440,(R Z5048 u120 120),Z440,Z440⟩,⟨(R u121 Z1277 121),(R (R (R Z5691 u48 48) u112 112) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7343 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3756⟩,⟨⟨Z585,(R (R Z5181 u84 84) u124 124),Z585,Z585⟩,⟨Z1591,(R Z5813 u127 127),Z1591,Z1591⟩,⟨Z2661,Z7672,Z2661,Z2661⟩,Z4239⟩,⟨⟨(R u71 Z749 71),(R Z5313 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1868 u98 98),Z6804,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7829,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4691 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25489 ok25489)
