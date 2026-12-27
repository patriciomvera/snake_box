import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s32580 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 8560145018799807512602) (lf 90117)) (node (lf 1008894837821472912) (lf 15301640220) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344827939107644646129676) (lf 1053965465221333036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 9150639026026098540640) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 13691347020) (lf 7453340383171314171946) (lf 221195)) (node (lf 7449468971) (lf 1080980466318344220) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 9150620988537844842550) (lf 117112149942421) (lf 117112149942421)) (node (lf 135255098540210) (lf 6051252706886319079432) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7674638256168252833928) (lf 116557561380948) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 704570) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195727) (lf 125351037157440) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260681) (lf 7305604284502109274124) (lf 3260681) (lf 3260681))) (node (node (lf 6789122479188201341064) (lf 918817891967926296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 117111747289221) (lf 131957099724906) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643239) (lf 1144030862041071700) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522875) (lf 7231979442191768993812) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204359) (lf 3441023) (lf 7305793446681575456800) (lf 1204359)) (node (lf 1351717) (lf 131948911886364) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 954863182198292534) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735759) (lf 720652914045222924) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112159649513604) (lf 16107266160) (lf 8560181059691454447664) (lf 112159649513604)) (node (lf 62126769446957) (lf 1026943867054456860) (lf 62126769446957) (lf 62126769446957)) (node (lf 991319) (lf 1117004865827602490) (lf 991319) (lf 991319)) (node (lf 16712130791) (lf 891813890416492552) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182728842672787832836) (lf 1008926172627337306) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11585104751532957909034) (lf 17046683712) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510338081) (lf 1117019159478976576) (lf 6510338081) (lf 6510338081)) (node (lf 3293461) (lf 7010528436916257636364) (lf 3293461) (lf 3293461))) (node (node (lf 119857170497674) (lf 954846689523875864) (lf 119857170497674) (lf 119857170497674)) (node (lf 5436399685) (lf 1144014369366392876) (lf 5436399685) (lf 5436399685)) (node (lf 9076843046387410583718) (lf 8855473099850629562452) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 828750302432985110) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 83571944112152) (lf 7231979450987862016036) (lf 4630618117)) (node (lf 1035923583015338118) (lf 5771837468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510223437) (lf 1116992771199598646) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946225) (lf 1071961172771455038) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1695889) (lf 918834388870463542) (lf 1044946176573243466) (lf 1695889)) (node (lf 12282388643) (lf 1144046255204073500) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357961290) (lf 1080983764853276730) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007707) (lf 8560181037701221892104) (lf 1007707) (lf 1007707))) (node (node (lf 84023517546404981246148614) (lf 1144046256076603504) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 139650796011694) (lf 136353669906516) (lf 139650796011694) (lf 139650796011694)) (node (lf 15772459235) (lf 1026932871938097228) (lf 15772459235) (lf 15772459235)) (node (lf 3178785) (lf 8191246158425383026700) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 8634031073187070640152) (lf 6375612447) (lf 6375612447)) (node (lf 860241) (lf 139646432968748) (lf 860241) (lf 860241)) (node (lf 136905372803303) (lf 1144037459110920278) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490139) (lf 891813891356016662) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 119856096296988) (lf 1044936279760633894) (lf 319495)) (node (lf 26941055131661) (lf 139646432968732) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670224) (lf 1035927976699150390) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507124760752) (lf 7305577260705321746440) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 2214731785) (lf 116557561364544) (lf 8191246189211708604484) (lf 2214731785)) (node (lf 65425170161703) (lf 12214288438) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321741) (lf 1144046255204073530) (lf 6510321741) (lf 6510321741)) (node (lf 140204243271870) (lf 7674512144379207122956) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214797335) (lf 10200907800) (lf 2214797335) (lf 2214797335)) (node (lf 14161584323) (lf 139652607492186) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 8855464088253328293964) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326251) (lf 7305604288900155785236) (lf 3326251) (lf 3326251))) (node (node (lf 14966841503) (lf 8486529178191163850776) (lf 14966841503) (lf 14966841503)) (node (lf 129207314784459) (lf 1053958868151468076) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207851638955) (lf 9150593986731289870426) (lf 129207851638955) (lf 129207851638955)) (node (lf 3457387) (lf 7231844337501482516506) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 7674737332057157451802) (lf 155655)) (node (lf 2885984291) (lf 16643981340) (lf 2885984291) (lf 2885984291)) (node (lf 114912724033677) (lf 1080989262411497516) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324327) (lf 9150639028225121796196) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1269899) (lf 1138774) (lf 855785096081817648) (lf 1269899)) (node (lf 11879702699) (lf 123151745466396) (lf 11879702699) (lf 11879702699)) (node (lf 117112082825364) (lf 9372062982216054931510) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023543) (lf 7305631303900850290696) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 1117009265149542484) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 16643981370) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202833862815) (lf 1008926169741606976) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244301) (lf 828750301761896460) (lf 3244301) (lf 3244301))) (node (node (lf 828750302635278472) (lf 1008889885857513496) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 954875284410613892) (lf 139654620758136) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805324288199) (lf 9150566961834990714964) (lf 135805324288199) (lf 135805324288199)) (node (lf 3350935) (lf 7305793440084505690132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 9060401163) (lf 8560181050895361425440) (lf 1335435)) (node (lf 15369281699) (lf 918834384642424860) (lf 15369281699) (lf 15369281699)) (node (lf 7449862223) (lf 1026920777309962294) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 855760903269236748) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 647185) (lf 17046683659) (lf 891817192172601406) (lf 647185)) (node (lf 11216124826914795126800) (lf 1117015860944044060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8120967253) (lf 1008922871206674490) (lf 8120967253) (lf 8120967253)) (node (lf 16577781943) (lf 1071957875511640072) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 1117012563684425818) (lf 10268876947) (lf 10268876947)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 1144050653250650176) (lf 6510223393) (lf 6510223393)) (node (lf 3277079) (lf 7010555458514021908492) (lf 3277079) (lf 3277079))) (node (node (lf 51129505521691) (lf 1143997876692008984) (lf 51129505521691) (lf 51129505521691)) (node (lf 663623) (lf 125351036928044) (lf 663623) (lf 663623)) (node (lf 62129454243941) (lf 9371999948313946046548) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391821) (lf 6272631657866327261206) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 1053925885017407512) (lf 7674737337554715590692) (lf 10000343173)) (node (lf 1400875) (lf 131948912001052) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 8043699250522946633782) (lf 7583965201) (lf 7583965201)) (node (lf 62129454063665) (lf 5903588682303826657288) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302663) (lf 1116992772475125814) (lf 7305793463174249873470) (lf 1302663)) (node (lf 12416606357) (lf 524332) (lf 12416606357) (lf 12416606357)) (node (lf 122610245066907) (lf 1117015860944044090) (lf 122610245066907) (lf 122610245066907)) (node (lf 893021) (lf 5534689831825006821388) (lf 893021) (lf 893021))) (node (node (lf 100615985504407) (lf 83566776254488) (lf 100615985504407) (lf 100615985504407)) (node (lf 1144019320927797406) (lf 15301640278) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504007363) (lf 1144026463994560588) (lf 15504007363) (lf 15504007363)) (node (lf 3195173) (lf 5682272796012252938260) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 981868287690981400) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 1008918473160097836) (lf 1663051) (lf 1663051)) (node (lf 131957033582820) (lf 1144039658134208598) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342687) (lf 7305766419586253045782) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 131950724382748) (lf 8560145025396877279270) (lf 1368199)) (node (lf 26941055082509) (lf 1008918473160097820) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 8265123229802647207990) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 5903633718300100444168) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 125353654517824) (lf 8781587035567761784900) (lf 5436088337)) (node (lf 11437512784544503480342) (lf 12214517814) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241755165) (lf 1008918473160097856) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 5682272791614206427148) (lf 3187075) (lf 3187075))) (node (node (lf 1677893641) (lf 112160387203096) (lf 1677893641) (lf 1677893641)) (node (lf 15235342531) (lf 131956428636256) (lf 15235342531) (lf 15235342531)) (node (lf 1044961022799544484) (lf 8855491109851092566092) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178801) (lf 828750302298767380) (lf 3178801) (lf 3178801))) (node (node (lf 35736342732825) (lf 8855491081263790243864) (lf 35736342732825) (lf 35736342732825)) (node (lf 8043708269824413548682) (lf 123151745466412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129207784521898) (lf 9150612001129799385178) (lf 129207784521898) (lf 129207784521898)) (node (lf 3342703) (lf 828753601236353050) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 7305703374689027883040) (lf 286739)) (node (lf 12013838499) (lf 4295327772) (lf 12013838499) (lf 12013838499)) (node (lf 112713499443340) (lf 1117019159478976556) (lf 112713499443340) (lf 112713499443340)) (node (lf 110621361574202983892762670) (lf 9150639029324633423974) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 42334217707533) (lf 15033491552) (lf 7231979457584931782704) (lf 42334217707533)) (node (lf 11745452199) (lf 136347495612444) (lf 11745452199) (lf 11745452199)) (node (lf 5839052823) (lf 119852807749690) (lf 5839052823) (lf 5839052823)) (node (lf 8121147447) (lf 6493992579054663139336) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 125353654517846) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 704576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708908190) (lf 1144034160575987776) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211535) (lf 7453205258689818394636) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 1116976278525018136) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026937276964839556) (lf 100061329932332) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 127008828350631) (lf 8855446078252865290324) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473729) (lf 8560181044298291658772) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597603) (lf 10201653272) (lf 828755800930730020) (lf 1597603)) (node (lf 10846928735012479320070) (lf 1008906378532012060) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040730831) (lf 1144014369366425654) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452463) (lf 101166881873968) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 385055) (lf 9328607276) (lf 1044939579503476798) (lf 385055)) (node (lf 131953275027600) (lf 1117018059967332380) (lf 131953275027600) (lf 131953275027600)) (node (lf 991329) (lf 119852807929914) (lf 991329) (lf 991329)) (node (lf 136905775456441) (lf 8191210127429340741640) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117108257235077) (lf 1117015862219309152) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956087) (lf 136353133035596) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709957996704) (lf 8412670172889455689804) (lf 123709957996704) (lf 123709957996704)) (node (lf 3195163) (lf 1044936278015803404) (lf 3195163) (lf 3195163))) (node (node (lf 10477894764999764770828) (lf 1116976278525181976) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 581641) (lf 139646432919596) (lf 581641) (lf 581641)) (node (lf 7584161895) (lf 1035947767908483158) (lf 7584161895) (lf 7584161895)) (node (lf 3342673) (lf 7305658333195195957270) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 1138716) (lf 7305703377987562766374) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 116553870213148) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353743) (lf 8043735279319965663286) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312604388730732592) (lf 828739306377019400) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1695903) (lf 125353654517818) (lf 8191246185913173721150) (lf 1695903)) (node (lf 1515685) (lf 14630469676) (lf 1515685) (lf 1515685)) (node (lf 122060489179290) (lf 1117018059967332410) (lf 122060489179290) (lf 122060489179290)) (node (lf 14093884496544902529118) (lf 6124985642184786214924) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 819738705199775878) (lf 83568655302680) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1441187619047604256) (lf 16643981398) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8634112179769926238370) (lf 8855419052257054507084) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211559) (lf 7010438369321756573716) (lf 3211559) (lf 3211559))) (node (node (lf 10805829783) (lf 1080947480969527320) (lf 10805829783) (lf 10805829783)) (node (lf 99740291179273090748661770) (lf 1080976068271767596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 1080992560946430038) (lf 1925227) (lf 1925227)) (node (lf 3424613) (lf 7674728322658879438870) (lf 3424613) (lf 3424613)))) (node (node (node (lf 84122371432581) (lf 139647305891868) (lf 828759099868315690) (lf 84122371432581)) (node (lf 11068532859376786243596) (lf 1117004865827602460) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916691) (lf 9371927874227233570870) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 7010438362724686807048) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 136348770959424) (lf 8191291226307494019142) (lf 11879456909)) (node (lf 105015777091735) (lf 126456051843126) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 116554004594752) (lf 69825498701915) (lf 69825498701915)) (node (lf 3318163) (lf 6493929530858903093260) (lf 3318163) (lf 3318163))) (node (node (lf 101715094462613) (lf 123155503644696) (lf 101715094462613) (lf 101715094462613)) (node (lf 5704884293) (lf 128658162139236) (lf 5704884293) (lf 5704884293)) (node (lf 61029942616135) (lf 9372062994310682837068) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309873) (lf 7674566191972782178324) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293657) (lf 12214255644) (lf 53330676293657) (lf 53330676293657)) (node (lf 8634058124478159274122) (lf 136347495612460) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742797) (lf 9150666044325327929434) (lf 7315742797) (lf 7315742797)) (node (lf 3482023) (lf 7010555466210603302938) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1044936279357980704) (lf 1138821)) (node (lf 15235080355) (lf 119852807585820) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 1117024657037197356) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090799) (lf 9372063010803357253738) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81000834017446539126980612) (lf 15436177510) (lf 8781505959779352690736) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 1053962166686400540) (lf 16040452263) (lf 16040452263)) (node (lf 8120885333) (lf 128649974513722) (lf 8120885333) (lf 8120885333)) (node (lf 7986798679) (lf 7453250292487068925960) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 136348502523990) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297241) (lf 15435874368) (lf 136901614297241) (lf 136901614297241)) (node (lf 1144036915530023070) (lf 1053967664244621376) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326223) (lf 828753600296828940) (lf 3326223) (lf 3326223))) (node (node (lf 120407194820755) (lf 8855256894083166552088) (lf 120407194820755) (lf 120407194820755)) (node (lf 1035941177349128326) (lf 1035927976698888236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805189808295) (lf 8855464092651374805076) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 7010456384819777716246) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 819738704393715736) (lf 7010555471708161441828) (lf 2483101701)) (node (lf 100617059360931) (lf 1144014369366392860) (lf 100617059360931) (lf 100617059360931)) (node (lf 14966972615) (lf 1008906378532094006) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762365821102) (lf 127555697860712) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1187979) (lf 128652189450284) (lf 936857586492899398) (lf 1187979)) (node (lf 3959873587) (lf 1080992560946429980) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1008926169741606970) (lf 1794139) (lf 1794139)) (node (lf 136905708339384) (lf 7674728314962298044424) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1237015) (lf 1144040758518464614) (lf 1237015) (lf 1237015)) (node (lf 96114251522628260181950494) (lf 123159530176596) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 9150539935839179931724) (lf 6913040483) (lf 6913040483)) (node (lf 3326235) (lf 7305793435686459179020) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 9150503878454858579992) (lf 1302559) (lf 1302559)) (node (lf 5436383241) (lf 126450682822700) (lf 5436383241) (lf 5436383241)) (node (lf 8121032805) (lf 1035951066443415638) (lf 8121032805) (lf 8121032805)) (node (lf 3473749) (lf 8781415873493153955862) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221798021) (lf 9328656412) (lf 891813892429758502) (lf 13221798021)) (node (lf 128654538793098) (lf 125351036977180) (lf 128654538793098) (lf 128654538793098)) (node (lf 132506252353681) (lf 9371900852629469298742) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 5903624711100845686792) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1140957193) (lf 136348502523962) (lf 8560226103384309628990) (lf 1140957193)) (node (lf 101167016476820) (lf 15704342572) (lf 101167016476820) (lf 101167016476820)) (node (lf 6241869909) (lf 1080992560946430010) (lf 6241869909) (lf 6241869909)) (node (lf 140204310388959) (lf 7010429357724455305228) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143619768341) (lf 1053925882802176024) (lf 18143619768341) (lf 18143619768341)) (node (lf 5033730115) (lf 126458467762266) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280612) (lf 8486511192379956658252) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326247) (lf 6272586620770541846548) (lf 3326247) (lf 3326247))) (node (node (lf 12819095707) (lf 9371927857734559154200) (lf 12819095707) (lf 12819095707)) (node (lf 120410416455883) (lf 981901273039798316) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288167125515646877738) (lf 1144050653250650198) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457383) (lf 6125039693076896153626) (lf 3457383) (lf 3457383)))) (node (node (node (lf 83572078723204) (lf 475147) (lf 8560081977201117233194) (lf 83572078723204)) (node (lf 4228259887) (lf 1008922871206674460) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 9371954895824997842998) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 8191029983444245594120) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 1053954472319729740) (lf 8781695123058330501190) (lf 14026940553)) (node (lf 135802102669463) (lf 139650191573046) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364451407) (lf 1080980466318344256) (lf 69825364451407) (lf 69825364451407)) (node (lf 3383707) (lf 6272586616372495335436) (lf 3383707) (lf 3383707))) (node (node (lf 88520954912905) (lf 131951596797976) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747289283) (lf 128658296356966) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 1035944469373567060) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359035) (lf 828753600833699860) (lf 3359035) (lf 3359035))) (node (node (lf 123705863905425) (lf 14227767324) (lf 123705863905425) (lf 123705863905425)) (node (lf 42336231399437) (lf 1053962166686400556) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 9150612004428334268512) (lf 7584194605) (lf 7584194605)) (node (lf 3539315) (lf 1044936278955327514) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 7305793443383040573466) (lf 155653)) (node (lf 123156108083344) (lf 15435874332) (lf 123156108083344) (lf 123156108083344)) (node (lf 100344827939109294114897932) (lf 1080987063388209196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856929895) (lf 9372063005305799114848) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 352267) (lf 14227767307) (lf 8191210146121038413866) (lf 352267)) (node (lf 4228243495) (lf 1117009263874179100) (lf 4228243495) (lf 4228243495)) (node (lf 14295908548) (lf 9371981917422762115126) (lf 14295908548) (lf 14295908548)) (node (lf 991349) (lf 6493974564656153624584) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 1008922874092453972) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 15033172026) (lf 135802505322663) (lf 135802505322663)) (node (lf 140202833862875) (lf 131948912230464) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293449) (lf 7453178237092054122508) (lf 3293449) (lf 3293449))) (node (node (lf 720660063086346376) (lf 954846689523761176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125907840311429) (lf 136355146301546) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726957799) (lf 8265123246295321624660) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244351) (lf 7305766418486741418004) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335431) (lf 3473791) (lf 7674728328156437577760) (lf 1335431)) (node (lf 55528357404707) (lf 136347495268380) (lf 55528357404707) (lf 55528357404707)) (node (lf 7449731147) (lf 100061329965110) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735727) (lf 720652914447876108) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 139275) (lf 16644104312) (lf 8781541988576371720240) (lf 139275)) (node (lf 62125695672337) (lf 1035951066443415580) (lf 62125695672337) (lf 62125695672337)) (node (lf 712729) (lf 1144026463994478650) (lf 712729) (lf 712729)) (node (lf 16712130743) (lf 936849886690279432) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980732527781374738436) (lf 1026940571136852058) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957909018) (lf 116561923440716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332689952801) (lf 1144040757645852736) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162391) (lf 7305676342096147333132) (lf 3162391) (lf 3162391))) (node (node (lf 981871590588432522) (lf 981868287690752024) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 581701) (lf 4295442476) (lf 581701) (lf 581701)) (node (lf 9076870068535266164902) (lf 9150621005030519259220) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195211) (lf 7010483406417541988374) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 981868290979348504) (lf 7305766427282834440228) (lf 2483200005)) (node (lf 1035927981061849222) (lf 119852807700508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583965261) (lf 1144014369366474806) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913489) (lf 5460866824533992112136) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302667) (lf 981884783653765174) (lf 1044949475108126800) (lf 1302667)) (node (lf 12282388627) (lf 1144050653250650140) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961242) (lf 1117012562409111610) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007675) (lf 8781541966586139164680) (lf 1007675) (lf 1007675))) (node (node (lf 84023517546408279848181766) (lf 1144050654123114616) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 139650796011678) (lf 139652204838996) (lf 139650796011678) (lf 139650796011678)) (node (lf 15369789635) (lf 1053954470104973388) (lf 15369789635) (lf 15369789635)) (node (lf 3211553) (lf 8560181039900245147660) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 8855392002071987912728) (lf 2080595991) (lf 2080595991)) (node (lf 663561) (lf 954875276826345516) (lf 663561) (lf 663561)) (node (lf 136905372803301) (lf 1053967664244621398) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178845) (lf 999900282413105174) (lf 3178845) (lf 3178845)))) (node (node (node (lf 581639) (lf 123154631229468) (lf 1071957877524906022) (lf 581639)) (node (lf 59926672416811) (lf 954875276826345500) (lf 59926672416811) (lf 59926672416811)) (node (lf 1080987069898653840) (lf 1080963973643943990) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132506722107568) (lf 7674512142180183867400) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 3288473609) (lf 9060401216) (lf 8560181070686570725444) (lf 3288473609)) (node (lf 11437260579116744491030) (lf 12214337590) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321693) (lf 1144050653250650170) (lf 6510321693) (lf 6510321693)) (node (lf 140204243140798) (lf 8191020978444014092300) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1677910025) (lf 100065759117336) (lf 1677910025) (lf 1677910025)) (node (lf 15235326147) (lf 125359358771296) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 9150611993433217990732) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375405) (lf 7674539170375017906196) (lf 3375405) (lf 3375405))) (node (node (lf 8191210140627843104918) (lf 8855464059666025971736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 129206509461699) (lf 1080980466318344236) (lf 129206509461699) (lf 129206509461699)) (node (lf 130857656139978) (lf 9371954915616207143002) (lf 130857656139978) (lf 130857656139978)) (node (lf 3162479) (lf 7305631313796454940698) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 8560181047596826542106) (lf 155659)) (node (lf 2886000675) (lf 17046683676) (lf 2886000675) (lf 2886000675)) (node (lf 114362968260804) (lf 1117018059967332396) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826438324303) (lf 9371999957110039068772) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1400971) (lf 14630469643) (lf 882806693846089776) (lf 1400971)) (node (lf 11879702695) (lf 125351037157404) (lf 11879702695) (lf 11879702695)) (node (lf 14295793812) (lf 112155286831162) (lf 14295793812) (lf 14295793812)) (node (lf 8523817079) (lf 7674566185375712411656) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 1144030862913814612) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 17046683706) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612367) (lf 1026940568519524416) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260685) (lf 7010483400919983849484) (lf 3260685) (lf 3260685))) (node (node (lf 828750302635262088) (lf 1026904284635430936) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1026932878448541828) (lf 100059450884140) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608413863) (lf 9371927890719907987540) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375425) (lf 8560172037099036901396) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 83571943637016) (lf 8560226086891635212320) (lf 1597579)) (node (lf 15369281669) (lf 954863182198259740) (lf 15369281669) (lf 15369281669)) (node (lf 14027448523) (lf 1035927976698921014) (lf 14027448523) (lf 14027448523)) (node (lf 140203773485263) (lf 891797396467007514) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 253963) (lf 17046790270) (lf 909831590682116158) (lf 253963)) (node (lf 11216124835161333678096) (lf 1144037459110920220) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 991317) (lf 1035944469373550650) (lf 991317) (lf 991317)) (node (lf 1144050661371723958) (lf 7231979435594699227144) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 117108257235091) (lf 1026943869671735392) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356244535) (lf 125358016593996) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025113761) (lf 954875276960628812) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293463) (lf 7305703363693911605260) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 954846689523925016) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047094343) (lf 128649974464556) (lf 7047094343) (lf 7047094343)) (node (lf 66527500755045) (lf 9150666041026793046100) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457357) (lf 6493992586751244533782) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 1116976279532273688) (lf 828755801064947750) (lf 11074084997)) (node (lf 58827831877675) (lf 136347495383068) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901350691461298487312) (lf 9150503894947532996662) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13577312605488510992464) (lf 6051162634893771505672) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1433735) (lf 9328656442) (lf 7674728344649111994430) (lf 1433735)) (node (lf 1466533) (lf 13690830892) (lf 1466533) (lf 1466533)) (node (lf 122610245001371) (lf 1144037459110920250) (lf 122610245001371) (lf 122610245001371)) (node (lf 1711434936395595868) (lf 5682263784414951669772) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 100615985488019) (lf 83567178907672) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356162593) (lf 15435874390) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 8412697194487219961932) (lf 15504007331) (lf 15504007331)) (node (lf 3227941) (lf 5903633724897170210836) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 1008889885857857560) (lf 6375596055) (lf 6375596055)) (node (lf 58829174317131) (lf 1026932871938015276) (lf 58829174317131) (lf 58829174317131)) (node (lf 136355080093924) (lf 1053968763756265558) (lf 136355080093924) (lf 136355080093924)) (node (lf 3514795) (lf 7674701301061115166742) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 136347495137287) (lf 7305793449980110340134) (lf 1630343)) (node (lf 59926403915789) (lf 1026932871938015260) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 8412697182392592056374) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 6051207670890045292552) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 126453166161984) (lf 8560289157077627813956) (lf 5436219409)) (node (lf 101717107957927) (lf 119858981978166) (lf 101717107957927) (lf 101717107957927)) (node (lf 105180088500219139439820828) (lf 1026932871938015296) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3219847) (lf 5903633720499123699724) (lf 3219847) (lf 3219847))) (node (node (lf 2214797321) (lf 116558433779736) (lf 2214797321) (lf 2214797321)) (node (lf 14161633475) (lf 136354475212896) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 9150639015030982262860) (lf 125909249589412) (lf 125909249589412)) (node (lf 3211569) (lf 7010483405318030360596) (lf 3211569) (lf 3211569))) (node (node (lf 53328528777241) (lf 9150638986443679940632) (lf 53328528777241) (lf 53328528777241)) (node (lf 8634004080183119200394) (lf 125351037157420) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071985919098699946) (lf 9150621008329054142554) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3375473) (lf 6494019610548032061466) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548899) (lf 3441021) (lf 855785095008075808) (lf 548899)) (node (lf 15235063971) (lf 112155286667292) (lf 15235063971) (lf 15235063971)) (node (lf 114362968211596) (lf 1080992560946429996) (lf 114362968211596) (lf 114362968211596)) (node (lf 132507192090855) (lf 9150666050922397696102) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 42334217805837) (lf 15033171979) (lf 7305766433879904206896) (lf 42334217805837)) (node (lf 12819226795) (lf 139646433148956) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 123151745286202) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 828753600028393480) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 126452897726550) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 14630469696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1144037465621479582) (lf 1026943867054456896) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244303) (lf 7674566187574735667212) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 819738698957897752) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6912925767) (lf 981884780365135916) (lf 6912925767) (lf 6912925767)) (node (lf 135805726941383) (lf 9150593983432754987092) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506497) (lf 8781541973183208931348) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 10200743947) (lf 7010528450110397169700) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1026920777309929500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893198023) (lf 954863182198341686) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762366017742) (lf 855780694075883568) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 647199) (lf 9328656428) (lf 891820490707484740) (lf 647199)) (node (lf 131953275027600) (lf 1144039658134208540) (lf 131953275027600) (lf 131953275027600)) (node (lf 794649) (lf 123151745466426) (lf 794649) (lf 794649)) (node (lf 16712122600) (lf 8560145008904202862600) (lf 16712122600) (lf 16712122600))) (node (node (lf 14295441557) (lf 1053967666459263076) (lf 14295441557) (lf 14295441557)) (node (lf 69823216705591) (lf 139651667968076) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709957996704) (lf 8486457149184428113996) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244315) (lf 7231979437793722482700) (lf 3244315) (lf 3244315))) (node (node (lf 10478164982626875818004) (lf 1143997876692058136) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7047012361) (lf 112155286831148) (lf 7047012361) (lf 7047012361)) (node (lf 8121032807) (lf 1053962166686400598) (lf 8121032807) (lf 8121032807)) (node (lf 3375445) (lf 6494019608349008805910) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 9328492572) (lf 8560081975002093977638) (lf 13221601413)) (node (lf 129204361715875) (lf 5771886620) (lf 129204361715875) (lf 129204361715875)) (node (lf 132506252353741) (lf 8265096208204882935862) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 7305541231908302716936) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1695919) (lf 126453166161978) (lf 8560181067388035842110) (lf 1695919)) (node (lf 1515669) (lf 15033172012) (lf 1515669) (lf 1515669)) (node (lf 120410617757850) (lf 1144039658134208570) (lf 120410617757850) (lf 120410617757850)) (node (lf 14093884496544902529086) (lf 6272559594774731063308) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 819742003801809030) (lf 981868287690506264) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 175926222913568) (lf 17046683734) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 9150566957436944203852) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 7305586274501646270484) (lf 3227943) (lf 3227943))) (node (node (lf 12819112095) (lf 1116976278525362200) (lf 12819112095) (lf 12819112095)) (node (lf 99740291233317385855918090) (lf 1117004865827602476) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 1117021358502264918) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457381) (lf 8560172038198548529174) (lf 3457381) (lf 3457381)))) (node (node (node (lf 684626317392527492) (lf 1138732) (lf 7010555475006696325162) (lf 684626317392527492)) (node (lf 1433647) (lf 1144026463994478620) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 8412724203990356328502) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 7231799291609604079624) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 954875280517398604) (lf 8560226107782356140102) (lf 14026940557)) (node (lf 135802505339063) (lf 128655075131446) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701911) (lf 981901273039798336) (lf 69825498701911) (lf 69825498701911)) (node (lf 3350935) (lf 7305586270103599759372) (lf 3350935) (lf 3350935))) (node (node (lf 88520954929289) (lf 125354526933016) (lf 88520954929289) (lf 88520954929289)) (node (lf 6778626117) (lf 131956697071716) (lf 6778626117) (lf 6778626117)) (node (lf 61029942616103) (lf 981901273039814740) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359031) (lf 8560009907512451268628) (lf 3359031) (lf 3359031))) (node (node (lf 87046200935750735069642768) (lf 475164) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1679437) (lf 139646433148972) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 9372026973210245202010) (lf 7315742765) (lf 7315742765)) (node (lf 3539313) (lf 7305703371390492999706) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 7674701306558673305632) (lf 1204357)) (node (lf 12013887651) (lf 123151745122332) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 1144046255204073516) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735783) (lf 9372063014101892137072) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 79174300680324) (lf 15704612970) (lf 7305793455477668479024) (lf 79174300680324)) (node (lf 16040583343) (lf 1080983764853276700) (lf 16040583343) (lf 16040583343)) (node (lf 5839167513) (lf 136347495432250) (lf 5839167513) (lf 5839167513)) (node (lf 7986798647) (lf 828759097586614280) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 136348770959446) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 15704342592) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 1080989262411497536) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 7305658327697637818380) (lf 3178773) (lf 3178773))) (node (node (lf 86871821664394) (lf 9150404799263056248856) (lf 86871821664394) (lf 86871821664394)) (node (lf 126457193447558) (lf 1053942375476805676) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266394310) (lf 9150611997831264501844) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227975) (lf 7305604289999667413014) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 83572212318232) (lf 7305703376888051138596) (lf 4630585349)) (node (lf 127005875298467) (lf 4295442460) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 1026920777310011446) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762097385646) (lf 891817187676307518) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1187975) (lf 131950724382764) (lf 999907981276201030) (lf 1187975)) (node (lf 1499315) (lf 1117021358502264860) (lf 1499315) (lf 1499315)) (node (lf 51133398212635) (lf 1026940568519524410) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712007864) (lf 8560172030501967134728) (lf 16712007864) (lf 16712007864))) (node (node (lf 47832447000599) (lf 1080992562758418538) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200551833775) (lf 125358553464916) (lf 140200551833775) (lf 140200551833775)) (node (lf 7181475939) (lf 9371900864724097204300) (lf 7181475939) (lf 7181475939)) (node (lf 3375389) (lf 8560172032700990390284) (lf 3375389) (lf 3375389))) (node (node (lf 2214846491) (lf 954846689658306584) (lf 2214846491) (lf 2214846491)) (node (lf 860229) (lf 128649974513708) (lf 860229) (lf 860229)) (node (lf 8121098345) (lf 1053965465221333078) (lf 8121098345) (lf 8121098345)) (node (lf 3359067) (lf 7305703369191469744150) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 112159514787868) (lf 909828290939273254) (lf 1105927)) (node (lf 128654337392778) (lf 126450682822684) (lf 128654337392778) (lf 128654337392778)) (node (lf 1080987069898670284) (lf 981884780365398070) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507124957392) (lf 6493920521460625080328) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 2214731789) (lf 136348770959418) (lf 8781587032269226901566) (lf 2214731789)) (node (lf 1499191) (lf 16107044908) (lf 1499191) (lf 1499191)) (node (lf 6241869901) (lf 1117021358502264890) (lf 6241869901) (lf 6241869901)) (node (lf 140204310388927) (lf 7231790286609372577804) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 13745439023113) (lf 1080947480969052184) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 128657491050586) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304034852) (lf 8634085144969901506636) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195179) (lf 828747003763834900) (lf 3195179) (lf 3195179))) (node (node (lf 14966579355) (lf 8412724187497681911832) (lf 14966579355) (lf 14966579355)) (node (lf 129206509478091) (lf 1008922871206674476) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962059) (lf 8412724223781565628506) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359083) (lf 6272613645666841002010) (lf 3359083) (lf 3359083)))) (node (node (node (lf 83572548509830) (lf 1138746) (lf 1044936280029069354) (lf 83572548509830)) (node (lf 7449485359) (lf 1026937269984591900) (lf 7449485359) (lf 7449485359)) (node (lf 6241820741) (lf 8634103147273783115830) (lf 6241820741) (lf 6241820741)) (node (lf 1859795) (lf 8559964864919107715080) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 1080976070084001868) (lf 8781587038866296668234) (lf 11879587985)) (node (lf 105015642841255) (lf 524346) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364418639) (lf 1117009263874179136) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 828747003226963980) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349909) (lf 136349643374616) (lf 101715631349909) (lf 101715631349909)) (node (lf 125907840311491) (lf 131956831289446) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 1053958868151484500) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391803) (lf 6494019607249497178132) (lf 3391803) (lf 3391803))) (node (node (lf 88521290481808) (lf 704540) (lf 88521290481808) (lf 88521290481808)) (node (lf 44535388872717) (lf 1080983764853276716) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 9371972933313251541088) (lf 7315693645) (lf 7315693645)) (node (lf 3252619) (lf 7231979445490303877146) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 8560172040397571784730) (lf 286725)) (node (lf 1335331) (lf 15704342556) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 1117015860944044076) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574827) (lf 9150621013826612281444) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 614411) (lf 14228217940) (lf 8781541985277836836906) (lf 614411)) (node (lf 7449468967) (lf 1144030862041055260) (lf 7449468967) (lf 7449468967)) (node (lf 14295908500) (lf 9150666024534118629430) (lf 14295908500) (lf 14295908500)) (node (lf 958565) (lf 828750301493461000) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 1026937272601968724) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 15704342586) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195679) (lf 136347495612480) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178765) (lf 7674539165976971395084) (lf 3178765) (lf 3178765))) (node (node (lf 828750302635278484) (lf 83568655433752) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 125908377182341) (lf 136355548954736) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777095) (lf 8634058127770183745620) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277119) (lf 8191210134026410508308) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 3539327) (lf 8560172043696106668064) (lf 1597575)) (node (lf 1315075282931302404) (lf 100059450884124) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6375989319) (lf 981884780365168694) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485287) (lf 792710508083281932) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 253969) (lf 16643981323) (lf 8781695110963702595632) (lf 253969)) (node (lf 62126769446929) (lf 1053965465221333020) (lf 62126769446929) (lf 62126769446929)) (node (lf 8120885273) (lf 116554004594746) (lf 8120885273) (lf 8120885273)) (node (lf 17114783975) (lf 999900281473581064) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981044251920580612) (lf 1053962168901124186) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104751532957843482) (lf 13690912844) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321697) (lf 1117021358502264896) (lf 6510321697) (lf 6510321697)) (node (lf 3211543) (lf 7453250294686092181516) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 1026904284635545624) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047012421) (lf 112155286781996) (lf 7047012421) (lf 7047012421)) (node (lf 9076870067985174806694) (lf 8855491114249139077204) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244363) (lf 7305631311597431685142) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 1008889888475185176) (lf 8191210142822503530532) (lf 4630683653)) (node (lf 1035927981531652230) (lf 123151745237020) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192781) (lf 7822338321638029361206) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 5534653800828964536328) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433739) (lf 1080963973643681803) (lf 1044957171689521246) (lf 1433739)) (node (lf 1515699) (lf 12214255660) (lf 1515699) (lf 1515699)) (node (lf 104576584816600607743361050) (lf 1144034160575987770) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007725) (lf 8560226073697495678984) (lf 1007725) (lf 1007725))) (node (node (lf 84023517546408279781031942) (lf 10200776728) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 139650795946142) (lf 14630469718) (lf 139650795946142) (lf 139650795946142)) (node (lf 15369789603) (lf 1080976068271849548) (lf 15369789603) (lf 15369789603)) (node (lf 3244321) (lf 8781541968785162420236) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 9150539907251877609496) (lf 4228112411) (lf 4228112411)) (node (lf 7047094281) (lf 112155958018092) (lf 7047094281) (lf 7047094281)) (node (lf 1117024664621465828) (lf 1080989262411497558) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277151) (lf 1044936278686892054) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122439) (lf 125353654517788) (lf 7231979452087373643814) (lf 1122439)) (node (lf 24741897609229) (lf 112155958018076) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1116992771199778870) (lf 1728595) (lf 1728595)) (node (lf 1007735) (lf 8191020976244990836744) (lf 1007735) (lf 1007735))) (node (node (lf 5435957257) (lf 9328836672) (lf 8781541999571487998020) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 112162400469046) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820749) (lf 954875276826345536) (lf 6241820749) (lf 6241820749)) (node (lf 140203706269886) (lf 8559955859918876213260) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 18143619751945) (lf 10201022488) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624729795) (lf 126458870415456) (lf 13624729795) (lf 13624729795)) (node (lf 127558718603460) (lf 9371972922318135263308) (lf 127558718603460) (lf 127558718603460)) (node (lf 3391789) (lf 6272613642368306118676) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 9150611964845915668504) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 1117009263874179116) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857656139946) (lf 8634103167064992415834) (lf 130857656139946) (lf 130857656139946)) (node (lf 3285391) (lf 7453205266386399789082) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3375485) (lf 828753601639006240) (lf 286731)) (node (lf 11208532131) (lf 100059182366748) (lf 11208532131) (lf 11208532131)) (node (lf 936861435992506508) (lf 1144039658134208556) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110620845065368920025317422) (lf 9150666049822886068324) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1663115) (lf 14630871130) (lf 936849889374634032) (lf 1663115)) (node (lf 12819243183) (lf 128649974693916) (lf 12819243183) (lf 12819243183)) (node (lf 6376054855) (lf 116553870213178) (lf 6376054855) (lf 6376054855)) (node (lf 8121147495) (lf 8560009900915381501960) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 123154362794070) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 13690830912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699612319) (lf 1080983764853276736) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293453) (lf 7231844329804901122060) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1053925882802307096) (lf 1269787) (lf 1269787)) (node (lf 1026937276495052932) (lf 100059853537324) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526599) (lf 8412724220483030745172) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408193) (lf 7674737328758622568468) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 83572212072472) (lf 828753601907441700) (lf 1335443)) (node (lf 125355399856260) (lf 100061329932316) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448519) (lf 1080963973643714614) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485231) (lf 855771897982861344) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 385035) (lf 3892674567) (lf 936853188446388286) (lf 385035)) (node (lf 11879694480) (lf 1053967664244621340) (lf 11879694480) (lf 11879694480)) (node (lf 696345) (lf 1117009263874179130) (lf 696345) (lf 696345)) (node (lf 2039929) (lf 7305766411889671651336) (lf 2039929) (lf 2039929))) (node (node (lf 14295408787) (lf 1080987065200279648) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244527) (lf 126457528238156) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101313232) (lf 8043735291414593568844) (lf 15101313232) (lf 15101313232)) (node (lf 3326231) (lf 8560081960708442816524) (lf 3326231) (lf 3326231))) (node (node (lf 18143888187405) (lf 83568655597592) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436399625) (lf 131948912001068) (lf 5436399625) (lf 5436399625)) (node (lf 7047274597) (lf 1008926169741606998) (lf 7047274597) (lf 7047274597)) (node (lf 3490125) (lf 7305649325995941199894) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 1105948) (lf 7453250308979743342630) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 139646432919580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085573325) (lf 9371864823832450269238) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510992432) (lf 6272523563778688778248) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1695879) (lf 112159514787898) (lf 8560172060188781084734) (lf 1695879)) (node (lf 1466517) (lf 14227767340) (lf 1466517) (lf 1466517)) (node (lf 122060489244874) (lf 1053967664244621370) (lf 122060489244874) (lf 122060489244874)) (node (lf 2089087) (lf 5903624713299868942348) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 918817891967795224) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 175926223028272) (lf 15704342614) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 8486484170782192386124) (lf 15772442819) (lf 15772442819)) (node (lf 3309861) (lf 6493929535256949604372) (lf 3309861) (lf 3309861))) (node (node (lf 6375858207) (lf 1026904284635775000) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 1035940071326973996) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355549880550) (lf 1080990361923141718) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375461) (lf 8191210135125922136086) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122313) (lf 136348502523932) (lf 7674737338654227218470) (lf 1122313)) (node (lf 11068532859376786292772) (lf 1053954470104891420) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698586323) (lf 8855419040162426601526) (lf 14698586323) (lf 14698586323)) (node (lf 1007715) (lf 6493929528659879837704) (lf 1007715) (lf 1007715))) (node (node (lf 9731940489) (lf 128652189450304) (lf 7674755370644922777670) (lf 9731940489)) (node (lf 101717107957911) (lf 123157516910646) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 1053954470104891456) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 6051207673089068548108) (lf 3227907) (lf 3227907))) (node (node (lf 88520954929301) (lf 10201251864) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235375299) (lf 139653010145376) (lf 15235375299) (lf 15235375299)) (node (lf 127558718357668) (lf 9371999943915899535436) (lf 127558718357668) (lf 127558718357668)) (node (lf 3244337) (lf 7231844334202947633172) (lf 3244337) (lf 3244337))) (node (node (lf 35736342732817) (lf 9150666008041444212760) (lf 35736342732817) (lf 35736342732817)) (node (lf 8634058124478226456714) (lf 128649974693932) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7584194667) (lf 9371981937213971415130) (lf 7584194667) (lf 7584194667)) (node (lf 3408241) (lf 7010528444612839030810) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 882806692772347936) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 116553870049308) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 1117021358502264876) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 9372063008604333998182) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 80999653353768227677749252) (lf 15301959780) (lf 8191210149419573297200) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 1008926169741606940) (lf 16040452267) (lf 16040452267)) (node (lf 6510272597) (lf 125351036977210) (lf 6510272597) (lf 6510272597)) (node (lf 8523800663) (lf 7305658325498614562824) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 128652189450326) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 15033172032) (lf 12416639129) (lf 12416639129)) (node (lf 9371954918371161129118) (lf 1117015860944044096) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260687) (lf 7010501415318493364236) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 819738699360550936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821735768159698950) (lf 1008906378532012076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 9371954912317672259668) (lf 135805726941351) (lf 135805726941351)) (node (lf 3522881) (lf 5903651740395191353366) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 10201686040) (lf 7305676355290286866468) (lf 872488965)) (node (lf 10847144912193109417990) (lf 1080963973643681820) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14966972619) (lf 100061330014262) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762366017710) (lf 936845487368699952) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 647215) (lf 119856096297004) (lf 936856486981271620) (lf 647215)) (node (lf 131953275027600) (lf 1117019159478976540) (lf 131953275027600) (lf 131953275027600)) (node (lf 8120967193) (lf 136347495612474) (lf 8120967193) (lf 8120967193)) (node (lf 136905708339384) (lf 8781505937789120135176) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14295408773) (lf 1080989264223535204) (lf 14295408773) (lf 14295408773)) (node (lf 96111964126363120197550110) (lf 14227783764) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101198496) (lf 8634031101774372962380) (lf 15101198496) (lf 15101198496)) (node (lf 3277083) (lf 7305766414088694906892) (lf 3277083) (lf 3277083))) (node (node (lf 10478164982626875817996) (lf 918817892639277080) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 663621) (lf 123151745286188) (lf 663621) (lf 663621)) (node (lf 66528037642341) (lf 1117012562409111638) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391829) (lf 7453250300183650320406) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 100064886702108) (lf 855785095410728998) (lf 11074183301)) (node (lf 95668988559498) (lf 119852807749660) (lf 95668988559498) (lf 95668988559498)) (node (lf 123709085556881) (lf 8412670160794827784246) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 5534689829625983565832) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7600842271574581133446) (lf 128652189450298) (lf 8781541996272953114686) (lf 7600842271574581133446)) (node (lf 12416491669) (lf 15301640236) (lf 12416491669) (lf 12416491669)) (node (lf 999919527894007962) (lf 1117019159478976570) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 14093884496544902398014) (lf 6493920523659648335884) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 819742003734659206) (lf 1026904284635299864) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1597507) (lf 123159932829786) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 9371927886321861476428) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260711) (lf 8559964871516177481748) (lf 3260711) (lf 3260711))) (node (node (lf 14966595743) (lf 1143997876692238360) (lf 14966595743) (lf 14966595743)) (node (lf 99740291233317385788735498) (lf 1144026463994478636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609034) (lf 1144042956669141078) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408231) (lf 7674737329858134196246) (lf 3408231) (lf 3408231)))) (node (node (node (lf 684626317392527492) (lf 12214255627) (lf 7305703380186586021930) (lf 684626317392527492)) (node (lf 3288719403) (lf 116554004594716) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 8486511180285328752694) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 7305586267904576503816) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 981896878281670732) (lf 8781587036667273412678) (lf 10805715081)) (node (lf 101717107859607) (lf 131953610063926) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909938767) (lf 1008922871206674496) (lf 52232909938767) (lf 52232909938767)) (node (lf 3449251) (lf 5903651734897633214476) (lf 3449251) (lf 3449251))) (node (node (lf 101715631349911) (lf 126454038577176) (lf 101715631349911) (lf 101715631349911)) (node (lf 6778691653) (lf 136354743648356) (lf 6778691653) (lf 6778691653)) (node (lf 57731273252903) (lf 1008922871206690900) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 6272631656766815633428) (lf 3408183) (lf 3408183))) (node (node (lf 87046201075363972919787536) (lf 524316) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388921925) (lf 1008926169741606956) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194661) (lf 9372063002007264231514) (lf 7584194661) (lf 7584194661)) (node (lf 3359091) (lf 8560081968405024210970) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 8191210140623480274976) (lf 1335429)) (node (lf 15235113123) (lf 125351036813340) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 1144050653250650156) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058063) (lf 666609718516678668) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 918813498284261508) (lf 16107044871) (lf 7674737344151785357360) (lf 918813498284261508)) (node (lf 1450033) (lf 1117012562409111580) (lf 1450033) (lf 1450033)) (node (lf 794711) (lf 981896874993221690) (lf 794711) (lf 794711)) (node (lf 7986667575) (lf 855785093397463048) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 139646433148939) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475160) (lf 16107044928) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510338141) (lf 1117018059967332416) (lf 6510338141) (lf 6510338141)) (node (lf 3195157) (lf 6494019602851450667020) (lf 3195157) (lf 3195157))) (node (node (lf 981871590588432522) (lf 9371765728147973521432) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 126457663250566) (lf 1080963973643681836) (lf 126457663250566) (lf 126457663250566)) (node (lf 9076870068535266394278) (lf 9371972926716181774420) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260743) (lf 8191048005539336503318) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 918817896196046872) (lf 8560081973902582349860) (lf 1409392645)) (node (lf 127005875364007) (lf 112155286781980) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040845519) (lf 1035927976698970166) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 999903578733396030) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302673) (lf 136348770959404) (lf 1044943977549987910) (lf 1302673)) (node (lf 1466531) (lf 1144042956669141020) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 1035947767908483130) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040507) (lf 7674737322161552801800) (lf 1040507) (lf 1040507))) (node (node (lf 84022336846697872777953286) (lf 1117021359777448042) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551833759) (lf 128657088397396) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181492323) (lf 981896874993303628) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 7453376395475658784780) (lf 3490077) (lf 3490077))) (node (node (lf 2214846487) (lf 8043735262827291246616) (lf 2214846487) (lf 2214846487)) (node (lf 565257) (lf 131948912050220) (lf 565257) (lf 565257)) (node (lf 132506789404901) (lf 1080987063388209238) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391835) (lf 8781442895090918227990) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 116557561364508) (lf 936849888703545382) (lf 73735)) (node (lf 1053937981793255562) (lf 131948912050204) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1008921229322190992) (lf 1008906378532274230) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507124957360) (lf 828743704423596040) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 3288473613) (lf 139647305891898) (lf 8781695118660283990078) (lf 3288473613)) (node (lf 34638307680295) (lf 16643981356) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869853) (lf 1144042956669141050) (lf 6241869853) (lf 6241869853)) (node (lf 140203773386943) (lf 7305577262904345001996) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1677910037) (lf 1116976278524887064) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 131956025983066) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425541) (lf 9150593979034708475980) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244331) (lf 7010456383720266088468) (lf 3244331) (lf 3244331))) (node (node (lf 12819095703) (lf 9150593950447406153752) (lf 12819095703) (lf 12819095703)) (node (lf 120410282221763) (lf 1026937269984591916) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962027) (lf 8486511200076538052698) (lf 131407411962027) (lf 131407411962027)) (node (lf 3391851) (lf 828750302701420570) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1138699) (lf 524299) (lf 7231979454286396899370) (lf 1138699)) (node (lf 3154468903) (lf 1035944469373550620) (lf 3154468903) (lf 3154468903)) (node (lf 5704818709) (lf 9150611981338590085174) (lf 5704818709) (lf 5704818709)) (node (lf 1859763) (lf 5903651732698609958920) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 1117004867103031372) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841239) (lf 13690830906) (lf 105015642841239) (lf 105015642841239)) (node (lf 105784551419033653416149022) (lf 1144030862041055296) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211529) (lf 7010456379322219577356) (lf 3211529) (lf 3211529))) (node (node (lf 101715094446217) (lf 139648178307096) (lf 101715094446217) (lf 101715094446217)) (node (lf 125908377182403) (lf 136354877866086) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777123) (lf 1080980466318360660) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473723) (lf 7010555462912068419604) (lf 3473723) (lf 3473723))) (node (node (lf 123156108132504) (lf 14630469660) (lf 123156108132504) (lf 123156108132504)) (node (lf 100344827939109294114947140) (lf 1144034160575987756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 9150621011627589025888) (lf 7315693613) (lf 7315693613)) (node (lf 3375481) (lf 7305766421785276301338) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 7453376403172240179226) (lf 548869)) (node (lf 2617548835) (lf 16107044892) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 1053967664244621356) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574823) (lf 8855491123045232099428) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155211) (lf 1106006) (lf 7674755355251759988778) (lf 1155211)) (node (lf 7449600047) (lf 119852807929884) (lf 7449600047) (lf 7449600047)) (node (lf 117112082825364) (lf 9372026953419035902006) (lf 117112082825364) (lf 117112082825364)) (node (lf 958549) (lf 7010483398720960593928) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 1080980468130512980) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 16107044922) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202833862863) (lf 139646433148992) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195149) (lf 6272613637970259607564) (lf 3195149) (lf 3195149))) (node (node (lf 828746454143238280) (lf 981868287690637336) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1026937276964839618) (lf 139654083887216) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407277777063) (lf 8855419056655101018196) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309887) (lf 8560145015501272629268) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204363) (lf 9328361479) (lf 7674737335355692335136) (lf 1204363)) (node (lf 10773348923200854310916) (lf 100059853537308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449731143) (lf 1008906378532044854) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994831) (lf 792710508485935116) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 385041) (lf 16644137080) (lf 882809992917844030) (lf 385041)) (node (lf 11215908654132681342992) (lf 1080987063388209180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 794709) (lf 981901273039798330) (lf 794709) (lf 794709)) (node (lf 17114783927) (lf 1044936277747367944) (lf 17114783927) (lf 17114783927))) (node (node (lf 10182981046451145187332) (lf 1117012563415990362) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11585104749883086422042) (lf 119860458373196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332555735073) (lf 1117024657037197376) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227927) (lf 8560054939110678544396) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 1116976278525132824) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294601) (lf 119852807700524) (lf 4765294601) (lf 4765294601)) (node (lf 1908841) (lf 9150639019429028773972) (lf 1908841) (lf 1908841)) (node (lf 3342667) (lf 8560009908611962896406) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 1008889888743620632) (lf 8560145024297365651492) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 128649974464540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7584096337) (lf 918834385313693750) (lf 7584096337) (lf 7584096337)) (node (lf 62129856716849) (lf 5682227753418909384712) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695883) (lf 1080963975456096310) (lf 1071984267011932264) (lf 1695883)) (node (lf 12416606373) (lf 475180) (lf 12416606373) (lf 12416606373)) (node (lf 122610245066955) (lf 1053965465221333050) (lf 122610245066955) (lf 122610245066955)) (node (lf 958557) (lf 8781587002582412951560) (lf 958557) (lf 958557))) (node (node (lf 100615582834835) (lf 83565836730392) (lf 100615582834835) (lf 100615582834835)) (node (lf 1144019320927797406) (lf 15033172054) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15772475619) (lf 1117004865827684428) (lf 15772475619) (lf 15772475619)) (node (lf 3277089) (lf 8560199054298754662412) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 9371900836136794882072) (lf 6375596059) (lf 6375596059)) (node (lf 860169) (lf 981896874993221676) (lf 860169) (lf 860169)) (node (lf 1117024664621465828) (lf 1117018059967332438) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3318163) (lf 7231979443291280621590) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 128652189450268) (lf 7305766428382346068006) (lf 1237127)) (node (lf 59926403964965) (lf 981896874993221660) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839167571) (lf 1144014369366655030) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 8559955857719852957704) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 119856096297024) (lf 8560226106682844512324) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 116560447045686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820701) (lf 981896874993221696) (lf 6241820701) (lf 6241820701)) (node (lf 1148553160883421374) (lf 8781316788803793485836) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214797333) (lf 10201071640) (lf 2214797333) (lf 2214797333)) (node (lf 14161600707) (lf 128657893703776) (lf 14161600707) (lf 14161600707)) (node (lf 127558718603428) (lf 9371981929517390020684) (lf 127558718603428) (lf 127558718603428)) (node (lf 3457325) (lf 6493974571253223391252) (lf 3457325) (lf 3457325))) (node (node (lf 35736342749213) (lf 8634112137980363456536) (lf 35736342749213) (lf 35736342749213)) (node (lf 129207314768067) (lf 1144030862041055276) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857655943338) (lf 8855464095949909688410) (lf 130857655943338) (lf 130857655943338)) (node (lf 3309935) (lf 7674566195271317061658) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548875) (lf 3391869) (lf 7305658338692754096160) (lf 548875)) (node (lf 11476967587) (lf 3892674588) (lf 11476967587) (lf 11476967587)) (node (lf 114362968260748) (lf 1080990361923141676) (lf 114362968260748) (lf 114362968260748)) (node (lf 110621361578709332299202606) (lf 9372063007504822370404) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1155085) (lf 15033171975) (lf 1044936280431722544) (lf 1155085)) (node (lf 16040468655) (lf 131948912230428) (lf 16040468655) (lf 16040468655)) (node (lf 6376054807) (lf 5771886650) (lf 6376054807) (lf 6376054807)) (node (lf 8121147479) (lf 6272631650169745866760) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 123154631229526) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 14227767360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1144037465621479630) (lf 1117012562409111616) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162383) (lf 7305631306099873546252) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 1080947480969183256) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670172895966150788) (lf 918834384642424876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526567) (lf 8634085149367948017748) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440961) (lf 8191246162823429537812) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 10200743943) (lf 7305658340891777351716) (lf 1597587)) (node (lf 1368103) (lf 981884780365135900) (lf 1368103) (lf 1368103)) (node (lf 14966989007) (lf 1116992771199549494) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452495) (lf 855775196517744678) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647179) (lf 3892674571) (lf 999903583229689918) (lf 647179)) (node (lf 16107577518) (lf 1080989262411497500) (lf 16107577518) (lf 16107577518)) (node (lf 8120868889) (lf 1144030862041055290) (lf 8120868889) (lf 8120868889)) (node (lf 1693419988264583272) (lf 7674701293364533772296) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10268876933) (lf 1117015861950873696) (lf 10268876933) (lf 10268876933)) (node (lf 69823350956091) (lf 131955086458956) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101313184) (lf 8265096220299510841420) (lf 15101313184) (lf 15101313184)) (node (lf 3162395) (lf 855785093665898508) (lf 3162395) (lf 3162395))) (node (node (lf 51129505521685) (lf 1026904284635594776) (lf 51129505521685) (lf 51129505521685)) (node (lf 860231) (lf 136347495383084) (lf 860231) (lf 860231)) (node (lf 66528037642343) (lf 1026940568519524438) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211601) (lf 828753600967917590) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 229387) (lf 828759099599880230) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 112155286831132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132505178595533) (lf 954863182332723254) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510795824) (lf 6493884492663606050824) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1433759) (lf 119856096297018) (lf 7674737351848366751806) (lf 1433759)) (node (lf 12013838485) (lf 704556) (lf 12013838485) (lf 12013838485)) (node (lf 122060489244826) (lf 1080989262411497530) (lf 122060489244826) (lf 122060489244826)) (node (lf 69826438225983) (lf 6051198665889813790732) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 711652314142883974) (lf 954846689523630104) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 175926223028256) (lf 16107044950) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 8634058123372137234508) (lf 15772442787) (lf 15772442787)) (node (lf 3162407) (lf 828744804740546580) (lf 3162407) (lf 3162407))) (node (node (lf 10805829787) (lf 1053925882802651160) (lf 10805829787) (lf 10805829787)) (node (lf 99739700883462732043010058) (lf 1053954470104891436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549880548) (lf 1144040757645852758) (lf 136355549880548) (lf 136355549880548)) (node (lf 3391845) (lf 7305793441184017317910) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9739988966106397196292) (lf 136348770959388) (lf 8560181054193896308774) (lf 9739988966106397196292)) (node (lf 11068532857727317475340) (lf 1080976068271767580) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916739) (lf 9150566945342316298294) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 828744803935240200) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 131950724382784) (lf 8560199086184591867974) (lf 10805715085)) (node (lf 105015777091751) (lf 125356540198966) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 1117004865827602496) (lf 53332690034775) (lf 53332690034775)) (node (lf 3252619) (lf 6272568601973985820684) (lf 3252619) (lf 3252619))) (node (node (lf 84122774184073) (lf 119856968712216) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 126459138850916) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 9150666036628746534988) (lf 1892455) (lf 1892455)) (node (lf 3260721) (lf 7305631310497920057364) (lf 3260721) (lf 3260721))) (node (node (lf 53330676293661) (lf 360476) (lf 53330676293661) (lf 53330676293661)) (node (lf 8634058123378647646346) (lf 131948912230444) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742821) (lf 9150639022727563657306) (lf 7315742821) (lf 7315742821)) (node (lf 3457393) (lf 7305676349792728727578) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 891813892027105312) (lf 1106053)) (node (lf 12013854883) (lf 5771722780) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 1144042956669141036) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090831) (lf 9150666053121420951658) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81000833945388945089052676) (lf 15435874315) (lf 8560145030894435418160) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 1026940568519524380) (lf 12819226791) (lf 12819226791)) (node (lf 712789) (lf 126450682822714) (lf 712789) (lf 712789)) (node (lf 8523800631) (lf 6494019600652427411464) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 131950455947350) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 15301640256) (lf 16711622839) (lf 16711622839)) (node (lf 1144037465621381278) (lf 1144037459110920256) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293455) (lf 8560027917512914272268) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 819738700836945944) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 113263053914246) (lf 1026920777309929516) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407143297191) (lf 8634103163766457532500) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 828747003898052630) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 83572212203544) (lf 8560054952304818077732) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 1116992771199516700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714443) (lf 981884780365217846) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 936845487771353136) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81605370723245044590002182) (lf 125353654517804) (lf 1044942878038360132) (lf 81605370723245044590002182)) (node (lf 16107577488) (lf 1144040757645852700) (lf 16107577488) (lf 16107577488)) (node (lf 991257) (lf 139646433148986) (lf 991257) (lf 991257)) (node (lf 16712122552) (lf 7305793433487435923464) (lf 16712122552) (lf 16712122552))) (node (node (lf 954846693886673028) (lf 1144039659006836836) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 96114251527134608588390430) (lf 119860995244116) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859683) (lf 8855392030659290234956) (lf 1859683) (lf 1859683)) (node (lf 3293467) (lf 8191210129628363997196) (lf 3293467) (lf 3293467))) (node (node (lf 10478164982626875768844) (lf 8412634115505134338072) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 7047094341) (lf 125351036977196) (lf 7047094341) (lf 7047094341)) (node (lf 7584161893) (lf 1026943867054456918) (lf 7584161893) (lf 7584161893)) (node (lf 3424597) (lf 8560054944608236683286) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 9328607260) (lf 882806693175001126) (lf 13221666949)) (node (lf 1053937981793255562) (lf 123151745286172) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132505178579089) (lf 9150539923744552026166) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 5682263782215928414216) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187857) (lf 131950724382778) (lf 8191291221909447508030) (lf 1187857)) (node (lf 1351829) (lf 15435874348) (lf 1351829) (lf 1351829)) (node (lf 6510321755) (lf 1144040757645852730) (lf 6510321755) (lf 6510321755)) (node (lf 14093884496544365527102) (lf 828743704692031500) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1253401) (lf 1035911484024258584) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 125358956118106) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 8412724216084984234060) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 6125012668180596998164) (lf 3309863) (lf 3309863))) (node (node (lf 10671579287) (lf 8265123213309972791320) (lf 10671579287) (lf 10671579287)) (node (lf 113813212455107) (lf 116554004594732) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176133265261609002) (lf 1117024657037197398) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424615) (lf 8560181045397803286550) (lf 3424615) (lf 3424615)))) (node (node (node (lf 79174032212100) (lf 12214951990) (lf 7453277332776530870314) (lf 79174032212100)) (node (lf 3288719399) (lf 981901273039798300) (lf 3288719399) (lf 3288719399)) (node (lf 981901281160872082) (lf 9150593966940080570422) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023635) (lf 7674521149379438624776) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 1026932874555457612) (lf 8560289158177139441734) (lf 11879456905)) (node (lf 135802102669479) (lf 136351656640566) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451415) (lf 1026937269984591936) (lf 69825364451415) (lf 69825364451415)) (node (lf 3482023) (lf 6125012663782550487052) (lf 3482023) (lf 3482023))) (node (node (lf 101715094462601) (lf 128653061865496) (lf 101715094462601) (lf 101715094462601)) (node (lf 55531042086981) (lf 139653278580836) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365639) (lf 1026937269984608340) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424567) (lf 6493992585651732906004) (lf 3424567) (lf 3424567))) (node (node (lf 123705863954585) (lf 13690830876) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535388921869) (lf 1026940568519524396) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194637) (lf 8855464099248444571744) (lf 7584194637) (lf 7584194637)) (node (lf 3391859) (lf 855785094605422618) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 8560145022098342395936) (lf 1597573)) (node (lf 8338730055520019054755) (lf 128649974349852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 100059853570102) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058031) (lf 666609718919331852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112159850864778) (lf 16107044875) (lf 8191246178216592326704) (lf 112159850864778)) (node (lf 62126769446959) (lf 1144034160575987740) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120967255) (lf 1053954470104891450) (lf 8120967255) (lf 8120967255)) (node (lf 17114800375) (lf 882806691161735176) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220629) (lf 139647305891926) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 16643981376) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338129) (lf 1144039658134208576) (lf 6510338129) (lf 6510338129)) (node (lf 3227925) (lf 828755799320117260) (lf 3227925) (lf 3227925))) (node (node (lf 119857371897994) (lf 83567179153432) (lf 119857371897994) (lf 119857371897994)) (node (lf 1035941177349128326) (lf 1116992771199516716) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8781695141208057757862) (lf 8634112170965712289876) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293511) (lf 6493974572352735019030) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 954846692946640920) (lf 1044936279626416164) (lf 2483134469)) (node (lf 819750800901554310) (lf 116553870163996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712209) (lf 1080963973643763766) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1044939575007182910) (lf 1974385) (lf 1974385))) (node (node (lf 1433745) (lf 139647305891884) (lf 1071965575314260038) (lf 1433745)) (node (lf 1466515) (lf 1117024657037197340) (lf 1466515) (lf 1466515)) (node (lf 50033349713947) (lf 1053962166686400570) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007723) (lf 8191246156226359771144) (lf 1007723) (lf 1007723))) (node (node (lf 84023517438318590189256710) (lf 1144042957541720170) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015575691422) (lf 131955623329876) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504023779) (lf 1008918473160179788) (lf 15504023779) (lf 15504023779)) (node (lf 3522845) (lf 7674737324360576057356) (lf 3522845) (lf 3522845))) (node (node (lf 4228128799) (lf 8265096191712208519192) (lf 4228128799) (lf 4228128799)) (node (lf 7046995977) (lf 136347495432236) (lf 7046995977) (lf 7046995977)) (node (lf 136904835916005) (lf 1117015860944044118) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473755) (lf 855785094336987158) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 9328836636) (lf 999900283486847014) (lf 188423)) (node (lf 26941055131685) (lf 136347495432220) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360118928) (lf 1026920777310191670) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1085498367650955440) (lf 7010429355525432049672) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5435957261) (lf 112159514787904) (lf 7674737355146901635140) (lf 5435957261)) (node (lf 34638307581975) (lf 17046683692) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321749) (lf 1117024657037197370) (lf 6510321749) (lf 6510321749)) (node (lf 140204243271902) (lf 7453151215494289850380) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 18143619768329) (lf 1143997876691763224) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624713411) (lf 136354072559706) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425509) (lf 8634103159368411021388) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309867) (lf 7231817312605183361044) (lf 3309867) (lf 3309867))) (node (node (lf 14966579351) (lf 9371954879332323426328) (lf 14966579351) (lf 14966579351)) (node (lf 129206375243971) (lf 1035944469373550636) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411765419) (lf 8634085152666482901082) (lf 131407411765419) (lf 131407411765419)) (node (lf 3441003) (lf 7010483408616565243930) (lf 3441003) (lf 3441003)))) (node (node (node (lf 106507) (lf 1138752) (lf 7305766430581369323562) (lf 106507)) (node (lf 4228243499) (lf 1053958868151468060) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726246480931749908) (lf 9371972910223507357750) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1728691) (lf 7305604282303086018568) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 1144026464867303500) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 14227767354) (lf 100617327796375) (lf 100617327796375)) (node (lf 105785658223678075989245982) (lf 123151745466432) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227913) (lf 7231817308207136849932) (lf 3227913) (lf 3227913))) (node (node (lf 101715631349897) (lf 83567179038744) (lf 101715631349897) (lf 101715631349897)) (node (lf 125908377247941) (lf 139653412798566) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608643271) (lf 1117009263874195540) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506491) (lf 1044936278552674324) (lf 3506491) (lf 3506491))) (node (node (lf 123156108132496) (lf 15033171996) (lf 123156108132496) (lf 123156108132496)) (node (lf 100344827939109294114947084) (lf 1026943867054456876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 9371981940512506298464) (lf 7315497005) (lf 7315497005)) (node (lf 3408249) (lf 8191210137324945391642) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p32580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x495604191fe8fe71fcc3cb879506a5494e034858b0739484e90981f4a47f0d6c91f51cfa39e02da8d6c27d2359494607f924e8f331e643d1c80b0f45493e045828901a90fb604683ec89ff1b3c27f51d1816e474409f43f1811a0fc2926cb7916f618145bf524b80d20a2c06a5245838a02049225249885e1462923c2df23814916084924385be47fa01ac03501311c6638c80b6a4831b3c19c523f8ba60f5291ec2db047d1c3e38780b6a36346c4119522ba45602da3fbc8110fee19ca570c32f15c148ee02e803900dd48e637f876ca46f057c0708277238148d618a830ca4670d2c1555231817a033c367860f245f18fc15a51c180ba476c3e387570462004400291c0a3b70174381872b23b5473e8e78234a45b0cbc612522b8e2a1e163f28784a4531964158475f8f8e1d7a12ec08b04b9489e147863c8f431e243d052258caa0ad2911c7c70e6d47ae8f580b68e231c4405b51c5863e02dc8e28192a4430a3c32d471d8e3a04828dec20d2379487e084813c849b0c7c126521d89ae11ac27784c2a34701a48d1521b851a0d1290cc08304994836341920ca42f0cbc1a65215903e1dee408877aa427474c3a2470d8ebe1f1c38651f3810e03c48f947b190021e3a379c6f30f614846145823ea41f1abc36587ff1022203a039c0bd019201ca8d1c28b2345483634586aea417207c3dec8110f79200640188008e2f1c5c05b47b590221ed23bcc34d0df31be43bc520988a61982903c5ab2239481615c83330645480e07791a69037207440d91968e3b1c7440586fca3cf10c406a51c381da479a3adc0b723861d6a900c04b00f11d4e3fd87528dff1fec37f51fb80c247ea8ffc05f016e47440a251fd903a1de23b5c75b0ed60aa203ac04900e947ee01b806e8e0f202c3835123a3560aa23fac6730d96448c3fa46d5a3ee1b528fcc683232e47de3659123103547d688787cca36f19cc8db87cca3e7014404d51e18106018410591e1049e1d448f8c80b0eb5473e8e78752a3df01848f051ed8376069c05b809723d71c3c4048704a3d3037413482a8a3cf021c023809a8de702dc3798718a3cb1c4c05b479b8ff61e6a8f1c4350a3147861058232a3bf0d6c2498394a3bb04243b851db80de000c09e51d9809644f23b5c80b0ed501ce0248072a3af023421580d4a3ab474405b47718ee202da8e9c7fb0e4d474639391cf8ff61c4a3b8c71522c204f2378c6f10ee1469e04391a68e47202439146e980be1ba28e6c05f007203840af91a980de02dc8d486faa37b0a5c03482ef047d1cd63f287348e9f46f43a751cb838604f28e4c8090e9d471e03280728e63202c398425d841e09728e2c7312387202c38846ef8e8207ca0cfc089033d1bae05e82ac8dd3042405b870f0e221c4c37486eb0dde1d04398872703e60654277813e8e531ca43f28754a38304f403791bf8e4646f640486faa3771d0c8dcc80b0e3946de40e87f4a35f022c8d75155811a45528dac6f10ead46ce40f87dd90221f728d8c757016e1bc438b51af852609628d6c20b046146ae05b87692353202438751a7809e026a8d2c0bd017e0d228d1c20d047d468618b86b4a33f01a414b820d04811fbe32686f78dee1fba8cec04d2269068e04481a2a2231a2c8884343887214b21a0c343019e0d028cdc0d10689466630d86e0842f085c10c86808367063c0d951978d16462237ac8010dea1e3c1a6519581fa07fa8c9c1e1068a034c28b51918d460c5c35b478b842200ca37cc6f90f15463e34b86d4a31b0d3c173918b8f161dce40e8772a3131af436a5187826612128c2c13b05cd1ede40187b6a3071a7c370477f8f821f2c3bf47bb903a1eea8c0c5c10d6545fe07d82aca2fb063c50e517b8dea1ddc1735179843a0a5412b5177852609528bac29104ad45ce1bf840aa2e30f8420544638d7a1b44325881b103a1faa22dc45b0182118a8b7c01b005e0e228b6c20f04a901e60328078a2730d9489c516b811a10cc1b283f0a2d3459476283af1d79459e154874f10121da28b2c3c107523b021cbc06b072d01d603280f502f201d28b1c79d22c31f9439443998732457e2bf85890d01457606380cd0065456e342855b22b31b2c3e888031025084610882130d01455e0358433072d455621a83f0a2a7196c331828f22a310f406a514f822211da8a6c1d50a21452e20b844aa2930d841b182cf0d01080e05d80c903fd07f610180bd03f9451e34f86b6a28b14ac2178460a287033c0ff51418b921a8435b513f80ca03dc03b513d80ca01da89dc0fb056944e6046843307d144b6046835f225944de216851380d60d741cc450f8a260344287513580ca03e403b513383aa14ac2178514a26301942168398a25f019407c8074a25b101421583e8a25710b41cb51298d960d3440788110f19449e11582290065449626086cb0f76448e40e880ca2430a5412c511f842a095288ec6830d5e156488dc7ff0f9f20443e751198d961d9c3f88814a22f19fc33b81d703b20c3288ac597220d444e26b84c2a2231abc36987fd221f207440d4dbd86321ada0cec11b033936468878d91093236f2887c49f095235f2886c46f08e200ca885c5f905421942884c6c305720cac1905107842a0a44123510589ae1b04277846b0981440e25084b119fd440625084b118b943fe682849d1a2943f615085f904d9) (ReplayFast.packedGroup 6 0x1c163918704a60f06b404a433584f20d2c19a53058a8e178a84dc3b1077a426a981c28d2451011e023809ca60300840d144c983ae044c0cd419d89920672953c095254e07ca97fc11903354bf607b92fb809a44f297cc1c905be04f297bc10d25eb073c0cd52f386ba4a6a978c19b033e046c266476b84be08243b552ef81f64a528e7c27d04160c7c16f91cea5db195c23051fb8a9e47ea2c9c28f25c116362c685930d014bae3668518a5d315bc1ce45518aa21a02973c15725cb03ec0fd52e3819e07ea970c65705694b7e07d81fb019e0ab296ec36906ce1a028e2c08304fe47123adc08304fe0c7c3ad52db85be487c3948230a5b30b7c08291ad0e5204f296bd1f907114b56216839ea5a7123c09f52d18c421b7a375c0cf0dd51d3e103923b0e9e08c2914c0ff24514b3e21c839ea34f03c48d342018a56080294ac1d125294b3631586dea597005c04d52c98a821592963c6150bcd4b16024913ca44b0a3c91252c386ba16141cf52c181a6117295fc1e1067d4af614681e124794aee0f09150a573151c2f452b78c2e035295ac28d05594ace3c48758a563042c0aa52af80b20e2293ac1dd00ce49d2956c14f255700bc1cb52a983e6025c953c7070e854a968fc838c85fb0c1417e8680a54709dc2b986450c19454614d9150a54310e41ce529f8a8217a294ec71f0e114a6e21c8396a463039c0d6803d24614a660248078a47f48fc8d6523184c248c2090c1ab02414a5e29481f2a52b05d40fd529380620e2a948c2110459459e13b85730c8a459c119528f89260512377c70f0ddd4a363c08672a51711f4091527fa4fe0cfa944c6dd06814a1e0bd81faa50b13a490252838ade0e7a940c04b238d49fe14d86dea4fb14ac0ff527b8f2a1b2a930c29b087603523b5c2750ed6093a92cc563071949163dd84c0a47f0b6c19f5237812a1c2438f8120a46703cc204809ca4630254386824ea40b1b2c3ca834ea3f30d8c1b08680a3db01bc8df91caa3c3074c0fd51df8092471a8e7c2510eba1d4c11851cd82be472a188c0f301350c261848679062146c607781fa8e2701a438944f5839a13d28c7c42924611ba60e386e8944b01fc512516980c246c28b2c061239d1b5635e86d4a227036c8f6439980d60e62888c1bd23990936041824c903b09e49194819810a48fa27fc42909fd205e1419244902b10848ef48138d7a47e2408c6bd222120362d391689017440c87f4809837a498203bc06b00ed200e03592588ff706f491b403580fe00d23f8c27d23c11fa636192048fcf1af48c747e587864592037c05d00dd176635f85d88baf1afc2eb45d58d7e1752260c6c10981064e040819284630184118409980fe0262127c083049d06560408194832f02040cb409580fe02521e8c08507a10e560318394846f018411b423380c208ca11ac0610469051602f8144827f017c09f414180be05020a1c05f028504f602f813c879f02141e743d3810a0f4a04bc07f012d11fe343847e84a3020c12843d5810a0f52357c6830d5d1b4635e86d086431b0c19044c58d821312261c6c109851f8e3609112864f1b0c19343258d860c92191c6c306451b4e35e86d28daf1af436b455b8d0a156a2abc6850aad156634285588faf200c3eb477790061dda3e8c8030fa11f2e408880c8f5320443d4476590221d9200ac7fb00291d2e3fd874a8e3f1fec38f470f90121c3a3cbc8090fc51e563cb87948f031e5c3c0473f8f2e1cfa3e0c7cb0f811eb63e587ac8e7b1f2c39e47e18fe21f823ecc7f10fb11eae3f887aa8fa71fc43e947db903a1f6a3c4c7890fd11f263c487c88f8f1f1c3f3474d8f8e1d323e2c7e50f891d1e3f287468e93202c3a446cb90321b2a407c8170d95203640786ca8ff3203436547c3902a1b2a376c8130d9519ce3fc867289d71f0c27540158dda00528d6c0612359472e084805f239549e60768047238d494e2169252a42301a4908521d8d8248728bcc08b22f145d60459174a2ef022c8bb516d811645b2895c06b2255451607e914487d302341f440a1810e028288ac069222908fe034823e87d702341f543ef811a0fba123c069048d090e0348242848301a4120424580d2091212ac08b04a9095e045825684b3022c12c511f8116447a12dc08b04b50536033814c82a7019c0a9415580ce055203dc06500f50276043809c813f021c04f415180ce05420a7c067029d0676044819c833702240cd41a1811206821cdc06b07350e76035839ca3031a848c0515786ca455a89fc04b227d49de07c91d8a20f01a488352758536479a8fdc54d00651c7601b80e30e3a47ea3b3c7f10ecd49ce07191faa4e307440fd409b810e026a937c17700f149b613c80e706960a9a935c15700f1487e0e2806105be487a915c05109f3021c077809a89eb13d48ff814509f21cac3c3833889eb13dc27a922b06710e7e035839ea4d3075428c52678c2a1b92932c0fd08bd488e8ed87878f8e1e1a3abd2230ead1e9e3c487a68e5f2024397526380fe0374134803f0129498608281590279497e017838ea4bb02240ed923ca4b70834116475b8eb60942890c08b224112fe25f84bb0fe91c562d88462816f1c5405b525981fe10b406a523d81fe47ae21780d4944b47ac04c4727944a0cc451d471380ba02dc02e87130ff61c9c91e813ca4af2b24563832f15bd)) (q (ReplayFast.packedGroup 6 0xee4859544d84060622a24c06b00d201941d483c31d293f0e7e1831b108b211425184b312192116422849d10813f0ea24806700d642ec7e1944b8922221aa24c0cd01921adc34f8516a88f05847375445846e1ca40a2544386621f9ca20c34d287f1e54412543d80d601a430d85a2a5c3032c05d92e0a87701ac03380651f823a840af9016a87314fc2d05437802e008c1165435803a08fa19ac1bf066950ce13b9168a31b070c0e2918ca317462c1a754318cf619fc10f542f9516127c550542d840e50ae1428232a853013403c5427803e00940158031090f44342435425a2ba0e7aa11c43b073d4f8e046808b0c02174c9f188d511a6151c2f554218b164ee2a0fc6270a8e166a39bc35f07d11c3635386e0832709ec06e91e4812b0c7c13080950326000c008870c812b1cdc39a875f0e1609340028094a83b12f40cb5241839a0a1c920470d84ea1c32a0dc1c302120512a0cc05f03961c5aa0bc36d0d0150560b6814ea82709f411b541183920512151c0850ba6082c8b482330fe21d6415187890c194f569ea860ca81f10dc2ed836d07d5361e6c384d909ba2a026c3cd8709ce2a6a3dfc7e10f7d5036034824100520352a05c7ff0f9e155aa04c61b280f1a9436f54058bfe0ff2a01c485091611bc1c554018a76155a9ffc46d0a56133c97b9356a7fb074c9c853fb8baa46cc36853718a824a7c9b885e2a7f30f8420853658ace159402c9364a7ef17fc04993f58f861eac201536b8bea181429d936b0ba94fce301853d0ba9497e00d925ea7e30cc41a753ef80a6028295cc08d01164ae29f6ce9320ae0e9c82c53eba096416c2e99062a7d316bc44c53e78d7a1afc46e93c911a94f9683d8f3104c2423a9f1c08d011618242f388d4a7c30234043840ea3331a948cc53df84d23c7a2ecc5f10bb14f7629c86850fe94f6e88786d29fb317fc7ec53d989da204a7b4c6130cb93d6e7b48f5b034e3b5a9ebc08d011617ec2f888b7253e22e27acc4e909ba23d2774cf591ed60c7c77453d58f8e1c5a9e7c68306662042774c08701123ba47b5503984ca097c7944f159e2a098481c5185811a021c229840e9ecb0234044850309a13d660458f59230a069c0d58f64a30b3d64043808b1da60694783504d8b4e159a7ecc08d011617cc2fe93ce9f6b0f342604ef7811a022477b4f958d3a46127a4c24b079a42047da82df2099176629d824b079a176277bc46d09a53ba677b82df1e923e540d68ee89eaf15f43404ef7810e02247ec8f57035a3bda3bec7e10ef91fbe3f787c2a7a71f0c9e8c7d30aad3d66043808b01123be47ed81ad1eb1230619588c0a6474c8c2eb51f7a3ee1b4a327c7c30dee193a9e7c8f9253e23da9e4c08d01164b1a9ded3bd127617e445c53bd8bda17cc45d517b8d864ef249ac9350bea17bc49d4935926617b449a5013a0263fda7b5c08701123bf677e8f0ba7923dac0d58f0a9fbf45ec4104efd9dfa3f7a9e6c461081d3c160d681a51e094f2e30a86609ebb1f3c3e5866d0ab13bf67ae81ad1df94f260d281a71db14f1e01380c302a9404e79781a720254f16148821504814f0e14593b8a7832cec1b98b22a77f1af42f986090f96207c9d553bd8be6092c3fc91fd0641086e10d821d0d014eee04182750e2d4ee610682408f33107c1ad83950f320f529dbc42306b615e41ca53b5821247429d9c08508421c3a9d8c283039a4792112c20704494ebe0b18142a75b174412b53ab8d261b4a9d4c1d301a94e9e32c82aea74b03ec9d1c1d501a94e8621d839ca73f0a248b6539d8bea4dda40dc81b0ff9446e88d86aea7370164952539987ee0fd476d5397854244a290cc64d0dee2012905c1631d9119ae90584c285d303f40778ee085c70b8c33582e88e1b098404a870d24313c0e1e68f02a72b174c1e85393852e0cfa945c04525154e46045829301a94e3e2f2916aa71b0a5c11f538b820a0424765538983a60cfa8e8c05f23a14e1e02c8032a70b15249c1c6a90d014e0613a820904be093a9bfc0d3018209049bec01d22794dee32382aaa6f3075c0898154a6df10cc9b751d5837a47540a142b783b20a4c19f42af856e02fc15753778a7215629bac67b0ac94dce2368482a6e30a548b6536f86ca0e7a9b6c2d30d6d4dae2ab83918fa21f7a1c3c387003e0e429b4c7c30dee19429b3c0f301394d961af8388a6c71acc9b0c6750acd4d7e2e1931ea6bb0b442b3535b85b219f42b5535986361ada9abc46d09094d562368488a6a70cbc192535188da0dfc244534f89da1b429a6c7c30fc217629a5c67b0ace159402c836107114d261bf848aa68f0aec16c534586fe15aa9a1c10d03354d062298534a67f15042f1533d87c2133299dc73d101d4ce62a28032a66f0a4c1a253358a8a150c019533388da1332998c67709994cbe0ec819aa65b188c06a532b8f620d3a993d32709a14ca61b7840aa64f19dc371932583b24bc2991c7e10f854c868fe873aa63f15042b3531d8f561efa98dc1ef03694c66217845901a94c5e21b86368f3f01843cf879b236a47940068232a62b0214211870ea627021c07780d4a6230d741cb530f80a60272986c31f06714c2e1f683f106be104a7cecf9d03864c2a7cecf9d1f32072c7ff4f9d839207140e68f9ca4fb03f493e530b838e07147e6530983aa03f48f5481580be124c40a91630289) (ReplayFast.packedGroup 6 0x410c08292f884070484035817b0812080c38e489185420d4a101c0cb00d6426c035806900ce05a41de8fcf20d6041493986fb0e46080c03580671f9e14ac89d90e12006071c969484d909a0ee41df90f2909b437c1e290e28e3b0f0c1de90de8197032c8bf440980d621342049471202110260bd806b109a04840648021081201ac0338fa5020a047ca2c80690e3a403a436c06b004209dc141932f2125213648c8535123244ec0bd884d10da2242426c06b201206944264919819201ac0338021123206f40dd819b1f35246606680bb123211741f98461024205ec96589270cb218fc0b280e1006e032c064806b00ce016c03786fb0dfa1c0c39187070de2212c7798f2b1012207416d833f1e69249e96580cd0176246422e83f3024205ec0b280e1006e01ac03786fd0e0e212c1e38f4292332464090817b02ca038401b945d0e89246628d812102f6059407080c900d600840f98409a5963f8a090c17b08120482436c5231231212e0d680db012d0486032806b00ce39d40ae806500d603240108fc31096019403580671cea041409f87252372005c05d8927020a00f4090440982f6019403580671cea3a8406480211cc610240ae848f0942125c75f853510da3ab4425806500d6019c73a810500d23a5497c8725237202ec00b88d9124f026c72948d9807a06ac091486d80ca01ac06580c9227639fc19f83450a06032405d81fb0632249c436818f11b147be38f8732a2770324010819a9f87019403580671cea032401081c31097066c73f483f835a4aa2204ce6300ca01ac0338e7502f6047c7e18e8902b210247e1806500ce060c2508497109620fc85dc6b320db19dc242440982f6019403580671cea398c7e18e8902b2041408f80cd017641b422f83f30306125c41f848b0812394c859c03d01b64a72836c17b00ca01ac0338e751cc63f0c7448159023e114c7e1806500ce005c0c184a1092e212c41f85c328053f0e032806b00ce39d4295848f1d7d398e032806b00ce398c73a4fc18aca3d4e33d84889d530dfc4864e63891e24be24e84a11f8624ba730c07f04ee037438c4e51875651da724c45328dd289616f87fa922f09a404c490d8a7e1592379c4fd0f921cb2225c6f30895238e1259108908b181c2bd48318c0e0cc49d542a5854a3a841de90b2854b0ec41d18e9e82f720c4152906d1c92238c48b84ed00ca0ea4246852d108a24340bd913a922f01ac03284ed00ce3af473a851f091e14b448648e380d6019c1d883c310523f52152c2a50762238c0358067122e0b4c7a94917905220c2489c0e304ee1c3c8e886fb000601ba471c2a500d620c403383b11f8220a62478886854b398c41880cd017601ac034806700ca398474d8ea11d2639bc212848d075e0e8c13b81cb1d4e3a7c85d891308be245c2048e5129020fcc06480bb03f620a402d815711c60a841528a2500064742489c06900ca3a4c0358ea1004a005c22986530716244c75450bb80ce0194a2688449cc30b4c7304f91875e0eec75b4e61906201ac03380651cc239542498886922716f44894e63819601ac03290bb1c92398c73083af2452399a731d0bb07623924065806b078e48a47c84e4980d6398c1d88e489cc701ac0328e631cc142ee41890bb05a641b289dc5211d1542ee065806b21760b4c914946a922715e448950bb85a613b406680cb017601ac0328ea1075e3a9c32c8461227614ba836c06b290a3c6e1d883c321713a961de83c721c520c675283b110612106105916890632104a3c8ea500d6019c78d83c321723f540b1853502f620c2817c27d23dd3c6ea3c8841217614ac033806520da0624a1d403581c601ac034902f1e3600e4134945f006942ee03590ba9d4b210475282d32909206e40d920ca90b01ac03294839d420ea47514ea5908251e4752806b00ce0194295906d1d4239bca40ce8503125202a3fcec107463aeaa3ec69f0d654a1e0b081bd03e93a960328ea5019202ec943852ea893177c12b50bb85a642ea836c2d3108141260358069289241b27c7c3c3209139961e183c721e52106732806b00ca39844208e4987863e32420c06500d639947308f8f00ce3d4c00b94790a56060c0b183bd1f12210424b883f26ae3924919806b1ec23dbca3e8edca8f351e44484e6587623992a3ec1a7105539960328e6528fa211403280671caa51fc72c948182c21244420547f8a56398e1d48e62a8fb019473280671caa51e4a3e8e5907521244731852b121951f6032806703ca060aa3dc79d0f3645848f2800b027d51e628d8918a8ef0e9475c54758a7617bc2ac54738a7e159aa38c0cb01760ab2a37c5cf0b9a14fc2b551138102444aa36c5390aad168e14192468b3f168c33a859ea8d70f1ca34c3b12179519e1d390b4a4b3009400b9258a8cb003c1ca54378ac650daa31cfad28c3158c116545f8e12517637f806ea59702ec965529d835a4a727f1c19b1e033c047f181ab1e1d3c060d681a51e01516e391813ca8b301ac0338fa502b63dbaa2bc68b0da151561f085e2a87b0b7c14191d492333f0c258849d12314ed61039432a6031a94a1e5197865e465a73ec35b079d395e0e193b49c9303249804e479c8e396472181a71cad391e7238e49035639f2723c1ad034a391a94ec097253a048aa1dd43b1061514ea278ea0a8a31a7c35a544f875a))) (q (q (ReplayFast.packedGroup 6 0xdbc88d54a78a7e16f42b24a1d8bde17cc50e54918bde5242a52d4a514e2138455454a589d2138c6ae45258662149428e834f287e1f9a6abcd5709c2138c5354ce9a94a33a42748a56a94b13842718a4ea94713a44ff4d579aae13a4550405588da016402a8488a9430cc489451b38c1251c48d993aa9b07360c26b84dd14f1360e6c184e314ed1bd637a86aea93f180414e8660a23717bc88d9400a93b17f43e5549b88d2119c6da549989ce136426f8a94a92710aca49549780b20e32a4ac6090d261b42a49c45307d952462f98bb6a40f14e43469206a4b314f43049258a67315b42b38383267148869108662a91f51049655227a44e198aa46c6a9061d522e2298530a913114c296548788a6196aa42c69f0dbd504e3469412a8b351641f5548180a20282a0bc36b282d51e62e1865aa8ef12642548db6a8bb17bca2e545981a60304a2c54718a7a18242ea546b8cb61974a31c28b28bf03fc1564d5f9abe17f42fd8bce9abf301c2ff8d5ea8bb17cc2f88bcaa8b30ab4a0e4d2f871215aa534ca691a5e298c2708a789a5f138c2748d2e94d3139426f84e714d1513654184e91a71339667284e914a1512e0f7920487ff10fc1ff543b86624812a1bc42b0a5950ae29f85bd0acd507621584370cc1505621583eaa82716ac357540b86ca10cc1f5540389322a226ddc4991b754fde35f853b0bde4fce8ac8558a7cf0a6c33053d781820fc29d8c5b316dd276e0f781e913b54e7634a84f70da94dee1f8842b082526be4d78a58a69b13cc6d747df8fbe1f44a00532fa8de15b2193c77f064d4b2e34b83310da51fde35f853d0d1a1fdc965530d8d4a14fc2d252db886e0a5496d53078d4a169297cc36d06be159296dc25700620fc290ad215104145e635e9178a5b310dc31c52cb8ffe1aba954d33b036d4a9e29c85a90bea4f4a486c5bf12194a763ee927d8fda192a93dc6930c0e1b426cfcda50c0e367a6d0c6050c123682406c1ef15751f9640687e49b7313dc6dc527389ee42ba73fce7f031149b693d8350a4b30e4c2bd5231872e169290ac8012419475630393aaa38b073c06a51798f961ffc906517580be47528b1c68b223926be0f589aea1ef1a1487b5151852a197289dc69f0dc5447e90a86d2a1ef1afc2f7853b2699025613c8094a1df13a49fb50e181b64a9a81cc1c523891d6e0e2875a80b716ac02d42a981b60aa2422c69310893c5681c8f14832701fc0c9509f81d64dea84dc061276120560e58814a12709fc986506f83924b62835c28325b5414613a9230a09303ec0ff4e53887e394a076c08701d9236608388d89cc301847304e5187663942752c3b11d49410e0e3941c844b00e4112503b807a4c1a126c27f04992076073881c9033107c40c44ff839a13fa408c68310211d260ed8748909700f4425503583a25052807c5ed27e5400e2d4939c9fc70cc43f34fd783aa49f2404c05f101101de07b80769f870a4c8b64fbb8bfe4f5a7d8c6c327cd06760ed819c9f5b17748bc4fa58522447a7cdc3ed07d611b41af84889f1f0e2c2414f4390021aba7a0c5bf0d653cf6106823e9de70a2c1224ebf82be168a74ac67f061d39fe0a992b1031539e6079809e9cef097c9364515887a078436e85149ceb082ca094a6789b2139c2728a669ce71a6434786951c2926f64de84dd129d39962db89269cc71aa41cd4e53875a2132497c6a90a7e166a406c92f10191f9649787e51d8924be1d88e64924f16ec5ba40ed80ca03b48a84919840e0a0c118404781da011a48bc20f0459228e23684ce910f076c9a141b389ba06ca436c54b006520fe1ae912a90571614a114829842a45d23a5c0f500f51d2621a84cb0a2918d62a683df0bc518ce31980d30c691c7614582408e13014c04d417b80f601e4060801f072d019e2fd855680b71a3429c940b0d5d00962bc942a802f05ec00b805b0762019c03283a9074639dc73989191c8a1c240128e79091a221a012c06700ca047c29581831cd2059c0124709910e123449742278e121d2c113440985a215aa154c03d107d080e0de80e723a1048616d82b6819b458c1ca40cb88ee1a0202dd44b002d00960d6882a8047072c249813e802f1024090817b019a02ec03580670196080c00b81691f760f0c1e3909d2142008c22e852b1052427a011c06b12323cac06c83f300461bf491d94372075008e06c806b00ce3eec082806920a200dc01087072372025c49381ab20763fcc436874f265e0b7c8494017840610240bd812125960aa40ad80e3023e0324035806900b6008c7328017078e41bc877827724e61bec93e8e5321ed005e0128017006b101489693570711008e154810502b6038c01b806b006a412493986fb0dfa1c8c38391b90e92249c7c7802307863cfa011c207004a005c011826907e6089c2a9838a806b033405d8025002e00d422f838b0b86221c25088a2806b10141f9810502b6038c01b80c900de1bec37e87230e0e46e4493803504ee008c93e8e62804701ac0118099122e098438e91772069398e035805b1e823cf4729c1cb2765249e92c847902490aa6071803700d6019c00b8023078605a41e38fd500de3f5c37e87030e0e1bc448c8ef305520fcc04c826928c50aa6033806b00d23ec413b80cd0176009400b845f071618fc2b182a904d23eb248cc01724651c7603580671f5a) (ReplayFast.packedGroup 6 0x327aacec6130bc933b62ff85f319d9563eac795aca7bf0924ace5031a0e24f7c81850339e2a41cc7908269206556c604695b097170cc41978b8aab9702e406282acab93455c2cf55c78b662dfaae2c28904b156e606995b8ab870a2414785e4ab834d9499f55bf85120952adec24b0641540605e95009ed316f47b455bbaafa4ad2adcc0c1055956de107825aab6b1174330553f9b6a54fc6e955b386d611daad8c35f006556be276881aab5b4cfc2a095772b5700740188d2eab53034c12a55a7820a04faad2c65d08a25662127c5d3049d568e1b583e8ab430c3c18581dd029d567e33d856a98a712c46295535817a54d2acec6010bc9566e14b8240ab330a6c31e557baaf63072acbc4931cad5656671832b1911564e0698344ab230cbc1a7558f8a824cfc2f4820f2aed56361f3933eab170c7c4b25589a5aa508c32f55878bfe2ccaac2cb41094e2daaa8ac6a92ade1a02617cc2f2a29560eaba8680a77f1a1c9df45d78fb6175a81cc10720712bee57c8b0b06562c82570cafb15c22b8a80ec4b120395606187957f822e1a02abec0bf017a0d129dfc32f277d55ee70c824b19c555e61d583c51d4155de2f4861904a955d615e82bf006555be160956ea467014c919557383be0622ab8c0bf018218f23fbc6830fed55be1618032aadb10bc22e4afb86620ccc57d556b85320902151c2850545244e0308912aa2b326c1998c40a9cb13cc6da54dfa9ca537c2598d92a75713b490a46d78dae4eac6f584f11bf953d633f830aa23f0cbc88f832498470cbc1988c2298df442465649d79986442463749a9865626a24e5d51513ae13dc4e54c8d894e53d24ecc9d909de2752619cc8d066630ca617c331065e30ba088cc9109ee323a087c10f02221a02a9cc68b2a7155a60e98344aacf2d0424b8b5086330c64185556584161d6aab1c32f23a9558626d939caabf38d49b4555d8d1a373a90ad21528ad271e4e384ad092e27524e3cd810946271a4d6d55d095a125c4d6555d99e2128c4d5554baaba33eaaa4c47307d5551e3028462938712944e149c1aa9627024f6d549095a551a24dcdab13da126c6eb555d9a0a126c4d843d7881e4c2c1eb9154aab752a424549bb895612dc4dd4985894212dc4c2498393061264257898493072f5c2528982aab312acaabc4a117ad555625584a11af5554e2508cf0aaa312ac2508d72aa9f0dd43f9554d88d213643dd554b895a125c4e749c19af6128c4e055499afe128c4e25547892e274aaa2cbe517e2126c4c8554386ba0e6aaa0c53b0ba954fe1e68d46aa7b13b47f14da98d7a1afc6d4553b86620d3293ec7cf24f91eee3dd87f8aa731a5434b8c64aa6f50fc369553581821462a99d0031a4154c6234846b1afd54be2d486030c9954b622a844d01a935de24f8d7690db15244364dc189323702a95d4bd006554a61bc8488aa4f01641c59525806208b2a91c49f09522f5aa90c0592521547e0ab831caa3717f42f78c14aa2717f4a8d53f78b6a0a8437a53db8c36502432e92bd0cb519362fe86850f961fe49fb87ed0fb6193412f95128fbf1f7ca89531d8b562d921fed31d07f9491692287cc8fd74f6c3f5548f86621814a47466b8d2a11ac27b866b2311547626d83312739546e3429396aa3344eca878510aa2f13b436a4e079c0e17b42f985ef1811545627884f31391544e29d85d68fe71afc8ac94008ca31fcc32855118542442c3c8834caa1f460c21e913aaa1b10dca0b83f08f7f1efc2ea550b806211daa2ec5a728f9357ea2e8d5eaa134b741cf55078d0a4fdaa82c0c10a2d540e35f85f3101d1e4637b8790aa03034422e54ff8c0213b4a4254fd822e0542a7dc6a50dc1193e150864ea9f30a8458952198c0a4862994c3c926511fbe15087ee8f771eec26154f7892e12b44e554f5893a12cc4dd54f38c0a4b2aa78c2a10c9953be35e86bf1c3153b621a83ea8ad314fc2b454eba9d617fc2f88be0a9d734d42f98bc2a9d300740188388a70714fc9c154e7a9ce17c42f98bc8a9cf356c2ff8c00a9cb12b4a6f54e38d821afc6c24c538956314aa6fc9dd094e27129e6c087011a02e406393cca9bb537c25384b129b9537ea7184ab29bd538e6ba84a11b25538622b840ea9bf125c6df54dd893a35faa6dc68b0d221a3464154058a7a180c2eb47ad8f5a501280ec4b70942272a80dc0c10a21147e28f90d70a52407228fc5210a3e406aa6cc545043d4dee9bd8410a9af0a2412b4123824646ee8dd81f2a9ab0d7c1f54d6d9ada17c42f98bd49adb305c2ff8d6c9827304c2f885f30bda2f428eec05f23b95316a6285f30bda3062a69d4d30be217cc5e954d3982a17fc6b546b98b7e1ae2a68c6770d655106a2086d2a433486490654cf8c0e16bc32554cd8b42167421d8396a99713dc36843538f961e341a954c986da1592a62ce170bf230526b4c3931089304ea628d690bfe304aa63c4e309c229b21f7c35f07dd53162fb85f9179d381e70385f90bea301a703ce070bfa304aa61c4e309ae2a62a60c5cb0cc552fe55685fd143d4d36278934c9dd704ec7754f0f83d23c3aa5ec6a92977152c34054b989ee13c46df54b7a96e378426e8aa8a96f135c2718a9ca95f19ec33b94aea96b0cc436a54b389ae27f2a58ca5509ae295aa57c23b0b4952b61e083bb075e437a6dbc4f71b6d52ae1b78488a953)) (q (ReplayFast.packedGroup 6 0x44f2b51c6a32d4507ce0d381f2ad47169c8d04e97917624ec12588d69d1f0314061833e9c9b393474782691d2d59d635285472ce95a8606280c306895a7e44c85ad11293d4e1bf8f53268952ee35f85f109d21f2a522c6a5297528feb4f8a4509be28fab4fc4e309ce32a2b4ec02f08e63d362698f4d0999296e52e8a6123aa296ab4dca8309be2aa2a58d4b11972138c52154b189ba135c5224de3953e138c6f14d09a962138c26e8d0887b30f6428084cca987022c046929e9bbf530c55284dd1bbd54de19795372b215a6627187caad2f0ddca00569589da4cf20a0c1050281504e3d89412a36f46dc2ab484b8e0e212ab49c6fb00dd5a460e495a6ad1f0cbc40947f38bde1fca995c6912655276622c89d8abe357c432d49df8c3e479a4ecc1f90a69272e4e589d913bd427e075909ead1b1aa4189568b8a8e1792093c5c328f2049c32e5689ac4e3bcc32e5687a0c23f1416f90b0ad0b151c31285e4ad070784288568186561b0c894567f86d6131c1f8567d821e00cab3dc30b061e0774ac0814eacf311b4242967789a6221c26656738d02169410b9672aceb18942cd5293803a4a4ab39c29705f608fab38c04f014159be157908eac970dfc24155f98c3616f4afc865aabe310f4af851bb887a10d49824f998d4a18942ce4bb997822ee48ea8bbc854f0a9c91d4127a90a4af48c1412388f206b428d803d024e079408f86cd0a3646ec06d803d035a048c29a93570a5e592c217851903be07847cc4123820a06f4091412781b606fc09381f2a37706b406d88d9037646eab2cc05126cd491626c84690a760ddc03383cd2489567602b848286430ccc15c83209f6b11ac7da54f5887a59627eec5472b393beea7a8fdd1df5118e2d486070d26118ab36c453081559ae3099304a9eb06b477d4d23850608d264bc67729e930f66918c97066630f2b34c20d06024e32b33c6330c6e10f43715665885a0e723bcd10906561de2b31c37300cd50fea1f93f09fc314b407e852e9e1b1a1c27387ca9dff3bfc0d581a51e193bfe77f81ad1fc13d867b08edcacc3556445e565f9ebe069c7b64f619ede069c7b0565d9db6596e1d18edc9df73c240d28efa9fbb06ac7ee45af8b5e2dd45c285a916f916beb2d8b730b5e2dbab2dc5ab0b6a2dea9f4d3e91141596614d8638a88f05aca234e6b82d605847355657848a090417b8216acab00ac1c54745821204fa38fc21b04a9049e3a2871f024d594e21a8736aca3077c2428471029d593e10a8587048113f627e81030972068ab26c363071548e610d9176854f48e4153564b8a5e06742425649817a034422f5647822e0552a6ac42b29a959161e484ccac87066cb1fc01b2c7d46ae15c83229e9b076c0cd4e6d83be054a72dcf4d1cda396a84fc27b2356427ab20c9b91a8e04ec625563f805e0e2a8e7ced91d923b2c76891cf1da5484e0de9213027958f68ce8534ac7709d4155563981f201ea4abcaa312ae07c452d529781d24a5ab1bc215052208fa039c10b00e60532b1ad619048a045c067814cac67003c0099168ac630d7ca76562f88521842b16c3e109a558ae28184ce82e305c4b14c10b02a1589e14c8244ac4b07740a954378a0250dc2665623862e588635186b4ac3f139c509561d8d1a182436855458cf6133c269836d29d9507621a83e89307260caa2531b8a8e167230bd41d0c2e178a94ec7d910451dfe26e87ca8e770ae4271931b06561cec8fe83228bab4a742ea44c38efe130ab0dc5790ae642f27efc6971fbe1f9ab0cc2170485585e2c58512ac2b072c24795a6a3d703e403281e123d5584e07a8534ac230d948b5938f0a8e0e7a947c1070376065210ec25904aa08742f1480983964a3a382c84b0e0a20227a6c16502be3d32b07c5410bc9583630a865cac1718542f2521d831e4872b04c3a721cd581e8ac806682b3056c0ac8e8c85cb0ae419582e4a9273d4c2b5530ba9264c2ab02c5972ad5427e13d909ea1270714849554182b25812a4cc5ef2a81360ea4c8d82a5b7177c96d54018bde5002076c1e101d940ee06d903aab5b1af4ad64cdd8d7a337281ac10b206936f63518dbc897f1b0425f44f580be13d28c7c287231d50f6030943c8ee3017c3b8518d83764632374c0810dd151ee02f947a9e831a847a05605837a569ab01c7550e0201bc0028232ac03114c30983ea8f17012c3c5549d8d0a52727aec6851eb957fe26d86ecabfb15241cb513b8d3e1b7c14d913aabf71a9431886e0abf3502430d91990b7a4af432e55f780ae0e22afac69f26b157ce36e8530a3cf03f48f35389863607ea996c6df0dc60a6c9c4532ba6561aba310c621265957c614793a4abdf140c2985227a44e196aaf6c4f10fcd57ae05f80c10c7157a62f28fa50b49579e043808d08215796044808d09a5578e9b792d5081557860a3830eabbf19dc33c811cabbb150c1be8564812b037404a4e6d82ca05647364847896212dc42346fd8e621bf22cac5950d01576e276852e93270cbc4c9558f8a824d94ac755d983c20d12aebd5690301168635485a0ab5711b423881a2a9cb52e4a728de0ab2b5654694555d8a8a56aa739ce732ab9575615d9384aba70be434055d18c32570c330426d849609b2aa9c4ab2aa5573e1c98dd8ab9b097c1a64cdd8d861afc66e55ad8d821b0c662542786fa509a64fc5ff0be6) (q (ReplayFast.packedGroup 6 0x3b7a49bcec92416491a49ad2b3046524ce0ee892d029a006c1d483b11dc244bc721492d924a3b5a495c1b912563b340ba8152925706ec9bc8eca924b05dc490c3b11c85243e9448ee6920f4bbc766490591fe01ea481c01f226923fe0bb8ed691f715e41ab8427072923e62c18f5691ef035431092d1085e1982463c6bf118d23d6a6f88f3895612dc25889be8daf1b4c34586d691df262c476c5ff136d23ae2fe85fb17a9239e2fd898091cb3bec7ad48e1987a335c1958c8291bf31fc68f832b19a5237646e8c3b0666325246ec331065e30a23f0cc3d06621f8246bc8d7171a2e8c1998bc091af2e2c5d0832b1761235643d89a9136521ee43d899c91a73a140b18fa091a330bcaca48cf98720ccc64948cd82c605a40b58f4a9197232c132825f1de1232e77682611f55231e36086c3197d230e0af8142918310ecb02859700620e7a45fc1bd0922050a45dc01f073d22e628392d0916b10a438748ab8852444244dc613263522660fb8532912b07dc297487b93262652438c87b10e122361978331184d21fe26f84e313f121ee43d81f103d627d243dcb1503d227fa438c97112ce07bc4a2486982b641ba433c28b0559217607c91de90b7128c2568a7490a73164657832b19f9214665b8c670656341a421d5c3107b186432e47e1865e30aa3d6c3ad07423aea3b3d365070d12ee16984848567139c2748d3280fb21ec43f88730b4e214478082b30ece01f42a980c5018602340458089127222642f9824b0bb222ac1a2832f21023fb425d84bd10251d9e2d988508bb314fc30d94090d4a3a442cd43ff8972248426d885a856721442dc889484df1e5490b40918f5a22ca03ec07d1dee223203ec0b9018a0ab44338fbb00fa2144046808910ba0acc13785d90122218442b8f6507fe21c22ecc08d011222d44588f65117e0ffe268832f27b109be470849911c9024603e82b310ba219c7dd8fb110a21a0c06280c3011a02242d387cb0f86207c3d5826f01223d941a284d109da1d9c04985d911ba204ca2b832f0c024f8c1ff865e8bb3021c0458f211e3a0d2c2ec4767919a5a3c47f45d9810e022c7838fd70cc5024643388f5012602421e5c221065b0c549a3426fa9861f82048c8cf00fa3ec442e88510d061f0c3b387f923fa1764043808b01222494884826f1186088418a9030856722144284091a986210a03ec867111a17640ab88510d06031406180b9107a530c1598869067e4f1c44d885310f621fc439824b011a021c03e808b01120a8404888c120e5024612590771fd63ecc78e90730796070c0848091065a0cac3b8489b920e23ec47788d7118e24ec45d84e511030ae4195917a90d302e406282b329861764043808b062a220447d88691d2e22ec0498f1e9103176418a808b10fe214c43982a110f6092c8384853a986226a41ec85311ee13947b088511ed620f42548880907b20f449a88510d0602340448f6512821344345832f2a2d219e433888d279a0224046808b09a619ec2f488b890cf219c44648819102214245cc089011a134c33d867710a2031c062802b0b4e3d941cb86390b364fa2442c885093212a448748859202127c4814881925a16d449548679dee2144356918529b9218e15087788bb31764780485390a2241c2da8904907b4fa442847e190a2023404592c71fba179c49b86010d1620f436945d98bb220d44288ef7095e22123d6c85911da239c46f88491195176643188f30f5a210c43985d910c2215c432885b10ce092c1e690f68bb33ec442886831f761f0c3f088731102176449188d1109224ca2ecc88d1136176443d484984963be2421c08b1fba5a7a41ec851107a16ac468832f11d120f6469832f11d51eb6a6188f31eee210c41e885b10ce0f34045808d10a6530c43388570496218c4288683017200648e38e992a060f141df87ac907b3ddc0468089107a2b2c45c883711620f340c78fe503d222ca41ecf77011a021c41e88f90126212441d88d5079a3c440f488ca90933ddc0438089031e092c77a884903d223b247cc8cd049623e241ec08b01123be4466883d031e3f6c0f488de9df30234043808b0112024c7928ef9079a063c46a4843810e022c421886111ea22d404989251e0e07a447348f3a30a211c428486391e6248443084db09ae218a479cef710bb217427384e909c623cc8c2890290bb217427284df10c7216c8c288629243138c26e8f59230a248249cc89b2986225249bc851127216ac49b4935a57224d27ecc37f2bcd23de42888fb0b6a23da7ddcfd91f762b2a7bbc0c3017207ea7b5c85111d216d44774f6190a223442da88d6928321444a085b5126d3c0642885bb11411efe1e685f10f7e1302748d2f3294d393e35086b28ec709941308f768baf19e433e859a84db09b412585d70ec524fe2fc93968807024c2014877a3fa4422426c5a707662132428c8a72d4621ec49f885110ee21fc06280c306560cfc7278e9105aa3daa748c0c301724e22727c0c501860cfc43f8877065602e4156903310e524fe2d394510d6a5a9c06180c70a3203141a3887f10ee22ac43d888d11120cac939435389c61b0c0f7835291bb2374125893e924b233c12589249c9b3c047b04e4b9c9a3a44725825f1c9d3a4613082651d2140ce043808b2065155676785551db55a9e04680890cee134ab52c0b90032) (ReplayFast.packedGroup 6 0x97c56341b79d9a074c76c81d51dc6073c76580cf036e090411f87c50ade0b6c77391cb08520a1c39587130f8e038c88841b79d9a074c76c81cf1d96387470f820d042a3b3c769831f12ca07dc58189f309c606dc39f86cb04ce2b1a17bced5273e3b4a053ce43019e44c424784911dc63b740ed81d5014e23047658ecd1dca3b9c0709421115647b401c8ece819b30bc61d8ecd030a0bbc17582f71db2033463f92dd0f8a3be47738ee510ce3b54322834b163a34cc32f40cd987606140ab8ec91d9a3b7424880cd1dc6148462c8899168d033676e8c2f05ee0bbc067918f042a4f1412b87c50a8e3b9c066859aa31f076c7658ed91da60c7c5804c2f817a033c61740cd884e02f497d8edb05b630ec76680cf07423b840668ed920de039c840d2291da9029e0ef81e103aa3b240538ecc8f8b033c12085871dca58141d78edc827f390c0dc820d1d9e00e43e28ed903a607740ec81e11d9a3b249c58ee301c2123c03791bf027d1f1610a8ed30f8a3b340e7958b1d951f1610a8ed304fe0ca4721820d01063b3c01c805d0372038403791a90e061bc473b8ed50f8a43dc7718ee503be029c76447c5884a42023cec7c50f39459e0ab807aa263482c0b581d11d9944be9748edca223463c76a48ab85b602f4067823f2c6e08347698ecf01060a0488888ab26fa390a888c2db2c6e3b4c1408083019e08fc1068ecf003a091405e913d1c86029c8888ee5084e162c76e50f7817a4892837c1b9050e109c81884931dc6076c765938b01021dc2818d47b22ea020c461c00f1da60e542b793c4814f029c7738e4311860b6c83796269187029c7738e4301c206e48188ecf007247b40378ecb0df6076c3918ee31186124c840c8c11db940c60538ee71c8640c47f65077a39a3b2a837c5971fd9078e7218ed9069609e40708f3d1d9e0a9c12f8ed3222a3fb2053ce4301c23b640dc80cf014e078c76581db1dc61b3c8378ed50c8a0cdc40e82db0eda3cf437f923b1d9d41be72180e103c63b2c0ed80a71dc610a483782db23463b3c8889071ac6e020c769506f9db23b8c36784290c0203840dc91db0f8e463c2b786e5278622a48888ece866f03841a59223066d40c606785972771078e72181e31fdb0ecc76e41e383ca04e40c681e30102029c06886011c863fb40188219041a0854767839f0b32444410b84231f563b7a7f6c0a71c861c4c2118edf06ca3f9606883968e27042404081b9019e1c4a053c0d1017a033c0648e43014e0a04143827b1da63b6476a821527fa07740ec8ecd1d923b2c0af939f1d9e00e48f68fdb85b608fa4c0c05d050a15cc8b4870f000a5a4a3cdc06b00fa03549c88273052e0a347698ed11daa082c3cd823301c61d643c483c525463b842e989811dbd3ec61e28ee09157074c0f08ecd11563b8a7d5c5e52cfd1d3e1408ee704ea3b54790874e9eef09e41438ed51dce03fc218924a9ed712447644f61ac6e3b4a433c0f710cd3d6e1069460933b01a417f868123f2045c8868476819b0a5c07c8c3b1d9a06f4b52919d227a47ac76d801d1dc60d5c12084930ade03340a1479b80fa15d42b98edd24c23b9a075c56f01d63b841488ed301060a2c76a82991dce017c13980d3017e4eec74b870f0f8e1e6c3a08f5b0c1e184431f86450ba63b9476f858b1dba0e541ab899d08bd3d6e06980cf0d9a1b3c77185170a3614ac766834b02c207d2075c2911da6020c1458ed505323b9c02f827301a6033c075841d0c8e1c6438887890e62183430785d30d9a1b3c76f8ee30a3212e42658ecb27163d5e18f8196846f072402f82df1e9647948ff8753002208da7a5c00b001a5112792c27305160a347688ed904160b7c11b872928350a8e21182a29e43165c76e8f011c8603e478fc3a91dc13c062cb8f009e3b0454abf474f81ae03dc72180ff1dc203ec766874f1da202fc78e8edd121f243c1204f1d81ee390c07f8f11875a3b82487c03101820e7a3a7c08302be06f413e874f2222168c16d841b083a3b644878ee29e0f055c0af814d1d913c0676e858707663b92481c90322613bee8ec8ece9df3162c9bf839e9deb019407b80d49de30ee476d4eed83363b2a74bc08304fe479247fc8ff1d2e05d476b4e9984ee09f476a92511da523fe0b98e9911fe3b8274cc419082e24e476e4e979c8623fc748c3c31dc123fe47f8e4303160be417683b11dba34ce96e912a99af0d948954cbfa3f24e1a65bc1df029d32be2468ee2992b09cc13a827704f63b4c768964f1dcd324e12f8ed299070ea41744c7fa6fa03040188396935310944d48ee298b30e8c8ce8eda987b390c61dc0f500f605fc76b4c3985ea3b5a617d435227930a621a967e984f05241864bd585de3b5a009c0610e3245a43d3801307a92106041884097173b4c15b8eca846b08d48b291c900025a4a4d9c40529a9264e07381c1132526a620f84191dbe3b8404691ea933b101476d4995899645aa4c9c6450ae609dc4c98083001a3b4c11982930eb209643c485d10c19264e13b9169276a082c7678fc31da52606219806b0c8a15cc13b93911da6082c81791670eb2097c3c48ecf0c1a1744a0584051db60efc8ec8e42928336445c2493b83aa10e403585851dca01f449d930901aa3b8407a83c51c8524ee2cb8ed104ee15bc14a861f1da6020c1059169228a3b8420b8939a2ae))))) (q (q (q (ReplayFast.packedGroup 6 0x29c06b80c901aa10c477041f582263b2c2c98ed10042009c0538ee703ea035c06480d51dc210b4217842b1dba3b8c76f84bd091a13fa3cec5d104ae3b4a27fd3b70f3a13fa0facee703ea044c7658081050607142c98ed100c222ac38b87c7005e32bc7718c390af20e6c76e4c398d9e0a0cb1785d1187132be455802f259e3b7476b8caf124a39b2657c5931da215e40898ecb01020a0c0e282db22c922ae213842311563b720facee70b263b440308113005e029c2b78caf0d4a1aa40a98c390b4617442b78ee71d96071404082830e2e02dc3e387350e8e18443678ee32376055c0e281030042009c05380d50a32145c25c851b03f2065c766832f03e930e60898ecb038a164c7688283005a30e2657c56f1dce044c76581c50b263b4408b8115050600b434085471873095c7698841005e168e20e84270b463b822c9cc390b2516662c885990d0131669d683d4985f029c0ab815293033b8407c83b31c85164e016823e85070a0c139802d047e0a0c4c08ee7050e164a4c0c981086210ec4604981850609cc0108027005a029c06a8f21048116562c7859485073b441418ed904fa3b4c016917692330a1477380a708623a62483c6df0cea178a433c1cd12560bc476c4803806200741cf80c107861bfe89e8e42866f0b04a5794bc827b107421384231dc23b7476f808d100501b63668ecd037a0b6c05c8ed5014e01b40af81011dae0bbc76c8f77066d002e0e486ff00be032474b8ed30df6002c387828304f23b4476a88671c864f142cb8003875a3b72000c1c900be03240008003007204f476791d327860eb476e85971dce107414391e48f933b640e48ec9037e241a3e2c2c3022e574a03bc43b014e0a3c77a801900ed13f6247816100c202140e0841b0a52032405382770e32395c8e887c909fa3b2a103ced1040e3b7401287590ea61e843e28caf05ee230677088b587523b723e2c427050a15e403088fb072a3b6c007804d0f8a3b8c17b8f1e8f8b30ec76681c123ca035c89e472f81fe44f400f92fd1db60e8c2d1d12b1db9093e140824e85ef4674b2e82b1a536007c89a835d1db603961da8ee081c7029c139827b1dea3b52066d1b51ce9029e0668e43014e3b8405e92fb076a3b6a066c0a71d21032607280e90f89029e0538ee50192390c8ce83bb1db5029e0648e4318763b340538ed101c63b5413b80e70192390c05e9167014e3b443978ee305620bdc040800b1d96075c0ec8ec91db2033416f85a28e5f1cbc0ef8ec88e5f076c76581e11db2029c76882df243e168e39485a2856310941588edc8b473b640538ed10192390c93b89191d9d0bde0648e43014e3b4403081b9016e45842d18ec905ee3b8c0f081db1db2487c76545a3817a241217bc0c91c8630ec76680a71da203349c581d91db2123ca1e40cd83724b4a064c0a71da201840dc80c91dca033476c81d303b2078417b8ecd1d963b8c07080810b463b741589303107e3b5476d8277007646a2158c42908423b9c1588ede8b47033476c81d91d9602040f08ee303ba3b2417b80c91dca029c76881b9019e10942498913210103360648ee5019e033484042b186ca20aa066d131019a3b240e88ecd01c2075c765808103be3b8c0648ee50372034405e834b056207d428d8461014e3b441418061037218fc329881d1dce22d43b442b1a262033476481d11d9a03840eb8ecb0102077c77180a71da20a0c03081b90e821d1c3879603084a15bc4608edc81c7033c91440cda262029c76880c91dca06e406785a301c64202064c0a71da203240708ecd03a2073c0e98ec91d963b6416f9131019a41ac3959161000a46d438082b10ade348a064cfed2262032217bc1d303ba3b340af8ec88193455c76f8085014e3b446178ee318b206e44c08ee701920efc91d806f1db63b3c00291370ade45a4a19827d05ed032604280a71da201840dc80d1017a1bec38086ff0e461cbc9d98747213609f413b8ed91daa074c0ee81d90192195c7668ec91d9611849c584bd0a36065c3bc81f49c3f0efc76d4c5981a202f40548c591dce30bc771842508423b7476f8365077e4dbc76d84052a02580422f4c2f814e3b440dc81df03c207547648c2f1db1316605480b5014e3b440dc84291dc6077c0f089371db130f6a248ede985f3afc76648c1884222ae9b78ede9133039c07187c5987a3b32389c0e324750ac603780e5077e0ecc77081b79db644dc76e40cd83a2073c76491cb1d9503260e981dd03b23b3483b8ec8814f029c0648e43187230ba064d1310192029c0e88ecd01c201740ef8ee303ba3b640dc80bd019e01bc38186ff0de2033411f9637041a3b4c7678e771d2e3b54214841b05623b9c32b8ee0819b30e405340c9814e033c06480c3007200ec7678edb041a090411f86a905fe052c65f40a79d92033477387131c86029c89888ab036d1c4e05e87c51dba459c38947c5985e033c63f82410d523b5c06882eb0e7f4b741cb4713985e0b6c61d8ecd019a3b9c76488671daa039c837859397aa3b6209fc58b0481029e76481b9019e390c89881b701c2029c9d791610e0201bc1e383b100723b9476e94211d9d03363e280bd003a04fc06691c6827f390c2c98e431d9207940af8183027d164e10682151da602f476681cf03a63b2c76c831f04ce43dc2c98fb11dc9099e7698ecf1daa) (ReplayFast.packedGroup 6 0x93608180131d92072408981970506020c25c81c7022a3b4416f84f51dc600bc1cf856f054639d4773875512761e1419a8ecc838f10e42198ee3097a3b7a08ac28300263b240e4805f049204549dd87c7005e071c77383050ade16442c5938f1dca3b7c32285d30c1908c68ff820785b6090a08ac02f082a04540e3c597073d045620a8ee70846584476f411380263b240e4808300be0a0c39a80b70167105495540258e661d4c10582df0461004e01780251dce04544558013004a3b9c147829b02260a547658ed91da60c7c00d80bf05323b4413380b31dae082c14182330aea3b940e38e43005a08b42b183a71db5071e0bb91c68167004c0128ee705323b4403081131d960a6c76c82951da60c7c105828f1daa226405980d301020a0c081802f0ea21d4c8f8873123ca09440cb841f0ba2081a08ac013004a3b9c14c8ed1052a3b4c105828f1daa226414d8ed901a6044c7658117022a0a0c2b7858d1dba0b843ab8232804b004c0e38ed505120a2c7698ed1049a1d44012856f205d009612687510026071c76a828b1da20a24769820b0732009476e43998026034c182c02f073d09360898ecb0026071c76a828d1db20a24769831f05163b4410580b301a60a0c081802f23e21cc412881970ba2174c103c4b907e23b7a0e3c01301a6045c08a802f038e3b441038edd045f16641cf4207838e3b4476b81131d96004c14b8ed905223b4c18f82f5185e24944b241f587320f1c77241c7805e168c1178061113202cc00980d302263b2c0408117022a0a0c01787170de246d40e38ed903ea390c61d8ecd103a19143238ee51dc249dc7678399040d07d600980d3005e0e5c12641c781a602fc1498ed3041624140128e4303ea3b72059c01301a602fc0898ecb022e04540178021004e02cc0e381bb038a3b8c7668ed9257630ec7738e4303ea09361d88edc83eb029c3cd83991dc9004e01781f500260e5c76e4013849a3b9c0138021014e07d406a80d700263b642c98ed102263b2c1418579084e12fa126c0270042029c0fa80d501ae004c76c85931da201840898ecb0102045c08a8283005e0c1422b85d10bbe3b7c26a824d0ede1a042ee83491da60b6c10591ad0ea21d4c8f887a323ca09440c883d4849b029c009824d1db113560538115022e004c76c84570bbe3b7c2b7858d09aa3b722efc5db049a1a0222bc305004e008405381f501aa004c76c8117022a00bcacc86390ade163447c8edd1dca135476f83eb08ae0eac77044d5804e008405381f501aa035c0098ed90b263b440898ecb0506107c25fc4bf0376320c76644bf8102459416d8932860b009c01080a703ea035406b80131db2164c768806102263b2c0408117022a0a0c017802d0db61b743408ee3038e0c1476f8421097a1c5c38c91b50f4e0f5412b923f1da50f562e885471d210c162ed8d22849b1b6c182834883eb164c76883d503ea3b4c0898ecb022e12fc76e8439086610ec77184d51dbe3b9c0e384bd0ba609345ad44bf9e3e0f540fa8ed3082a03040098ed90b263b440898ecb0506009c2169275085e3b747738ee30af2071c42043d581923b842168edd124203247708c3b1d9a039c16ec72f1da907d60098ed903ea3b5c178892a83eb07d4219842b11810aae917860c83eb044c7658081050610542c98ed100c21c643d381f5005a095c126cedf1dce1054040828300c21c643d387170f8e174499f824d097a3b8c21c842f1dba3b842bc835b0c1a110c1e8424d882a00bc00d83d507a60d641f9838b1db507d620a802d087610f421b8edd1dc63b7c25e835b18b1004e2c98ed100c2044c76580810506040c01681c503ea13fc15587350026105421d843d086e1c6476e8ee31dbe1e9c25e904306b60c7c3ce83d480270aac39a81f509fe044c76581c50b263b440408117022a0a0c01680a7049a15bc2c68edd05c23b4c12b82dd0ba2177c7718edf084a12f400942e1838a0a0c081802f04160c7c420902f032e107c3a884b91dbe47c41f885d104a10b7612b85dd0bbe1a042698e98849b009c01080a701aa0aac39a81f509fe044c76581c50b263b4408b8115020600bc016876f1cae093476f8caf04ae455476984b91ead093601781f51cae508c76e84ff02263b2c0408283038a164c7688061022a045c0138021014e03543b787190f4e1c5c3af82ab0f0a1cd4081802d1c3a0d6c61c82570c7a3b4c36686d904160c7c849824d0d021d6c0cb82e105ba14dc2f984be9873018405385d107aa12e474c86810bba30e274cc6d90a31395e0fa84ff02263b2c0408283038a164c7688061005e045408b80270042029c06a876f0e321e9c1558735020600b47718e571dbe12f4821831f1da6095c2e88e9187aa0d6c4554e579d9632bc691c4cf07e132be03085d10bbe30e6ab28ed28edf1dbc77184251157508c76e476f814e508c76e84191dc21dbc20f8ede8edf32bc22b845929da185428b42ab83ea13fc0898ecb038a164c76880610102045c08a8283016e0aac20c84171dba3b7c2c6936e855700bc08a811703ea044c76581c501020a0c2c98ed100c213fc05b80270042029c20a80d518723b8c3b78755005a3b84174923d1d9a3b541a582ab0c7e22ac76e841f1dbe32bc2b7902f28923b4a657c6370c76176c36c86809873109476e88ab8b1a508a27fc021004e)) (q (ReplayFast.packedGroup 6 0x72c249805f0506065c8ff8e971185065e0128ecb0236226476a828b2cae15bc151411581463b441268ed511320b6c0098ec9039602cc76e8493005a090c075823e8147004c764811505be028c76c4115832e3b540598edd06723b9c2bc811500263b240e584930506040c1518f4b23fd028e0518ecd032e3b540598edd06723b9c2bc811509da009476580131d920a0c081801b014e0b6c76b82b7068e3b4ca428083045e035c07086fe845f072c249951f23a1028e0cb8ed501663b7419c8ee70af204540098ec90396124c14180a7045e028c7a5823705b613d2117c1971daa02cc76e83391dce15e408a80131d92029c1ea822f054504560598edd00263b240818289051a3b4c76c82df022a20221eac0b31dba065c76a80131d92072c24982830206029c97391d08673065c76a80131d92072c0598edd09260a0c08180a7051e13fc0fa91ff045f0b6c27d41f5805a020c0428c3d1da5065e0098ec9039602cc76e84930506040c00d8899032e390c1178ee703ea49ac8e841f5805a07d2117c89900263b240e580b31dba124c1418579016d065e44c80131d92072c0598edd09260a0c01680b70af23b9c0cb81f5810602147698edf052a51220cbc0131d920a0c0e580b31dba124c081920b23a102de3cf96330729009601281f51dce02dc76880131d92070c04080b31dba0a0c0818021004e029c14784ff032e035477a80fb01fe390c7668ee102be1064acb87711dc60b6c19c419783ea3b9c0598edd08623c7a012ced500263b2405b8ed1032e0b7c76c82db004a12fa0cbced5004a02dc76880b31dba004c7648021004e029c0cb8ed9045e105420c89a901aa0ba472187fb1d9908be76a8899045d065e0128899016e3b440098ec901663b740cb8491102d065e0598edd00263b240108027014e105420c80d51dc203e41748e43144a3b32012c89903ea3b9c05b8ed100263b240e180b31dba0a0c081802f014e034c14d82951db23b4c16f831f004a08bc0cb8425083e12e47718edf07e218b428c41f5816e3b440098ec9038602cc76e82830af2109c1ea84d51daa22640fa82df08ae3b6226ac3d501663b7405b8ed10af2004c76482891da6124479243d581663b7405b8ed10af2004c76480a707aa135415184fb85be13d619f8ed889ab004c76480b71da207d416f8ed907aa12fa0fac0b303ea3b721eac0b31dba109c05b8ed10af2004c76481c301020a0c16d9165054702cc76e80131d92040c0108027014e035c06480d51dc210bc2158ee3102a3b7a05bc02d016e0a8c44c871d1da90a8e0c680b7054600b4103822e854702cc76e80131d920084013802d014e1054213842508323b9c7718ee10532479c91e824701aa0b0c07c811d1c8611d40369534816f00b405b8267852e044e5ea823e816f02dc7728113019222647708ed5051648a2089c56f1db202dc77285810b0e044c0598edd1dce07d621381f4845f02cc76e81f580263b2404081c302060a0c24891fe822702cc76e8ee7084e004c76481c30102017c1418103005e00b405382db049a3b5444c823f2c6e1c4438b80d31da61cc43e3831f032e12e42f283f11dbe174c821861125d63b8a05bc18d01663b740098021004e029c2d38113053202dc20a84191302035205bc013016606342d38113053213fc76481c301023b7402f82830206008401380a7016e458411788091dc610f406a83ab1301044eaef85d70b3619ec08e40b387aa390c0098ec9005e02cc0e581c31dc63b2c21c8119023607d2059c0131d92099c0898ed105be3b6405982a30ade0b6c14180a708ae0cfa25fc0a7067d115e14682931daa3b4c44c8840822702cc151826705b6004c764805f005a165c2c592112c6e08fc7738ee51daa3b4c14b864511323b640e4811327760cac378963a87ab00bc00d913d073303041cb433985be0cd69448ed8860b3b649c88ed285c3004c7648021004e029c95e80ff1db2492c16f8ed0854700bc1cd4267a55610e477180131d9210540e5842d1dc20324081828308663b7c042848f23fd071e1e18e42827b585c77241158e5239d2089c08300263b241418103004e00b405381c902263b5408a8ed10516071c9258ef501f6390c766815f049a1dc409e8ee70b2e0902126c28b045f00b47ed41c782263b5408a8ed10516004c76481c90106017c141802d082a10e4219843b016e1c5c7718edf1dce1e143e385d324821b3c16d86110ade091a08ac0131d920724041805f05060b7c08a8415087210ec05b8ee31dce1e14920411580263b2416f820b02263b540e4808300be0a0c0178021004e029c08a875d0f06479412883390c163b9c147807701aa390c07d8ecd02be4702089c0131d920724041805f050600bc0e38edf02263b4416f822f022a1e0c8f28335082e10847668ee11fae3b8a117c415087210ec9dd8ee3049a3b9a089c1131d96046c08c80131d92072402f802d0b3208bc0698415087210ec12393bb1dc63b9c16d824d8f0e4902117c1131d96046408d85990609071e0898ecb023604640178433038e08bc76841c78866044c76580131d920724041805f0506040c017820b05be04543ae878323ca094419c85d1132a46b4771875509f64584a0841158ea64a0c73a411380263b240e483290492040c0c68113032e12e40e38115049a3b7c8b585d1239d) (q (ReplayFast.packedGroup 6 0x390c1dc8edb2b72144a0cbc74d0e0505362b780a7051656e4a06414580ee0f1c72140e582ae0532071c217048101de03b8edd01ca3b940a281b71dc101de03b80f9028a3b8203bc0e31dce01dc76a843b01ca3b9403e8c3b1d9a019405380d504e60a6414a829b1da23b4c76c820b032e15bc11987530eda39dc77d419798763b340718ee705363b640df82951da6020c03b8ed501ca3b9414c8ed100c209cc44c89031dc2192440e87690e1e105c76f83652845038e0728ee501c615c476e85731da215bc0cb80bf121d065e0728ee501c615bc2b88edd0ae63b4489e937f1175038e0cb8ee101ca3b940718edd036f46741d28eda832f038c76e80e5032d038e07181b71daa30ec76684391dc610b4770852303c614c45b241e388663b7c2168ee101820394772913f25f6155420693990ad22caa0dbc0e308663b7c0428c3b1d9a10e477181c1085a3b8429180e51dca190c06484150182180414e827b0cbe227422592fb2731038e0728ee500fa029c0db8ed101c63b5407b924a81c706dc7688c7f18763b340718ee304ce3b640df834b05ee3b8420e80e51dca191414e86011dc2197c44f889d213d038e0728ee50c8a01f40718c3b1d9a078c1338ed883c710a4367881d0c1e1e5c3b441b781ca3b9403e80e318763b341588ee30382078c76c81f51daa226432281b7103907d61588ee303c63b643678c3b1d9a070421480e51dca01f40718065014e03dc9278ed3205e21043ac80c90f123b84b1785d319ae3b7a0f1c42901ca3b9403e8c3b1d9a029c4c98ed5051a3bd20dbc06101ca3b9403e8065001e1db43b48753262a08cca168edf040a3b3c1b2804b00650516072811987823b92072c1451dc222d407282b11dc503960bb8ed11272039476a81451dc204647648c3b09fa3b320bbc58b26fe0e72072d2fd1db603940a2c2dd028a03e489e801f2255051664a88990b4e029477381191d9230ec76680f922ce0bdc7718429037a3b7489a8493003a0134a3d8edb11f60d5c76883950ade081c818411982323b8407c8904827f10dc1478ef48233046476e8ed702ee05ea08cc3a11db601349378ed6822b040c089c3c51dc9040e401813e81d70bbc19f40cd9d92072449b40b787620ef40db40b3a26e3b6a054c5410ad5029605480f91c86029477240a99dca02a489a92fb003e3b6c415965a8153390c052c431077a0ec476d92c31db9028e1ae882a80db0a2c089402183463b2a009cecd1c86004c01092e11da9004e01280a700260a3c91e4025801e00a400c802b011a01f476f8ee5083e3b742c29424804301a40108ed080273b347218ed50026105405380d500423b4401280a300da029498c8f010c75029620a80a70a2d028e76c834b1c86004c0af80a9016a078c79e8ee51d9e161c1539107192500967668e4300423b4405386dd00262f541a440218ff6289416d833480270a6414d8ed1144a3b62007c0a7004e008401780131d9202cc76e80251d96046408d800f082a109c212841f08323b9c7718edf1dc2132c1f883e90bb61a0436c91330e923b34a968299051e0a6c7688ed51db20bdc5128e42801f009476580131d920a0c0818021004e029c0078ee3049a02940518ee703ea10f406a80b71dc20ba492e80f91d9a3b54721815f040502de05988b4814702cc76e80eb1da215e40078ee3014a028c12680131d920a0c0108027016e06f47668c3b26123c4472140a5849a03ac76880b31dba004c7648283022a02941178ee70af208dc76c82931da60ea48178ee10eb21e849db88fb1dbe44b476d40a581a609340758ed1001e3b8c0598edd00263b2408180a5019222647708ed505c20a3c14481451dce3b4c3958579019908be12680eb1da2004c764828302060a6c14a8ed91da6072416f9254822b09340758ed1001e3b8c0128ecb00263b24141810309963b7c0428115045e3b9c14d8ed90392490a117c115004a3b2c0078ee309963b7c25c824d01d63b440598edd00263b241418579046e1e6476c85d305263b4a08ac0d3049a003c77180131d92040c05280c911323b8476a82e1051e0a240a28ee71da61c943d1823081d702cc76e80131d92124411780131d9204541458ed511320a5c76c81c901d508c60128ecb01663b7425c84cb10323b7a117c0131d9202cc76e8491022a0a2c76a889900263b2414b8ed903920a4476980830506040c0168230822b08bc08a424d81663b740098f6a845f0094765811b01663b74017801b0042009c016823f048254542c0819787563b9208ac00f1dc6028c0598edd00263b240108027014e3b84984842f1d9a03540de80f91c86057c248800f1dc6009476580b31dba004c76482830206474404283a71dbe3b6c265912c8147008401380a701ae032406a842f1dc1003e01680a31da2045414b8fdb01463b4408a829700263b240e580b31dba124c0128ecb023604641418103005a202439687a1032e47fc0418085001e3b4c76f83950ade20a412385e106061a020cbc02d045d04560518ed1005a3b6408a819711323b54145822f854615bc12041979db2065c0598edd0206004c764811510121cb43d091d301463b440e58493004a3b2c08c805f050600b48ff8e97001e3b4c1ca82910ade07d41238ee7061a1a9c367891c832f02cc76e810300263b2408a88090e5a1e848e980a31da2) (ReplayFast.packedGroup 6 0x13cc6ee41198d520c3208ac1151e9e05a4737411582c6057472e4113aad61792081c0cf048104067108e23255103ae26d85f1079a0ff47da40e5a67e59342f140b39172276406a406980d202ca06fd44711a503362f6940481931804b0740bb84960c82055c3e10bd1029eb4d84e709c6364a052c40b0622104204bc6c10d0e553203bc67d0cea0c2a036c5f90c0614f4136403b88360734387403985364ea2012c10d0345008643d88d506620ccc4cf40138836037c1fb84bd032a1ce439a87a70e160f3c0038096801f003c83c82652079003e1348261206d002e1ac9394800b18cc31d84370bd1000e1ed93048003000416d80211da2029476480050006002c8d18ecf0e9e3d82005c0771c86004c002800b0005000603b8e4300260014001800100173b54080827b001e3b9c0818edc800300847688005014a3b2400180011db2002c769874f1d9e0834036400b80023b640108ed1042a45da000c00301fe3b840108ed1014a3b2403b8e4300263b340af8005016a02c406b828700023b9c03786fb0016516a010c021000a09dc1578ed4804301dc7218003000a0a1477380bb12323b8413b8ed50caa044a009c0210005003e00282791db209d4769827b1dce09dc7688bd5222900160018021000a01dc01280030202003c76f80130199003e0528ec900ee108c210800e80270294764800300ee106421384251dc20ba4007cee700263b8a002c0051da2003c00180bf014e03ac76b4005814a01dc721920b001e00ec0028003014a3b240de8ecd00430084174400580723b540528ec90006035c06080771c8601748f291a912261d4c0028233072644ba01dc0a51d92000c06b80771c86020c04080ab1da63b2c09091c08073003c0528ec90006035c03b8e4301f63b340de91c105b600e40418081171500e60528ec9000603ec76681bd01fe3b8406b80c100ee390c02e91a900763b6c1d693111db9003e00180d700ee390c02e80a51d923b640e4811523ca474c38786fb01ca030408c8edb001e3b4416f9165019215bc1d685131db9003e07280771c86003c01c8ecf041a000c05bc0bf047d003e07280a51d923b640e480771c86017400180d7022a1c3c37d81191db6003c05391a91e0e3b3405b82e8823301dc721803b0006035c03b8e43001e029c1dc806f05d206da08ac0e5014a3b2476c81151da20b7c43a4115a0e203960728ed8816f01dc7218003018202da072c0e501023b2c00780a70335039616d80a51d92072400180d700ee390c02e91e523a60084064c0a51d92000c03b8e43001e029c1748ecd239a3bb205bcc831dba0f1409e40b3841a32fa012c00301fe0092052c0a51dba003c053892d029d029600780a702aa053c47f815705b6000c06b80c100ee390c0108ee105d203fc766818b1daa0bd417882f905da3b4476c950904ee06fc2b7823480d7127c2548cf08007000c012cee1004301dc0e34003804a08bc76e806b0192000c768827700ee390c44c80a7085a0084052807d01aa0a5476980b7108215bc1df80b2816f00841178edd00d610b405380a500fa035414d8118804308bc76e80210ade5992010c1151dbe3b9c1178edd085a029c03580b702324e4476985d300063b441058025019209dc007902f0ea21d648f887a30f120944306863f08be0fcc1e984b90322008205bc1151dbe02141178edd085a009403580c900063b4413b8899014e02dc42080e5060902de03b8e430ade02da072c0250192000c768827700ee390c44c805d001e029c8b49165000a0b6c16f91a901ca3b2208cced9085a029c0e681bf1dc63b3495091450a56466428b4115845e03368ab8edc804b08bc76e80251dce108c49c402582323b8c06480031da209dc44c80771c8604540668ed9045e3b7403580252575046606480031da209dc44c80771c8604540668ed9045e3b7403580a7083610a42108ee11dce3b7c14d91d6822b003c053814f001e029c47f815482070ecc052400380ee390c08a8ee100060454770810301a601dc72181192c2e3bc208cc11502323b8208ac10305223b4c14c8ee70192226403b8e43022a3b9432281451d9e1dac2e885d31dbe26cc70f4145822a3b9410680771c86040c0628069001e0efc76d805900660d747f64115845e494c76e4103820608bc76e410382063b8403480a7085a0354015807d1dca162c96a410380ee390c08988b50b16040a064c0771c863b540a28ee5040e080c77080c91da20a2c2c581148193080c7708ed5040e01ac05382670192107420b8ee71dbe0a3c04680d481933b540a28ee50192489477340c99daa053411b8ed304fa080c77080c900ee390c02e81f5010647943a98e7505b6099c103806b001e029c1268edf011a03541468ed905be0554764424d9daa053411b8ed304fa080c77080c900ee390c02e81f5010647943a98e750e2e1d7c38c8789041609342e9828d0c2209441998ed883eb3b5c0fa8ed484cf08dc769827d00ee390c76b82031dc2032476a8207029a01740698415087210cc21d8ee31dbe3b9c126886703963b22126c5d301061c643c482aa846f078c76a42039daa05141014231880a117a117c0771241081e0a288c104074e9c77241f5a56a1f220a6c1451dca05349d38ee083c70a2415641b79e0e3b320a6c1451dca4894773814d1da215e476e856f00ee)))) (q (q (ReplayFast.packedGroup 6 0x428c14090749b6f09d413d90849b6335d4b394993810247721b5c08d0d020dac4c94da5898e10d4ad143fba1ca0fec7a24d758112445c63f80249a472b0c54e84f71521335e0c7866a995f1a143438d9a8f3b1a3c3ce49ef854227ba64ac48f09224342649c6a919053236ab5870c99070aec91a4c7f8d0231d623a8473006501be6428d270656337a01ec0dd007a01ba633c6e10a31298e5318a71093229920ddd0111fe63cac29481ba98bb12642548b4698b324bc92d4c3d987a12441a5909c987b3f2c24890ce98772e1456e82a1163d30e629a81d50a5930be2a08bd58c52148a5c5c481229d2dbe371852f0c9214b251cc0d107d1289627094a293db116433049d98d7a1b0c67149c38726393237ec76f0dfa00da379c4930de526fe7d291af061526ee24c89c293531a0c907499f98ea0e4c62e487b817a034423047278e4e21ec52649959b6e37ea05bc0b72279264e03280492cf92606863961b20c11d8ea2684e709ca29c22ebc763000101be08381ab246d00de01b80e102ca01ba2d1c5d70b4524ee2298663081e03c4499493983d254da246c48d091e3f2249bc6790cfa1672499c40f0e12102a496c92d1ac617fc605492d8bfa17ec5e9492baa36302c2f98e08924b17f42fd8aca924317dc3fc491d8b5a14e4b3149198d4e140c37149138e7e1692487d64b0cf64d12482c5cd263d1fce0c788868fc705d40fe46718d0a1fca191c77b0f7a0c8c33887e28523076c0cf4097831e1b0c04b85210521240e1ae848291ff03d48ec48fb8032595247cc32f0f61237e6d285f11a6d18be296853509da18ba261c32b098518be0f2862e91bb0cac99548d5968612ac5c448d39cbe058c7a848cb82c23952461c345051a4f9a1a1c42d06851ec61a787b1241923062dc8b16917f28ec26e8c90917714bc0ba81d1116918a631493048987139c0c78469098646aa393c72710f721ec5308333144d22d67f081fb0a5d22ae0f295da9133138ca25409981b60262443c32b235521ee197832b1471219e0f7959090833dcc0ac8fa6903b34d42f68d3690332cac2fa8b2e902f49e4a149639082520562b580a92a892026229866290071b8c0ec82e88ff758fc7a647eba81e13323efc1d925fd1f262a0856726ca4dc23ddc8dd11bd1eb607a87488f3f221c97a85328f3b1a443458c668f3754e434e8c88888313bc22080ea888b111407541f3a9ca37d2095c12b026200ca0ddc1bb03e51e662fc94f08c9303f4324425f8b62097a3cbc161117d17662de85d88eb30eac3d643dd87ba5a72231c5f508c508060ea8200838b1d648cc4095838a02522ccc41f1cf90c0607f859885c30c04170478b8096496a09fc08d027d1e1e36e94f48f0b151c7cc407382de01ca3c1c15d2c291dbe0d2928e8eaf1ab43ab476d8d7a50ea3b5c0650f151da616195808c9b1afc326464f8bf2193a3aec6bf2a5d1d6698093da8eaf1a2c739475589fa27b23a8c5ef0fbd0b0616094bc8e9f16e49d846f38de6569a3a2c0ef261d07ce06d81f28387070c3a24231885608c23a6c6771d291d263a483b107520e8c75c47498e920ef41da8ebc8e93437c1e18eb68e73514c85c4735852e09121a9c68506a51cc6361926c8e5f0cac37c472ba3fa46aa394c50b25a113fe30384fe8e3b180490a46ff83de18ba37dc23b043d1be615c8f948db7591c95884848d9f13740c787ba8ce71a0c8bc465fa6e626cc9994649886200e2323c6850b5a14e42fd91592cc5190e29c85ad0af518bea1f8fe28c3311b402a92908c233f8422f852c8c1f14d48ce81828c170e1c2f0c38d00a6103a2efcdf3031e2b022ebc5d71c26182470b45d78c0a181c70845a39c2a386c3018e188b3310c497645938bde17f45dd458da5e21342138c09309d2446413845698c4a4c122aac5f50c0a49f4a0045238bd2178c14a863a89ff1fac32544fd894226ea27dd5f10cc513d664694f7137e128c6ba43d587aa232c77744f38b86159a071c30d061e0a5c07144d5852e091a0d9c18f03d20cac0d99321235512fe33b936c88af063c8d540ab815619ecb16444ba8be196a21dc167252d106e0b3928a883314e434c8672882b11b41f09677091110462f7954e881b161cb1343fd8d4a141c31786de828b10d40a24347833606840ed84cc8017108c0054335866a0d1c59543d5811e232c7d482691f650f4e00e802d026d0d9614b92be86af02fc9714349805a00c4a74933907190d1e1b893c08673015c952433586ea4f0218fc0ef013d0c1602992a485ef47d4a0042ef8d861f2a176c6a50dc50ba693f86e285c307749c942df88560fa216ec0b9018607fa158c24b01990aae2d385670b5d0a9e376866d0aad0a8e15d95d52a550a4699d81b2851f013c9b3409d81de013c04e4283a5ba0e6a13ec47508e6449a13ccc23186909de19591090df20d42136d4e51c05099e2d885b716dd097e2d68b7284a300c412a825b052a18d2126c6a50d3e172a11bc3e1258d08d674d908d0772422a119c02d003608b2117c5c326be016496442158c2a1b82105c619256d019e1bb8066840f19ec11583850ad5080e1c0848883eb19b488e41cd85760c5409782d8839307a494241c78d1e2d120dbc4e90bee1bb20c8d0b120f60c7c7fc414d8826103c0a2c35f07e104f604684352745003e0078f2d1e2e097c79341219b62) (ReplayFast.packedGroup 6 0x13127c6c4390e7d3e2627189a89eef142444a4e1d842a387436f4f73acce1b827b8cee309090f2e09983ca9ed72dbc36f4f618d4a21b43404f5b82660cb213bc2a104ed3d5e03a82d89ea302fc8a14f4f8b0e15f4b3d4e81818203440fd4e6b9cd63a027a5c5090dc53d1619d95fa9e7f1a7c5b794849e7b0cac0f8918b0df13ce631291209e5730f418949138cf619fc48940b181e2027a00bc0170161121e00b848684c3005c1304d75802e35d263fc01718fd31d600b8c7496df005c5b7412b802e04aa324c0170c9113ee00b84fa84fb005c13e413d802e04f21a4c017069121b600b886c9e4f005cac142a3802e0a8a059c0170165082e00b820a997f005c65f4039802e00e247bc01711ed3c9600b95149e43005c99a4f1f802e57e2093c017024d277e00b89de9e3b005c8f34621802e188278bc0172b613c4e00b95749e23005ca964f07802e55ba780c01726713bee00b93a49df3005c9c84ef1802e4c4a777c01725753bb600b92bc9dcf005c8a94ee5802e449a06ac01701a900ce00b80329dc7005c8864ee183de224276fc50326793b76281962b2a92134211bc61507c208dca2a821d0cea3b6e14982149db3455c2d24ed78c2a499c36f86770cea1a9c26782b72c153b569988e1e8bb718542818e1f0bb6499c33b86a72c160adcb154ed385e25892768c5031c46184433b94369d9f1a947114ecd8d4e388a765c2bb0e7d3b26ae5865c9d83083cb054ebf8cf219f415e821522ee582a74dc453291214d41eb80ef09f224cc00f91549d33151caf44e9786562262395c18f0e553a5602984f89d231a444d44e1d9c3a0a4c10e8e73247138769638e1d2c1539f600b86150cb658349e489070bc64af433a82149cef51741bb83cd248a53fc1a54e75805a542a739c6772b4636949664e6f8c5a0952027c0a127de013c2444e6581424fbc02880a89cbf4d2c2664e5d87c24c942684e578b9a159a729c5cd26c9176e281867b0cea13342ed8e1e9c87005c8fd4e23802e140c7b28b6f1c3d38860fc95ee9c3f140c36f479191221e443cc4e1d8a9a5072064c249019137d631294069b6f140c29745e18bc245c26d8c6c1224932561bc8482992703fc9254c598216053a61ecf1d029d2fa6125875097b7392c0b183d49327180c3cc49278cfe12223d0ce6902ba39623cbc32b2b9a44223c5c6c12bfd1dc664a8fcc8ebf17ec29c96068eb314e49e8474189ba0bba396c5470c4a4c1a38bd4550cf64cf2387c13326ad1c1629c85a90aad163e34292a689972dd42d68b7c87f70fec762960921e511065b58b8316a22d7c2208b30884f178c2f482950e3d0fee72987591d810e561bf8fc0872303d497d848a86d71514106856686ab548c5f4849917b50d2ea00839129310bfe0f0940706810bee17d81ab034e3dc217dc001034a3c4a130c089238902560d38094849f3cc40d6901882ef05dc2dc892716e505de7328b84816f51cc1c64065809a44f41ae83988023012c106913d017e03049dc801102ee164498882608023083402580b7227a02fc9dc80110b0e163c127804b227a019405c82bb0d5231fc9008c930d02443407c80c1238655f4b3a8261029a4b5a130c04b0375093e032804b041a44f400880b9016e02fc9dc858f05761aa463f8587133a06ee2b2822c8287554c05acd05092e33ea058c2ff18fe2672008c20d009602dc89e80bf2772480407c88ff18b202c47ad814300220ea405a83a3204502d62b7815705b6035c05a84910f2e1cb43d081bb084e51948ba41bb874643a205ac3a31fa10046032804b041a02dc89e80b9017e4ee462c86a90b023d6c07c80c1017a23fc0089027016a146c29090f10a22145c9b98c7f29ba0bac8a340b5809644f407c801121ea23fc813913f213a02fc9dc9201041a02dc62c81431faa1604354815705b6035c06080bd037610a421190f121da02d48678c670696132c9098109201106ee032804b227a02fc9dc9201041a02dc62c814301f200447ea88ff204e06f48e18f3f00fe017c05885810d52055c16d80d7227e45d4387877113261d040829009250e3e3461e817d05f636c2008c04b227a02fc9dc820d016e31648e18f5b00220ed479c4011809644f405f93b9041a02dc62c81431eb600441da8fce8023012c10680b7227a02fc9dc8c591eb623fc00883b52041004602591c3041a02dc900913d017e4ee462c8f5b0162055c16d80d706aa00447c9817d217d00468e1804b227a035c10680b705b648040ab80b1017e4ee462c8f5b06aa06f409c805f00fe10743b889930e1e1c5c00887410ebe06ec1da8f8883773e94900817d009644f405f93b900ca083405b8c590b021aa40ab913f11fe470c15d8c931b6202d47f781bb200e09841274355837a01fc08287050ee210741fd40b1a27e02c47d28db6816b083402580b7227a02fc9dc86a911fe4804b3491bd05f60dac0c240b1809644f405f93b9041a02dc62c878b1f4a583c025913d017e4ee42c0820d016e1aa42b7920102ae03e406080b9227e019405880b502863ee413a8fbc8287012c89e80bf2772160410680b70d5203e406080bd017223fc032966905fe08b463f86810b7e319c886853329b902d689f8287050209ec7d9966920e502c605a80b105b612440a1872d0f420e541aa835b075255bc63f83f121f60a048434db79b6e)) (q (ReplayFast.packedGroup 6 0x1c3c7f6859b118240445958b4916ae357ca8e4d4b89ba352a88ac5b916c712c45b14d2b895634ac2dd8b3e99b31b0c35f8cd89fe7139c2728a6e9a573fcca53836f0d5a12acaaa94dd0d7e3fb434184a12ab20f0453a90ef1a55444627384df13fd3b2e57086d2864f0ae4193459b802e2bba1b5c86d0b39005e765836b002e1a9c2cd807d0b4e577415d822904563e3c77186810ac2121a765c5a70b360dac2b3867b213a04b42424d95a1ee1a9c7a580b2984f3a0429947eb8cf6140c3f58e1e933b0dec2b2433d867a309a1b5cd951e0e005c2d38fb918ba005c2cd85a706d60aec9c1807d04fa0ff43538ecb125e54342d386a707fa3b2ca1c892f05764e0c03e827d045608a47a2853f1e9615949a5899d1e22103c1688ef12be60c32886d60f253e18ac1f45107821e04da46fc23b0615207640e85f711bd43ee29f943906ba53326cac59b00fa005c78f8d9499331b0c35f8c98a1ef0cec311870c82970df40a550f186fe1592826c9e90be6263a00bc0171e0e41342cd853f0d5201f42d395dd0aca533411d814a82573b8c09550eda8e243a62769644a09b005c82650e5ac7a062a591cb2309d227e286fc4e513ed41362dd902189562cfa7e7c5a70ad93c1e2dd85b316f5317662e8fce99ff0c541618ee48c3b561c56f436b8a7e41320a5c53f070a3632095c12b0909005e00b85a7029648847f7866285d713742748d4c8297005c229859b087e169c0a595dd00fa0bacae386bd051a0dbc1b5856485d7169caee807d0d52529ca15853f00b20baa0a5c59b0b4e33fcac7859b0b4e052c2a1856506de33fc00b861d2b8e1af48108f070cc540862cd85a70296150c2b2836f19fe005c30e95c70d7a56e49138f07887e0a3634185b315ae280c8778b2c82971ab42cd80170c3a33fc03e85a721be19f433a854521360a340a586630cba116493a830b062a1d520a5c5a70b36005c30e8cff21be0a340a5916f2bee158419686eb029d052e2d3859b002e187467f90df0a8a15b411582d102950ace1598a029b2b16cc2508b4a851b151484d85410cea19f4189828d2b4a198a146c28d055a56e422c922699ff3fb400b461d80fa529ca1580590c3a00bc1b082a28c3b529ca1580590a7e1aa403e85a7299a437c783823b290e202449d8c7f0c2618748f9930a86d719ec2a2902082274f14089414b8b4e052c1b54ca9994a127c6544cf59b2a127c6c0406b80d633fc24c8cf494f3500c53c50df8aca4abc2b34017802e410e2589042a14754048ca509f845607321b5c67d06d5427603e85a70ada159c1c28f20948301f42d38f21197e15920a5c07d0b4e19d4790814b213601dcabe8a411185426eab5946aa1270dfc9ba964a86d719d41b5508d80fa169c780c56d06f63c02845c18711fe06121b5c30f06d60c321cad5dd06fe0e542b285450255410e2d98b6486d70dacacd40178b36529ca15908b203a016429f86a900fa169c00b95dd05d7410ca66401780b214fc354807d0b4e53a41c4934b06ba50e400893832292005c1758186a1171ab42cd94a706fe5372843c0c101a207fa7a5c6a7067a3d2a2cdc59b0e9d4216018801f0459376e2748d30932b26546ed5081914610d48375077a78a153c2f25075843a179a839c1850312012489a5071a6aa590c451506f88da59da53bc4db14ed41ae05e9504a08708ec6c6503789021a02818c6130cb515262a58548a04711b434050219f1e12226c6cee31e4935de6bb8d8c9f9f2cd424f8b3891373f747d2889a9f9b08cc23b4a41857601f42d38077061e077493a921b0cb92696239847507d64bd4268459b8d523f44341807d0b4e0aec2cd8ff31f9a04cc19682330c32071452090112b5a40c4300861f0c26515c40f89a50b2a496c034846f00a24dec6af87cb0b72355a7e6c59b2039152633d85491f1e12124d2c31505761aa4185830f03ba0d122cdc2bb0d523f4403e89a51fe6166c30d861f201204cc18a8fcf090a0cb47e6848aa013128425b896c9f9f0aec35495d90615269615d86a91fa201f47f989a502661214196848b1fda11c49498cbe934b23047e894092022166c300868b0a5e0794a9b84b71349166e7f98fd10b4e166a7c7c1351f9d166ea438f8f0b35290635485a72046169ca354379948212142418379025529062378ee302560e0424545178a2e076c2694903948213dc521459b8d52166c810846f12053e3e33d854920123e3a818d0110b724d345b1502f8b3e167421c95fc860b102c182840ea047167c2ce8549204344ac32d50118b722dda804d59d0909401e35688d49fe716e459dc4ab16753fb603e85a71fd93fbe8bf85349fdb114c7efd48909f64d024d2c5b913493f6e08681a09fab13dc8cb4fd18d5a05da138c5ff04e13f3e096803299af137466b42c3858657827e6c47100d13f2e11d85a09f9331d41514fc18d7a47da705c6bd0d7e382a7dec10b061d3ee63c28fa52d093ed6965949f2a750c8e19995ed09e2063c191881e9f674814455c8ab0da91d4e3a9902e9f2b04ec15c83331f6a3e523f3c333221e47f47d987e69f6b1dd47ef877b1f6713b48d5818d11453ec60c784dd1f313ea6b1b95c884df0a841374f998ff247f43f444338c4e507c21993049db33b64982432784960c9a10dc21b04b504060f7809302013e4e28882e8864f0f34235818f064e) (q (ReplayFast.packedGroup 6 0x1abc3ff877b14e928fe5f3849917e511964e786bf0d220a34099935709160dbc88d84651d223a6c7034465a6ae11924e7c691051a1abc3ff877b0d7e273c53e83550be6238c51f8e9094fb04cc9a449cf98ba1a44099848b29522d8a42fc2eb1292273c42f8691051a1abc3ff877b095629d6250955911c6329242fc28d02664d5c242846f08e2217c2f985f109422f1242fc6910d5e20043ff86bf0d063a44250885f2976137469e49cf8d220a3435787ff0d7e25246af89cf14fa2c8c53a4a7d8f9e1afc7868a7c939f1afc14681332ab6273a53ec49914fa2992566cd9d0932372253ed697151529d614694eb1351294e29f8c6c82730b9c0f281390c1d273e38788c1051a357c4d449ab894229d2459c4b1094234fa3c5c4a11af9164e53a839314f911962508a8b09ba36ba175c6910b260bac232828d0d5e1e2c3ff47f789b229523c5c9f519561afc855446592920a3438781331166122c1bf86830d5e1ffc4008c8b08ca1d04a5d8ce688cb293c3c58a5485d7554c2c98949051a1c3c09988b3090a509c245846508e20dfc0488ee528561afc34886830d5e26a43ff8c8b057227d43fb82ea8723122c4d5839121c9164e4e78d010b26126467b49cf8bde164c35f8691051a1abc3ff8b0f0932294a2c9c9490266122c387869106de1afc146911b19e2164a4d5c4850316061c23881f702a9268635f853b236d22ce2f98bb311660dfc4878fdf169212222c9c593135126762f789a8932f26747728f009293273c4a484b70942265a4a4c6bf051a1a4456684b713561abc3ff877b12c217cc47189a91342139c4a449a18ef6238c4d049ab93562b3625b90ef0d220a3435787ff0d06437ca5d89b51fb2243cb25837f159a122a877c4b70d220a3486f90ef222312844e6485f90be2a1c772878b121e29926d6ca8909ba36b2877c6bf0bde446c4d4836f09ba4dcc25089c8936b12844da50df8942254256ccad921731e5c58250af95ce3c344f84bb583d62ed2855cf0d161d322e51d94bb191542062f98f0ca0e30df478950118cee1b8a64ccc99135132ae2f985ed17792ece2f985f117652f7e5ef88e31955217642e83a71d4d327e2508c4e9327264caab4a598be617c45c749db993e2eaa4d7ca5913b626bc68942038cfe080a265c74f09951e6e347879a83eb19940fa434980520d227d5c4351f551f7e33c87de8e0b17d43824ff388a6104a5c5c3611715080607e8200933b150c4ce4caf8d0632ba7efc46f2a513c0e35f9322854f1a141534c638d7a48122eac5ed0ba91066342841883eb1b140fa4349803a0d223dfc4db0f7d2e465c88f0318c5296652c895503e22a82781c44322153af685b90bd0742430a53cca790952127c53a49ab895612dc4d54eb78cee244a754c5191169273e25b84a1139d39468698eb3074e4332685c67f0592342a705d06f07d603449a190808fbf19fc3ef962a871f47e402b838e9bc703448384ddd88be1f926edc68123f21204afb4dc188a646147ef48d78f7617f446b4db9866242c26cccd8f09c629fa6bbc22105aa52ac2ad4cc5949a13746624d739bc6135c26e8aaa9ab729d426e8d729aa313744d44d4f9a9e139c26c8a2e9a9f314426e8a2a9a9719fc685d5290405200e2368503100658aa678ca5909ba342a507ca0f09ba2e9a506ca0d09c62e52101c2bd1f1e080c7894527a216149c4484a5399e23c345294d358a064cb4af74a6d9a6a2a6426d8a6c9a6b13742748d4e9673531c59c84e91ab534b634186ed13521f44333868f0d22155c62f4c6d8d4a31fa566c12d08de3b9255cc4dd18d9299e0a8962914bb11c424246cf88d613dc3674a49805e0faa4e8ca351572288452e88e3149126ee56682a1161d230646084e91a9512be4dd8d7d095e2742531ca6714c613a426e8d2c94ef29dc53f84e514d929de27384e91a69298e5338a7714c533ae7f98cea9a8b28042748b2a9a6f005c57a4d2b9b3212646e24d199a8a17c46e84cf59f7e058c74e4ceb9a6e13a45404639886218e24cad34d1329004e85690ab215e3fdc0098f2e99cb12a424f8d7a91c333d42548dc08fc31f844704cd98126063c7814b9b8d861afc5824a7b973629ea630d4771aed13c63468c60824304842788db894f7376c53d456da33a15b263dcc45150a13945394c4589ce13a469d4b2999ca139c2728a4e944b289459484e313ed2e6e27384e514d52de65bc8b970bde2e6a5bcc5f30bfa31ea2c9c5932922346230fc61f0b3d1cc60f78730943b2874a5f4b39a98e2a92596cb2d188a13a45154b2d89ce13945144b239646139c86f487f99d613a452c459ba22221fc59c428d8b360a347834a03940613a4596428d96f2166c1464c618d1e1a446304b799fda166c82145b389b613846ee428d87820eec2d98b790d7e0a323f5c6750fd53126198893e969311c47724a9b8ff2443c7f183310a424812537cb4914de136c54d4b4989d213746a847df8a061f7a2cdc59b0b4e34ac2dc85bb0942371475483c1077633643418b2f15b643bc50345df8bbe33823efc7df0dc521364268e511d6e0edc75e4a97aaf23a8c1d990b88b3734ac03e85a70b36529ca1595dd070a08a47c78f70936f13a426e8c488b3734ac03e85a7222a07142dc86831c16166c1dd84b707823fb44c5895521de26da460ca9709b629aa2cdc5b90d06) (ReplayFast.packedGroup 6 0x242e36086c3198124264858499123d221644289091262125448d4bd184aa00124dec9bd09ce13644a944ff8d2613fa1efc3df0bd12f2e5e885f90bee17d45e54bd197a230242ff8d6097a317ec2fe8bd0824304846f684ef1b9d31560908dfe931f278c4c74c47800a381a136c5f90bfa38320f9d4e504da07cc2778dd893c717e42fe89e2986b158c2e54c17abba3b925f9c42f08bd2a5602c8a94908340ac1d6902882bf21040b2815f1ea90f065f983c707760f0475c4c079d4a3e4453b4c019cd239540d68e4497f3393472383a71dfe00045fc81a71ebd2fe67b683a71edd2fce5f983bd076a3b125f9cebb0786439a5f3c00f078e392a1fdc40b26de0fea113c02f071900fe01f8269044e498a0acc1591cf52f7e309966b1f523f725ddc6131d31293e4bd8a4f15ed2ece274949c8bd7455c2f54bab922e3f725c8d637081a583a5bcc059071529668048a5896e340745364b4982c63eba59ecb3d0ae615d485f4b3da0b215c48314b3981523c5c94f45eba74217aa58dcfdd2c1e172a587cabd0116245c72189972b81089648b8abc832f065c1124b058d0e09c2002c0050bc92b668ab8585267d0a5614a8254957b17942f3808d1c852abe02b9106955b015c1c64aa58ac62a5254cd02d1e3209948254a97aaaa374c24b8da693d327a42fc898c952b54941c64a85805e007c09b446188b611844cb484da5ba457439f43fb909a0fea53bcea528fd29d64c884a317e129664bd84a316a122cea348ea687732d441c98b7c876f22cc1dc83c5076e3a7a1dccea7077242da502ca9714b11ce639c8a0528ce3a8a536ca6d096612744e94a6d93ba128c6df44618172031c2304a659e36520a52ccea721860eb485e4a55a5424e84a424a518c0a368430484971b99293e09d8b50948f35fc09d8c56947b5894518ce6d0dc528b659883cd16bd28a61258be4943f139c26c8a9c940b513c1d08e9e9167430c75183bf2169218669e84dd14c903ce0798f528b6716cc6a684d71ab10ffe1ff8f5910c1138645984e109b613a454a40f386fe509c9bd80510136030407983f122e527e654284dd1b15276e50a84e917852746a4484532cda30e48f14753a682114c3a98c392361273e25b9110936f3d2c353918521ee02ca4c9c99309d2136c50c4993942613745e34949929213a426d8a429293327426e8a3c88cb119467384dd149d249e7a586a70a06387c2c6843707d63b74017819a924727f426c89f891bb1a9c70f486594a21374679485f8f9e1f74a00932929311fde7a583fd1e8a3c4471080d48fdb3bdc43284dd12451d4e22983d729111cce557818f1bcd1ba64ff84dd16a9137e9c2886d1e49098e35386e2827304e4579813904c612ac64f426384c61afc09c8949051a1a0c53e870f14b20b9c26f87cb0fda26a4347879d09e2311c2ec8b9089bf128461a42e7936e28a426d8a2e84c7252409c82e709be098c62a84e71465098e4a4813904c60b9c26f86c90d7e0a34374879d0d5e42bc3ff46e99a9e388c344911b06ea327a26fc70f0942316c26e8a2c85df480c04d82eb88aa14d214cc2990dc10b9e173813905d6317c24c8c5485d71afc09c828d0bde26a43478ae885cf2524099848b06de1afc09c828d16f234b213aca3109ba31a2131c1392201065649382d88273252417581950272098c53e8b3d09ce2812131c13905d6252453b870f14d904e64a48195027229f417595548273252417582630dd25554099848b0e1e1a4414686af100e1e543fe8773118e3a444ed82b9065604e41a74263832a0bac4a48263167229f46cc84df09ce2a92131c2eb032a1a444a4828d04c61ba435787ff100e1dec3ca8a7d0fee3a446728cc718020cac173910884c70bac348828d04ea1abc3ff88070ef61e543fb8e9113b6539c1959109069e0d340f78263143d09d61758691051a2eec6768c98832b0bac3488949051a1a0c37486af0ffe201c3bd8795032a2ab46038275199a0cac88482ef05cf098c1a6427589ce13746cb870f1bc9065617581950d221ba414686af100e1e543ff877b0f9e25243a9873305ce217c53b8b3d09b2139c13a8a99148e140c195834f069a0794150948b13a1217e099848b06de42e42ad47538d220a3435788070f2a1ff488787ff0ef617f46af8a1d1c0e2eac229832b110e3ed41a7818f182e0794af78bf88e670bac14687f71d210b9e50f84e709ba2f843878bf8832b1ba41758b710d220a3435788070f2a1ff43b987ff0ef6237442f8ddf0972264c15c832b110e4424172834f05ce46340d48109143e06543cb8733240e1d4a4c9ca4709c6331a46ec28d0bfa28746008bab03de237242fc691051a1abc40387950ffe1dec56c8f5c8fef1b0c58246e985d62c6a153c6af0ffe20043e782a684eb1a44175828d0d5e201c3ca87fd0ee6443c3ff877b1292055c5238abd0e4e0ae444391092b224f3c7f1921705ce09d407384290dd11e2e27387f688f70a344d4446589d2136c52a42eb92920a34175885f139e119453e84ab0d7e26ac23d955109ba3a442f9955688f71a4435788070f2a1ff4887847b0f16114ca448fb50a06401a23dc6910d5e1ff488788050dee1ffc3bd94f31326401c7678bde88cb1a4414686af0ffe1afc232849908f62a2c8408bea88f71afc2f7911b08f626a2232c28d05d61a444a4885f08ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab466e9553152e554480390210c0a17b466784dd09b226aa667c6830fde55625f9cc992a6a2fcc6e64cbd88be1ce265cc5d71ee9032e8fc80ca996719fc33c842706be1f7c1f4965301a20ba264cc61101a222d245cc6d9283a178a1f8d18508a61a9c87b8f4b11724a9420580d5282e07e4af783f094d75a8403b49e5841617921b8c37106ea29aa475c8eb13c9316e015838d2bcd0f7e72183df00650b7e30a82df1bca198433a95bf2c15314630a8453089e2e3cb058675042a5a0c36f4b8fa2da45dc06785b38a22499a16fcde505be2e3a158c8c70f9a1f4c3ed87c3296216cc6ef8a6f0562264a610cc5b1f1d2fee15d812917f60b62607cd07093233f25fdc147058600440c34bf79c8600cca0b85e31cde17a24f1d5351b9907c60f889e297b3199c64c4a9f8bea17f460749f993f2139c54f4a2b8c9610fc42f47338e6617e45154a21944217d42fe818f17f5285650a84e709ba2f6248cc9191e96140c46e833b262e16325f1c7df1b6e388c16c8ab98cee4bdcb154a35957228d2515d17d17ed13166288c211456063c2624bad8bea300c2fe84a917c52ea65d485f50bfa2eb2629c6c10d86246c5219413197901ae2788c6100d6314c6c883551aca32a2055c887015644225d4cba90bf2333a654cca9093212a46594a438d861b044858ba71922290c7708cb897ff37dc2fc8bfe99d3355c4a48ce899631b043618cb1093e32e270ec6152c1a196cadf803105bd383e4a4846493471b0436189a3094a32c24a4c99314de25246b282e6930f261c26e89469bcb185470e4d6586564fda50aca1509b228626a7c5031dbe39748084d1b8d064fdc332893e977b28840f78c0293c707a450d498f93c6263a5dbcbb70bf217f468d4bb7977a17d45db4c7983e207a4554441586de1052467c4ed2665223663c888d119d31265d789911e7a2fc2055c249031a02aa619c5ff176d07ae0f58b3903e22aa2606d57113d927966b285ff181907266b189e51c1e34745588d4f0d7a0722615c6bd11312ce64d881eb14bd257e2a0821f16711f461508799242e54ec3038c2a84df09bc7068e1b0d0a1f42137c8d113b209bc7078de5183909be3e88685186633446058d1d04de20923e8c8d104da27644af8c490f961bb436586930eea1e3440f87d10f0247dc8ea8c191a4e321466f82e50f2e15cc9bb4e2189da180438b4c498d7a34847098c811892304260dc6af0ffe26a4a4e85f51835257e6a7895f181502ee09c8d2518822efc05d8c9a9c3f369c5f28cad18ae238c67d4dff83d2288a6f6cded02d605847384ded9d0e058c7d14a9f89b22a7a6f3c6cb22521e041928c9a9bcb544c6944de394de25244c982e710c61192257c4af09352cb663d8b2d165110f621e85189a9f347463e83311c1d0f561ea815b1c95327e2a38fa50b2a17924afce0d127e3472091c12312bd22fe45f872698e3301c241842d0cee1cfa45fc4dd117e3444662832b18e122fe64f8331066622fa64fd22d186d09b61368c190bea302a0afcc9f12b905660af81591ccd33de759901f02ca3e1a3fdcd4f0ff50e961d28e50955b16b4a364851a6de322c0188850877f32fc16c43a5874a3aac1d990c8874b0efc1d28eac950b2a1455647598f861d6467b4dcf91a212dc0104c038bfa17d46014dcd987207ec29a41998332133a6d0c139183a04e470c8ce31a52238c6444d9d8a6e32621a1c343073935f66be8d9c9ac34a946b083869b3f13642738a8693cf5004a3689e69b3b43241d88eaa9b3355cc73f49e393c617d44c54d9790a6125c13c4d8b870a41c26bec3bd07463ab23f3c7e70ff935ae668824b181535861c6867507bd28862fa85fd14411f86393827913861f82663c9cb198d35666ac90cb075243226acc3a3076a433a6a7c3ef2c62378c7cd4d4d82aa060269fcd3f19410e9e96e915d2a11042674283a72029004e7ce8fbf1fee04240094265a0fa41041328f329a7f33bc6258bd311c635aa698d0dd21aa0ecc75a4d17a1aa436c1d68eb499ef19c47084a299b4e28a465645718ae615c48334ccb8a9a0f7e12883de98f3332c68b832b18f1323e05f80c10c7521462a68c6c84f309e44284c2381f2301a13cc2790666308c6474a5194a2367c24b8dcb0c0e374262acc5507520f0c7614c559d8e0ec487a412182423152679c92d19e312ac5e14ceda95a33b487383a921c52f7635e86c118e12f0e5ee85fb0bfa2f0a676c3b5074643ca39dc18f0e75333675990d9075a434a663ceb121a20eb486b4ca3998e33346cd4bdd97ba17fc6984a1f8e4e139c4294865943e362426e8a828f171e2c4324c3399a2383468e8e0f2ac638125e4c8d1178f12ac429c85318660cbc1988c20974b063c5414b8f8cea31b2526c6bd0d8638a4509ca4d1946024c5d843238bfa23ac2fd8a13174a2e3c5e48323178d339e2f482950bc533361b883751ac5331e1b983751a71330e0f9850f1c7a3ffc7c28f3703562a44561939d153932eea9c91f691db17f44764ca583fa32920f5c1eb03d23452655c8e50e4d329634289af1c59327e4ee81ef13612cb61988b2c874f0e9c80b49319e2609444984c998d0a4fca645c39f28464dbc069907498db55dc2f140e59e2e55dc0724c698b0e17922f5c39d2b5217aa62dc3e720dd302636086c3198524c633e83df1e25246e36086c31975) (ReplayFast.packedGroup 6 0x5d429a843f17062c7c5be86030c9d2c3e4828139157a2bce3be868710ca531446388b90d961e046d34abd890a19ec72b422584660892147d2f5051d2ad6a939354942f0f849b84869a0f63dfc7e290611d4e21a485849a39436285c8828a18895f260c25785f9134626a2558ccfd17a617dc60c4aad981236fc6f0846b18ee37f46648df90d360ae49ee4aa98bf217dc56549eb8c2a275c119908513d62aa4628801d0b962c3a554c66123e64e7c20980591579275e30a82290a82583c4eb8ccf171d291e93b841294534434a0e8fc325b61b924f5cde505be19d476049e1a84e421224dc1390efa5314343849a93af0b7c4e6cc512c1657448b649c5ac2637321dfc233077d26e602c848a91bb0b6434082211b3906660cc82e884ef2ac47068c0b1ad637e468e8cd118fa07bc13b47f79eca23743fb8625124d25762a3862505fa4c1c1b384768e5f125c65a449baa963594432872f093506ce66d8af313d62aec0d98dee92ab33bc4ae89b89283300c5ff48c9a21e558a440c95513c2270c4e647f39e22103a3e9ca4713891df66568c5719f62f946d58a2910c5033668e8d6f0efa033219ec6a706791ede65780a7110224ac3e98c0906ea1edc2d687588f6f1edc6904247857a091c6a547d3925632bc6b280a7195a315c67d8a2910711ede60486850f861b2c3e98781155a2482123c24711910a6614c8d1c812f302405386cb012e203a22bcc090f861b2c3e9878108ad1cc6065856a883332bc13687c30fa6106468e8d212006349a20cccaf04da1f0c3e984190d961e043db894120062ad46408c111bfa0cac15087308f6f31f4055888088333354668900319bd025e3e08781083212543db809718ce1fca24aca831522125455440978f6e1fcc04b818f110e31da3f9cdb5092a37823dbcd7f1b1248746c94419995a32d424a8cc880df30247098dd719be36ac7068c8500de119c20c45a9924221946048d5d0f6e163c1ba8cad18ae1fcc6c4445780de115ca998d1c88af24842d489d680df2afc66f806f190a115c6f845a9a0061edc2d449d79242275c9bb8ab0816b16bc6ae8865195e30243e186cb0fa61e0405a89d792424ddc3dbccd118fa1fcc6f444c59fb6047c432836f2a86275c2628c090dda1b2c3db87811c3e526c23f44c586de38146ff95431fb6275c08f84c50285275e3438cad1b4635fc6c48393174a38aa262c86518121bb440786cb0fde1edc3e087810c024cfcb0783c90492275ca98847f18de1312702cdd7092e36aa6ffcbe51bef125c5f84deb99a22ac47028de91b8e063c1c9900a9b373c441eb485da17a42dc42e8ebc989319f478983830ad528e66248bbe9357345476d89aa933709b46578c0910ca126caa5872f9a7228e43fc899b0ee61cba45ace230a0636dc33b88b5039e133a69fd0ed2929278e89d8636923b59dc1f594ed01a24d0c26747b993c614b23acc6850eb11ece65187631172366c620949b08fe1ee43d987d323fa34fc48e8920902b20542b580891e41377e33b86750ad659dca748f16935718544d5821482f3328c0bc492199aa2ad46f587f319011cae6048d631a3a33447068ab118fa37a414c872b12410a66668832b18f905e62d785c51e76357480281a7204a05e414c83c0819b38247068e051ad60332440cd1d1c12334463e8881181535ae6b58e089b4f2ce424b8dd31b4e31926b7cd6f18f91fee23687fb26a9369e5f888e31969366e6b18e0919a22ac463e8de918160c9c6e34d6f9c1233444718c0a89ab421c26a4c918d821b0c6484d5d9522125c541473b9ac633445588c7d1bf237a460580930e7521de2f485e30c5a45b2424ce0b282e41ba080c1fd020120ee49e886f11b622f447e8849125120e643b87f8884f109c2f281950c561cda416c839105a3ba441d438b9bbe0e2a69cd205120e01ba464d3c7119134965f28d3901262a0a464ce8f10de236c77488c899373bfcb2f80009883302462b8d891afe368c6cd8cad167254c420cc2b90f02106259ccc571b4e2f944718cac89ab45349964299acca301a123c24709aa0a624d8c1fd177e297c6208b3919dd040608089b09673341459c80931dd531265cf8c49180929263618898934b176c6db85031d02269476e84cd14924bd2600ce7d1bca387433a960a93bb233472c815d1801264651b8a9114963cf4554495d9aba32846258f3d1a8d22e65df8a5f188233bc6828c9b08ca343c1938d248e5f07a4397475d94462aec55a875d156116a655a85a915610406a5289911372257408089dc8e5f28dc548872f14950f8e70b8d6f190a375c60c8abf14de37c41938cde871719dc33a88b9091217a41c583e30e6d377e33b867511721224b1f92931e2e095431685e2851f19dcb15409d813a0a3c29a4d918d0a534c36587c30f021f4c69f9663123a14ec7084d658d861afc66d4d15a24246bc3704d07867e3dca633c0971a2928e649f8d0724091b9e12a9177019e034c31686e6946309548bb8fad019e034c373cc670dcd241e36592050f2a22445d7832b173d22e600f8675117228c448385e5134e1b92518c01f003a18b4315825507d217a2371ced3146107660cf81d903b61b8a4d3d17705260cfc0188a389337269c195899a9a0f37fc4c84cfd8bfe17e46b74ccf87c618ac2f149aba57e1b7a0adce5b1ece3a0c0ad8f9e89b3)) (q (ReplayFast.packedGroup 6 0xb641158229016a296453e819926ae04e441d8441090d06669e485412c16121c12a8563108501b605a80ff05b229640cc8a7d051e08840368b1f142e188a147c139142e0f8a0ccc19901fe0b6452c85cd051e1f2484584c9132e5514729428fa6ae066607f82d90442173411b93710f92509c51440b581fe0b6452c8199046602d416f8453071634d414795ee8717102474d42df94b203fc16c8199016a421411982df0a06176ca2c93271e990b7e52c80ff05b2066441c80b584420b7c05a8d4f046d02d611085af072202d4278878a816b09b405a42df9da252042d785c7055e0b7c09c95b727ca2b7216fcbcb0b5e08841c5866d0169066607f82d914b206641c882df08a6461423a850304fa57bc26783d903f248ac13084130ac6488223ac22908ea04e46b28b83163e2df45a88af715ba2c245a0853d0d320ae4471868729364a3223ac54113990b7ea4082df1eca140c13e85db099a04e4adb936f06eb0dd450442df8b520e4411486150a820b7cb07802f1f86163c93380bf019e57448ec81550a5606020ccc0ff05b208840cc8237827201b60368b848333296407f839105b215049b881991a9e394a0ccc0ff05b24dc452c83910332173496484072ace173478382af1efe423c11b8a0713de27d211bcf31049e06ac0fb819f1ff1066607f82d926e2150452c83911ca504762618b1e81ff296408e819908ea1df407f8237027224ac6b28a0d195e1fec09c80a71aca1ef458f4a0d82724d5426589a386de267e5c18b6b16ea2824271867081ff1df423a8a59023a066407f94dc8ff72e7c5d78a23177e3a5c60240b1816239e4330450b8c2a4b1c2f18675135503fe3fd8ed70b961854285960d0cb603fc22e477d88ea29643be811c932f132426984d10a1a591a379c6150a82583c99f858f07ca1bca3bec1990efa29f411b891b82722e6c5c18b1f15ba029c2f987bc8efb06643be8b6b163e282457b8add16122cc4361832b0bfe2264343935716811df609c86150a82583c99f83e526ae163c379c0bf08ba57422c7d16d2aba095223aca59023a066423a83538b1e09b41a9458fa6ae31721a9cb6b16ea2c7c5048b0918760d4a23aca59023a066414c8920833312e40ab851b0a064d5c0cc85db027211d422884531dba4de42c79665070e328c26585cb21c63e2c8758fd3084a072c379458f88a61fac28182d10ace15ac32989b31da911d6281852c86eb2e0c56e8b0916620ee412580931e4506669ab81991da2353c066c139019a1df41ba8d65170a28245be84e70b1d06662818f651da2173416889970ace11d433a819885330b44482411d823a0a6448d8941886a248609c85b396d612745a844358b961854b06865b2b721bac07f92b50b6500c62d486151bca19d4b0585e3134e499c21a941d0a2200c4067825492370a6408e84091d36047414c8839881216a609c832795ba2d7c50484dd064d102630a84090b96521a204c5cb18010a6608e8a590532102409c85a914fa43fc311cb5f16d62d4427784c28b530a6452c811d081204e4a5b8add064f2d7c5c18a0916a22bdc58483271661110609c836f0881102630a89d70a8202a4b07933f225a5744330917f04aa1bac97e802d02aa060a14cc11d0532102474d44c396be2d045048af709862c22204c4530c2a1504204429994b204742d482991076188c56e88651172534c60487bd97062d0457b8b0904961a1c41c4623890a19dc33d82071dc60b447bb89ab0166087c31182970dc116a609c86150a820a642298409aba219848bf93408533185499f960f0a82269c93396530811047608e87bd181209b42d494b7155a2c7c2d78b8504da111c48d82992a22302a39dcb1f296e09b4604873b12371a1469c81ef141116a63de811d0b8e29643ed806f163e2194657826d18121b2c3c085a88fb7121433b846f09163ddc17486db259e1f6a3dec11d0f7a149a485cbad18c1149e2d784f118a61ccc09c880d19961abc3ff877b0b8e0abc6458527121626a4a588a350656221c99581a9140d242e25889408e672edc68489a88a4f13c435788070f2a201437b87ff0ef61ccc4d494b110ee283429382a1133e428243bc32b110e4cac1a681a913dd20365e58ce913511ef62788a59027204742d785c70f7a20343c5c78b10ee33e424c8d0290ef242c6c386af13521ffc5d4877b1a5617f4510888717391e2e34186af0ffe21dc648878b176e1f2a43bc6af100e1e5440286f70ffe1dec3998877142a26a436086c3174d21de448910b03ca10fc29a4733975217d439985f9110e2e5a406cccb090a19dc2458f7719160ba436d87db8c1e05fc7eb87e48f7b04e408e85af17960e2c336c4f114c6193e35789a90ffe1b0433686c312361f3c653806719390e2e242838b0cf639cc24585e925261b9a301ca83149628dc343968087c704e42a0887707923c1c27886af0ffe1ef41f18b4f16ba44145b443e389e2360c35787ff100e1ef43ca8a43135217e44d18ad315a22b3c90e8ac680db2e0c5be8add161230ec036411d85a2296408e83e3121e53721f1c11d120a04e4a5b94c5118e22e41f18abd0efa1a1c36587f91a721e043ed89210c0628b48074603901a380208ec2af120a04e44638abd0efa21943438b0f0b9a4cbc2b383490cf619d45188dff1c0a0764301811d1e024234043800e8c07) (ReplayFast.packedGroup 6 0x37a42228df88447508c2f34211855e2b745048b311876024c7964203842215420d9c62d0c56035205accaf18122bdc5848b3116822d7c5ba8b7d0a7211a434d82b9016905e6343893e823b2c6402d8b16820304e458440b586ee46da035c1010d0602d45788ae715d62bbc57286c100d504062fb881881d303a454e84db14e103a627484dd1aa502d6348864e8063040401880b529ba502435289ab1fba04e42768503023902d608080e9016a246a074c101006203a40bc41818cf609f42b54179827253146b28add1682282458f84e70f7904060808179030200c48cc8e8f1e3e50240f0861b0d4a0d9419f80d3036614441018133205e4d542d389a284070c747368440836700c40c094092332078419f80d306ca186c35281b30266244c24241b3830200c435294090a0607640bc831d147a2c245048b5f149e063c7cb41999dee14fc6c59022830306040bc85b2830300c435281011a2a05e440181d9055e2b745c18b09141230ec5af824b031e3faa0bcc139020300c435280b513563f7205ac0310c4a1a947dc80b50b9d03a66fa85090c4a53ec19f82932d1502d699f91571d3101be09c8af280d70ddc3af403180d619fc01880e900de04040358679095e00c4074806f016a04e40c084d5059a091a05ac67f016a04061ee95e50406246a05ac13904ee1a146b2892b296e2d7c556880f0f822c245a8921d141101be074803100d61f7c74d806b057e1f7c0d080e9095e04e415785c70b5e2c7c5af8add016a310403788650eba0a84397818f1fe902d603587df095e03a409c8b1f0b5e171c15e825b0202047c0999629016a06ca080c67f090903a601884af00d60af433e86791d7e332c67385af011a0f8410186e70bca32bc30080e91b0608dc604826d163e01bc3f78adc81d301ac15e8679006219f467383e10dce332c1ed85e50c5a02341018931095e3afc15f82c5059a0f8c7bb815501aa01c40c34031895e01ac33c80e902f2357c0cc80310e52246c09c82bf0cfe3d347cd82c902660402018c19901d200c20ccc0e902f204e4a528d65095e16bc6c8827682f303a4257806b0cfe0afc75f81791e9a02340cc82232b0906660cc8bcb0b5e171c278822314d20a3a111c2bd18424d5a0ccc2c906a505e6074806b1d7e12bc5e585af0332529439d8aac81d301ac3ef85a900d61f7c25782bd0cfa19e433f8ebf0dce0abc2e385af01d205e458f8add059e088c1ef806e859f0b3cb38800e82f31074257806b1d7e1f7c0bc441d81d212bc03582bd0fbe19e4373867f0cfa088c163c13314b1088e244842713c22de2074c4af00d63afc5e585af0b8e0abc15e87df0cf21b9c2e882bf034219fcb0c82c9058e0c743ed8caf0cda298c58f8c0900de1cac56e82a12252241c3f7903d26d2414c83c8ff501d2107411180610eb512be03584af0596130a079d35101e5130e15f82bd0cfa19e433f85670ad60e0c1bd8f171e2645742e68089018646142698f92895f01ac16584af00d6130c26244f986be5162209c139082622e2262c91b027219f42b58d8b1dee20ea261cebf120912be25782cb00d512be03584af0fbe16a2257c67d196602a224dd4c31b1602a223acbf10126351a22bcdbb1b1d03362fe85ff1a8101ae03580cd29b911565548adb0bfe2cba220c1fd10e2293c7d04101947207f4b14811f2ce2255408089b1132231e40498f08882704e431143fb85ae243a035c06b019a0e2e0998b70819b01ac0668db71572388a066c0cd00d62964099838b023e172c1fd8453290e24ec29686150db254321fdcc0102721eca0bccbcb0b5e19b2066c06b14b204cc1c580cd00d60e2c52c813302f2171c0978d610826470c18883fa882701ac52c812f02660e2c0bc8ccb073635842e3841308aa44f460341798b5e3f6cb388bcb070e19b40bc43e38b5e266c27880a7095d0f7e150908e8723003c439438b871601ac1f1812f026604a41c882d717c60f7c2208453230a14b479083d70e62469c36c866088830f7c09c806b07c604a41c882d7211a0e2c5f18133298a131499743df80d60e441f182d7025204bca61931f07be2e442e6895f08a618541298fef0cc10e4603583e3025204cc09783910b521fac16b88151bbe376a20ccf651b6e2f8c97b827d2c5510265a08b3118762b745828a0887c701ac1f182d7121e0f4c20488b50ea6126a204c54101524c7c67384050b9a14d461c8dcd0c2a4b944f643e387220f8c4d285a887c73b442d4439180d615041c885db0a16582c4d392672ca60b5c054439180d60b5c482438b85a601aa0c0c435030108de6c1890b09e226a43618ca881ff2d144fd8b4d164a336458040b5949e2b74584824b1f6d029e49184dd09ce2cda036c60314bd01ae52c80ff05b202d4036823700d6029c48d418182721eda053c2330c2a27ac76b82250a1a012c0aa81811ea23f5c8bf866080d732bc11085c70b5e0e2c035826d014e115c71c8418871716bc2e3958514d22f2c278828f9c7226a211bc233046e0a3c2e5894108da4d547a684050cc64884375913f22fe3532147cab5006108de1198221051e0e2c2368f4d07c208da1c5c5270b650a3e55a822117960a3c5ba94a50d0a115a147c5af033313c4658880c80db02d407f82d900da0664147891a85bf470c27c818a851f18542a089d728aa1bca0ccc06d01fe))) (q (q (ReplayFast.packedGroup 6 0x1a9c15d80e304664214112820d08ee10d4101420d94b2014404e80e3044a00c435382bb062a43dc8b6833d0266121433d960b055a122c36f92d100b25434116802901aa08348ce8ef5298108362458059045a00a41b788c70442062c8bf922b1e3a53843318d5f0b4e0832112d085046600c487b82bb062a0cf435389b71bca080c23b81b39b2a04cc00c822481c70274018805121ee0aec52c8315067a1a9c19680e3061e05bc0d982ad25a2542411bc21f0b96301a10fc0310d4e0aec52c809d065a04cc19c41b3826600c487b82bb062a0cf435380b30b960ce4015828e813b06cc018809d14b25374114822b062a04cc2428ee301720b748ec818a836700c415d8051013a08a411586a714b20c5487b93b9058629041d3833d036602cc76680b9098a0ac4340855f23b229da0d9c03114b20c5415d86a7013a08ac02890f727720b0c11482371b2a1c3c53e883b0942222204ec03114b20cb409994dd0062296418a82bb067a0cb49a1813300a243dc35380b3083226dc04e808d2792032e41d9661094203fa028c0cb0062296435381b300a206643fb94dc833304cc30c819926a9014606582d70496032c0288011036600c452c82bb043e16542cb82a3088201440d98031057629640658011043e165435383150496165c1518bfb059d0a8e238846f054626e492d42a39dca08ac53e82de8497032c0288011006206cc52c858705ae087e18a870d05c2061a028c05105ae032a028c03114b20c5435382c3019606cc15d821f05460b3c842847700a20064948405180620aec0d98a59062a1a9c16182a30196087c167908508ee29143c28e07118e08847b08cbf00a24dec053824b051a0cec46e8b62867706cc10f803114b2032c18a82bb0d4e0b0c15182cf210a11dc5228cbf0ed60ff439f8c06859f14fc15885648547087c01880cb03661a9c1518029003208b429f90fb0ac90a8e0188a59062a0aec06589e10366087c35382c3299a19ec2a58cbf0911087e06581b300620aec10f82a300520064262938304590a8e2e781b300620aec52c83150d4e0c2c161821f01963b9496e930d29ba08e636e8b6e843f00c452c83150576032c353821f0052006405c80c7045a158c53e873f227a32f210fc03114b2032c4f086a719fe173a106ca25133e456c5b140cb836600c452c832d039a04a415780cb043e08ec7d2820d07223f22106c03114b20c5415d81b3039a0cb40998129041a173a10fc03114b21fdc18a832d025204cc0e686a705760c2c11c8885057621b4151821f18e908e68d78353059d032e52c8031065a04cca6e803114b20c5411c8fa5057606cc0e6832d026604a410682af0b9e0e4452c81b300620cb4099831505760734094820d0472173c1fe823d067a1a9c43680d501961cfc149cc2319d908e601882bb14b20c540d981cd065a04cc094820d0d4e0c2ca46816d12ba537419d8259055e1a9c29786dd0b9e0e441b5420d8d4e4e0c29f87310ad60d4c96b87f7137e4f3437d8a52836700c40d98239233e0834646423994b200c41968133036613c4071c32d02661a9c07182e10dc255ac73a821681c70c5415d8c8301c639d4acd4219818a08e412341bb84323c840628240836729640d981bb05ae171c01886a705760c541878133055e142ca6e816f1ed64a84149450b81160e420ddc03114b20c540d9813303761064a6e41bb8062296418a86a705760c3c0d9816f025e04cc16181bb04520ac41d385cd180d06ee0188a59062a0abc35382bb036604bc099830b06760b0c398867b1e421c7c2e68390836700c40d981bb09e33b34a6e41bb94b200c419681bb210a171c0d983150d4e0b0c23b92910096016414741bb836600c452c831505760cb435382c3045208ac11b81bb1232221426acf2118fd06ee01882bb0d4e296418a82c3065a08a411583a703660ac42e6832d045608a40dd8f212bce0b7e06380b9227a3772158c561019508dea618bf683672964018832d0d4e0aec0d990230c3215849aa41b38062296419689b909aa16bc0188a59062a0aec19686a706160cec8b68221067a0b0c0cd822d2522084c0d98e07118e089415886df1f561024288809b03fe10bc11b42b18062296418a82bb067a1a9c185833b065a13540d98225118e381c2d782210586066ca8686370182421c218809b046f24cc245836f056252943ac82368563381c34182b10ab62394a174225845a00a4353848b2a4e3dac16f8d9a83672964018832d09aa08b401486a70b5e171c18a82bb13c20c2c19d916d04420cf4161819b044a06cc11186dd1fc2122c1b784f104da52dc604915b1bd513c625084b1168d13560188a59062a0aec19689e10d4e0b0c67f8229045629f405c80c7074e117c2e6913d0fc90e4603e83908897112c32e41c58c363b240e24445888a1a021c8c08707211316013802b08ed130e78887f31de214d2257c61b28123e349834469801e261453a4445843e3b8a220d0851f990ab62048511055a031c47b44278b96197220ec05924b5102605e901a87c712143aa43df863e39e429a4237846e38221a9cdf5098e15a2167c6a724721c7c316870c85270ce4603428f980e4b541e0427794122cc40498adc84972e0c35f840882f32b745a08b8502f22c7a123c129025e00ca111d36f044508de6e38de91bf213bc6b18dc71c1a) (ReplayFast.packedGroup 6 0xf4025805100da040408e80b083730e1c6519040816332bc3b189d9125a1fe48fe87cb0f1a05e44688341070e328c82081c52a721b5465d84ed0c0210a40588f330372369c05d41b98c0218fc2b785d10a8e3f7412496371db2419433b8285099e18340c6819b0f12379c0dc8e60838b32246718d290f2e30720bcc8d113b205e208ec13919e6060408e85a703672c8c0ccc673200d0606591879d0301060e6078a3f159a346c810418182ee26a433981358d862c2a08ec6130a8e1974421945f2061040602583410a7e50ac2b582af27de2f2452681010ec630ec5588e332252050a080c04b0a7e15ac9f7834117922934a3985a70d061e7435787ff02022c8c3e54101a8561152036c05100960d0401e95ad0342298c09a811d11a224b40808327125a234453183410c2602c41c38ca320823e047998ffb1bfe09a40d5806c823b00f4028813514c6012c3ce81390a8e33cc0c09637193e19dc08e4181ab5a0604309966b2272167c2d389a8830305dc327417f8b6a2e1a09aca63009656b41a0853f285651cc398856b29d2160c5e480b50272534c08040b5ac1e4cfc12a80d30e6d01ae0498a5e80a300f49ab804b068256b40d0805101d2234405a892d090a19dc080806b064d04061578c3b1c6644a46878d291a0a558467740b5a856524c1578c3b15624fbc7948ff11c663df40d5912914bd0146025879d0272014405a88c11c1e41b403540b582721e74242867708de01ac5e5813900d6151c34195ad13521f2c2d3881f08660fa498285e90c0209247658b8716422be4585886315bd01ae5dd91392cd5014609c804b0f3a56b4a159473292642745c8838512be092422a8de3135100f6028804b0d5600f403580b5071e040402588d106820b4c65190a68203012c1a086ab071e2f1c16980e3866a429a05ac04b0d5600f4028806b016a557426a801f00ae060448e40b580961aac02885411bb602a2035c1352046390c4244051807a0b64028806b00960d0405a88d1012f0e1c04b40b5809600f416c805100d6029e1a08387178e025e02586ab050601be26585cb21a60e8c866406b807a0b6402894dd007a0b64028804b06821aac035813911a201bcaae84d504b60a0c00f94591e9a06049f7837480df0abc3198c3b0b464262035c04b05b21aac2a0931f0d02169c14c955d18da131c29781e52ace554c8038bc90f610146387831c807b02d4028806f007a047c02586ab00d6025c053812f11e902d601e806f0715025e28783410272534c46881f31c7a025a037c051007a012c355806f00d61d5409785a9014f390c0e2406b8b5e2f2c05380b500d64082037c04b0682014401e81a10d5604cc09a831d00de038c3408e430366040426585cb0321038e099929900962e2c3dc85cb18e101be099804b17e5014601e804b0d56066409a8f21206e15aa01ec1a1009601bc071806f00961aac01e80510825038e071848b29b9038e1a0836f27de038ca5b892d11a2330a071d5ad16c60c8c02d8a251a5a2d2c24f931c8167172c949884304a900f603780b30096143c16c831d02ae0d040d086ab213a524c14193ef02fe1baca8080e3296e23440f98cc31ffe3cdc8228f85212a09ac01e40e38cc21804ad6879d09c21abc4d487fd221e038a0bfd3ef0a1e0d040d0815502fe52dc46881f319862b7479b826b208905fe9f7850f06820c74ad6879d09c21abc4d487fd221e05fc0c192fd233a198430087e10a3e1b5c77e8aaa82ff1e7435787fd221e412485186610c02038e765861c81672414490406f85b202cc03780e30b52012c1a0831d03421aac08e854d0446132c2e583871b2e0e9480090d3219a470c0bf8f0b06e2164a08ec6812b6617a2071c0b300de047416c831d090a122c33d80cb02aa183c0fc89e50b5101be059804b0d5601bc071819980a216a2071c04b0d56121433d82070ace11142068b1b0b5102ce02586ab01c604740cc80b30366071634084771cea505c63641b38332153c2ee95bf084d02ce16c831d090a122c33d80b283334484ae284268167032c0aa860f03f202cc1058289084d047602585af17960474531826f0f3a193a08ecbcb0b5e171c02595ad09160f7c1b78211023a1e7469689491181038e02586ab01c60144aae825a81c70b6418e806f284e1214a49867b040e00cc2d480cb04a602ca065c1f7112a077c30740b382aa183c8bf81f90c2e0352037c04b0d562af4028806e813b41342f689e880a31504398404b80a2027430d8a590bb200c487b82bb062a0cf435380cb210a02cc3948199292e0e5c19b822d003204bc02580d5031603f43a440b380a2296404e9409006243dc15d8315067a1a9c1568051013a29642ec80cb210a00c487b916d1fba0aec18a833d04661a9c07184772522006405940e3a1ee0aec18a833d0365032e028809d0c3629642ec80310d4e0aec19681cd026604a406587290fee1cfc19b8fc90172572c62d95b4819700c452c83150d4e0aec028809d038a038c2ec833d065a4d0c09981cd281243dc15683fd07e202841f680cb0165038e2a38bbb0b1612ba04ec20300621a9c04e80e31d9a1864a6e420380621a9c15d805101c61ca4a84809d21ee296418a833d0406503410f85cb0525080e0188a59062a1a9c15d805101c60cb43949509013a0c3c0b7823681c70274028803114b2)) (q (ReplayFast.packedGroup 6 0x2ce05982a7854e0b8427486ad0096282c0d48017241a1ffc3e784db09d20aec2fd89fd06e6016c2ab853720461aa450142e1854e06a47ad86ad009617ec00b867304150a9e0d48b230bf6005c1b982a6835316e409a82e115ca1a4458686af100e1e543ff877b13ee1ab40188b330ce64fc40d487e915f90b860588096826b16e409a42df8d061db40f7888f112606e2167c6910d061db419888aa826b1ab409a8b2309d2136c4f889fd00621a4450589f30fce1aba09ac5fb0d5a19cc0188af9026a3a420dcc6830d7a1db4198912903ce07b40dc881304f610a49ea42a78d060a9c333866527a50b3690688050dee1f6429c805b299e0e8442242c781260f347a342c38a7235a215ec9db09ca587a158c46f19290ab6afa804a85471af47d942998d7a2a6a149c6c31f610a263548f4e850b034c617410d821a1e7a137c6ad009509ae23587be82ff05fc5bb42659be62b043a08ce0849707d45ec89a8846f2b542da8ada840f1a0c33982070f95089647788ed11cd088e77b846d1e49087e81a8cb70a5d07260e484991039087628083e52665086e4dd8b3e8433128448a4211ab3e120a106c4a11ba9082e25084b713a9081e3608bfc84071af435f8dd4839307242f685f71a8507ce069919a8393207424c8d18838b59e49ab937306be382a0ddc6a910520964890821b01a6244a0dcc6830d1647da0d9c4b721bd066625b89b48307128459a4181a15242b41d68e9c82f313a420041438cb2570c7f741298316061c0e8815481ff19947a140bb87c251542918c8f086224ca058c6ad009602c405d82bb028603fc354853f2856060418a832d039a04a42b5938323f24b5c0b882471aea3c5ca6193bd27c210fc39884d109da24248108a970d16551a0b8c23b0df6523464b8149266d05b6adc8660827b58e44e240ff81761ab402580ff0ad606042a28543062a0cb40e68129048e06ec53540ff82f202ec356804b0286060418a832d039a03fc1bd94dd08a64d0409e8c3902da0864461830881ff02ec0a1817102f21ab402580cd03020cb409481cd19ba0aec3418b2327de57dc96b84f906c2377c1a395532aa2060c3fc910f2ab204747ea80fe830712aca75417982861ab42e6834902e202ec02580b10d06096c0bc8e5706f619ec0c0832d048e579426c4181828613f20bcc2af19ba2c8c9f78c13001e1fe45648adf158e2b6c4648ad682e31ab40a1931f0b9a033498f8541028602ec3568171070605e40c0832d2ba204f6a6e852d26820bbc0fc813d081d06060a180b111e64d04a448c391b9a4b94276871d13d905e62028653267d05c605d85410d5a050ca74916f01ca07343aa414381763d6c804412fab96142a080c653225a4cfa05dc6ad016a00f409c8541121e02c4080920d0ffe1ff43bd910f0d1604e45708ecb0c021794a2a8249023a0c8419280bb13e104762558afe82031ab405a803d121e0336356804b200d02ee0c78aea816b530c09c40b38bfa2b2a04bc925012d02c62d3931f051901ae74e83b1215100f6035956700d600f415f867f0096461c468834102a20c745278fbe80df012c5c44067a41a1ffc3da86c91786019c24c866f019a2f1423f837717d501ae01e806b00a201bc679804b200e02c42d38b230d7a04e4025879d0d0619f45e491f70c0224dcb1b85e48163012c035805119e606ca053cb230ce501be33e82bd0272012c1a08bc7070e17ac037409795aa17fc595405180a200f433f918680d700f4035804b057e0af433f813901524c7c2d3900702722f24408881b0c0213b4b0780b50b1e033c0cd84ce80d7126c09c40518eaa04e4028803d00d60b3415e867d18da0c740258341057e054433c81952852455c5dd82430b9602cc265886880d7014418e804b068205dc2e78dcf2161014601e813909361d5201ec04b007a00b400d80a100a2029c3b189d90682234403580b1195e24b492f86cb0f02025c4688341194606e479980bb1fba09946fb8e1e817756fc0a1826915b9025e02588d10682025a058c04b007a006c05080a700a21d8c4ec834111a201ac017802d285634bc2a0825b00961aac050828306e901ae1578c3b156238cc8948f29177e01ac67740a780a200f400d802d00960d0409c80b124be029c05d8fdd0c2659acb1b825522ae02fc679913d0332287c6be40bb97960602053c0510162012c05340b1807a04e4028916f0151019e35784990ffe03343e78beb00ce2f12028c03d025a297201ec04b007a01440808183016204bc43680bb0239050e1c38ca3212104765c4876302f224b465788d1068227643b186cb0f020e1c65190a702e205f44969539195e1b541c38ca31afa3f1c75591570286123c1e3966b1ade2ce42088dd28177012c468834113b21d8ca15811d055e30ec5588e330d961e046d09129017502c60258151026e015c058892d195e0d0418e88d10392429c7df964106ee1f4a058c04b285602c20c1c10100a200f43aa812f10da2c8c3aa8139009604bc08e813903061af40e28fdd2c6e59ac3098cf1033107165e5879d13522f2434190212ab216d449f8b16830704e463d88eb0306184c7ee966b2c6e0666ae485a70331060e63d8bc903050476054931f172253a46ed895f1e2e160c314821c81630d0418e82af016104061638050816330ec468908880db282c26e8b6080a3) (q (ReplayFast.packedGroup 6 0x2ce5ef84ca81570f842f040a799ca115a036c3e12cf1019e26481868063019c356855302721744018812100da16d42d5817f1a6e2c7444e889f140e029c5ae84dd037217f411b40a78d5a154c2d7854702fe16d469b82e1160d01b63568031014e01b415e80aa80db1ab401880a702421a14ad680b302221a4435787ff0ef604fc2fa806d0f9504fe67085df110d044605386ad00622be2059c6ad00622c82055c6ad0062048435788050dee1ffc3bd8067027204fc2a394550c02029c05980ab164102ce6438c430f322e82053c0b30d1604e409f85470d5a00c40908553035e029c5d48673117e283c40d8903022213749fb8cc0835f02cc90687ff0d1604840d781f5040e28d49fb8ac4816704e409f85470d5a00c40339455016618042368bc9102104fe3568031027e0484a6d86af100e1e543ff877b0272019c3428b21054e2be410e95ad04ca306c43b8cc4843b1abc3ff877b015702ac58542078d5a00c40908727065e0c9a0fac685186e30fc60f8a270bea1d020d7c12103e904fe09f86bd0d5a00c409094db0d5e1ffc0338553035e1ccc10e833126560b7c5de8225040d0876090821d03e906be35e94db02720f8405d867b267a58b427681db10360b3c4468f890e4d04fe09085530492146c35e86ad0062536c35788070f2a1ff488785c700ce04e41a08ccb191604fc198953b1fc64b2c6dc932b21a61094300827b063a070407380630622055c834833d153e225c9da8e910dde411c0d782d51f0d04fe124813f0d5a00c409094db0d5e201c3ca88050dee07d43648a350fa20b345cc4249827e1af435680310242536c2a985c7176e2b8c15786af0ffa443c09c8341135222fc1928335212e1374a7c8d0c827f019c09c81210d5a00c405d867b267a13b440d83d90a9a0e7c29b94db0d5e1ff488787ff0f9e154c2e3813f1fc607d4364855706de4fe48e18a76827f0ca409c806702421ab401880bb0cf658b49bc86ab2c32154c2e38ae32d0e0c743878d96824316e4173863f0272019c0908fdd17be092409f8275049204e42a3856f0d5a00c414c82bd1ae61abc3ff877b064244245d895ad29390c865ee949d17410a6609c85d10d7a48343ff87fd100e443c3ca82992a76029c1988fe3259609ec1a7842903821834073878905be22b4457871885bf09aca4e42998d7a0874a4e82de84eb3424356803104ea34445e082bd0d820a6213acd09241a19cc3ff85fd0ef60b7c1908ba2827f151c309845302861982090c2e70d5a00c4a6d86af0ffe04fc09086ad006235ccad6949d15bd0486173813f06761ab401894db0d5e09d440387950ffa443c2a985cb0272019c1988fe3259654ec300829d0c6a562418881210d5a00c41a0833da1a615e48344311a0ee090a13ac6ad006209d4564413f8aa61ab42e580670272114ca43880912762144375813f0fc90b9e35680310272019c1f0966b29b60cf4188833d0272019c1f086ad2cd600c4a6d86af0ffa443c56482e715bd0c461f085530d5a59ac2e5893b0bfa09d4188835316fe1af47c48b6486a72adc55185250ce50c461f0805b06de45c49fc8311003a006c636867b1e9909d62fe8b21162a09d44fa433d8272019c1f085530d5a59ac2e5893b06770b7c35680310bfa2be4576827513e10b8605594550f02180417043358d221abc3fe910f14c228ec1778a5a864f56b46168c31184a17d43458d50864b2f045d18bb905df151c05342e7a59638847f142df89622e52167c8d72b5e163215ec69115f10a9e36286c918350a662fe89a884eb138c339421d84ea138c10e426b8dd2138ca594225844a135c26e8a1a844b2fd42718a18843b135c51741f5a41a1ffc35e949d0ce617d45ce413588da02cea2a933d0c024eaa053d20d0ffe1dec9e793df0641025e236969480cf1ab42a98031026a019c04b85b50b5624941468b3315ca27dc51285d105be2c3204bc6ad0aa600c409a806716662894492867280cf16e409a86ad00962ccc028822100ce2f2c12581390d5a012c345920d0ffe1f3c04b80a708ca264c53782e706624fda053c2210ab60dbc84286ad043a11b438793551aee0e5c2e7885c812f2ca415e8ceb165a4fda033c13500a208840fa81390d5a012c04b8067189a29cc7488c4509ba481c6aa8d6700aa2eaa033c0510442483433987ff0f9e156c16b836f13ee029c26e9355164d014601e80b101662caa01ec0b1016600f40288d57064a02cc05880511aae1ab4025803d0d06019c14c8225054e37ea112c6ad00961a0c35e87cb16e2318440f8133064e3f8c9ab899480cf340424f8d1280a302c40598d4500a2005c05880b30d5a012c01e82ee80a31ab405980b100ce29ec3f6805080cf02c4059803d04d61ab402584a11b920b3c62f403d807a1ab402585ff016223ac34580b3002e02c45f584a5044a3d6c196811f00cd0c9e62f849f18e50c9600b86ad00960bba01ec6ad00960d0405880b30f7600f445b8323ab9640ca177c67316ed0b8641292ca854f1eec5248cd285331a0c5508a3305322aca135c0b101661ab40258d1f0d161af443f826b002e30cc4d4426b816202cc35688e9007906a627b826a81671ab402582a713ee2ccc05981a91eb60a9c00b8b0d15fa23e40f4896881ff1a0c3c6878f01fe1f2a059c2a7035202cc356804b002e029c69d84991a91) (ReplayFast.packedGroup 6 0x20b46f688cd1c8e215442b832b10b102ee05c80c303f6031419f802702a2006409b83db105900061688000807f0f141d58eac800306bc00092992852122a000c1af05a6122c1029357225a48ccb3280ef063a02ec00081d90702342c24286770cf65344238865302a206842f1803f075a345422241d9a4665994b1f950103b205440d0803f04b71a7c174403f83fa091401f420581de06bc18e80bb00020b4c24593572a861f943588205070212142388ee302a2096ca1889ab048a0a0e28783410831096e779840d0cc10816245954326ae58fc0d0848b03fa08149f782fa840b27fc25983e481df06bc18e80bb0002299c077845108a60894b1f929304860b4c85d848526ae068435886590cf6568c636825b1cf2081414183ed049a00fa141c34104be09161a08169094609e2112c2d3091503be18e80bb035e299c1028c391b9a14d43f280bf018203bc07d86b1048a0b4c9ab833f044a26ac9e5875304cf1d241f7824d04bf25844b2896312d225bc7a48976849b128c5ed8ace83b31024ab641af835e13d403d80f928520fc20d7c4f505a60c7405d8001040a0b140ec934108a65224740835725be075414187e50cc23bc40d786b10c2a388c1eb41d9840a0c741c383df08221d24603824d0dc6388c1f68de503b20f6c1b58881129e25344a98e7712b10816950839d2cca309a0d7d34108a6522474083571d2a4b7c2078c390cc206bc1f0863c82d3234c0b4815d1ce102ee1688001023602ecaa194290b920c7416982050692089c0a8825f02b20fa2113c01b044d097e1ab825528fa0abc3f286b3087e48cc33a800f188e495c1a542058b9242ec18e411b84be099c5bd40bb80020b4c24584f5068604f42e48c0680030c7400085c305a24d8a04ec09d015325c424e896c813b128c4ee84b315110006168809d0a821004aa180a9063a4c7c358800109ea0b142a086810236099405d8523225a30e40d7852c82370c2c64c8da505090006a148d8b070a0dfc6ed93ef00010276168831d0152100416982052a8650a404e83410c66271c2128ae11a61027620080a905a60c7410285a70d621574a149543055e10cc919843f08820e0c1bd8c491e4e0274b1b963508ae0084087409d935a0abc2128cdd068218cc226825b18ea00cc08b811b086a079422b8021013a26f4720920488af2f6c25684a317ad113601694d902a209640678357033610d2220d4292a8610cc919916f2c9205440cd84351d02499221ac3db007d10ce3198c55084b29444e34205aa8650a41c2837f27de00042b190ba80034d5c1578553068212145f98ee308e207f422d850f040a05440d08001083300846634413817e4b02208c34108210a0e1e087490d620a0a200c2d30152122c1a084012c725994208cd7d004212b4429440189ea0fc629685351b9a4a843d640a985a602a2087c96112ce54444bc40a9821e0c7434f86e305a202a21b8c9472a22252a054d47d0b8602a41b883d3891613d21b8c48b06e202fc1ab807b05930f6c1f4410f863a51f434f855d0ac60f4c16480571bb6043c487813687a70c7434f86e307a50fa64b5849712d90f6e4d688cd10b607a43d043d3a8fa170c1e983db0b4e14d40f2835718720cfc1f4918286e31a7c1b88d0687d318041f4896112ce1e444bc43e989462c445678791169d0f6ea3e85c30ac6157452a869f09ea07f415794290aa6362c1c2837f20461a040508ee303b20f6a1f2c49d12a10f4ea3e94290b86295434f83d31c46076491983e507da0fa401f43ed84023daa1f4c2af02b626b44668e4713de2a3c24b8a8087cb51f42e183d324661a7c2b18e2303b250a452a8553070a121479f8ee3055e08041edc205000200fe4b6897513862512000c15b119a391c735803f0002057472243d3a8fa158c2e1845b121e13d21d6c7352c4e460a17dce4705f60eb4726437181a214241b843cd80ba018c75043a7886218ea1d2c01710210e462e584cb001d0a8656a82a116e50e3e21c853083532df45c1853d03510dde4bc89610542259a1bacb41163e2e245848b7d15ba4efc5c142a7acca0e749d0816c853744f40c5410385761a8c14d810305760a9a1b8c9e329090bee17d8fe705f63c147b1436b99360e8c726412b82563b8c1be848286a71bacadc851883532d445c48b3116be06a45c140e58a825574697856b005e0392185c541061602a21a5cadb15be13fc56b41afaa6a06ba19dd2a126de0e6c1b384cc866b56b45a38b0316aa27fc3678b6c864f3864abd83271c2900162a08004864f14f478143258d2a525494e9258864738dcaaf43218c0e1c52188c5471f4a31a2185d4e917a10bde46d804b128623c4b50832f064622f2173c6a901a50b7e2d785c718760abc31985a321490b3e88b95aa859b2dac2718a08857b1aa444d429b85760a6c153c2d90466085ead0919f27720c34067814e8207040c09684bf042e568214dc3d30207040cacd8fbd2b41040e186830b0206316214cc5f50bfa2b6a13ac0010bae09a47bd426581820f6c2268932849314e423190e90ba908de30286d30b6e0bda112c5191fc2035210ed5cf1c29081e4a284dd12dd07d6338898c8373138c26b849f150d06be8f18932830712ac0c1417fa386291a03bd6a10b0201da09fc5f50c0a28aa090c36f0695044606780d10c79034e069829b2461))))) (q (q (q (ReplayFast.packedGroup 6 0x2482b905f00160f54749400b866a3c641e2834b1ef2036c00490570016415414381bf20be00d482d808525e6416403187110e0e49dc047903a866b002482b905f07a603b6919905c801300d482d834b1ef20cfc23e83bd1d2603b4004836b05030fe485940ed806a416c042800b20aa06fc14383bd1d260d2c7bc91c31e32036c1fc884b0e21002e18c9057066a0d2c7bc831920ae11f482f803520b60cfc195800b20c603b47778f1901120fe485981071fd1002e1a58f790632415c022905f03c20cac1e2842f1df2412c0f2803520b60a040058eed0112021c7f488e51e32209c1fc9112801700d482d904b0ba6415c1a58f79209e49dc8168209270241443b08f190f4e002c1f9804686330f141e3831907890f5e41f905887a70ed41d4905725e641620f1c5170a1d00d61e481e306960f1401a90570746455c82c41e3a0b63a4c1e98e93065610ac0f183d708b9078e74981e307af10141c141e39d26078c1c1c3bd20ad078e1a5912d13664d5c1c181e30ece15041c34383865608c21b6c42d0621078e74981e3205a0cfc195863f0cb2114c329904f20c609ec38987030de247a41b641e3869601642b181e308a60e1c47d92931ee1078e2b191410705023e8168269209e023c54c832b03c50f1682e83c5076a415a1e2d05d06560f0c1e2404d86564bea01ac35f009a00d21ead2f306210dae8e18f1886970d2c1ea905d06d641648ce834287ab0dac1d4905886d70f541b58e9287ab0f0c41f905c87a70f0c82e43c7a33a3a4a1e2d2fb1d250eb6831827b209d0eae31f86590ca6413c831827b23d109ce13980d4871f48cc78c43838b9e05dc830434ba0ae0d2c19a4381876a41721b8c3a920b90db69878f1886d7015c195913c86970cac962434387623a4a19fc32b02ae0d0c806833f06963a4a1b2c32b24e10d2e9388b48868705ac749833f82ae01ec195c32b20ba03041da83a920ae4c4482c40a3877a0f1c1d8905720c2028c82c432b8656415c07c8335877a3a4a195c0f91d260c6641f831187624162185c69b0662181ca204305802e206a17fc6a306310bee77280b08027404c00942eda6d208847e742c98d7a528215ac6950c0a532a070c0e10ddd0a8634d869319110066150801884eb0f5413a8cb883430ad40d042c5858a0ec41d48e8a858b409c1e18e88856b0ad41d983ab1d150ad681383c51d110a861e183b1219d0a161ae92c8834f069c79842838266085610a848484cf58dcb07425f8d421ae212cd13d039a01ea126c2d10161091618b82438636000211fc28d22c508e62f6828d2431085633b9358840b0a8458b42018be251c20fac0f525f506864208e8c81f729e424a408d8342196ca0784370aca1cdc9b2865b086e4884331808d0a6a03ec27d82611145076674e90a9076642c20d0c1a1035f50544d994c8834310ac96487370a821d9c9ab82d7263d05a658f8b09065e2e220b1c163042a1a7c0254167a4ee44fc330416382c60d7c1b685650b86012a0b1c3eb29da10dc3724161a28e012a0aec001228d054e18b934682a3005c125414d82c2058c7464145a8464b5432d4137841e09549cf883d2b6d043e8ab96652a86102a077c5852741034e46680d302ba059c73440d3919a232c72c40bb891a1dc2055cae115f5027639f8d33071d00761e08d33180d0006168800080333ab41d48eae80030c7400086a10d660b14000831d0b7e169c16991810d420064b1b840d0b1616041888681003a02aca7e809d00f601e405f9434813b0d0415784f526ae122c287836f048a00844e58283013a420c9198f148157460c1b29484803b0c7400086a10032160434082d30622162c206963723020abc2df85a7035e04f400e848b0156460c1b2940681570dbc9ab83410f7248cc1228021013a3c5472583b120fd02764c381f51315007600e8e23230639d49c6401d8682027421f8245004235f411392a52466007411f80cf06ae066c05d409d8a5a30a418283870e91006618e800105a602ac00c942907a500662df85a723021a8400c815102a6045c00d887b22be121495287488033460435080ef003213d49ab848b0a920274699887b0b4a0ba428a9518813b1a848fc81fd021e034c19f80bd05fe1894a868933013e21c404e410fa3020abc350950f23060bb439f86252a1a3ce42048933261e099a00cc34109ea4d5c00c8169026e10fc08740198032008209bc50f03fa32940b4851f131e0cd2055c2d3063a00042d391810d4206bc09e80ab26ae122c2428471034204dc1fe873f1d6e1cb4318950d1e720514919814d1d1e08e20a6c43f07fa46041768509040203bc26180bb0032097a05dc169017505169ab82af0a5a14d461c87871de205341334137a6ae0d040ec87b881773bf40a240ab863a0b4c00085a70b7e06bc09e86a1017602ac71183fd1ed61cfc396813707da0b220a2c37112b504de09b91f9028a182a055d1810d420d0405581d983b2091401041d9887e05a408740ab86820abc29681370a6a3734a9a838723f2182c20383570156455c96c825903b2115c01041d99a2e26b44e38169138218143178998835f39b445d41378e923e3429640ef818a02e4043808b23020ad412688348033128c00c8b1106562c0200cc4a315d1000600080c3018a0cfc0138151003201e401482430172021c04481fb05a6) (ReplayFast.packedGroup 6 0x492477340638d5a012c051806701620234031828d018e0084a9a83530cc6197492496591dde076c168808e811b028c2de826f06a6023406d8660811b09bca9a80b123b2023206dc1110879031e06380c30a32012c06380c301ca146201bc0370186031c28c80db01cb170ca3e40db806e031c06180da806f00dc070c0210a6900de300803701c21bac07240e1a8f2049c375924881b7012c28c40cb94e22aec54880eb153900de30086610cba16f42e189ed00ce028c276802100960a4404f80ef03c2077cb3280ff16fa036c1c980e1006e41cc16980cb1c9a08446ae40ff81c202c2077c6010cc219742e180e58096114428c40e182ce023206ed553200e0cbc08e40db820e374a033d34100430374010856301c2019a048c5f30ce5019e033802101ba23fc046c5630b7a0b44b3282a480cf019c010866101ba23fc2b182d101de1ce2033c52d024a012c1a9808d01ba23fcae592df04fa0b4416b806709a5023601080dd0146158c47f940b0e910086010852b09f6572c33140218146522429681af01ca0084046864906520374915812503ca028c1ff807d1f76036c04880ff069d036e03e88bd10de24f447e82c7125102360108fe1256a1972010c0dd0a5a036c1318021028207dc051948901ca48ac0468125045208ac16b95b725e2045400b81911e6243147bf8ff9142606ac4814115914e3dc4ab340db80420504a4480dd01b6197489f95cb045208ac16b812b025200bc8b794a7051d036e01081250146522429680e503ee3f843008139114e277c31081a8804303742968fe12502050409281fb03a2012c16582d7022a4b7c32e80db294e20fc08c802103b1050616880dc81cb197c07241258b86040608086ba81bb037427985c30cea1ad4080d623048503760a1942b009603740fb81010a5a230c0928439028104966ac81f50031040606e81f72856028c229852b020216340b192d5226e04920b1c0a308a602c4a6980dd0a56050ca158b7d0096058c0ba8315068202ec6e98dd92a7e46ca0b1c0b101ba050c0fc8163227a4bec024935a82c7012c03583411eb6559a0a1c0b1009605a20a0d2cf0a2604961b4856a820f14f40828d471bb254fc2f8860927f5041634986991bb10406a0a89b30a8615aa072c1af1cbd037696f80dd0cc214ac4f681fb03a607443728037ac72039401b831c81cb02c401b88d119ea25ea06ed42b0096036e0518c0d022207ea051c5410146114c06d80dd0c2e4f2c0728e95081e0f84076d2692911039606d80a30a8215ac070d22b1fe5037606d80a30a82114cae8917e81b74d04051c0a3045615042b580a3070a08bc06ac0b12acd033e1dc8e4c8147028c89e80f5226a14d2052c4e90bfe1bb2051c0a31ed2029406a852d0ca6033c2a08617073a036c08080dc81b70e74ac693ff0712038206ac0cf014a028c7b485410c2e0e7429581d527961d2428c856314ca0b4c9ab80e4819f0294051852f0a6a194c06781e101b5033e0518f69014a14d4329960f267e116429785c30a82185c1ce94c302c6033c1f3850501aa094c070838902562962070c54101bb15ac16882a4819f194cb078541020214642b580cf22d9036e2a086172c1e27b477c40a5a63e02349b840a3814615040a140a3811a15042f4933f0caa4e7c98f4095979e18245e6408fa1623fe480c907b211e02547984085967a2602031c20f00bb095ca6b9150807f333401f90cf07663aba026c28d2235011e9bd809b27ae0292022c3931521010e5a88b1f04ee25ec50483931e1d00de8c88a58806b0cbc1d240238662510200ac68d054100260048e9306320e0a004c04d20ae0e048ce8015085a002480680231f5e07440b992ac8047415c195802323b240b41b5834b1ef211f402281050012403419f81250e361c8439186f10f060eac8a2905e8047415c1dd9060802b005482c8009201a008c0b98342804700241b2900c802b41647d78491006e00d482d9059002a1c943d185990972008c82f84bd1fd2002480681cf033d008e82c8009201a3f5c1b84015806a416c82c8faf006e0d6c20f804706963de40828063010a0cfc19581410046070cb4882db20be3fa482a91d9205a010c02e83d10f4a005410482b72095017619580891dde00d415b93ea808f0c447494037806a416c1f9803720ae0fe478c804727d900de7d7805d20ba0fcc82c8009201a0cac0478f1907623a4c051905f039600dc06e92fd209d028e295956c806f0ec4749849106963de4082803520b6107c0318085067e0cacad391d123a60ebc83092fd006e413c22f81930862418a047c0ed00bb0fcc01a905b001240341fb83f51e321d1482b400980120f12005c3f9055100261a58f79006a416c004800b20ae01747f483bd1d261324047405d820e069425e841b23de1dba01bc6590ca60eb2005c00906963de40058faf00ba55048b08701233a00dc749405d89260f5a005c00b233a3a4c0518fe90112075c02e803520b6002421081c1010a0cfc195852106da09cc07040a39d260d2c7bc803520b6002425e86fc80170d2c7bc81ad071d002601a905b20be002420f842320b2002c831408f86963de423e81e5006a416c19f8faf030a041493c82811e31002e97990570776002a004c3c50012418c0518e93011e467482b408f8012418c1d183bb20b2002e07790608013)) (q (ReplayFast.packedGroup 6 0x1b24356804b1eb62a4c110823e82c3016c250816502ce2a1c54584db02c221820b3c16509d2137469e81611b5d05966cf8d5a82c30ac47ec964b08e20bea06eca8d09ba36ca02dc15d0d5a00e406e8a9726e6083402d84a11b862a341bf84e91a85016e01886ad01ba2a5c9b9836f26ae015c23682190d920a3434580db0ffe1f3c2ab855b0a6e088402882b10266016c79284a513cd03760ae86c9051a0584018853b02ca1a2c06d823f009a1ffc402822106de1bdc028937301ba04fc81040dd8072522427680dd060905960ae80390d5a2354387820a82c305840c14163804240820b0d35726e604cc0d984e903320dfc4e7405b8d9200c4026822300b6372a0aec15d0b361ab41c5935682bb06e42508dac82b30584122804a8257065c389411182b200d2084d429240215aa083c107128e25fc0f78988820f07c45da8a1081df21c408440e59e020e42054c9c909ba2542051c43f09da14b201ac3e9015225cc342883501461ab42dc803100960aec4be86bd241a201440087d9006a02742fa86ed040e11b44b682c312ea0b049c28f8f26ad00d60548973014616e4356804b12fa483440387950ffa443c3ff86bd12ce00c44a28833105e18fc0728965006a465c47c921709da10a40f281e703da09eca459123176625a2072c0a912e616e490688070f2a259c4a2897110ce2592051c97b048a028c05491410d75028e12280a912e646044b68975228e25f4051849d12e102a6072897b0152008404e85bb12da1a3c058804b044225841bb897d12ce031c0b1897681cb03944be8245228d0396054896d0042027434a80ef12d2205c1f4837f05624dcc48695e312de25d43a480e509ee10fc19040ef92da03bc24b896a81df02a4010809d0bee0fcc34a844301de0c847a0897481df02a401084ed09ee14b4308896f08564cca072c5f912c1028e3668945106a15bc07284e9014625a2072c6bd01ca191c4b440e58d9a20d42b780a3a68252241ab8e8108a6075428c8efb1b9a130c1f08c0c813b02745b480a3096625e2051c0a30266039459f40a381462e140728215167d039604e84a716d1028e04e84b116d102764508107163a2bd405180ef170a25e4018811116e62d7402580b1170e08a4115812b167e0274a2184f7169d028e0518b87055a041c0ae40a3820e2bd458e80e512f2028c58341238d0a048a0b1c5d10471046627481188287152c7e541058d1a04120a0cfd90729000e3138002825319fc0b841278216087a091c5ef1341047636086ce823317fc201411580b22a92051c11116ba281c0c784dd020e2bd41568b8701462d3a088c10715ea2c745038039170e1af419886970e1e2cfc34384e7160e0d0415c8111170a0c6c5a786b701fe119c33b86750d422b6ca1b8b7b22f62e041708523165e115418f936f012647dc3fa85771e6904463438b1d00722e1c35e810715ea281c356803102722dcc2a082e101622cbc1108adb013a09c2083c107022225e46de8b850e1e4082088d19101dd041e0838b872322012a083ca0716ba137458e8b07031e0cbc3358b4e81ff36f429a852f1b3244d4839801b03be0552077cb85094a2d3a072c0e503d2281a072cb4f06624fc43c787770df22c1a059c0b302ed0386157908881b7005c90640cf8b7a2f7a065c5390bea181c40f882110461f3c3eb86f70e0a21141d0864a81930abc85040c78d5e1ffc40287650dee43f4064879881470ccc335409d895630ea04ac15905e233da046d0c7010a493201cc0391b6d019e23a8a9080733b34281803909a213340e7867705d100e62818039290a012a01cc503086e019c01c80bd04b6012a01ccf650a06098401c90112c55019e281913b009500f61f9803c806f18145f44021818e170c0258021018e170c04a95668043028c0338037012a031c2d385c30b7a2df4046810500420e4cae78dd30c121c3c68289d3127232d2010c095018e170c5c480a3012a031c2e18b83018e16f404a85c316fa041429e85a70c1215ec3ec88230faa1f7401b802100ce028ca698d3e811b04145388abb15862a4492c87d50fba125c1008a830792233c1924021818e02542e18a09006e031c2de80950b8619fc0108677013a19ec239846d00ce0234697856b00a6015c067819d0a5d023616b80c70ac619fc01080370cee027404a85c30a5e14d40ce9277011a09f2063c03700ce031c06d80cb005e3d32065c03701b6019c06384cd01c211640778501072e03940658c0681df47642b640eb81a60b4c06f40e580ce00dc05181c481b74be407240cba2de3d32063c46d26950256010852f00ce028c01b8139124e036ca5380c701961afc146868309da1d5c35787ff0ffa443c07587cb0be617c46b68095242903ae63d961d056503960338021014653b4a0a853081b7019c05885610ac6031c01b916f26964d947a640c781460a3403380b10d5a00dc236804b0e1e0b5c900804f26aa158c06340cb8146019c06581c5006d032e0519554818f008416882d71d4e40647988f7f049e0594091408d810e2fe443740639ff2069c80c4037806e00842974037806e460401b85c3018e028ca3e8353011a044432e40378096028c0338063006e032c2de81a8819754d40338353013e018c06384ed0042028c32e808d0cc6076c088843f2856529c1b780cb05a20b5c472408daa6a) (q (ReplayFast.packedGroup 6 0x7cc189830d0b220c5c6c68754805b007c00e835d1cc60aec01680eb2afe0202075c35d1cc60aec075402d803e00741ae8e63057600b4075c147109a01640e6402d803a0d74988954322ae44ac04080c10a7e24ccb1f402b825e152200fc01d005a019400f802b01034c44068814e80570d7473182bb02b20c54988954303e6237a00fc01f02ae0d740158e81072d00ae075801fa6220d74731815903e6320c01a401d803a00bc15d802b06ce007c26f839d018201fcb3283c1003a00bc00f82bb00560d9c26f813f25ba1a8c04085cb029b00845b8413f803a007c15d802b005e0d9c26f839d018201fcb3292dd062a0edc1538080813316c42658021013900767f2801d02b2564c1cb401d81320c5473182bb072e0e6c0bd80d1003a162c2bf8f2a82632c7c5c48a0903d2318a08fd1e10221036e5f38982813344ac04c40d781be00d2057c0f900fd026604c839900fd026615d8159076e0264057915f0afe162c64b874d03ba0b9c1a240af905605b41cf4099a3220edc73182bb02b217342e7853f2706162c3b48c97055e5a8411a82fb1875020635185890b9901c663b849d18c9018e35e8f9880bf23fc7ab40418b5a2d6201ed4f915a100962fc81ef2d320202005c0fd2529001e8e18f31001602e405f80bd0182035c07c80f701ea430c84780af01b6055c038803d02de001c13493e5207e083c12e8917050a091a003c00d20323f140de805f0a523cc40208063004a455c25c90c1082e0fdc00387430f5e1c44943829f2295001e3d18707079e001c04c4041837a43840209311216d00f600580af01ea406407b80f9017e470c7bf803d049e3cc47bf903b0e161d1c861843b0382431497983b5216d036e0bd80afa17a002c07c83a9218500f68478f3104d24f948b6903e80174bec85b800b074642f2005c0af218a44f4024801b25f6476403d91c3216e3dfc23e81571e62002c0b98fc50f061c943d191b911b23fe40e781a322ae12e486083f906b210841e7400ba16e3dfc23e8f312032070429082a900160fcc01e90c122721aec9aa8d24815f44f400f80af01b60e5c85e40dba5f60e8c85b40af887210bc85e90c325f60e8485b40ad86020212041cabf1576181456140818f1a224203fd1d904b1003603f813f0ffe003406d8150801b054409f87ff00fe21e490685a7001a0204041887d00fe1a2c88f8601027e1e3490b829d0c8a1974462400d8102020c43e807f0d16447c09f87ff0eea047c2e8800d015e02b417287790262483209fc15910f21dec43e808101064d4c454411f809601fe43e884f00fe07940f781e9112620cc0a688a480ff213c040807f027e06d40d884dd09ce047c4459357110504fe39e8793027e21d49f8815182b222a20a6c31b01fd04fe8c888a482634a8c2b9893481bb44243f882e480ab03740ac80551415037601885fd0d16005c35e89a900aa27d401880db0ffa443c02a89ff13e614748cb4055806217f402a801704420374339813102b212a45a18f5b096a00d2098c15916d9037600b859b09c605647ad8b6d10e22c5447c8b0280ab154c02a8031002e17f412584e302b2014406e87ff0f9e51d42ac85370b36005c1358b6d026a2d9a06ec159241a2db202ac5fd0062005c12584dd0b36481c84280550d5e1a2430c81c680ab138c2fe87ff0f9e156429b859b04d62d9402a8222811b18cc04640cd963e28240f78b6a81532c7c5048b8918562daa053c1eb02bd02460a68090811301f4043808b011206449f288b0813754e43cd8dd8812339ec0b58fa6809b158c9cd404b8272012c80484a102b2026c048804d016204cc84f82291ee1013602680a71b8617d46e840a78bde17b46e2404d80964024026828d0ce637546e483cb2a0d02460ac809100961284026828d0042029c3398dd51b9219c4a83836f04424dcc4e88050814f024401084a1014e370c2fe8bec814f024401084a10bde029a04dc091009a0a3448f89150ce617bc2f985ed122200845f7405b83f20baa025c09b1676012c24c809101ba1a3c026828d133a012c24c868f051a1abc3ff809101ba0134a4e8be080970134356805b009604e409880a91baa036c3ff949d17d902a6098804d019a17bc05441318d5a012c04d804d051a370c5668673014f17cc5f5405b81221b0435f82030072016a04dc0a70136024401081c9009a0a34356804b0ce62d4a053c49901220374010809b0392029a06ecda90072538a04dc4a10135029e34780a68137024404d9009009a0a3434184ab120235ec35f85ed01ba360401c8f772aa2203c3e58e910f821ffc62786a70d5e3dac334868d09da141c6bc84c11e8a0f2426140dd813612ac6bd85ed0d7e1a2c053c04d08f5026e0b18090808f0ac4079837f02624dcc02340918d5a012c804804d012204cc06e813905760c547ad848504420b3c33b848b00b2496c64b830f2afa05240ff809b11ca50bc50e815081231ab4025804d051a029c470809106a90376058822b045204cc09c8315090a3b8c05c82dd053502a6146867280b736cc24c8d84809b0574146805b02c202a40b284990d1e0374026836f02b2059434786af0ffe201437b86ad14c627e44e8813f1b0d03766c284dd14fd02a625081610062016c364828d01ba14ec0b384dd038e447411084b71eb602a20b3c05b01ba05840d9853b0062) (ReplayFast.packedGroup 6 0x430485e8ea71ff242c47988f7f20f6107c06c81ab207100ce15d800b23f21a8c1be80d48017001c00483150056051c005832d1eb602c4afb919105ee00b4780402b862a051c15d81590d5214fc9c191f904be002c19680b102520bdc123400b82b2158c0158ee48013002c004801d0d52001c019853f062e30f40ef88bb16e100ce29f86a9057605649c191f9022e00cc16c856304523b94264892f052a021c05c80c300fa5a84ae581fb011d00ce2408aae80575a84ae58088801700243548007003a0aec0ac800b005600cc9a3805702160ce4240868100ee137a019c0070012002c18b85cf006615f401f80d12b721984227963f029d00fe00e800900160c5c2e782bb0d5247e4019857d0a8e50a401f83eb1366198496f934100aa0b1201fc00900160c5c2e782bb0d5247e401f83870c16114c47a403f81be00ce00486a9003a001c17a800b062e173ca1487c50b4a194c0a78cb70a5a074443882c480570b4402c82bb05120cdc116400b80121aa4a14801d0576050c00588b300fa00cc03483be801f05a4098400b8012007400382f50b3e1684005803f28521f9432b82d11f5a48cc01580da8017002401f801d02861aa4a148007057605640bb88b305ea16842cf85472bd61f9431c80c500d219ec0ac82af2a423eb401a800b0e12003c92b403f8d524682004c04d0086002402685c9023650a4003801d02b2014c02e8035001612dc0b4400b85e200fc005809480bb002402685c902360172040c2bb05ea107416c4053801201342e4811b2852007416988b2809b0024a148053000e588c02682f1003a02040ac85610a8202c431985a302d234c2040c00900a64d74026c007285200240299623003a0aec0ac8a0501020b642b0804d01160c1c0428035169612945be408b8576020416c8561000e1a0408b821681030024a14801d00a6281400396230216118401388b280a746442e640098012014c2e1814c8013002400381272c462dc2004d429000e00740049623010200840fe808b0452024450284c92466239409b909b0132406474283b3202d0266053810712ae005c05693e481230be411485612c46008415d87c5197e211c453408b83fa0aec0ac82d901620bc426480a7034248cc0b48efd14110206004962328520074040838711ea114c3f24081800e0204004962316e2594445d40818012588c265805da852007445940098012014e2e58043862e040a004c0070576158c05885c300420b645be87e311ea00741bf83850142010a003c0072852002418b805d00a6172c2e68021006a07f416980d280d347e47c7833880a70024169805d00120c5c0039429003a0aec0ac805325be56ecadc95cb0dd60abcb468c930b7a0b1429a805580aa029a029c05300d21aa402e8009062e001ca14801d02b2022cabe91e1012200d40ad8c3b177606ec040409182b255f48f096a1016201442e78b7129163bbc9044055820e01544d7408b80a601a415d805d00120c5c00394292d1a3e942c3808b0cc203ac028845316e1022e034805d1f4a08ec0298009062e001ca1485cf016200d445382750296260a029c06905761aa402e8009062e001ca14801d02b2021c0298e950e1248cc05e80c12afa03c4b46823b0b0e16043308c7f0b9e3aa405880a7058901760348009062e001ca14801d0576056404c86a9028601748fc808b01ae5a347d2809108d23a540884091800e50a4034805d05760264354801d028647e4045815901ae5a3411e945f0fc9022ea148057016e3e3c04580870172030cae581fb001e024441b405d80fa02640348009062e0174072947302ed039602b809900d2001c15d942b150a04b424084de80bb002418b8007002e00d400e8099028601a4a14947302ee0af402e80e50fca48cca2f808081cb08f430f40d7aafa047a04cc06900120c5c00382bb01320bcc3aa80d701bf19ec25d40d782b250a481186811716159cabe84cb023d026600482d3000e50a403480990576159c01a86750a8a034c18983570481026600e800728521f9403482bb2466002418b84cb01320c4c9e2946308d1026618b867707c501a61688008809b323c31983a7086208c45ea4009800e0aec0ac80090d525234186823b2d4200cc03480d701320134b104033a3f20b6402b8f8f220e00cc29f822681af08ec35482bb00d21d5404cc14b046500260039429003a0aec004830d06121a8c04c93b906ae035a04cd42900ca172c2e68021006a07f406f4065a6c2007e26588b28013001ca1481592afa00d48f080de800f0564003957d00fe0c5400f830300125a8435486a30cea56ec384802d00ca0b5c8454065862a055c0e685671eb6089c265838d070e3a9c81f908f04a203940954007803e1aa43518007005b172c2e68c3500423d6ca6e4007862a0c2400f86a90d4619d4016919d25fa001c0088663055500b600f86a9062a0c243518675003a281491993c5062a05640c3813305ae0d242b382410226426c265828b05be4f94aac4027802e02645be401f99060c5415d830f052e0564abe956900fe062200ec2bb02b200741ae8e6300ca007c0168027062a320c18796a1052e091caeb4027805a007c013801c81d700d4040c27515b9009e013835d1cc60aec988929b2256213402c805702a63a042988b70804f0d7473182bb02b2009c00d93112a86)))) (q (q (ReplayFast.packedGroup 6 0x2403740178012005a041c009010501c600480708137002404d40cd80120332054c0090151019e0048066808b002402240e58012348a06fc00916f90376004816881b7002410e40d9801209da06bc0092acd035600482cc81a7002407440d180122ac2067c00904d9032e004892a818f00244ec40c5801230ea061c009125902e600485a2816f002446840b5801253ba059c009297102c6004886a815f00246eb40ad80123192055c0091969029e0048d26814b002462540a38012351a050c00919dd02660048a08812f002455f40958012288a048c0091711023e0048c04811b00245df408b80123072044c0091a51021e0048e1a810b00246b840818012376203fc0091c0501f60048ca080ef002466f406b80122e7a034c009190901960048a5e80c30024525405f80122c2202ec009158501660048b3080af00245f8405580122d42029c00915b901460048b1e809b002457b404b80122a42021c009146d01060048b40807f00245c1403d8012306460a8605183900ee236800a8063025c0054027899a002a004c0070011005651b869d1521002601f8009016208a4115804b016a1ab401880150ac6009c067802110a200ec32991352c1e00f418e81fd01dd00f653e841304a900ee1158229090e0b5409992990e71009e004803f0062005402586ad0b9a027401e8027171a05645e082ef1745009e0ac803b0d5e1ffc40085410d0617e459086bd13ea06dc0138b0d026a002a01ec009009600fc04e81590162088401e879d018d00f6025803f002a1ab42e68159158a2b7c1778ac6802b00fc01880090096150400a90f102b202c43ce86af10020884341809d008200f45908ac9161a1af405289f4807b02743ce86af0ffa1dcc88787ff0ef608842e8803d018e20c406e8ac680832b8c0638ac4807f012c00485a70b76005404e4031806200fc15784ab0082086c84740418d5a0024025803f0162056425585630b9a2b641a08853214e0e8c85440318062002201fc24d001100f604e80c715bd00c60108c5c801300c4004403b8d161a44621400980122bba019c5a701650096065927a80471a142fe8c62801f001c000400b80162d7c00784971689003e59b80230b4e003c5ab8e4f0081008e1418007001e05645b086bd00660abc01a8023048a38c44fe8ad1013a2d5c589829915d600940f486512886028c5aa4033848a04042e08283000e05640198341015600b2019d201253250a40ca4023807a2d72008c3411c65003e007800b000e05645b08b5f013a2bac589803d06161a5c011948f16b218045ad85bf0d420042007c00b024a2d7a005c0070062002c0048c6a8017002c007804b013a05645b0868b000e16ec0198c6b186e02c411080c7172500ce2dd815916c21a2c00480b104422c4c0638ad0801700842588b5480130b6c0188b1705b600c4004815916ed002616d81390012169c3568fd109960b6c5ef400980660cc416d803102721a4434186af1022206c3ff87fd100e20043b98795069a280413d84ed0852180419886bd0ba24fc40e080e70012183432081b7004e2cac38b8b5680131e243e3800900160184171403386621ab42b7803b053a00fc01988110c02109a01fc03b05b600c4102403b86621a4437a80338ade1d3a016c06b1d3a0f0c1de90ad226e429a015c01f0cb500560038bdf002900a63009208804f1b043bf4017800e18fc61d8af700de2c7c31f82af0b9e05dc003815906620d0484b4015802a005c0109102802b005c00a85411086112c3008007004e0084880833120862042013c159002e00842588b6c802f00542a0884308961804964836f024a056400b8b89024a00840038af71412033456e83312596207c41287a90f2a0d4414e8663087e0464ac290931661005e0928b1e802b008400a84790b360494003815902720dd200ac00702725a24092802114da2d04092800702b204e45be8015004257740a0814529a652941a088d1002e009c7e08326804f38fc71785751c7500760ac80aa802f15c419e40118a7e099c2ce400f800e00c2006c00d0075002e00694188013003438c40078016002418a813d00120b4c0088007003a301c0058009062e0c540ac848b002e51bc0288021006a1d8c4968caf001d005e16880088023001c00e8c070e92002c004831705a23922005c009062e0c5447a8009000e0892004c007003a0a9400482bb00fe02bc900805f0022005c29a800a803f172c01085cc802f0aec0ac957d05fd002e0ac807f001248040088007001655f464b848929b9002e09994dc80130aec9a38009015e4a6402f8f5b0a6a4644a6e4009800e00741524007803a0aec0038009062a002c00b81cd065a3d6c0b792a523221aa42e58064802f002c0048315000e007415d8059002e009c09992a50d461aa42e5801e804f0024003800b002e01641168a952a4e245c10980091b7a00a418a8007001602040a4801d02b2062c532848501fa101464b927503fe17a419b802708a600b4046401782920c540ac807f02de004405f8345152a325c242400b800e00240a38149062a0aec0ac800b238601fc8ce817302de02e405f832d068a00442b184c905fe305c472853501f5002e0048315213e002c1bd80a1000e0aec8fc86a306c60d8417e835f06fa00ac00e83cd028e0d1c0198c3505ae4dc4adb9567002e) (ReplayFast.packedGroup 6 0x1e540668003000200841a7880a8003056406b8003000e0314157800114fa0c7406e80e68003014c02c80d900de034415780c50002001c00584430012003403282c90085002e03780d1055e03140ac8001000e029c0348331059238cc71291a5013d002600580d100120abc06280010006110c00682ed04e100360308e2480170abc06281590016000a004c2af018a056400180d706fe0024005c6bd0056012a004c00b0006035c1bf80d106de0314004809c80170abc0628159000e0374008400982b2000400380090142021416480a48013000422180d927e9000e005800302b2031c06e801500060564004868501d217ec042400b81ae00340ac800701ba0d040058017001e42a48ab801900be01d404840178016056400180d7000e0d0400080c30136037402880090d0a461c44a82a30a5a19dc33f86db010234cc05d400b82b2000c06b800706820004061809b01ba014400680090d0a002c237819d25363ff4854800f02660f7c1518f831e6a06ac02e400b800e035c0279187006a003c7368f2f1f7e00e4033400382b2001c04d80030016007c360800100121a1400b85fd293a00dc40f880b093a01c47f1807e802f022c04a808d011e1bfc035400b80121a140ac8003004e056406b80dd0006003402680632326132c08785cb21a5000e0ac80090d0a000c00780170122014c02885fd0015005e06281770b9e59ba001c00101ae0024099918709160dbc001803f002e01b2001c0d702663f7c003815904ca00cc1cb80230006172c6e04023801a03142e780c8802f114ca44805b185224ca006c07700de003400ac0150d7a030c00080090d0a035c3e187ab002e2c4403280a10d2a4e7404986d509da0dcc00c83c902f1005e04c80010186002401181e9006a015400080090d0a035c9ce803b230d005635e80c300020024342808d00ae025490286951132079436a95db011d00360008159001201dc00a8017005200fc05a8031013a16dc006403182b2002434280408053005c06780090d0a01bc06b86bd00522c4449f80ae80531a549ce80310da9005e067815900121a1406b805701161a549ce86d51f8213b4026803c802b01dc000815900121a1402380150196005c046805701160254894869511320a747e08029011d005e03b8015019600240ac8685015202440058050802b05640238001002e005406f839300a9005600485fd02b21a14b3580030792005400f949d1b62207c334846b2312020200bc0570726127406f808f0007114c309966b0a8e000cae89209002a1bac8bf80170a61011e35e86c1016a011c06d407782b2037203ac05519ae0262036c1770ce1018e001803b002a078c026c015003100e609d803880170564063802100120004a4e87f9103e47f40038001016e017c04c804d2a7a0ae403195bd05260634005803e80c339e471a404b8d7e389c732803e808f0054b3540398072010a022c9ef0646111c4ff4041810e24fc0444037806e02b201cc06b0126029201bc081296a2c42015c08500ba024c0454027807e17bc06e80a8804b00ec242401f816601fc2778080803300ec013400b802a002a00bc4b90a31002e268800a802b0f84005400d8c0a1932000c001001a13a405180d3008203bc3878007006a02947ca807c801b000407780d30082012c3878035000e010c7ca80608003026400b8041000200241fd80f28003010426e800b07ba035423683d9072e00e4006801508a6001c0008817068202dc0c0401581aa137400580390082003401a801500ee02bc07d8086802b035426e800b007202440038017007e181402085b701aa137400580390d92026c012836f26e50036020801f01aa0ac400a800b1dee11b401c83d926ae4dccb3c837905820e5c2038405021a00641a080b702fa01d480980d50082005400593571dee0de400f846d058259e49b9840500720ac41ec8397003201d49a0836f002e011c004803f07e611e428d80b10096017404b80830019005606a8041002e011c00484dd00960184235800700860ae400a85b71fda025a00ac03f00120054020812306de04cc2454017803e000c02080d502b22964387801701da4d0200bc04114fa1c3c00584dd002e025a012c53b0aae4dac3e683c9221e4d3c999400d8d2a16dc29d86c90aae15543a882370f9a112413f910f056a1b4400684ea803f007c2748098803f01640ac804101be03543648105003e0024012803700de114c06f804509da00ac2d686d1103e1f3c42f80eb28d9011623684530b5a14c499988a3267a0f2497b803f09121824090403781aa009422980df003e0024082800b09ba01740728045006e00ae300802a806f190c94e86d0804b037c00f80090b5a03c401b800b09ba01740728024806f03c402080df003e00242d6846d067601b401f80b901c20e4c06d8057015609241d0803681e3007c02080df0d921b1c03b8097015e021c08e839300160cec03680e1817218cc078401f8082035436486c70042038400f8077012e02bc0438035023a002c07dcf95000e01a2078c5c50b5e43e2077c0d501a600e402e84e9010901f603e84e900c100661a080b70031010604c84e70081007e00f814081c3001c31f815914fa00041a080c5016e0382075c415007d03a60ac807f0112226402e40e786824222004c00916e90056004801480df)) (q (ReplayFast.packedGroup 3 0x2f440b81950cfa066c0848cab01c5000e0008003000b476489e804905b219e435b4003800203d40ac800301fe41aa001c00101ea02f414191c3000e05641a08533000601cc9a18009111a00148ab80128013001c0ac83410a3e129c4294005800e05641a0888d0176404c544400380020a0c07a85330b3603dc06080bd017e00242d391c3000e05641a081850992055401782bf072e0b648b68115046605fc092825f000a1f840018c131dfa295c0228aa680131aec00040038002451c28f849d04f100060ac809101ae29640998003000200840ac8009003e0092004c15901ba000c000802102b2001c04d9189104a) (q (ReplayFast.packedGroup 1 0x56435b86a100060d040164005800e0072001c0010012000c07c8004801309140004003a386001c0ac83410006480494c807900f61d2ca1482d90036) (ReplayFast.packedGroup 0 0x209140028001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32580 : (runProg 6 (evenMask 217) (s32580,get4 s32580 0) p32580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h44 h64 h84 h90 h94 h100 h107 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s32580 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,Z7368,(R u1 Z4 1)⟩,⟨(R Z809 u96 96),(R (R (R Z4915 u20 20) u78 78) u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1949,(R Z5294 u86 86),Z1949,Z1949⟩,⟨Z2825,Z5848,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4148 u20 20) u84 84),Z7654,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5018 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z5501,Z2171,Z2171⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6779,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z386,(R Z4556 u107 107),Z386,Z386⟩,⟨Z1384,(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),Z1384,Z1384⟩,⟨Z2429,(R (R Z5619 u96 96) u107 107),Z2429,Z2429⟩,⟨Z3355,Z6925,Z3355,Z3355⟩⟩,⟨⟨Z593,(R Z4773 u86 86),Z593,Z593⟩,⟨Z1756,(R (R Z5187 u20 20) u84 84),Z1756,Z1756⟩,⟨Z2643,(R Z5760 u107 107),Z2643,Z2643⟩,⟨Z3596,Z7137,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,Z7461,(R u65 Z25 65)⟩,⟨Z864,(R (R Z4934 u78 78) u86 86),Z864,Z864⟩,⟨(R u7 Z1992 7),(R Z5421 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2859,Z6041,Z2859,Z2859⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4180 u20 20) u84 84),Z7716,(R (R Z298 u78 78) u86 86)⟩,⟨Z1197,(R Z5036 u78 78),Z1197,Z1197⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z5540 u93 93),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u121 Z3046 121),(R Z6841 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4624,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1469 u30 30),(R (R (R Z5126 u20 20) u84 84) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2461 44),(R Z5645 u96 96),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3418,Z6973,Z3418,Z3418⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4816 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u36 Z1819 36),(R Z5221 u86 86),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2663,Z5780,Z2663,Z2663⟩,⟨Z3651,(R Z7192 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4014 u107 107),Z7531,(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4970 u78 78) u93 93) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u36 Z2041 36),(R Z5441 u96 96),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2882,Z6597,Z2882,Z2882⟩⟩,⟨⟨(R u71 Z322 71),Z4328,(R Z7757 u28 28),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R Z5055 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2316,(R Z5563 u93 93),Z2316,Z2316⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6867,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z517,Z4728,Z517,Z517⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5155 u20 20) u84 84),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u121 Z2538 121),(R Z5719 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3469,Z7019,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),Z4864,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R (R Z5246 u86 86) u96 96),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2697,(R Z5801 u107 107),Z2697,Z2697⟩,⟨Z3739,(R Z7250 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4092 u78 78),(R Z7595 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R Z4990 u78 78) u96 96),Z1079,Z1079⟩,⟨(R Z2081 u100 100),(R Z5476 u107 107),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6741,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4432 u96 96),Z7800,(R u7 Z339 7)⟩,⟨Z1359,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1359,Z1359⟩,⟨(R u62 Z2362 62),(R Z5585 u93 93),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6896,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u44 Z553 44),(R (R (R Z4751 u20 20) u84 84) u86 86),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u65 Z1694 65),(R (R Z5171 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z5740,Z2596,Z2596⟩,⟨Z3525,Z7061,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z751 71),Z4889,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1905,(R Z5273 u86 86),Z1905,Z1905⟩,⟨Z2764,Z5821,Z2764,Z2764⟩,⟨Z3806,Z7299,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,Z7378,(R u1 Z9 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1963,(R Z5300 u86 86),Z1963,Z1963⟩,⟨Z2836,Z5858,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7688 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5022 u78 78) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5508,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3018,Z6786,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z4584,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1388,Z1388⟩,⟨Z2437,(R Z5625 u96 96),Z2437,Z2437⟩,⟨Z3375,(R Z6936 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z597 u108 108),(R Z4777 u86 86),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1760 u100 100),(R (R Z5192 u20 20) u84 84),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2647,Z5766,Z2647,Z2647⟩,⟨Z3613,Z7145,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3939 u107 107),Z7472,(R u65 Z29 65)⟩,⟨(R u90 Z899 90),(R Z4955 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1997 7),(R Z5425 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2864,Z6067,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4187 u20 20) u84 84),(R Z7734 u28 28),(R u7 Z306 7)⟩,⟨(R Z1205 u20 20),(R Z5040 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u44 Z2254 44),(R Z5544 u93 93),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u121 Z3059 121),(R Z6847 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z469 90),Z4644,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1553,(R (R Z5141 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u44 Z2472 44),(R Z5652 u96 96),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3427,Z6983,Z3427,Z3427⟩⟩,⟨⟨Z656,(R Z4825 u93 93),Z656,Z656⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z5229 u86 86) u93 93),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2667,Z5785,Z2667,Z2667⟩,⟨Z3672,Z7203,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4036,Z7547,(R u65 Z63 65)⟩,⟨Z1023,(R (R Z4976 u78 78) u93 93),Z1023,Z1023⟩,⟨(R u36 Z2049 36),Z5456,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2897,Z6716,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z327 71),Z4364,Z7769,(R u71 Z327 71)⟩,⟨(R u90 Z1317 90),(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2334,(R Z5570 u93 93),Z2334,Z2334⟩,⟨(R u62 Z3191 62),Z6884,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z525,(R (R Z4737 u78 78) u93 93),Z525,Z525⟩,⟨(R Z1605 u93 93),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2547 121),(R Z5724 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3489,Z7037,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R Z4868 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,(R Z5261 u86 86),Z1871,Z1871⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z5806 u107 107),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3757,Z7258,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4112 u78 78),Z7603,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z5005 u78 78),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z5481,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),Z6749,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4448 u96 96),Z7811,(R u7 Z343 7)⟩,⟨(R Z1366 u28 28),(R (R (R Z5093 u20 20) u84 84) u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2368 62),(R Z5601 u96 96),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3318,Z6901,Z3318,Z3318⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4757 u20 20) u84 84),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u65 Z1701 65),(R (R Z5175 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u122 122),Z5747,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3545,(R Z7072 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z770,Z4898,Z770,Z770⟩,⟨Z1919,(R (R Z5278 u86 86) u107 107),Z1919,Z1919⟩,⟨(R (R Z2770 u118 118) u125 125),Z5826,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3825,(R Z7322 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,Z7437,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4924 u78 78) u86 86) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5305 u86 86),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2851,Z5864,Z2851,Z2851⟩⟩,⟨⟨Z263,(R (R Z4162 u20 20) u84 84),Z7697,Z263⟩,⟨(R u71 Z1167 71),(R (R Z5027 u78 78) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2198 44),(R (R Z5513 u93 93) u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z3022 57),Z6795,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4600 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R (R (R (R Z5118 u20 20) u84 84) u96 96) u107 107),Z1392,Z1392⟩,⟨(R Z2449 u107 107),(R Z5631 u96 96),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3384,Z6940,Z3384,Z3384⟩⟩,⟨⟨Z615,(R Z4782 u86 86),Z615,Z615⟩,⟨(R Z1764 u100 100),(R (R Z5213 u86 86) u107 107),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2655,Z5771,Z2655,Z2655⟩,⟨Z3617,Z7156,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3978 u20 20) u84 84),(R Z7502 u28 28),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R Z4959 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2013 71),(R Z5430 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2869,(R Z6493 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4200 u86 86) u93 93),(R Z7739 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5045 u78 78),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R (R Z5551 u93 93) u107 107),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3106,Z6853,Z3106,Z3106⟩⟩,⟨⟨Z481,Z4668,Z481,Z481⟩,⟨Z1560,(R (R Z5146 u20 20) u84 84),Z1560,Z1560⟩,⟨(R (R Z2504 u110 110) u128 128),Z5711,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3443,(R Z6999 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z673 u30 30),(R Z4836 u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z5234 u86 86) u93 93),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u36 Z2672 36),(R Z5791 u107 107),(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3696,Z7220,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4052 u20 20) u78 78) u84 84),Z7581,(R u65 Z67 65)⟩,⟨Z1049,(R (R Z4981 u78 78) u96 96),Z1049,Z1049⟩,⟨Z2064,Z5465,Z2064,Z2064⟩,⟨(R Z2904 u64 64),(R Z6721 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4400 u93 93),Z7779,(R u71 Z331 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R (R Z5065 u20 20) u84 84) u86 86),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5575 u93 93),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R Z3232 u64 64),Z6888,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4742 u78 78) u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2556,Z5729,Z2556,Z2556⟩,⟨Z3500,Z7044,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z736 71),(R Z4873 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1894,(R Z5265 u86 86),Z1894,Z1894⟩,⟨Z2719,(R Z5811 u107 107),Z2719,Z2719⟩,⟨Z3778,Z7267,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z178,(R Z4120 u78 78),(R Z7633 u28 28),Z178⟩,⟨(R Z1102 u30 30),(R Z5010 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2119 121),Z5487,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),Z6755,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4464 u96 96),Z7824,(R u71 Z363 71)⟩,⟨Z1373,(R (R Z5097 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2404,(R (R Z5608 u96 96) u107 107),Z2404,Z2404⟩,⟨Z3326,Z6906,Z3326,Z3326⟩⟩,⟨⟨Z575,(R (R Z4761 u20 20) u84 84),Z575,Z575⟩,⟨(R u36 Z1723 36),(R (R Z5179 u20 20) u84 84),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2619,Z5752,Z2619,Z2619⟩,⟨Z3550,Z7077,Z3550,Z3550⟩⟩,⟨⟨Z777,(R (R (R Z4906 u20 20) u78 78) u84 84),Z777,Z777⟩,⟨Z1923,(R (R Z5283 u86 86) u107 107),Z1923,Z1923⟩,⟨(R u62 Z2780 62),Z5835,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3830,Z7344,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R Z7451 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R Z4929 u78 78) u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),(R Z5310 u86 86),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2855,Z5871,Z2855,Z2855⟩⟩,⟨⟨Z270,(R (R Z4172 u20 20) u84 84),Z7704,Z270⟩,⟨(R u71 Z1174 71),(R Z5032 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2245 44),(R (R Z5517 u93 93) u96 96),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u57 Z3032 57),Z6823,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4614 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1430,(R (R (R Z5122 u20 20) u84 84) u96 96),Z1430,Z1430⟩,⟨(R Z2453 u107 107),(R Z5639 u96 96),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3390,(R Z6961 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z638,Z4810,Z638,Z638⟩,⟨(R Z1814 u100 100),(R Z5217 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2659,Z5776,Z2659,Z2659⟩,⟨Z3644,Z7179,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3992,Z7513,(R u1 Z38 1)⟩,⟨Z954,(R Z4965 u78 78),Z954,Z954⟩,⟨(R u71 Z2021 71),(R Z5436 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2875,(R Z6563 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z318 71),(R Z4240 u86 86),(R Z7749 u28 28),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R Z5051 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,(R Z5559 u93 93),Z2295,Z2295⟩,⟨(R (R Z3121 u108 108) u122 122),Z6858,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z493,Z4708,Z493,Z493⟩,⟨Z1579,(R (R Z5150 u20 20) u84 84),Z1579,Z1579⟩,⟨(R u57 Z2509 57),Z5715,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3449,Z7009,Z3449,Z3449⟩⟩,⟨⟨Z705,Z4857,Z705,Z705⟩,⟨(R u36 Z1831 36),(R (R Z5242 u86 86) u96 96),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2680 36),(R Z5797 u107 107),(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3712,Z7237,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4072 u78 78) u96 96),(R Z7590 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4985 u78 78) u96 96),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2076,Z5472,Z2076,Z2076⟩,⟨Z2923,Z6733,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z335 7),(R Z4414 u93 93),Z7789,(R u7 Z335 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5069 u20 20) u84 84) u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 Z2354 62),(R Z5581 u93 93),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3254,Z6892,Z3254,Z3254⟩⟩,⟨⟨Z547,(R Z4747 u78 78),Z547,Z547⟩,⟨(R u1 Z1666 1),(R (R Z5167 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2582,Z5733,Z2582,Z2582⟩,⟨Z3506,Z7056,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z745 71),Z4882,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1899,(R Z5269 u86 86),Z1899,Z1899⟩,⟨Z2744,(R Z5816 u107 107),Z2744,Z2744⟩,⟨Z3789,Z7294,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z4135 u20 20) u84 84) u93 93),Z7641,(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1137 7),(R Z5014 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z5493,Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z6761,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4540,Z7832,(R u71 Z367 71)⟩,⟨Z1377,(R (R Z5101 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2415,(R Z5614 u96 96),Z2415,Z2415⟩,⟨Z3341,Z6920,Z3341,Z3341⟩⟩,⟨⟨Z583,(R (R Z4765 u20 20) u84 84),Z583,Z583⟩,⟨Z1743,(R (R Z5183 u20 20) u84 84),Z1743,Z1743⟩,⟨Z2632,(R Z5756 u107 107),Z2632,Z2632⟩,⟨Z3589,(R Z7097 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z802,(R (R (R Z4911 u20 20) u78 78) u84 84),Z802,Z802⟩,⟨Z1931,(R Z5288 u86 86),Z1931,Z1931⟩,⟨(R u62 Z2787 62),Z5841,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3841,(R Z7360 u28 28),Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,Z7370,(R u1 Z5 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4916 u20 20) u78 78) u84 84),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1950,(R Z5295 u86 86),Z1950,Z1950⟩,⟨Z2826,Z5852,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4151 u20 20) u84 84),Z7657,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5019 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5502,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6782,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,Z4564,Z387,Z387⟩,⟨Z1385,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1385,Z1385⟩,⟨Z2430,(R (R Z5622 u96 96) u107 107),Z2430,Z2430⟩,⟨Z3357,Z6926,Z3357,Z3357⟩⟩,⟨⟨(R Z594 u108 108),(R Z4774 u86 86),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1757,(R (R Z5188 u20 20) u84 84),Z1757,Z1757⟩,⟨Z2644,Z5761,Z2644,Z2644⟩,⟨Z3609,Z7138,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,Z7463,(R u65 Z26 65)⟩,⟨Z871,(R (R Z4935 u78 78) u86 86),Z871,Z871⟩,⟨(R u7 Z1993 7),(R (R Z5422 u93 93) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2860,Z6043,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4182 u20 20) u84 84),Z7717,(R u7 Z302 7)⟩,⟨Z1198,(R Z5037 u78 78),Z1198,Z1198⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z5541 u93 93),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u121 Z3048 121),(R Z6843 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z462,Z4628,Z462,Z462⟩,⟨(R Z1470 u30 30),(R (R Z5138 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2463,(R Z5646 u96 96),Z2463,Z2463⟩,⟨Z3422,Z6975,Z3422,Z3422⟩⟩,⟨⟨(R Z651 u93 93),(R Z4818 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R (R Z5222 u86 86) u93 93) u96 96),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2664,Z5781,Z2664,Z2664⟩,⟨Z3663,Z7193,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4020,Z7532,(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R (R Z4971 u78 78) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u36 Z2042 36),(R Z5442 u96 96),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2884,Z6713,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z324 71),Z4340,(R Z7761 u28 28),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R Z5056 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2318,(R Z5564 u93 93),Z2318,Z2318⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6868,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z518,Z4732,Z518,Z518⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5156 u20 20) u84 84),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u121 Z2541 121),(R Z5721 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3470,Z7020,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),Z4865,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5258 u86 86),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2703,(R Z5803 u107 107),Z2703,Z2703⟩,⟨Z3742,(R Z7254 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4096 u78 78),(R Z7596 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1080,(R Z5002 u78 78),Z1080,Z1080⟩,⟨(R Z2082 u100 100),(R Z5478 u107 107),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6743,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4434 u96 96) u107 107),Z7801,(R u7 Z340 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z5089 u20 20) u84 84) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2364 62),(R Z5586 u93 93),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6898,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4753 u20 20) u84 84),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u65 Z1695 65),(R (R Z5172 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,Z5741,Z2602,Z2602⟩,⟨Z3527,Z7063,Z3527,Z3527⟩⟩,⟨⟨Z754,Z4891,Z754,Z754⟩,⟨Z1909,(R Z5274 u86 86),Z1909,Z1909⟩,⟨(R (R Z2766 u118 118) u125 125),Z5822,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3818,Z7300,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,Z7381,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4920 u20 20) u78 78) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5301 u86 86),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2839,Z5859,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4159 u20 20) u84 84),(R Z7689 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5023 u78 78) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z5510 u93 93) u96 96),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3019 57),Z6788,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4588,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R (R (R Z5114 u20 20) u84 84) u93 93),Z1389,Z1389⟩,⟨Z2441,(R Z5626 u96 96),Z2441,Z2441⟩,⟨Z3376,Z6937,Z3376,Z3376⟩⟩,⟨⟨(R Z598 u108 108),(R Z4778 u86 86),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1761 u100 100),(R (R Z5208 u86 86) u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2649,Z5767,Z2649,Z2649⟩,⟨Z3614,Z7150,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3974 u78 78),Z7481,(R u65 Z30 65)⟩,⟨(R u90 Z910 90),(R Z4956 u78 78),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2007 71),(R Z5426 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2865,Z6265,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4188 u20 20) u84 84),(R Z7735 u28 28),(R u7 Z308 7)⟩,⟨(R Z1207 u20 20),(R Z5041 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z5546 u93 93),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R Z3069 u107 107),Z6848,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z470,Z4652,Z470,Z470⟩,⟨Z1554,(R (R Z5142 u20 20) u84 84),Z1554,Z1554⟩,⟨Z2489,(R Z5708 u107 107),Z2489,Z2489⟩,⟨Z3428,Z6985,Z3428,Z3428⟩⟩,⟨⟨Z657,(R Z4828 u96 96),Z657,Z657⟩,⟨(R u36 Z1824 36),(R (R Z5231 u86 86) u93 93),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2668,Z5786,Z2668,Z2668⟩,⟨Z3675,Z7204,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4042,(R Z7568 u28 28),(R u65 Z64 65)⟩,⟨Z1032,(R (R Z4977 u78 78) u93 93),Z1032,Z1032⟩,⟨Z2054,Z5462,Z2054,Z2054⟩,⟨(R Z2899 u64 64),Z6717,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4372 u93 93) u96 96),Z7771,(R u71 Z328 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R (R Z5062 u20 20) u84 84) u86 86),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2336,(R Z5571 u93 93),Z2336,Z2336⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6885,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4738 u78 78) u96 96),Z531,Z531⟩,⟨Z1614,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z5726,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3491,Z7038,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),(R Z4869 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1874,(R Z5262 u86 86),Z1874,Z1874⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z5807 u107 107),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3763,Z7260,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4113 u78 78),Z7605,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1095,(R Z5006 u78 78),Z1095,Z1095⟩,⟨(R u57 Z2095 57),Z5482,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2941 57),Z6750,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4452 u96 96),Z7815,(R u7 Z344 7)⟩,⟨Z1369,(R (R Z5094 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2370,(R Z5602 u96 96),Z2370,Z2370⟩,⟨Z3320,Z6902,Z3320,Z3320⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4758 u20 20) u84 84),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u65 Z1703 65),(R (R Z5176 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5748,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3546,Z7073,Z3546,Z3546⟩⟩,⟨⟨Z771,Z4899,Z771,Z771⟩,⟨Z1920,(R (R Z5279 u86 86) u107 107),Z1920,Z1920⟩,⟨(R Z2771 u125 125),Z5830,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3826,Z7332,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R Z7444 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R Z4926 u78 78) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5307 u86 86),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2852,Z5866,Z2852,Z2852⟩⟩,⟨⟨Z267,(R (R Z4163 u20 20) u84 84),Z7698,Z267⟩,⟨(R u71 Z1169 71),(R (R Z5028 u78 78) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,(R (R Z5514 u93 93) u96 96),Z2207,Z2207⟩,⟨(R u57 Z3029 57),(R Z6808 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4602 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1393,Z1393⟩,⟨(R Z2450 u107 107),(R Z5632 u96 96),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3385,Z6941,Z3385,Z3385⟩⟩,⟨⟨Z620,(R Z4799 u93 93),Z620,Z620⟩,⟨(R u36 Z1773 36),(R Z5214 u86 86),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2656,Z5772,Z2656,Z2656⟩,⟨Z3618,Z7157,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3979 u20 20) u84 84),Z7503,(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R Z4960 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2016 71),(R Z5433 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2872,Z6497,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4204 u86 86) u96 96),(R Z7741 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5046 u78 78),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R (R Z5552 u93 93) u107 107),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z6854,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u90 Z482 90),Z4680,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1566,(R (R Z5147 u20 20) u84 84),Z1566,Z1566⟩,⟨(R (R Z2505 u108 108) u128 128),Z5712,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3445,Z7001,Z3445,Z3445⟩⟩,⟨⟨(R Z675 u30 30),(R Z4837 u96 96),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u36 Z1828 36),(R (R Z5236 u86 86) u96 96),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2674 36),(R Z5792 u107 107),(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3707,Z7227,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4056 u78 78) u86 86),Z7586,(R u65 Z68 65)⟩,⟨Z1062,(R (R (R Z4982 u78 78) u96 96) u107 107),Z1062,Z1062⟩,⟨Z2070,Z5466,Z2070,Z2070⟩,⟨Z2910,Z6724,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z332 71),(R Z4404 u93 93),Z7780,(R u71 Z332 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R (R Z5066 u20 20) u84 84) u86 86),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5576 u93 93),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R Z3233 u64 64),Z6889,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4743 u78 78),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5164 u20 20) u84 84) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z5730,Z2560,Z2560⟩,⟨Z3501,Z7046,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z739 71),(R Z4874 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1895,(R Z5266 u86 86),Z1895,Z1895⟩,⟨Z2735,(R Z5812 u107 107),Z2735,Z2735⟩,⟨Z3780,Z7270,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z4124 u20 20) u84 84) u86 86),Z7634,(R Z188 u84 84)⟩,⟨Z1129,(R Z5011 u78 78),Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z5488,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2948 57),Z6756,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4516,Z7825,(R u71 Z364 71)⟩,⟨Z1374,(R (R Z5098 u20 20) u84 84),Z1374,Z1374⟩,⟨Z2407,(R Z5609 u96 96),Z2407,Z2407⟩,⟨Z3328,Z6910,Z3328,Z3328⟩⟩,⟨⟨Z577,(R (R Z4762 u20 20) u84 84),Z577,Z577⟩,⟨(R u36 Z1724 36),(R (R Z5180 u20 20) u84 84),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2620,(R Z5753 u107 107),Z2620,Z2620⟩,⟨Z3572,Z7080,Z3572,Z3572⟩⟩,⟨⟨Z780,(R (R (R (R Z4907 u20 20) u78 78) u84 84) u93 93),Z780,Z780⟩,⟨Z1924,(R (R Z5284 u86 86) u107 107),Z1924,Z1924⟩,⟨(R u62 Z2781 62),Z5836,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3832,Z7346,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,Z7456,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z4930 u78 78) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),(R Z5311 u86 86),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2856,Z5872,Z2856,Z2856⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4176 u20 20) u84 84),Z7705,(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1175 71),(R Z5033 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2246 44),(R (R Z5519 u93 93) u96 96),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 Z3033 57),(R Z6829 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4616 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1436 90),(R (R (R Z5123 u20 20) u84 84) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2454,(R Z5640 u96 96),Z2454,Z2454⟩,⟨Z3412,Z6964,Z3412,Z3412⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4811,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5218 u86 86),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2660,Z5777,Z2660,Z2660⟩,⟨Z3645,Z7181,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3996 u93 93),Z7515,(R u1 Z39 1)⟩,⟨Z958,(R (R (R Z4966 u78 78) u93 93) u96 96),Z958,Z958⟩,⟨(R u71 Z2022 71),(R Z5437 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2876,Z6573,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z319 71),(R Z4244 u86 86),(R Z7751 u28 28),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5052 u78 78),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2304,(R Z5560 u93 93),Z2304,Z2304⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z6861,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z503,Z4712,Z503,Z503⟩,⟨Z1597,(R (R Z5151 u20 20) u84 84),Z1597,Z1597⟩,⟨(R u57 Z2512 57),Z5716,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3451,Z7014,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z707 7),(R Z4859 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z5243 u86 86) u96 96),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u36 Z2683 36),(R Z5798 u107 107),(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3733,Z7241,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R Z4080 u78 78),(R Z7591 u28 28),Z88⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z4986 u78 78) u96 96),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2077 u100 100),(R Z5473 u107 107),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6737,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4416 u93 93),Z7790,(R u7 Z336 7)⟩,⟨Z1341,(R (R (R Z5070 u20 20) u84 84) u86 86),Z1341,Z1341⟩,⟨(R u62 Z2356 62),(R Z5582 u93 93),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3255,Z6893,Z3255,Z3255⟩⟩,⟨⟨Z548,(R Z4748 u78 78),Z548,Z548⟩,⟨(R u1 Z1672 1),(R (R Z5168 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2586,Z5734,Z2586,Z2586⟩,⟨Z3519,(R Z7058 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z746 71),Z4883,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1900,(R Z5270 u86 86),Z1900,Z1900⟩,⟨Z2757,Z5817,Z2757,Z2757⟩,⟨Z3801,Z7295,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7650 u28 28),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1139 7),(R Z5015 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2147 44),Z5495,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u121 Z2961 121),Z6762,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4544,Z7836,(R u71 Z368 71)⟩,⟨Z1378,(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),Z1378,Z1378⟩,⟨Z2418,(R Z5615 u96 96),Z2418,Z2418⟩,⟨Z3351,(R Z6922 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z584,(R (R Z4766 u20 20) u84 84),Z584,Z584⟩,⟨Z1744,(R (R Z5184 u20 20) u84 84),Z1744,Z1744⟩,⟨Z2634,(R Z5757 u107 107),Z2634,Z2634⟩,⟨Z3591,Z7107,Z3591,Z3591⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R (R Z4912 u20 20) u78 78) u84 84) u107 107),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1937,(R Z5289 u86 86),Z1937,Z1937⟩,⟨(R u62 Z2789 62),Z5842,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3854,Z7362,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,Z7375,(R u1 Z6 1)⟩,⟨Z811,(R (R (R Z4917 u20 20) u78 78) u84 84),Z811,Z811⟩,⟨Z1951,(R Z5296 u86 86),Z1951,Z1951⟩,⟨Z2827,Z5855,Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4152 u20 20) u84 84),Z7672,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5020 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5506,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6783 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4568,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,(R (R (R Z5111 u20 20) u84 84) u93 93),Z1386,Z1386⟩,⟨Z2431,(R (R Z5623 u96 96) u107 107),Z2431,Z2431⟩,⟨Z3372,Z6927,Z3372,Z3372⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4775 u86 86) u107 107),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1758,(R (R Z5190 u20 20) u84 84),Z1758,Z1758⟩,⟨Z2645,Z5764,Z2645,Z2645⟩,⟨Z3610,Z7142,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,Z7466,(R u65 Z27 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4952 u78 78) u93 93),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u7 Z1995 7),(R Z5423 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2862,Z6057,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4183 u20 20) u84 84),Z7732,(R u7 Z304 7)⟩,⟨Z1202,(R Z5038 u78 78),Z1202,Z1202⟩,⟨(R u44 Z2252 44),(R (R Z5542 u93 93) u107 107),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u121 Z3055 121),(R Z6845 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z464 u26 26),Z4636,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1471 u30 30),(R (R (R Z5139 u20 20) u84 84) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2467 44),(R Z5648 u96 96),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3424,Z6976,Z3424,Z3424⟩⟩,⟨⟨Z653,(R Z4820 u93 93),Z653,Z653⟩,⟨(R u36 Z1821 36),(R (R Z5224 u86 86) u93 93),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2665,Z5783,Z2665,Z2665⟩,⟨Z3665,Z7195,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4022,Z7536,(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R (R Z4972 u78 78) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2044,Z5454,Z2044,Z2044⟩,⟨Z2885,Z6714,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z325 71),Z4359,(R Z7766 u28 28),(R u71 Z325 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5058 u20 20) u84 84) u86 86),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2320,(R Z5565 u93 93),Z2320,Z2320⟩,⟨(R u62 Z3181 62),Z6876,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z519,(R (R (R Z4733 u20 20) u78 78) u84 84),Z519,Z519⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R (R Z5157 u20 20) u84 84) u107 107),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u121 Z2542 121),(R Z5722 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3471,Z7021,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),Z4866,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1837 36),(R (R Z5259 u86 86) u107 107),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2713 u100 100),(R Z5804 u107 107),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3754,(R Z7255 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4100 u78 78),Z7597,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R Z5003 u78 78) u107 107),Z1082,Z1082⟩,⟨Z2083,(R Z5479 u107 107),Z2083,Z2083⟩,⟨(R u57 Z2938 57),Z6745,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4436 u96 96) u107 107),Z7802,(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),(R (R Z5091 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2365 62),(R Z5598 u96 96),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6899,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z557,(R (R (R Z4754 u20 20) u84 84) u93 93),Z557,Z557⟩,⟨(R u65 Z1698 65),(R (R Z5173 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z5742,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3528,Z7070,Z3528,Z3528⟩⟩,⟨⟨Z758,Z4892,Z758,Z758⟩,⟨Z1911,(R Z5275 u86 86),Z1911,Z1911⟩,⟨(R (R Z2767 u118 118) u125 125),Z5824,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3823,Z7301,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3873,(R Z7413 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R Z4922 u78 78) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1973 u118 118),(R Z5302 u86 86),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2848,Z5860,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4160 u20 20) u84 84),(R Z7692 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5025 u78 78) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2194 44),(R (R Z5511 u93 93) u96 96),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3020 57),Z6791,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4594 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1390,Z1390⟩,⟨Z2443,(R Z5629 u96 96),Z2443,Z2443⟩,⟨Z3378,Z6938,Z3378,Z3378⟩⟩,⟨⟨Z599,(R Z4780 u86 86),Z599,Z599⟩,⟨(R Z1762 u100 100),(R (R Z5209 u86 86) u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2651,Z5768,Z2651,Z2651⟩,⟨Z3615,Z7153,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3976 u78 78),(R Z7491 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4957 u78 78) u107 107),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2010 71),(R Z5428 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2866,Z6313,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4197 u86 86) u93 93),(R Z7736 u28 28),(R u7 Z309 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5043 u78 78),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z5549 u93 93),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3071,Z6849,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z476 90),Z4664,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1555,(R (R Z5143 u20 20) u84 84),Z1555,Z1555⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z5709,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3430,Z6990,Z3430,Z3430⟩⟩,⟨⟨Z663,(R (R Z4829 u96 96) u107 107),Z663,Z663⟩,⟨(R u36 Z1825 36),(R (R Z5232 u86 86) u93 93),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2669 36),(R Z5789 u107 107),(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3677,Z7208,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4050 u20 20) u78 78) u84 84),Z7572,(R u65 Z65 65)⟩,⟨Z1044,(R (R Z4978 u78 78) u93 93),Z1044,Z1044⟩,⟨Z2058,Z5463,Z2058,Z2058⟩,⟨(R Z2900 u64 64),Z6719,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4380 u93 93),Z7774,(R u71 Z329 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R (R Z5063 u20 20) u84 84) u86 86),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5573 u93 93),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3211,Z6886,Z3211,Z3211⟩⟩,⟨⟨Z540,(R Z4740 u78 78),Z540,Z540⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5161 u20 20) u84 84) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z5727,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3495,Z7042,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z725 7),(R Z4870 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,(R Z5263 u86 86),Z1879,Z1879⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z5808 u107 107),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3775,Z7262,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z141,(R Z4114 u78 78),Z7613,Z141⟩,⟨(R Z1098 u30 30),(R Z5008 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2115 121),Z5485,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2942 57),Z6753,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4456 u96 96),Z7818,(R u71 Z361 71)⟩,⟨Z1370,(R (R Z5095 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2401,(R Z5604 u96 96),Z2401,Z2401⟩,⟨Z3321,Z6903,Z3321,Z3321⟩⟩,⟨⟨Z573,(R (R (R Z4759 u20 20) u84 84) u107 107),Z573,Z573⟩,⟨(R u65 Z1704 65),(R (R Z5177 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2612 u118 118) u122 122),Z5749,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3547,Z7074,Z3547,Z3547⟩⟩,⟨⟨Z772,Z4901,Z772,Z772⟩,⟨Z1921,(R (R Z5281 u86 86) u107 107),Z1921,Z1921⟩,⟨(R u62 Z2774 62),Z5831,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3827,Z7334,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R Z7445 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z4927 u78 78) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,(R Z5308 u86 86),Z1977,Z1977⟩,⟨Z2853,Z5868,Z2853,Z2853⟩⟩,⟨⟨Z268,(R (R Z4168 u20 20) u84 84),Z7702,Z268⟩,⟨(R u71 Z1171 71),(R Z5029 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2243 44),(R (R Z5515 u93 93) u96 96),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u57 Z3030 57),Z6811,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4608 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1423 90),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2451,(R Z5636 u96 96),Z2451,Z2451⟩,⟨Z3386,Z6950,Z3386,Z3386⟩⟩,⟨⟨Z621,(R Z4800 u96 96),Z621,Z621⟩,⟨Z1791,(R Z5215 u86 86),Z1791,Z1791⟩,⟨Z2657,Z5773,Z2657,Z2657⟩,⟨Z3619,Z7173,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3980 u20 20) u84 84),Z7505,(R u1 Z36 1)⟩,⟨(R Z942 u20 20),(R Z4963 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2018 71),(R (R Z5434 u96 96) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2873,Z6513,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z316 7),(R Z4224 u86 86),(R Z7743 u28 28),(R u7 Z316 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5049 u78 78),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u44 Z2261 44),(R (R Z5557 u93 93) u107 107),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R Z3119 u122 122) u128 128),Z6855,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u90 Z486 90),Z4684,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1574,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1574,Z1574⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z5713,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3446,Z7002,Z3446,Z3446⟩⟩,⟨⟨(R Z676 u30 30),(R Z4850 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R (R Z5240 u86 86) u96 96),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2677,(R Z5794 u107 107),Z2677,Z2677⟩,⟨Z3708,Z7232,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4064 u78 78),(R Z7588 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z4983 u78 78) u96 96),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2071,Z5467,Z2071,Z2071⟩,⟨Z2911,Z6731,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z333 71),(R Z4408 u93 93),Z7781,(R u71 Z333 71)⟩,⟨(R u90 Z1328 90),(R (R (R Z5067 u20 20) u84 84) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2347 u125 125),(R Z5579 u93 93),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R Z3234 u64 64),Z6890,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4745 u78 78),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1659,(R (R Z5165 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2576,Z5731,Z2576,Z2576⟩,⟨Z3503,Z7051,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z740 71),(R Z4875 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1897,(R Z5267 u86 86),Z1897,Z1897⟩,⟨Z2740,(R Z5813 u107 107),Z2740,Z2740⟩,⟨Z3786,Z7273,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4131 u20 20) u84 84),Z7636,(R Z189 u100 100)⟩,⟨(R u7 Z1132 7),(R (R Z5012 u78 78) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z5489,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),Z6757,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4524,Z7826,(R u71 Z365 71)⟩,⟨Z1375,(R (R Z5099 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2412,(R Z5610 u96 96),Z2412,Z2412⟩,⟨Z3333,Z6917,Z3333,Z3333⟩⟩,⟨⟨Z578,(R (R Z4763 u20 20) u84 84),Z578,Z578⟩,⟨(R u36 Z1726 36),(R (R Z5181 u20 20) u84 84),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2623,(R Z5754 u107 107),Z2623,Z2623⟩,⟨Z3574,Z7083,Z3574,Z3574⟩⟩,⟨⟨Z783,(R (R (R (R Z4908 u20 20) u78 78) u84 84) u96 96),Z783,Z783⟩,⟨Z1925,(R Z5285 u86 86),Z1925,Z1925⟩,⟨(R u62 Z2783 62),Z5837,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3833,Z7351,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,Z7458,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z4931 u78 78) u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),(R Z5312 u86 86),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2857,Z6029,Z2857,Z2857⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4177 u20 20) u84 84),Z7713,(R Z295 u78 78)⟩,⟨Z1182,(R Z5034 u78 78),Z1182,Z1182⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5534 u93 93),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u57 Z3034 57),(R Z6839 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z436,(R Z4619 u107 107),Z436,Z436⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R (R Z5124 u20 20) u84 84) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u44 Z2455 44),(R Z5641 u96 96),(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3413,Z6971,Z3413,Z3413⟩⟩,⟨⟨(R Z647 u78 78),Z4812,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5219 u86 86),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2661,Z5778,Z2661,Z2661⟩,⟨Z3647,Z7185,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4008,Z7520,(R u1 Z40 1)⟩,⟨Z961,(R (R Z4968 u78 78) u93 93),Z961,Z961⟩,⟨(R u71 Z2023 71),(R Z5438 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2877,Z6589,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z320 71),(R Z4248 u86 86),(R Z7752 u28 28),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5053 u78 78),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2310,(R Z5561 u93 93),Z2310,Z2310⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6864,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z514,Z4716,Z514,Z514⟩,⟨Z1598,(R (R Z5153 u20 20) u84 84),Z1598,Z1598⟩,⟨(R u57 Z2518 57),(R Z5717 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,Z7016,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z710 7),Z4860,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5244 u86 86) u96 96),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2693,(R Z5799 u107 107),Z2693,Z2693⟩,⟨Z3735,Z7247,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4084 u78 78),(R Z7592 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1075 u93 93),(R (R Z4988 u78 78) u96 96),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2078 u100 100),(R Z5474 u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z6738 u28 28),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4420 u93 93),Z7796,(R u7 Z337 7)⟩,⟨Z1352,(R (R (R Z5071 u20 20) u84 84) u86 86),Z1352,Z1352⟩,⟨(R u62 Z2358 62),(R Z5583 u93 93),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3257,Z6894,Z3257,Z3257⟩⟩,⟨⟨(R u44 Z550 44),(R Z4749 u78 78),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u65 Z1689 65),(R (R Z5169 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2589,Z5736,Z2589,Z2589⟩,⟨Z3521,Z7059,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z748 71),Z4887,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1902,(R Z5271 u86 86),Z1902,Z1902⟩,⟨Z2758,Z5818,Z2758,Z2758⟩,⟨Z3803,(R Z7297 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4139 u20 20) u84 84) u96 96),Z7652,Z194⟩,⟨(R u7 Z1141 7),(R Z5016 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2151 44),Z5497,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z2962 121),Z6764,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4548,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1379,(R (R (R Z5104 u20 20) u84 84) u93 93),Z1379,Z1379⟩,⟨Z2423,(R Z5616 u96 96),Z2423,Z2423⟩,⟨Z3352,Z6923,Z3352,Z3352⟩⟩,⟨⟨Z586,(R (R Z4767 u20 20) u84 84),Z586,Z586⟩,⟨Z1746,(R (R Z5185 u20 20) u84 84),Z1746,Z1746⟩,⟨Z2640,(R Z5758 u107 107),Z2640,Z2640⟩,⟨Z3594,Z7119,Z3594,Z3594⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R (R Z4913 u20 20) u78 78) u84 84),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1945,(R Z5291 u86 86),Z1945,Z1945⟩,⟨(R u62 Z2790 62),Z5845,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3858,Z7363,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,Z7377,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4918 u20 20) u78 78) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,(R Z5299 u86 86),Z1957,Z1957⟩,⟨Z2830,Z5857,Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7673,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5021 u78 78) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5507,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6784,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4580,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,(R (R (R Z5112 u20 20) u84 84) u93 93),Z1387,Z1387⟩,⟨Z2435,(R (R Z5624 u96 96) u107 107),Z2435,Z2435⟩,⟨Z3373,Z6934,Z3373,Z3373⟩⟩,⟨⟨(R Z596 u108 108),(R Z4776 u86 86),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1759 u100 100),(R (R Z5191 u20 20) u84 84),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2646,Z5765,Z2646,Z2646⟩,⟨Z3611,Z7143,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3898 u78 78),Z7469,(R u65 Z28 65)⟩,⟨(R Z887 u20 20),(R (R Z4953 u78 78) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1996 7),(R Z5424 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2863,Z6059,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4184 u20 20) u84 84),(R Z7733 u28 28),(R u7 Z305 7)⟩,⟨(R Z1203 u20 20),(R Z5039 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z5543 u93 93),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u121 Z3057 121),(R Z6846 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z466 u26 26),Z4642,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1472 u30 30),(R (R Z5140 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2469,(R Z5650 u96 96),Z2469,Z2469⟩,⟨Z3425,Z6980,Z3425,Z3425⟩⟩,⟨⟨Z654,(R Z4824 u93 93),Z654,Z654⟩,⟨(R u36 Z1822 36),(R (R Z5227 u86 86) u93 93),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2666,Z5784,Z2666,Z2666⟩,⟨Z3670,Z7200,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4024,Z7537,(R u65 Z62 65)⟩,⟨Z969,(R (R Z4975 u78 78) u93 93),Z969,Z969⟩,⟨(R u36 Z2047 36),(R Z5455 u107 107),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2888,Z6715,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z326 71),Z4360,(R Z7768 u28 28),(R u71 Z326 71)⟩,⟨(R u90 Z1316 90),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2332,(R Z5568 u93 93),Z2332,Z2332⟩,⟨(R u62 Z3189 62),Z6877,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z522,(R (R Z4734 u78 78) u86 86),Z522,Z522⟩,⟨(R Z1604 u96 96),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2544 121),(R Z5723 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3472,Z7025,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),Z4867,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5260 u86 86),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R Z2714 u84 84),(R Z5805 u107 107),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3756,Z7257,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4108 u78 78),Z7598,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1083,(R Z5004 u78 78),Z1083,Z1083⟩,⟨(R u57 Z2086 57),(R Z5480 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),Z6746,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4440 u96 96),Z7810,(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),(R (R Z5092 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2367 62),(R Z5600 u96 96),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3263 u125 125),Z6900,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u44 Z559 44),(R (R (R Z4755 u20 20) u84 84) u96 96),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u65 Z1700 65),(R (R Z5174 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2608 u118 118) u122 122),Z5746,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3531,Z7071,Z3531,Z3531⟩⟩,⟨⟨Z761,Z4894,Z761,Z761⟩,⟨Z1914,(R Z5276 u86 86),Z1914,Z1914⟩,⟨(R (R Z2769 u118 118) u125 125),Z5825,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3824,Z7302,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3874,Z7416,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4923 u78 78) u86 86) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5304 u86 86),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2850,Z5862,Z2850,Z2850⟩⟩,⟨⟨Z247,(R (R Z4161 u20 20) u84 84),(R Z7695 u28 28),Z247⟩,⟨(R u71 Z1165 71),(R (R Z5026 u78 78) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2196 44),(R (R (R Z5512 u93 93) u96 96) u107 107),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3021 57),Z6794,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4596 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1391,Z1391⟩,⟨(R Z2448 u107 107),(R Z5630 u96 96),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3382,Z6939,Z3382,Z3382⟩⟩,⟨⟨Z609,(R Z4781 u86 86),Z609,Z609⟩,⟨Z1763,(R Z5211 u86 86),Z1763,Z1763⟩,⟨Z2652,Z5770,Z2652,Z2652⟩,⟨Z3616,Z7155,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3977 u20 20) u84 84),Z7494,(R u65 Z32 65)⟩,⟨Z917,(R Z4958 u78 78),Z917,Z917⟩,⟨(R u71 Z2012 71),(R Z5429 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2868,Z6413,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4199 u86 86) u93 93),(R Z7738 u28 28),(R u7 Z310 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5044 u78 78),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u44 Z2258 44),(R Z5550 u93 93),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6851,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u90 Z480 90),Z4666,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1557,(R (R Z5145 u20 20) u84 84),Z1557,Z1557⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z5710,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3441,(R Z6992 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z665,(R Z4832 u96 96),Z665,Z665⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z5233 u86 86) u93 93),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2671,(R Z5790 u107 107),Z2671,Z2671⟩,⟨Z3690,(R Z7217 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4051 u20 20) u78 78) u84 84),(R Z7578 u28 28),(R u65 Z66 65)⟩,⟨Z1046,(R (R Z4980 u78 78) u96 96),Z1046,Z1046⟩,⟨Z2059,(R Z5464 u107 107),Z2059,Z2059⟩,⟨(R Z2902 u64 64),Z6720,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4392 u93 93),Z7777,(R u71 Z330 71)⟩,⟨(R u90 Z1322 90),(R (R (R (R Z5064 u20 20) u84 84) u86 86) u107 107),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5574 u93 93),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3231,Z6887,Z3231,Z3231⟩⟩,⟨⟨(R Z541 u107 107),(R Z4741 u78 78),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5162 u20 20) u84 84) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z5728,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3498,(R Z7043 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z733 71),(R Z4872 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1893,(R Z5264 u86 86),Z1893,Z1893⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z5810 u107 107),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3776,Z7265,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4116 u78 78),Z7616,(R Z162 u20 20)⟩,⟨(R Z1101 u30 30),(R Z5009 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2117 121),Z5486,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),(R Z6754 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4460 u96 96),Z7821,(R u71 Z362 71)⟩,⟨Z1372,(R (R Z5096 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2402,(R Z5606 u96 96),Z2402,Z2402⟩,⟨Z3322,Z6905,Z3322,Z3322⟩⟩,⟨⟨Z574,(R (R Z4760 u20 20) u84 84),Z574,Z574⟩,⟨Z1712,(R (R Z5178 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2613,Z5750,Z2613,Z2613⟩,⟨Z3548,Z7075,Z3548,Z3548⟩⟩,⟨⟨Z774,(R (R (R (R Z4904 u20 20) u78 78) u84 84) u86 86),Z774,Z774⟩,⟨Z1922,(R (R Z5282 u86 86) u107 107),Z1922,Z1922⟩,⟨(R u62 Z2777 62),Z5833,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3829,Z7336,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R Z7446 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4928 u78 78) u86 86) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),(R Z5309 u86 86),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2854,Z5869,Z2854,Z2854⟩⟩,⟨⟨Z269,(R (R Z4171 u20 20) u84 84),Z7703,Z269⟩,⟨(R u71 Z1172 71),(R Z5030 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z5516 u93 93) u96 96),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u57 Z3031 57),Z6818,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4610 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1424 90),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2452 u107 107),(R Z5637 u96 96),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3388,Z6957,Z3388,Z3388⟩⟩,⟨⟨Z625,(R Z4804 u107 107),Z625,Z625⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5216 u86 86),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2658,Z5775,Z2658,Z2658⟩,⟨Z3620,(R Z7178 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3984 u86 86),Z7510,(R u1 Z37 1)⟩,⟨Z943,(R Z4964 u78 78),Z943,Z943⟩,⟨(R u71 Z2019 71),(R Z5435 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2874,Z6515,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z317 7),(R Z4232 u86 86),(R Z7746 u28 28),(R u7 Z317 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5050 u78 78),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u44 (R u36 Z2262 36) 44),(R (R Z5558 u93 93) u107 107),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z6856,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R Z488 u78 78),Z4692,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1578,(R (R Z5149 u20 20) u84 84),Z1578,Z1578⟩,⟨Z2507,Z5714,Z2507,Z2507⟩,⟨Z3447,Z7006,Z3447,Z3447⟩⟩,⟨⟨(R Z678 u30 30),Z4853,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u36 Z1830 36),(R (R Z5241 u86 86) u96 96),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2678 36),(R Z5796 u107 107),(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3710,Z7236,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4068 u78 78) u93 93),(R Z7589 u28 28),(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R (R Z4984 u78 78) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2072,Z5471,Z2072,Z2072⟩,⟨Z2914,Z6732,Z2914,Z2914⟩⟩,⟨⟨Z334,(R Z4412 u93 93),Z7788,Z334⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R (R Z5068 u20 20) u84 84) u86 86),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u62 Z2351 62),(R Z5580 u93 93),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3235 u64 64),(R Z6891 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z546,(R Z4746 u78 78),Z546,Z546⟩,⟨(R u1 Z1663 1),(R (R Z5166 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z5732,Z2581,Z2581⟩,⟨Z3505,Z7055,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z742 71),Z4876,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1898,(R (R Z5268 u86 86) u107 107),Z1898,Z1898⟩,⟨Z2741,(R Z5814 u107 107),Z2741,Z2741⟩,⟨Z3787,Z7276,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4132 u20 20) u84 84),Z7637,(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1135 7),(R Z5013 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u107 107),Z5492,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2956 121),Z6759,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4532,Z7830,(R u71 Z366 71)⟩,⟨Z1376,(R (R Z5100 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2413,(R Z5611 u96 96),Z2413,Z2413⟩,⟨Z3335,Z6919,Z3335,Z3335⟩⟩,⟨⟨Z580,(R (R Z4764 u20 20) u84 84),Z580,Z580⟩,⟨Z1729,(R (R Z5182 u20 20) u84 84),Z1729,Z1729⟩,⟨Z2625,(R Z5755 u107 107),Z2625,Z2625⟩,⟨Z3575,Z7084,Z3575,Z3575⟩⟩,⟨⟨Z791,(R (R (R Z4910 u20 20) u78 78) u84 84),Z791,Z791⟩,⟨Z1928,(R Z5286 u86 86),Z1928,Z1928⟩,⟨(R u62 Z2786 62),Z5840,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3835,(R Z7353 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,Z7459,(R u65 Z23 65)⟩,⟨Z859,(R (R Z4933 u78 78) u86 86),Z859,Z859⟩,⟨(R u7 Z1990 7),(R (R Z5418 u93 93) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2858,Z6031,Z2858,Z2858⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4179 u20 20) u84 84),Z7715,(R (R Z297 u78 78) u86 86)⟩,⟨Z1191,(R Z5035 u78 78),Z1191,Z1191⟩,⟨(R u44 Z2248 44),(R Z5538 u93 93),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u121 Z3045 121),(R Z6840 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z440,(R Z4620 u107 107),Z440,Z440⟩,⟨Z1461,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1461,Z1461⟩,⟨(R u44 Z2459 44),(R Z5642 u96 96),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3415,(R Z6972 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4813 u93 93) u96 96),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1817 u107 107),(R Z5220 u86 86),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2662,Z5779,Z2662,Z2662⟩,⟨Z3649,Z7191,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4010,(R Z7529 u28 28),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R (R Z4969 u78 78) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2030,(R Z5440 u96 96),Z2030,Z2030⟩,⟨Z2878,Z6593,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z321 71),(R Z4252 u86 86),(R Z7753 u28 28),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5054 u78 78),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2313,(R Z5562 u93 93),Z2313,Z2313⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6866,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z515,Z4720,Z515,Z515⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5154 u20 20) u84 84),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u121 Z2535 121),(R Z5718 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3458,Z7017,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z713 7),Z4861,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1834 36),(R (R Z5245 u86 86) u96 96),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2694,(R Z5800 u107 107),Z2694,Z2694⟩,⟨Z3738,(R Z7248 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4088 u78 78) u107 107),(R Z7594 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R Z4989 u78 78) u96 96),Z1077,Z1077⟩,⟨(R Z2079 u100 100),(R Z5475 u107 107),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2927 u118 118),Z6739,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4428 u96 96),Z7798,(R u7 Z338 7)⟩,⟨Z1358,(R (R (R Z5072 u20 20) u84 84) u86 86),Z1358,Z1358⟩,⟨(R u62 Z2360 62),(R Z5584 u93 93),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6895,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z551,(R Z4750 u78 78),Z551,Z551⟩,⟨(R u65 Z1692 65),(R (R Z5170 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2590,Z5739,Z2590,Z2590⟩,⟨Z3524,Z7060,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z749 71),Z4888,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1903,(R Z5272 u86 86),Z1903,Z1903⟩,⟨Z2761,Z5819,Z2761,Z2761⟩,⟨Z3805,Z7298,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4140 u20 20) u84 84) u96 96),Z7653,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5017 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2161,Z5498,Z2161,Z2161⟩,⟨(R u121 Z2963 121),Z6772,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4552,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1381,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1381,Z1381⟩,⟨Z2427,(R (R Z5618 u96 96) u107 107),Z2427,Z2427⟩,⟨Z3353,Z6924,Z3353,Z3353⟩⟩,⟨⟨Z589,(R (R Z4771 u86 86) u96 96),Z589,Z589⟩,⟨Z1755,(R (R Z5186 u20 20) u84 84),Z1755,Z1755⟩,⟨Z2642,(R Z5759 u107 107),Z2642,Z2642⟩,⟨Z3595,(R Z7135 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z4914 u20 20) u78 78) u84 84),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1948,(R Z5292 u86 86),Z1948,Z1948⟩,⟨(R u62 Z2792 62),Z5846,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3859,Z7367,Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32580 ok32580)
