import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s35857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 855765298430066708) (lf 57349)) (node (lf 1008894837821472912) (lf 83566776467480) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6375989323) (lf 125359358771296) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574827) (lf 1144050653250650176) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1138699) (lf 83571943882776) (lf 8560054952304818077732) (lf 1138699)) (node (lf 4228243499) (lf 8634112137980363456536) (lf 4228243499) (lf 4228243499)) (node (lf 8120967255) (lf 1026937269984591916) (lf 8120967255) (lf 8120967255)) (node (lf 2023635) (lf 8855419057754612645974) (lf 2023635) (lf 2023635))) (node (node (lf 3422773267) (lf 17046757502) (lf 3422773267) (lf 3422773267)) (node (lf 35738356244535) (lf 963882476215304220) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699612367) (lf 1117004865827602486) (lf 140202699612367) (lf 140202699612367)) (node (lf 3547567) (lf 855760903269236748) (lf 3547567) (lf 3547567))) (node (node (lf 828746454143238280) (lf 1144030862645379156) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12027736550504854511622) (lf 14227767350) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407277777095) (lf 1053962166686400570) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326257) (lf 5903633720499123699724) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597573) (lf 3162479) (lf 855785094336987158) (lf 1597573)) (node (lf 8338730055520019054755) (lf 981868287690752024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1728595) (lf 136355548954736) (lf 1728595) (lf 1728595)) (node (lf 132507192090831) (lf 8634058123372137234508) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 79174300680324) (lf 229387) (lf 8560145025396877279270) (lf 79174300680324)) (node (lf 1450033) (lf 15301640220) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961290) (lf 1080983764853276716) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523800631) (lf 8486511200076538052698) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268876947) (lf 116557561364534) (lf 10268876947) (lf 10268876947)) (node (lf 139650795946142) (lf 1117009263874179100) (lf 139650795946142) (lf 139650795946142)) (node (lf 6510321697) (lf 1080981565829988406) (lf 6510321697) (lf 6510321697)) (node (lf 3260687) (lf 1044939575409836094) (lf 3260687) (lf 3260687))) (node (node (lf 51129505521691) (lf 1144039659006836836) (lf 51129505521691) (lf 51129505521691)) (node (lf 127556637982856) (lf 15301640250) (lf 127556637982856) (lf 127556637982856)) (node (lf 9076870068535266164902) (lf 1144042956669141050) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375425) (lf 8560027917512914272268) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 828755800259641370) (lf 1409392645)) (node (lf 126455045701766) (lf 8633995044390051610648) (lf 126455045701766) (lf 126455045701766)) (node (lf 51132995625029) (lf 112155286781996) (lf 51132995625029) (lf 51132995625029)) (node (lf 8855513644349823500462) (lf 9371999943915899535436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302667) (lf 1138732) (lf 909831590682116158) (lf 1302667)) (node (lf 1466419) (lf 3892756508) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 1144042956669141036) (lf 6510321749) (lf 6510321749)) (node (lf 16712122552) (lf 8634103170363527299168) (lf 16712122552) (lf 16712122552))) (node (node (lf 84023517546408279781031942) (lf 119856096297018) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 1080987063388209180) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 1144040757645852726) (lf 15369789603) (lf 15369789603)) (node (lf 3244315) (lf 6493974564656153624584) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 1026904284635299864) (lf 6375596059) (lf 6375596059)) (node (lf 129206509461699) (lf 116561923440716) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175145189) (lf 1080980466318344256) (lf 16175145189) (lf 16175145189)) (node (lf 3293511) (lf 8560145011103226118156) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 3359103) (lf 7305703374689027883040) (lf 73735)) (node (lf 26941055131661) (lf 9150548914451132366872) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609976631495) (lf 128649974513708) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192074417) (lf 8855446078252865290324) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288473609) (lf 14630871130) (lf 8191246185913173721150) (lf 3288473609)) (node (lf 34638307680279) (lf 123151745237020) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825364418639) (lf 117653516058678) (lf 69825364418639) (lf 69825364418639)) (node (lf 140204310388959) (lf 9372063007504822370404) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143619751945) (lf 128652189450304) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111747289283) (lf 475180) (lf 117111747289283) (lf 117111747289283)) (node (lf 127558718603428) (lf 963886874261880890) (lf 127558718603428) (lf 127558718603428)) (node (lf 3227943) (lf 5682263784414951669772) (lf 3227943) (lf 3227943))) (node (node (lf 35736342749213) (lf 131951596797976) (lf 35736342749213) (lf 35736342749213)) (node (lf 59928551661581) (lf 136353669906516) (lf 59928551661581) (lf 59928551661581)) (node (lf 130857656139946) (lf 1026943867054456896) (lf 130857656139946) (lf 130857656139946)) (node (lf 3178841) (lf 7010483405318030360596) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548869) (lf 3457381) (lf 999880487445594132) (lf 548869)) (node (lf 2885984291) (lf 963853888912801816) (lf 2885984291) (lf 2885984291)) (node (lf 7449862223) (lf 139653010145376) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 8486457149184428113996) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 614411) (lf 954846692946640920) (lf 8560145024297365651492) (lf 614411)) (node (lf 7449600047) (lf 9150638986443679940632) (lf 7449600047) (lf 7449600047)) (node (lf 6510256153) (lf 1144030862041055276) (lf 6510256153) (lf 6510256153)) (node (lf 1728691) (lf 8855446079352376918102) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 9328656428) (lf 14161191059) (lf 14161191059)) (node (lf 35738356211759) (lf 1035940071326973980) (lf 35738356211759) (lf 35738356211759)) (node (lf 9371954918371161194702) (lf 1008922871206674486) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3227913) (lf 101165808132128) (lf 3227913) (lf 3227913))) (node (node (lf 50029859676187) (lf 1026940571136852058) (lf 50029859676187) (lf 50029859676187)) (node (lf 14430101703) (lf 15301640246) (lf 14430101703) (lf 14430101703)) (node (lf 128108608413863) (lf 1053965465221333050) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522871) (lf 8559964867118130970636) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3309935) (lf 7231979443291280621590) (lf 1204363)) (node (lf 10773348923200854310916) (lf 954846689523925016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430150867) (lf 4295409708) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 8412724216084984234060) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253969) (lf 9328607260) (lf 855785095679164458) (lf 253969)) (node (lf 62126769446957) (lf 16643981340) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245066907) (lf 1053965465221333036) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114800375) (lf 9371954915616207143002) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108257235077) (lf 123154631229494) (lf 117108257235077) (lf 117108257235077)) (node (lf 175926223028256) (lf 1026938369496236060) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843422) (lf 1026940568519524406) (lf 1843422) (lf 1843422)) (node (lf 3195157) (lf 6493884492663606050824) (lf 3195157) (lf 3195157))) (node (node (lf 10477894764999764770828) (lf 1144046256076603504) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 50033081294923) (lf 16643981370) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500755045) (lf 954875276826345536) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506497) (lf 7453250294686092181516) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 855785094605422618) (lf 4630683653)) (node (lf 58827831877675) (lf 8412670144302153367576) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974726246480931749908) (lf 126450682773548) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974385) (lf 8634040113371674230868) (lf 1974385) (lf 1974385))) (node (node (lf 1433735) (lf 1105978) (lf 1071961177267748926) (lf 1433735)) (node (lf 1515699) (lf 117653515976732) (lf 1515699) (lf 1515699)) (node (lf 6241820701) (lf 4295442486) (lf 6241820701) (lf 6241820701)) (node (lf 1007723) (lf 8855473106447699329120) (lf 1007723) (lf 1007723))) (node (node (lf 711652314142883974) (lf 131950724382778) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 15235342531) (lf 1053967664244621340) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 112155286831162) (lf 15772442819) (lf 15772442819)) (node (lf 3375389) (lf 6493992579054663139336) (lf 3375389) (lf 3375389))) (node (node (lf 10805829787) (lf 1143997876691763224) (lf 10805829787) (lf 10805829787)) (node (lf 8634004080183119200394) (lf 125358016593996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 1008923970718318656) (lf 1925227) (lf 1925227)) (node (lf 3244363) (lf 828744804740546580) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 3473791) (lf 891813892027105312) (lf 1122439)) (node (lf 59926403964941) (lf 9150566928849641881624) (lf 59926403964941) (lf 59926403964941)) (node (lf 122609976533143) (lf 954875276826345516) (lf 122609976533143) (lf 122609976533143)) (node (lf 16175186096) (lf 8855464092651374805076) (lf 16175186096) (lf 16175186096))) (node (node (lf 5436219409) (lf 15301927012) (lf 999910174259544138) (lf 5436219409)) (node (lf 11437260579116744491030) (lf 112155286831132) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 105785658228184424664121374) (lf 126450682822710) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204243140798) (lf 9150666050922397696102) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 88520954929301) (lf 954875280517398604) (lf 88520954929301) (lf 88520954929301)) (node (lf 15369674949) (lf 14362001452) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 1117009263874179130) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 6272559594774731063308) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293661) (lf 83566776385560) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713566560397) (lf 125358687682646) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194667) (lf 1144037459110920256) (lf 7584194667) (lf 7584194667)) (node (lf 3359067) (lf 8191075026037589147668) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3178857) (lf 828750302432985110) (lf 548875)) (node (lf 11476967587) (lf 1035911484024471576) (lf 11476967587) (lf 11476967587)) (node (lf 14966972615) (lf 136354743648356) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324303) (lf 9371900864724097204300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1663115) (lf 1026904287253135384) (lf 855785095410728998) (lf 1663115)) (node (lf 16040468655) (lf 442396) (lf 16040468655) (lf 16040468655)) (node (lf 1549304248285167640) (lf 1035945568885194796) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 958549) (lf 9150611998930776129622) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 126453166161964) (lf 12013756563) (lf 12013756563)) (node (lf 69823216672815) (lf 1144026463994478620) (lf 69823216672815) (lf 69823216672815)) (node (lf 9371954918370892693662) (lf 1080980466318344246) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3178765) (lf 101166210785318) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 1117012563415990362) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8486466157489704943750) (lf 16643981366) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941383) (lf 1053967664244621370) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473723) (lf 7010456379322219577356) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3441009) (lf 8781505945485701529622) (lf 1597587)) (node (lf 1368103) (lf 1035911484024553496) (lf 1368103) (lf 1368103)) (node (lf 14698602707) (lf 123151745204268) (lf 14698602707) (lf 14698602707)) (node (lf 131407411994831) (lf 9371954907919625748556) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647199) (lf 117657073008668) (lf 101166881570864) (lf 647199)) (node (lf 11216124826914795126800) (lf 116553870049308) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122060489244826) (lf 1080989262411497516) (lf 122060489244826) (lf 122060489244826)) (node (lf 17114783959) (lf 9150612001129799385178) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237015) (lf 136348502523958) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 1026940568519524380) (lf 1597507) (lf 1597507)) (node (lf 1843360) (lf 1035951066443415606) (lf 1843360) (lf 1843360)) (node (lf 3162391) (lf 7010429355525432049672) (lf 3162391) (lf 3162391))) (node (node (lf 10478164982626875768844) (lf 83566507819032) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 58829979639883) (lf 14362001472) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621361844068098150) (lf 1053954470104891456) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3195205) (lf 855785093665898508) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 8191210137324945391642) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 9150539907251877609496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117112082825364) (lf 139646432919596) (lf 117112082825364) (lf 117112082825364)) (node (lf 62129856913457) (lf 8265123246295321624660) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695919) (lf 1138752) (lf 999907981276201030) (lf 1695919)) (node (lf 1466517) (lf 131948911968284) (lf 1466517) (lf 1466517)) (node (lf 69825498701915) (lf 123151745237046) (lf 69825498701915) (lf 69825498701915)) (node (lf 958573) (lf 9371999954911015813216) (lf 958573) (lf 958573))) (node (node (lf 963857191810515078) (lf 139647305891898) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55531042086981) (lf 1080990361923141660) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 123151745286202) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211553) (lf 7010555456314998652936) (lf 3211553) (lf 3211553))) (node (node (lf 10671579287) (lf 10201071640) (lf 10671579287) (lf 10671579287)) (node (lf 1679437) (lf 139651667968076) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261609034) (lf 1117010363385823296) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3178833) (lf 6272586620770541846548) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 9328607239) (lf 1071957877122252832) (lf 1122313)) (node (lf 11068532857727317475340) (lf 8634085116382599184408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 999917328870719638) (lf 1026932871938015276) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974947) (lf 9150621005030519259220) (lf 974947) (lf 974947))) (node (node (lf 10805715081) (lf 15436177510) (lf 10805715081) (lf 10805715081)) (node (lf 93696104730988573316399126) (lf 123151745286172) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 140202833862875) (lf 139646432968758) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195139) (lf 9372063010803357253738) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349911) (lf 1080976070084001868) (lf 101715631349911) (lf 101715631349911)) (node (lf 117111747289221) (lf 15435874348) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808365639) (lf 1026938369496236090) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375405) (lf 7231790286609372577804) (lf 3375405) (lf 3375405))) (node (node (lf 87046201075363972919820304) (lf 963853888912719896) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713499443340) (lf 139652339056726) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584194661) (lf 1117018059967332416) (lf 7584194661) (lf 7584194661)) (node (lf 3490139) (lf 828753600833699860) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 828753600967917590) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1143997876691976216) (lf 12013854883) (lf 12013854883)) (node (lf 12396644407632502292496) (lf 136354877866086) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 110621361578709332299202606) (lf 9150548943038434689100) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 80999653353768227677749252) (lf 1053925885017407512) (lf 101166210482214) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 14227767324) (lf 12819226791) (lf 12819226791)) (node (lf 52233044189259) (lf 1144031961552699436) (lf 52233044189259) (lf 52233044189259)) (node (lf 8121147479) (lf 9371981935014948159574) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190542357) (lf 9060171830) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819218590) (lf 1026937269984591900) (lf 12819218590) (lf 12819218590)) (node (lf 6510338129) (lf 1008923970718318646) (lf 6510338129) (lf 6510338129)) (node (lf 3326221) (lf 104465953628222) (lf 3326221) (lf 3326221))) (node (node (lf 119857170497674) (lf 1080987065200279648) (lf 119857170497674) (lf 119857170497674)) (node (lf 15637979273) (lf 14227767354) (lf 15637979273) (lf 15637979273)) (node (lf 9076870068535266394310) (lf 1080990361923141690) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244351) (lf 828750301761896460) (lf 3244351) (lf 3244351)))) (node (node (node (lf 872488965) (lf 3359091) (lf 7010483408616565243930) (lf 872488965)) (node (lf 10847144912193109417990) (lf 7896125281440327368728) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698569875) (lf 131948911968300) (lf 14698569875) (lf 14698569875)) (node (lf 140203773452495) (lf 9371972922318135263308) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187975) (lf 136348502523932) (lf 8560145030894435418160) (lf 1187975)) (node (lf 131953275027600) (lf 125351036813340) (lf 131953275027600) (lf 131953275027600)) (node (lf 6510321755) (lf 1080990361923141676) (lf 6510321755) (lf 6510321755)) (node (lf 1693419988264583272) (lf 9150666044325327929434) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 84022336846697872777953286) (lf 9328656442) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5570617411) (lf 1144034160575987740) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 1117018059967332406) (lf 7181492323) (lf 7181492323)) (node (lf 3293463) (lf 7010438362724686807048) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 954846689523630104) (lf 4228128799) (lf 4228128799)) (node (lf 113813212455107) (lf 15435874368) (lf 113813212455107) (lf 113813212455107)) (node (lf 136905372803303) (lf 1008922871206674496) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162439) (lf 1044936278015803404) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 7453250305681208459296) (lf 13221601413)) (node (lf 128654538793098) (lf 8412679151501408124952) (lf 128654538793098) (lf 128654538793098)) (node (lf 6376054855) (lf 119852807749676) (lf 6376054855) (lf 6376054855)) (node (lf 13577312605488510992464) (lf 9371927890719907987540) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214731789) (lf 14228217940) (lf 122058139484240) (lf 2214731789)) (node (lf 12416491669) (lf 112155286781980) (lf 12416491669) (lf 12416491669)) (node (lf 52232909938767) (lf 136347495383094) (lf 52232909938767) (lf 52232909938767)) (node (lf 69826438225983) (lf 8855491123045232099428) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1677910037) (lf 123151745286151) (lf 1677910037) (lf 1677910037)) (node (lf 11953940565911115702276) (lf 1117024657037197340) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 128108474425509) (lf 981896874993221690) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195173) (lf 1044936277747367944) (lf 3195173) (lf 3195173))) (node (node (lf 14966579351) (lf 119856968712216) (lf 14966579351) (lf 14966579351)) (node (lf 59928551710733) (lf 125358553464916) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407411962059) (lf 1053962166686400576) (lf 131407411962059) (lf 131407411962059)) (node (lf 3293521) (lf 6051252713483388846100) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1188963496369373188) (lf 10201653272) (lf 882793493264105504) (lf 1188963496369373188)) (node (lf 3288719399) (lf 8486529178191163850776) (lf 3288719399) (lf 3288719399)) (node (lf 9076798001593970114710) (lf 1144026463994478636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811091) (lf 9150666041026793046100) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 16107044875) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909034) (lf 131948912050204) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862863) (lf 1008918473160097846) (lf 140202833862863) (lf 140202833862863)) (node (lf 3318163) (lf 666609718516678668) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349897) (lf 1026937272601968724) (lf 101715631349897) (lf 101715631349897)) (node (lf 1630279) (lf 17046683692) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 1144031961552699450) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211569) (lf 8191020978444014092300) (lf 3211569) (lf 3211569))) (node (node (lf 88521290481808) (lf 1035911484024389656) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436465223) (lf 128657491050586) (lf 5436465223) (lf 5436465223)) (node (lf 7315693613) (lf 1117019159478976576) (lf 7315693613) (lf 7315693613)) (node (lf 3318163) (lf 8560081965106489327636) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3375461) (lf 8191210134026410508308) (lf 90117)) (node (lf 123156108083344) (lf 83567179120664) (lf 123156108083344) (lf 123156108083344)) (node (lf 7449731147) (lf 126458870415456) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929871) (lf 8043735291414593568844) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 106507) (lf 83567178874887) (lf 7010555471708161441828) (lf 106507)) (node (lf 7449468971) (lf 8855473066865280729112) (lf 7449468971) (lf 7449468971)) (node (lf 6510272537) (lf 1053958868151468076) (lf 6510272537) (lf 6510272537)) (node (lf 2023603) (lf 9150566962934502342742) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 17046683659) (lf 10134659219) (lf 10134659219)) (node (lf 35738356244527) (lf 981896874993221660) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202699612319) (lf 1144026463994478646) (lf 140202699612319) (lf 140202699612319)) (node (lf 3383707) (lf 82471627128854) (lf 3383707) (lf 3383707))) (node (node (lf 828750302635278472) (lf 1008923970718318603) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 98531217821735768159698950) (lf 14362001462) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 1080983764853276730) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359031) (lf 6051207673089068548108) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3244399) (lf 891813891356016662) (lf 1204359)) (node (lf 1351717) (lf 1026904284635545624) (lf 1351717) (lf 1351717)) (node (lf 5839167571) (lf 139654083887216) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 8855419052257054507084) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 918813498284261508) (lf 1138716) (lf 7010555475006696325162) (lf 918813498284261508)) (node (lf 35737416622125) (lf 15435874332) (lf 35737416622125) (lf 35737416622125)) (node (lf 104576584825608357357961242) (lf 1117012562409111596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798679) (lf 8634085152666482901082) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108257235091) (lf 117653515976711) (lf 117108257235091) (lf 117108257235091)) (node (lf 139650795946142) (lf 1144030862041055260) (lf 139650795946142) (lf 139650795946142)) (node (lf 53332555735073) (lf 1117010363385823286) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293455) (lf 5460866824533992112136) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 1053968765970890854) (lf 15944730714125) (lf 15944730714125)) (node (lf 15570878600) (lf 15435874362) (lf 15570878600) (lf 15570878600)) (node (lf 9076870067985174806694) (lf 1117024657037197370) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408193) (lf 828753600296828940) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 7010528444612839030810) (lf 2483134469)) (node (lf 126455515504774) (lf 9150503878454858579992) (lf 126455515504774) (lf 126455515504774)) (node (lf 6241820741) (lf 116553870164012) (lf 6241820741) (lf 6241820741)) (node (lf 9372026984762365821102) (lf 9150666036628746534988) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1433739) (lf 1105974) (lf 104465953325118) (lf 1433739)) (node (lf 3959873587) (lf 4295409692) (lf 3959873587) (lf 3959873587)) (node (lf 6510321741) (lf 1117024657037197356) (lf 6510321741) (lf 6510321741)) (node (lf 136905708339384) (lf 8855464099248444571744) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 118207768879251) (lf 123154631229498) (lf 118207768879251) (lf 118207768879251)) (node (lf 15235326147) (lf 1117015860944044060) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 1117024657037197366) (lf 15772475619) (lf 15772475619)) (node (lf 3277083) (lf 828750301493461000) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 1035911484024258584) (lf 4228112407) (lf 4228112407)) (node (lf 129207314800843) (lf 117661435084876) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016101) (lf 1117009263874179136) (lf 16712016101) (lf 16712016101)) (node (lf 3342663) (lf 5682272796012252938260) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 3383707) (lf 792721500716531744) (lf 188423)) (node (lf 59926672416811) (lf 9371909843336049639448) (lf 59926672416811) (lf 59926672416811)) (node (lf 122609976631447) (lf 131948912050220) (lf 122609976631447) (lf 122609976631447)) (node (lf 16175186152) (lf 9150593983432754987092) (lf 16175186152) (lf 16175186152))) (node (node (lf 5435957257) (lf 15033171975) (lf 999903577189777470) (lf 5435957257)) (node (lf 34638307581975) (lf 128649974464540) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364418591) (lf 119852807749686) (lf 69825364418591) (lf 69825364418591)) (node (lf 140203773386943) (lf 8855491124144743727206) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214797333) (lf 131950724382784) (lf 2214797333) (lf 2214797333)) (node (lf 125908377182403) (lf 524332) (lf 125908377182403) (lf 125908377182403)) (node (lf 1044961022799544484) (lf 981901273039798330) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3260711) (lf 5903624713299868942348) (lf 3260711) (lf 3260711))) (node (node (lf 35736342732825) (lf 136349643374616) (lf 35736342732825) (lf 35736342732825)) (node (lf 100344827939109294114947084) (lf 139652204838996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130857655943338) (lf 1035951066443415616) (lf 130857655943338) (lf 130857655943338)) (node (lf 3227993) (lf 7305631310497920057364) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 155655) (lf 3506533) (lf 5903651740395191353366) (lf 155655)) (node (lf 3422855203) (lf 981868287690719256) (lf 3422855203) (lf 3422855203)) (node (lf 13893198023) (lf 126459138850916) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574767) (lf 8634031101774372962380) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1155211) (lf 963853892201398296) (lf 828755801064947750) (lf 1155211)) (node (lf 11879702699) (lf 9371999915328597213208) (lf 11879702699) (lf 11879702699)) (node (lf 8120868889) (lf 981902372551442476) (lf 8120868889) (lf 8120868889)) (node (lf 135255098540210) (lf 9150593984532266614870) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10403111059) (lf 112159514787884) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956087) (lf 1053954470104891420) (lf 69823350956087) (lf 69823350956087)) (node (lf 8265145767599913156766) (lf 1026937269984591926) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260681) (lf 855771898385514528) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 1035947770391609434) (lf 50031738724379) (lf 50031738724379)) (node (lf 15503843527) (lf 15435874358) (lf 15503843527) (lf 15503843527)) (node (lf 131407143526599) (lf 1117015860944044090) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359035) (lf 6125012663782550487052) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3342703) (lf 7305766419586253045782) (lf 1335435)) (node (lf 15369281699) (lf 963853888912883736) (lf 15369281699) (lf 15369281699)) (node (lf 14698586323) (lf 112155286749228) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735759) (lf 8486511192379956658252) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 647185) (lf 9328656412) (lf 1044936280029069354) (lf 647185)) (node (lf 62125695672337) (lf 17046683676) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610245001371) (lf 1080987063388209196) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712130791) (lf 8486529214475047567450) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295441557) (lf 125353654517814) (lf 14295441557) (lf 14295441557)) (node (lf 1441187619047604256) (lf 1080981565829988380) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101313184) (lf 1080983764853276726) (lf 15101313184) (lf 15101313184)) (node (lf 3227925) (lf 5534689829625983565832) (lf 3227925) (lf 3227925))) (node (node (lf 10478164982626875818004) (lf 1144050654123114616) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 58829174317131) (lf 17046683706) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642343) (lf 963882476215304256) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522881) (lf 8560054939110678544396) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 882806692369694746) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 8486457120597125791768) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117112149942421) (lf 128649974464556) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946281) (lf 8855401042256591503444) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1695879) (lf 1138746) (lf 909834889216999492) (lf 1695879)) (node (lf 12416606373) (lf 119852807667740) (lf 12416606373) (lf 12416606373)) (node (lf 6241755165) (lf 116553870164022) (lf 6241755165) (lf 6241755165)) (node (lf 1007707) (lf 9150621011627589025888) (lf 1007707) (lf 1007707))) (node (node (lf 7895918115861830975622) (lf 136348502523962) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14161633475) (lf 1080989262411497500) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 116553870213178) (lf 15772442787) (lf 15772442787)) (node (lf 3490077) (lf 828753600028393480) (lf 3490077) (lf 3490077))) (node (node (lf 10805829783) (lf 10200907800) (lf 10805829783) (lf 10805829783)) (node (lf 8634058124478226456714) (lf 126457528238156) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030211084387) (lf 1026938369496236096) (lf 61030211084387) (lf 61030211084387)) (node (lf 3342667) (lf 7010438369321756573716) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1237127) (lf 3506559) (lf 909828290536620064) (lf 1237127)) (node (lf 26941055082509) (lf 9371927857734559154200) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804653068439) (lf 963882476215304236) (lf 135804653068439) (lf 135804653068439)) (node (lf 16175136944) (lf 9150611997831264501844) (lf 16175136944) (lf 16175136944))) (node (node (lf 9731940489) (lf 15301959780) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 116553870213148) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105785658228184424395685918) (lf 128649974513718) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140203706269886) (lf 9372063008604333998182) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 84122774184073) (lf 981896878281670732) (lf 84122774184073) (lf 84122774184073)) (node (lf 14295801989) (lf 14630469676) (lf 14295801989) (lf 14295801989)) (node (lf 61029942616135) (lf 1144030862041055290) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195179) (lf 6493920523659648335884) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293657) (lf 83567179038744) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758972100) (lf 126458199326806) (lf 13758972100) (lf 13758972100)) (node (lf 7315742821) (lf 1035953265466703936) (lf 7315742821) (lf 7315742821)) (node (lf 3391835) (lf 6272631656766815633428) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3228009) (lf 7010483406417541988374) (lf 286739)) (node (lf 12013838499) (lf 1053925882802389016) (lf 12013838499) (lf 12013838499)) (node (lf 16040714439) (lf 139653278580836) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291503) (lf 8265105227498765598796) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 1035911486239457304) (lf 882806693175001126) (lf 1155085)) (node (lf 11745452199) (lf 475164) (lf 11745452199) (lf 11745452199)) (node (lf 1549304248956272664) (lf 1053959967663112236) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2023543) (lf 9371972927815693402198) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 128652189450284) (lf 14161240211) (lf 14161240211)) (node (lf 96111964126363120197550110) (lf 963886874261880860) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9371950412022486253726) (lf 1117009263874179126) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195149) (lf 101166210834470) (lf 3195149) (lf 3195149))) (node (node (lf 86871821664394) (lf 1117012563684425818) (lf 86871821664394) (lf 86871821664394)) (node (lf 15637995717) (lf 17046683702) (lf 15637995717) (lf 15637995717)) (node (lf 135805726941351) (lf 1080989262411497530) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506491) (lf 7453178237092054122508) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 3457393) (lf 6125039693076896153626) (lf 1597603)) (node (lf 56628540203047) (lf 1053925882802470936) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430134467) (lf 125351036895276) (lf 14430134467) (lf 14430134467)) (node (lf 131407411994799) (lf 8634103159368411021388) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 647215) (lf 119856096296988) (lf 999900284157935664) (lf 647215)) (node (lf 11216124835161333678096) (lf 117653515894812) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122060489179290) (lf 1117018059967332396) (lf 122060489179290) (lf 122060489179290)) (node (lf 16577781975) (lf 9150621008329054142554) (lf 16577781975) (lf 16577781975))) (node (node (lf 30238650343447) (lf 136348770959414) (lf 30238650343447) (lf 30238650343447)) (node (lf 4765294659) (lf 1053962166686400540) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 1117015860944044086) (lf 1859683) (lf 1859683)) (node (lf 3211543) (lf 5903633718300100444168) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 83566776254488) (lf 1302559) (lf 1302559)) (node (lf 99739700883462732043010058) (lf 14630469696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789404901) (lf 1117004865827602496) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227973) (lf 882806691430170636) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 828753601639006240) (lf 13221568645)) (node (lf 129204361715875) (lf 9371900836136794882072) (lf 129204361715875) (lf 129204361715875)) (node (lf 117112082825364) (lf 112155286831148) (lf 117112082825364) (lf 117112082825364)) (node (lf 62129856716849) (lf 8412697198885266473044) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7600842271574581133446) (lf 13691347020) (lf 1071965575314260038) (lf 7600842271574581133446)) (node (lf 12013838485) (lf 136347495350300) (lf 12013838485) (lf 12013838485)) (node (lf 69825498701911) (lf 125351036928054) (lf 69825498701911) (lf 69825498701911)) (node (lf 893021) (lf 9150666047623862812768) (lf 893021) (lf 893021))) (node (node (lf 1253401) (lf 112159514787904) (lf 1253401) (lf 1253401)) (node (lf 55530505150469) (lf 1117019159478976540) (lf 55530505150469) (lf 55530505150469)) (node (lf 107598678076773038304280644) (lf 125351036977210) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244321) (lf 8560081958509419560968) (lf 3244321) (lf 3244321))) (node (node (lf 12819095707) (lf 112160387203096) (lf 12819095707) (lf 12819095707)) (node (lf 44535388921925) (lf 117661971955796) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288176133265261609002) (lf 1144031961552699456) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3211601) (lf 828747003763834900) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9739988966106397196292) (lf 9328656391) (lf 855771895499833376) (lf 9739988966106397196292)) (node (lf 11068532859376786243596) (lf 8855446045267516456984) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1108007568553951382) (lf 1053954470104891436) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974931) (lf 8855491114249139077204) (lf 974931) (lf 974931))) (node (node (lf 11879456905) (lf 15704612970) (lf 11879456905) (lf 11879456905)) (node (lf 16711622809) (lf 125351036977180) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195679) (lf 954875276826345526) (lf 123710025195679) (lf 123710025195679)) (node (lf 3219847) (lf 9372063014101892137072) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462601) (lf 1117004867103031372) (lf 101715094462601) (lf 101715094462601)) (node (lf 125907840311429) (lf 15704342572) (lf 125907840311429) (lf 125907840311429)) (node (lf 65428391780423) (lf 1053959967663112250) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391789) (lf 7305577262904345001996) (lf 3391789) (lf 3391789))) (node (node (lf 87046201075363972919787536) (lf 981868287690637336) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758922892) (lf 123159932829786) (lf 13758922892) (lf 13758922892)) (node (lf 7584194637) (lf 1144039658134208576) (lf 7584194637) (lf 7584194637)) (node (lf 3162463) (lf 6494019607249497178132) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 6494019608349008805910) (lf 1138821)) (node (lf 15235080355) (lf 83567179153432) (lf 15235080355) (lf 15235080355)) (node (lf 12396716465226540220432) (lf 139653412798566) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 110621361574202983892762670) (lf 8265123241897275113548) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 81000833945388945089052676) (lf 1080947482513244184) (lf 999900283486847014) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 14362001436) (lf 16040452263) (lf 16040452263)) (node (lf 51133398212635) (lf 1008926169741606956) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147447) (lf 8855491115348650704982) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 9328656438) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 17047216302) (lf 1035944469373550620) (lf 17047216302) (lf 17047216302)) (node (lf 6510338081) (lf 1026938369496236086) (lf 6510338081) (lf 6510338081)) (node (lf 3162383) (lf 104465953677374) (lf 3162383) (lf 3162383))) (node (node (lf 981871590588432522) (lf 1117015860944044043) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15570878660) (lf 14362001466) (lf 15570878660) (lf 15570878660)) (node (lf 9076870068535266394278) (lf 1117019159478976570) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277119) (lf 7010483400919983849484) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409359877) (lf 3391859) (lf 7453205266386399789082) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 8043699234030272217112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043744303020015894674) (lf 136347495350316) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 9371981929517390020684) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302673) (lf 136348770959388) (lf 8781505959779352690736) (lf 1302673)) (node (lf 131953275027600) (lf 128649974349852) (lf 131953275027600) (lf 131953275027600)) (node (lf 6241869909) (lf 1117019159478976556) (lf 6241869909) (lf 6241869909)) (node (lf 136905775456441) (lf 9372026973210245202010) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84023517438318590189256710) (lf 112159514787898) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6644359235) (lf 1026943867054456860) (lf 6644359235) (lf 6644359235)) (node (lf 15504023779) (lf 1144039658134208566) (lf 15504023779) (lf 15504023779)) (node (lf 3326231) (lf 828747002958528520) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 963853888912588824) (lf 6375612447) (lf 6375612447)) (node (lf 120410282221763) (lf 16107044928) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175145191) (lf 1026937269984591936) (lf 16175145191) (lf 16175145191)) (node (lf 3211591) (lf 7305766414088694906892) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 828759099197227040) (lf 11074183301)) (node (lf 128654337392778) (lf 8486466127796380549144) (lf 128654337392778) (lf 128654337392778)) (node (lf 6376054807) (lf 123151745286188) (lf 6376054807) (lf 6376054807)) (node (lf 13577312605488510992432) (lf 8412724220483030745172) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473613) (lf 14362402902) (lf 1044957171689521246) (lf 3288473613)) (node (lf 1351829) (lf 116553870163996) (lf 1351829) (lf 1351829)) (node (lf 69825364451415) (lf 139646432919606) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529118) (lf 9150639028225121796196) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143619768329) (lf 123154631229504) (lf 18143619768329) (lf 18143619768329)) (node (lf 13758931139) (lf 1144046255204073500) (lf 13758931139) (lf 13758931139)) (node (lf 125909316706469) (lf 1053954470104891450) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227941) (lf 855758701360300040) (lf 3227941) (lf 3227941))) (node (node (lf 14966841503) (lf 123155503644696) (lf 14966841503) (lf 14966841503)) (node (lf 44535388872717) (lf 126458065109076) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962027) (lf 1080983764853276736) (lf 131407411962027) (lf 131407411962027)) (node (lf 3342673) (lf 6272613642368306118676) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1188963496839159814) (lf 10200743947) (lf 8191237162221244547104) (lf 1188963496839159814)) (node (lf 4228259887) (lf 8634103130781108699160) (lf 4228259887) (lf 4228259887)) (node (lf 6510272597) (lf 963886874261880876) (lf 6510272597) (lf 6510272597)) (node (lf 679987) (lf 9372026969911710318676) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 16107266160) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909018) (lf 136347495432220) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862815) (lf 1026932871938015286) (lf 140202833862815) (lf 140202833862815)) (node (lf 3350935) (lf 666609718919331852) (lf 3350935) (lf 3350935))) (node (node (lf 6789122479188201341064) (lf 1053958870366240852) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12027664488512300269574) (lf 475190) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608643271) (lf 1008926169741606970) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244337) (lf 8559955859918876213260) (lf 3244337) (lf 3244337))) (node (node (lf 1008894837821472912) (lf 1080947480969183256) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6376005711) (lf 131956025983066) (lf 6376005711) (lf 6376005711)) (node (lf 7315497005) (lf 1080992560946430016) (lf 7315497005) (lf 7315497005)) (node (lf 3342687) (lf 855785094202769428) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 8781505944386189901844) (lf 155653)) (node (lf 1335331) (lf 918817891968008216) (lf 1335331) (lf 1335331)) (node (lf 6375989319) (lf 131956428636256) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 8265096220299510841420) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 221195) (lf 918817895927611416) (lf 8560081973902582349860) (lf 221195)) (node (lf 4228243495) (lf 9150620972045170425880) (lf 4228243495) (lf 4228243495)) (node (lf 8120885273) (lf 1080980466318344236) (lf 8120885273) (lf 8120885273)) (node (lf 1859795) (lf 8412724221582542372950) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 17046790270) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244511) (lf 1008918473160097820) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202699579599) (lf 963886874261880886) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178761) (lf 792721503199559712) (lf 3178761) (lf 3178761))) (node (node (lf 828750302635262088) (lf 1117010364392734806) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 14430036163) (lf 14630469686) (lf 14430036163) (lf 14430036163)) (node (lf 135805324288199) (lf 1117012562409111610) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408183) (lf 6272568601973985820684) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3260783) (lf 1044936278686892054) (lf 1335431)) (node (lf 55528357404707) (lf 1116976278525132824) (lf 55528357404707) (lf 55528357404707)) (node (lf 6107603027) (lf 139654620758136) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735783) (lf 9150566957436944203852) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112159850864778) (lf 9328492572) (lf 7453277332776530870314) (lf 112159850864778)) (node (lf 62126769446959) (lf 15704342556) (lf 62126769446959) (lf 62126769446959)) (node (lf 104576584816600607743361050) (lf 1144034160575987756) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 7986798647) (lf 8855446081551400173658) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408787) (lf 117656804573238) (lf 14295408787) (lf 14295408787)) (node (lf 35738356162593) (lf 981902372551442460) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510223393) (lf 1144031961552699446) (lf 6510223393) (lf 6510223393)) (node (lf 3326223) (lf 6051162634893771505672) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 1080992562758418538) (lf 18143888187405) (lf 18143888187405)) (node (lf 15570862216) (lf 15704342586) (lf 15570862216) (lf 15570862216)) (node (lf 1908841) (lf 1144046255204073530) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 6494019602851450667020) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 7010555466210603302938) (lf 4630618117)) (node (lf 1035923583015338118) (lf 7896161310237346398232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6241820693) (lf 119852807700524) (lf 6241820693) (lf 6241820693)) (node (lf 9372026984762097385646) (lf 8265105231896812109908) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1695883) (lf 442379) (lf 999903583229689918) (lf 1695883)) (node (lf 1466531) (lf 112155286749212) (lf 1466531) (lf 1466531)) (node (lf 6510321693) (lf 1144046255204073516) (lf 6510321693) (lf 6510321693)) (node (lf 16712007864) (lf 9150612004428334268512) (lf 16712007864) (lf 16712007864))) (node (node (lf 118208171548823) (lf 125353654517818) (lf 118208171548823) (lf 118208171548823)) (node (lf 13624729795) (lf 1144037459110920220) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 1144046255204073526) (lf 15504007363) (lf 15504007363)) (node (lf 3293467) (lf 7010483398720960593928) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 1053925882802176024) (lf 6375596055) (lf 6375596055)) (node (lf 129207314768067) (lf 119860458373196) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712081641) (lf 1144030862041055296) (lf 16712081641) (lf 16712081641)) (node (lf 3162443) (lf 5903633724897170210836) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 3408255) (lf 8560081971703559094304) (lf 319495)) (node (lf 24741897609229) (lf 8265123213309972791320) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211661586583) (lf 136347495432236) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507124957360) (lf 8486529211176512684116) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 3288604689) (lf 15033491552) (lf 1044939574134571070) (lf 3288604689)) (node (lf 65425170161703) (lf 136347495383068) (lf 65425170161703) (lf 65425170161703)) (node (lf 105785658228184424664186958) (lf 123151745286198) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140204243271902) (lf 9150639029324633423974) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1677893641) (lf 136348770959424) (lf 1677893641) (lf 1677893641)) (node (lf 14295867589) (lf 13690830892) (lf 14295867589) (lf 14295867589)) (node (lf 125909249589412) (lf 1008922871206674490) (lf 125909249589412) (lf 125909249589412)) (node (lf 3309863) (lf 6051198665889813790732) (lf 3309863) (lf 3309863))) (node (node (lf 53328528777241) (lf 139648178307096) (lf 53328528777241) (lf 53328528777241)) (node (lf 100344827939107644646129676) (lf 119861129461846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 129207784521898) (lf 1053965465221333056) (lf 129207784521898) (lf 129207784521898)) (node (lf 3277145) (lf 7453205263087864905748) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3539301) (lf 828747003898052630) (lf 155659)) (node (lf 2886000675) (lf 1008889885857595416) (lf 2886000675) (lf 2886000675)) (node (lf 14966972619) (lf 128658162139236) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324327) (lf 8855392030659290234956) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1269899) (lf 981868290979348504) (lf 828759099599880230) (lf 1269899)) (node (lf 11879702695) (lf 9150666008041444212760) (lf 11879702695) (lf 11879702695)) (node (lf 8120967193) (lf 1008923970718318636) (lf 8120967193) (lf 8120967193)) (node (lf 991349) (lf 9371954913417183887446) (lf 991349) (lf 991349))) (node (node (lf 12013723795) (lf 119856096297004) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956063) (lf 1080976068271767580) (lf 69823350956063) (lf 69823350956063)) (node (lf 9371954918371161194654) (lf 1035944469373550646) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3293449) (lf 1044923082332766240) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 1053962168901124186) (lf 50031738740763) (lf 50031738740763)) (node (lf 15503909063) (lf 15704342582) (lf 15503909063) (lf 15503909063)) (node (lf 131407143526567) (lf 1144037459110920250) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391803) (lf 6272586616372495335436) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3375473) (lf 855766397941694486) (lf 1597579)) (node (lf 15369281669) (lf 981868287690801176) (lf 15369281669) (lf 15369281669)) (node (lf 14295916739) (lf 116553870131244) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735727) (lf 8634085144969901506636) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 385035) (lf 112159514787868) (lf 7453340383171314171946) (lf 385035)) (node (lf 62126769446929) (lf 3892674588) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410684874907) (lf 1117015860944044076) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130775) (lf 8634103167064992415834) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408773) (lf 128652189450294) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047604256) (lf 1117010363385823260) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101313184) (lf 1144034160575987766) (lf 15101313184) (lf 15101313184)) (node (lf 3277077) (lf 5903624711100845686792) (lf 3277077) (lf 3277077))) (node (node (lf 10478164982626875817996) (lf 10200776728) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 50032947060803) (lf 13690830912) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642341) (lf 981896874993221696) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 7010555458514021908492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 909828290133966874) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 8634031073187070640152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295908548) (lf 131948912001068) (lf 14295908548) (lf 14295908548)) (node (lf 62129856946225) (lf 9150548947436481200212) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1433759) (lf 1105984) (lf 107764488208452) (lf 1433759)) (node (lf 12416606357) (lf 123151745204252) (lf 12416606357) (lf 12416606357)) (node (lf 1826911) (lf 117653516009526) (lf 1826911) (lf 1826911)) (node (lf 1007675) (lf 9371981940512506298464) (lf 1007675) (lf 1007675))) (node (node (lf 963853893275631750) (lf 136348770959418) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15235375299) (lf 1117018059967332380) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 117653516058682) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 6494019600652427411464) (lf 3522845) (lf 3522845))) (node (node (lf 12819112095) (lf 10200989720) (lf 12819112095) (lf 12819112095)) (node (lf 8634058123378647646346) (lf 131955086458956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 59930565173291) (lf 1053959967663112256) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457357) (lf 5903651739295679725588) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1368199) (lf 3539327) (lf 999900283084193824) (lf 1368199)) (node (lf 59926403915789) (lf 8412724187497681911832) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116066455) (lf 981896874993221676) (lf 135804116066455) (lf 135804116066455)) (node (lf 958515) (lf 9371972926716181774420) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 15436144742) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 117653516058652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195735) (lf 131948912050230) (lf 123710025195735) (lf 123710025195735)) (node (lf 1148553160883421374) (lf 9150666053121420951658) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101715094462613) (lf 1026932874555457612) (lf 101715094462613) (lf 101715094462613)) (node (lf 15369543813) (lf 15033172012) (lf 15369543813) (lf 15369543813)) (node (lf 61029942616103) (lf 981902372551442490) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244331) (lf 828743704692031500) (lf 3244331) (lf 3244331))) (node (node (lf 87045020344130017658339344) (lf 918817891967926296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 112713499443340) (lf 131955757547606) (lf 112713499443340) (lf 112713499443340)) (node (lf 7315742797) (lf 1053967664244621376) (lf 7315742797) (lf 7315742797)) (node (lf 3440987) (lf 6493992585651732906004) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3309929) (lf 6272631657866327261206) (lf 548883)) (node (lf 15235063971) (lf 1080947480969265176) (lf 15235063971) (lf 15235063971)) (node (lf 16040845519) (lf 128658296356966) (lf 16040845519) (lf 16040845519)) (node (lf 110620845065368920025317422) (lf 8412679180088710447180) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 42334217707533) (lf 1035911486507892760) (lf 891813892429758502) (lf 42334217707533)) (node (lf 12819226795) (lf 524316) (lf 12819226795) (lf 12819226795)) (node (lf 1549304248956256280) (lf 1080981565829988396) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8523817079) (lf 8855473100950141190230) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 131950724382764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96114251527134608856825886) (lf 981901273039798300) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1843297) (lf 1144030862041055286) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 101166881873968) (lf 3244301) (lf 3244301))) (node (node (lf 981871590588432522) (lf 1144034161180262490) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277897) (lf 524346) (lf 13356277897) (lf 13356277897)) (node (lf 131407143297191) (lf 1117018059967332410) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522875) (lf 6272613637970259607564) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 6272613645666841002010) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 1116976278525181976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430134419) (lf 126450682740780) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485263) (lf 8855464088253328293964) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81605370723245044590002182) (lf 125353654517788) (lf 1044936280431722544) (lf 81605370723245044590002182)) (node (lf 11879694480) (lf 119852807585820) (lf 11879694480) (lf 11879694480)) (node (lf 120410617757850) (lf 1144039658134208556) (lf 120410617757850) (lf 120410617757850)) (node (lf 1144050661371723990) (lf 9371981937213971415130) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 47832447000599) (lf 139647037456438) (lf 47832447000599) (lf 47832447000599)) (node (lf 5033730115) (lf 1080983764853276700) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 1144037459110920246) (lf 6913040483) (lf 6913040483)) (node (lf 3227927) (lf 6493929528659879837704) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 83567178907672) (lf 2214846491) (lf 2214846491)) (node (lf 99740291179273090748661770) (lf 15033172032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835916005) (lf 963886874261880896) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260741) (lf 909828289194442764) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 747685504442744864) (lf 10000375941)) (node (lf 95668988559498) (lf 8043744270026546003992) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295793812) (lf 116553870213164) (lf 14295793812) (lf 14295793812)) (node (lf 62129722695729) (lf 8855419056655101018196) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1187857) (lf 14228185172) (lf 111063023091786) (lf 1187857)) (node (lf 1515685) (lf 139646432886812) (lf 1515685) (lf 1515685)) (node (lf 53332690001951) (lf 126450682773558) (lf 53332690001951) (lf 53332690001951)) (node (lf 1711434936395595868) (lf 9372063005305799114848) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 18143619768341) (lf 116557561364544) (lf 18143619768341) (lf 18143619768341)) (node (lf 11953868503918561476612) (lf 1117021358502264860) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 107598678076773038304280612) (lf 128649974513722) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277089) (lf 855785093397463048) (lf 3277089) (lf 3277089))) (node (node (lf 14966579355) (lf 116558433779736) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921869) (lf 119860995244116) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261412394) (lf 1008926169741606976) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3244369) (lf 7010456383720266088468) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9739988966106397196292) (lf 83572212072472) (lf 8191210140623480274976) (lf 9739988966106397196292)) (node (lf 1433647) (lf 9150593950447406153752) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 1080976068271767596) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974899) (lf 9150639019429028773972) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 16107044871) (lf 11879587985) (lf 11879587985)) (node (lf 16644513944) (lf 126450682822684) (lf 16644513944) (lf 16644513944)) (node (lf 140202833862871) (lf 963882476215304246) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227907) (lf 720650715424620552) (lf 3227907) (lf 3227907))) (node (node (lf 88520954912905) (lf 981901276328181844) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377182341) (lf 16107044908) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 1080981565829988410) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457325) (lf 7453151215494289850380) (lf 3457325) (lf 3457325))) (node (node (lf 123705863954585) (lf 1008889885857513496) (lf 123705863954585) (lf 123705863954585)) (node (lf 1695823) (lf 125358956118106) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 1053968763756265536) (lf 7584194605) (lf 7584194605)) (node (lf 3244383) (lf 7453250299084138692628) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 7010555464011580047382) (lf 1204357)) (node (lf 12013887651) (lf 954846689523875864) (lf 12013887651) (lf 12013887651)) (node (lf 12396716473473078771728) (lf 131957099724906) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192090855) (lf 8412697194487219961932) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 81000834017446539126980612) (lf 1116976279532273688) (lf 1044936279760633894) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 14630469660) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 1026940568519524396) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523800679) (lf 9150666042126304673878) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980732527781374738436) (lf 112159514787894) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 17047216286) (lf 1053958868151468060) (lf 17047216286) (lf 17047216286)) (node (lf 53332689952801) (lf 1035945568885194806) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211535) (lf 127555697860712) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 1053967666459263076) (lf 18143888236565) (lf 18143888236565)) (node (lf 13289160840) (lf 14630469690) (lf 13289160840) (lf 13289160840)) (node (lf 8781695141208057757862) (lf 1080992560946430010) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309887) (lf 7453205258689818394636) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483101701) (lf 3424627) (lf 828753601236353050) (lf 2483101701)) (node (lf 95668720124038) (lf 8265060162915189489688) (lf 95668720124038) (lf 95668720124038)) (node (lf 1744981) (lf 139646432886828) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 8855491109851092566092) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1433745) (lf 139647037456412) (lf 882809992917844030) (lf 1433745)) (node (lf 131953275027600) (lf 131948911886364) (lf 131953275027600) (lf 131953275027600)) (node (lf 6241869901) (lf 1080992560946429996) (lf 6241869901) (lf 6241869901)) (node (lf 16712122600) (lf 9372063002007264231514) (lf 16712122600) (lf 16712122600))) (node (node (lf 84023517546404981246148614) (lf 116557292929082) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13356277955) (lf 1035951066443415580) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 1053968763756265526) (lf 15772459235) (lf 15772459235)) (node (lf 3162395) (lf 7010456377123196321800) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 981868287690506264) (lf 2080595991) (lf 2080595991)) (node (lf 129206375243971) (lf 16643981376) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712016103) (lf 1035944469373550656) (lf 16712016103) (lf 16712016103)) (node (lf 3227975) (lf 7453340366678639755276) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 7010555469509138186272) (lf 13221666949)) (node (lf 1053937981793255562) (lf 8634040080386325397528) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5839052823) (lf 125351036977196) (lf 5839052823) (lf 5839052823)) (node (lf 13577312605488510795824) (lf 8486511196778003169364) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435957261) (lf 14362435670) (lf 1071978769453793374) (lf 5435957261)) (node (lf 101167016476820) (lf 117653516009500) (lf 101167016476820) (lf 101167016476820)) (node (lf 69825364451407) (lf 112155286831158) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902529086) (lf 9371999957110039068772) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214797335) (lf 125353654517824) (lf 2214797335) (lf 2214797335)) (node (lf 14295802051) (lf 1144050653250650140) (lf 14295802051) (lf 14295802051)) (node (lf 128108474179749) (lf 1117004865827602490) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 8781505937789120135176) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627843104918) (lf 125354526933016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 51132727140365) (lf 128657088397396) (lf 51132727140365) (lf 51132727140365)) (node (lf 131407411765419) (lf 1117012562409111616) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391829) (lf 6493974571253223391252) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10268844169) (lf 10201686040) (lf 828753601907441700) (lf 10268844169)) (node (lf 7449485359) (lf 8855464059666025971736) (lf 7449485359) (lf 7449485359)) (node (lf 8120885333) (lf 981901273039798316) (lf 8120885333) (lf 8120885333)) (node (lf 111830139851395718072385586) (lf 8265123247394833252438) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 11585104749883086422042) (lf 139646432968732) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699612375) (lf 1053954470104891446) (lf 140202699612375) (lf 140202699612375)) (node (lf 3449251) (lf 720652914045222924) (lf 3449251) (lf 3449251))) (node (node (lf 720660063086346376) (lf 1080980468130512980) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12027736546106338197510) (lf 524342) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608643239) (lf 1026940568519524410) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260721) (lf 8781316788803793485836) (lf 3260721) (lf 3260721))) (node (node (lf 123156108132504) (lf 1116976278525018136) (lf 123156108132504) (lf 123156108132504)) (node (lf 7449747535) (lf 136354072559706) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 1117021358502264896) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 7231979442191768993812) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 909808493958610964) (lf 286725)) (node (lf 2617548835) (lf 954846689523843096) (lf 2617548835) (lf 2617548835)) (node (lf 7449731143) (lf 136354475212896) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897103) (lf 8412670172889455689804) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 352267) (lf 918817896196046872) (lf 855785095276511268) (lf 352267)) (node (lf 7449468967) (lf 8855491081263790243864) (lf 7449468967) (lf 7449468967)) (node (lf 8120967253) (lf 1117009263874179116) (lf 8120967253) (lf 8120967253)) (node (lf 1859763) (lf 8486511197877514797142) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 9328574508) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 1026932871938015260) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202699579551) (lf 981901273039798326) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211529) (lf 792721503602212896) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 1026940570868416602) (lf 1269787) (lf 1269787)) (node (lf 15503777987) (lf 15033172022) (lf 15503777987) (lf 15503777987)) (node (lf 135805324288167) (lf 1144034160575987770) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424567) (lf 6493929530858903093260) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3285391) (lf 1071957876451164182) (lf 1597575)) (node (lf 1315075282931302404) (lf 1143997876692008984) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6107619411) (lf 3892756524) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058063) (lf 9371927886321861476428) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112159649513604) (lf 9328574492) (lf 8560081977201117233194) (lf 112159649513604)) (node (lf 35737416605713) (lf 16107044892) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610245066955) (lf 1026943867054456876) (lf 122610245066955) (lf 122610245066955)) (node (lf 7986667575) (lf 9150593986731289870426) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268876933) (lf 119856096297014) (lf 10268876933) (lf 10268876933)) (node (lf 175926223028272) (lf 1008923970718318620) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600452128) (lf 1008926169741606966) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178773) (lf 6272523563778688778248) (lf 3178773) (lf 3178773))) (node (node (lf 51129237020685) (lf 1117021359777448042) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 16107044922) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 1144050653250650170) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473729) (lf 7010528436916257636364) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 8560081968405024210970) (lf 2483200005)) (node (lf 1400875) (lf 8265096191712208519192) (lf 1400875) (lf 1400875)) (node (lf 5704818709) (lf 125351036928044) (lf 5704818709) (lf 5704818709)) (node (lf 9372022478413690945710) (lf 8412679184486756958292) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302663) (lf 1138742) (lf 1044939579503476798) (lf 1302663)) (node (lf 1466515) (lf 116553870131228) (lf 1466515) (lf 1466515)) (node (lf 6241820749) (lf 1144050653250650156) (lf 6241820749) (lf 6241820749)) (node (lf 1040507) (lf 9371972933313251541088) (lf 1040507) (lf 1040507))) (node (node (lf 118208171532435) (lf 128652189450298) (lf 118208171532435) (lf 118208171532435)) (node (lf 14161600707) (lf 1035953265466703900) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 1144050653250650166) (lf 15504007331) (lf 15504007331)) (node (lf 3326235) (lf 6272631650169745866760) (lf 3326235) (lf 3326235))) (node (node (lf 6375858207) (lf 1116976278524887064) (lf 6375858207) (lf 6375858207)) (node (lf 8043708269824413548682) (lf 123158993305676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621465828) (lf 981902372551442496) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195211) (lf 6493929535256949604372) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 3441023) (lf 855785095008075808) (lf 581639)) (node (lf 59926403964965) (lf 8634058094784834912280) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804653068487) (lf 139646432968748) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507124957360) (lf 8634103163766457532500) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5436088337) (lf 15033171979) (lf 999906875724660804) (lf 5436088337)) (node (lf 65425170161687) (lf 139646432919580) (lf 65425170161687) (lf 65425170161687)) (node (lf 105784551419033653416149022) (lf 125351036977206) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204243271870) (lf 9371999958209550696550) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214797321) (lf 139647305891904) (lf 2214797321) (lf 2214797321)) (node (lf 15369609413) (lf 14227767340) (lf 15369609413) (lf 15369609413)) (node (lf 127558718357668) (lf 1080980466318344250) (lf 127558718357668) (lf 127558718357668)) (node (lf 3326247) (lf 6124985642184786214924) (lf 3326247) (lf 3326247))) (node (node (lf 35736342732817) (lf 83566507950104) (lf 35736342732817) (lf 35736342732817)) (node (lf 100344827939109294114897932) (lf 123159664394326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1071985919098699946) (lf 1117015860944044096) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3342681) (lf 720657309608706068) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 6493974572352735019030) (lf 286731)) (node (lf 11208532131) (lf 1026904284635512856) (lf 11208532131) (lf 11208532131)) (node (lf 16040714443) (lf 131956697071716) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833839) (lf 9150539935839179931724) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1400971) (lf 1026904286984699928) (lf 8560081975002093977638) (lf 1400971)) (node (lf 12819243183) (lf 360476) (lf 12819243183) (lf 12819243183)) (node (lf 1549291054145634328) (lf 1026938369496236076) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 958565) (lf 8855464093750886432854) (lf 958565) (lf 958565))) (node (node (lf 14161207443) (lf 125353654517804) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705591) (lf 1117004865827602460) (lf 69823216705591) (lf 69823216705591)) (node (lf 9371954918371161129118) (lf 1053958868151468086) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326217) (lf 90168208523300) (lf 3326217) (lf 3326217))) (node (node (lf 85232590831888008332066826) (lf 1080983766665396314) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127008023044291) (lf 16107044918) (lf 127008023044291) (lf 127008023044291)) (node (lf 127008828350631) (lf 1035953265466703930) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440955) (lf 828747003226963980) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3408241) (lf 8191210135125922136086) (lf 1335443)) (node (lf 125355399856260) (lf 1026904284635594776) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295916691) (lf 117653515976748) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485287) (lf 9150593979034708475980) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 385055) (lf 116557561364508) (lf 855785096081817648) (lf 385055)) (node (lf 11215908654132681342992) (lf 112155286667292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122060489244874) (lf 1053967664244621356) (lf 122060489244874) (lf 122060489244874)) (node (lf 17114783975) (lf 8855464095949909688410) (lf 17114783975) (lf 17114783975))) (node (node (lf 954846693886673028) (lf 131950724382774) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926222913568) (lf 1008926169741606940) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101313184) (lf 1026943867054456886) (lf 15101313184) (lf 15101313184)) (node (lf 3326229) (lf 828743704423596040) (lf 3326229) (lf 3326229))) (node (node (lf 10478164980977407000588) (lf 83565836730392) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 58829979623499) (lf 14227767360) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621357445551800420) (lf 1008918473160097856) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178821) (lf 8560081960708442816524) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 7453340374375221149722) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 8855392002071987912728) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295908500) (lf 136347495383084) (lf 14295908500) (lf 14295908500)) (node (lf 62129856913489) (lf 9371909876321398472788) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695903) (lf 524299) (lf 999906881764573252) (lf 1695903)) (node (lf 1466533) (lf 125351036895260) (lf 1466533) (lf 1466533)) (node (lf 53332690034775) (lf 119852807700534) (lf 53332690034775) (lf 53332690034775)) (node (lf 1007725) (lf 9150639026026098540640) (lf 1007725) (lf 1007725))) (node (node (lf 963857191877664902) (lf 139647037456442) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1613893) (lf 1053968763756265500) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 119852807749690) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178785) (lf 7453250292487068925960) (lf 3178785) (lf 3178785))) (node (node (lf 14966595743) (lf 10201022488) (lf 14966595743) (lf 14966595743)) (node (lf 8634058124478159274122) (lf 136353133035596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076604459) (lf 1080981565829988416) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490125) (lf 6125012668180596998164) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1630343) (lf 1105931) (lf 1044936279357980704) (lf 1630343)) (node (lf 11068532859376786292772) (lf 8486511163792654336024) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1108007568553951430) (lf 1008918473160097836) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007735) (lf 8855473099850629562452) (lf 1007735) (lf 1007735))) (node (node (lf 11879456909) (lf 15435874315) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503480342) (lf 119852807749660) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123710025195727) (lf 136347495432246) (lf 123710025195727) (lf 123710025195727)) (node (lf 3187075) (lf 9372026982006338224234) (lf 3187075) (lf 3187075))) (node (node (lf 88520954929289) (lf 1053954472319729740) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377247941) (lf 15301640236) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273252903) (lf 1008923970718318650) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309867) (lf 7010429357724455305228) (lf 3309867) (lf 3309867))) (node (node (lf 87046200935750735069642768) (lf 954846689523761176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13758972044) (lf 136353804124246) (lf 13758972044) (lf 13758972044)) (node (lf 7315742765) (lf 1080989262411497536) (lf 7315742765) (lf 7315742765)) (node (lf 3473755) (lf 7010501419716539875348) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548899) (lf 3342697) (lf 6493992586751244533782) (lf 548899)) (node (lf 11476983971) (lf 1116976278525100056) (lf 11476983971) (lf 11476983971)) (node (lf 62128917192781) (lf 131956831289446) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567638062) (lf 8855401037858544992332) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 42334217805837) (lf 1053925884748972056) (lf 909828290939273254) (lf 42334217805837)) (node (lf 16040452267) (lf 13690830876) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 1117010363385823276) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 9150621006130030886998) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 136348770959404) (lf 1220629) (lf 1220629)) (node (lf 96114251522628260181950494) (lf 1008922871206674460) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510338141) (lf 981902372551442486) (lf 6510338141) (lf 6510338141)) (node (lf 3260685) (lf 855780694075883568) (lf 3260685) (lf 3260685))) (node (node (lf 119857371897994) (lf 1026943869671735392) (lf 119857371897994) (lf 119857371897994)) (node (lf 15637995657) (lf 13690830906) (lf 15637995657) (lf 15637995657)) (node (lf 135805189808295) (lf 1144039658134208570) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162431) (lf 6493974566855176880140) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1089541) (lf 3539313) (lf 828750302701420570) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1143997876692058136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698569923) (lf 128649974431788) (lf 14698569923) (lf 14698569923)) (node (lf 140203773485231) (lf 9150611993433217990732) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187979) (lf 128652189450268) (lf 7231979457584931782704) (lf 1187979)) (node (lf 16107577518) (lf 123151745122332) (lf 16107577518) (lf 16107577518)) (node (lf 999919527894007962) (lf 1053968763756265516) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2039929) (lf 8855491117547673960538) (lf 2039929) (lf 2039929))) (node (node (lf 47832447049751) (lf 139647305891894) (lf 47832447049751) (lf 47832447049751)) (node (lf 5033746499) (lf 1117012562409111580) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 1053967664244621366) (lf 7181475939) (lf 7181475939)) (node (lf 3277079) (lf 828744803935240200) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 918817891967795224) (lf 2214846487) (lf 2214846487)) (node (lf 99740291233317385788735498) (lf 15301640256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257893) (lf 981901273039798336) (lf 15638257893) (lf 15638257893)) (node (lf 3342661) (lf 101164465651724) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 828755800662294560) (lf 11074117765)) (node (lf 1053937981793255562) (lf 8265105198911463276568) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761367) (lf 117653516058668) (lf 1761367) (lf 1761367)) (node (lf 62129454063665) (lf 9150566961834990714964) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1140957193) (lf 14227767307) (lf 999910180299456586) (lf 1140957193)) (node (lf 1515669) (lf 4295442460) (lf 1515669) (lf 1515669)) (node (lf 69825498701855) (lf 131948912001078) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089087) (lf 9150621013826612281444) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 119856096297024) (lf 13745439023113) (lf 13745439023113)) (node (lf 11953940561512599404548) (lf 1144042956669141020) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 107598678076773038304034852) (lf 136347495432250) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3326241) (lf 999900281473581064) (lf 3326241) (lf 3326241))) (node (node (lf 12819095703) (lf 117657945423896) (lf 12819095703) (lf 12819095703)) (node (lf 42336231399437) (lf 123159530176596) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288167125515646877738) (lf 1026940568519524416) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3260753) (lf 7453178241490100633620) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1188959098322862084) (lf 10200743943) (lf 8781505950983259668512) (lf 1188959098322862084)) (node (lf 3288719403) (lf 9371954879332323426328) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568553853078) (lf 1117004865827602476) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007715) (lf 9371999948313946046548) (lf 1007715) (lf 1007715))) (node (node (lf 792721505079361672) (lf 16107233392) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 34638576050203) (lf 128649974513692) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162911) (lf 981896874993221686) (lf 123710025162911) (lf 123710025162911)) (node (lf 3252619) (lf 74775045734408) (lf 3252619) (lf 3252619))) (node (node (lf 101715094446217) (lf 1008922871206674443) (lf 101715094446217) (lf 101715094446217)) (node (lf 8412670172895966150788) (lf 16643981356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 1117010363385823290) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178801) (lf 666609716033650700) (lf 3178801) (lf 3178801))) (node (node (lf 123705863905425) (lf 1026904284635430936) (lf 123705863905425) (lf 123705863905425)) (node (lf 5436465227) (lf 126458467762266) (lf 5436465227) (lf 5436465227)) (node (lf 7315693645) (lf 1080990361923141696) (lf 7315693645) (lf 7315693645)) (node (lf 3277151) (lf 7010555462912068419604) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 8560081966206000955414) (lf 1335429)) (node (lf 15235113123) (lf 963853888912834584) (lf 15235113123) (lf 15235113123)) (node (lf 12396716473473078755344) (lf 136355146301546) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140203907735787) (lf 8486484170782192386124) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81000834017453136398098442) (lf 1143997877296545816) (lf 1071957877524906022) (lf 81000834017453136398098442)) (node (lf 8781505959783715651750) (lf 15033171996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 50033349713947) (lf 1053962166686400556) (lf 50033349713947) (lf 50033349713947)) (node (lf 8523800663) (lf 9372062999808240975958) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182981044251920580612) (lf 116557292929078) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139650795946142) (lf 1080980466318344220) (lf 139650795946142) (lf 139650795946142)) (node (lf 6510321745) (lf 1053959967663112246) (lf 6510321745) (lf 6510321745)) (node (lf 3244303) (lf 999903578733396030) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 1080989264223535204) (lf 18143888236557) (lf 18143888236557)) (node (lf 127556637982856) (lf 15033172026) (lf 127556637982856) (lf 127556637982856)) (node (lf 9076843046387410583718) (lf 1117021358502264890) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3350935) (lf 7010501415318493364236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3539315) (lf 6494019610548032061466) (lf 4630585349)) (node (lf 1035923583015338118) (lf 8412634115505134338072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5704933445) (lf 4295442476) (lf 5704933445) (lf 5704933445)) (node (lf 9372026984762366017710) (lf 9150639015030982262860) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1695889) (lf 1105964) (lf 891817192172601406) (lf 1695889)) (node (lf 16107577488) (lf 136347495268380) (lf 16107577488) (lf 16107577488)) (node (lf 6241869853) (lf 1117021358502264876) (lf 6241869853) (lf 6241869853)) (node (lf 136905708339384) (lf 8486529217773582450784) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 84023517546408279848181766) (lf 117656804573242) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 13624713411) (lf 1053965465221333020) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 1117019159478976566) (lf 15369789635) (lf 15369789635)) (node (lf 3195163) (lf 6051252706886319079432) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 1008889885857382424) (lf 4228112411) (lf 4228112411)) (node (lf 129207314784459) (lf 17046683712) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803301) (lf 1053958868151468096) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260743) (lf 8191210129628363997196) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 7231916398394055458848) (lf 13221798021)) (node (lf 26941055131685) (lf 8855401009271242670104) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 126450682822700) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312604388730732592) (lf 8634085149367948017748) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214731785) (lf 14630469643) (lf 8560172060188781084734) (lf 2214731785)) (node (lf 34638307680295) (lf 119852807700508) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825364451359) (lf 116553870213174) (lf 69825364451359) (lf 69825364451359)) (node (lf 14093884496544902398014) (lf 9150666049822886068324) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1677910025) (lf 126453166161984) (lf 1677910025) (lf 1677910025)) (node (lf 15369543875) (lf 442412) (lf 15369543875) (lf 15369543875)) (node (lf 127558718603460) (lf 1144026463994478650) (lf 127558718603460) (lf 127558718603460)) (node (lf 3211559) (lf 5534689831825006821388) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 126454038577176) (lf 1318945) (lf 1318945)) (node (lf 59928820162573) (lf 131955623329876) (lf 59928820162573) (lf 59928820162573)) (node (lf 130857656139978) (lf 1144034160575987776) (lf 130857656139978) (lf 130857656139978)) (node (lf 3490133) (lf 828750302298767380) (lf 3490133) (lf 3490133)))) (node (node (node (lf 684626317392527492) (lf 83571943850008) (lf 7010528450110397169700) (lf 684626317392527492)) (node (lf 3154468903) (lf 9150611964845915668504) (lf 3154468903) (lf 3154468903)) (node (lf 5839167513) (lf 1008922871206674476) (lf 5839167513) (lf 5839167513)) (node (lf 2023651) (lf 8486484176279750525014) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 16644137080) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 954875276826345500) (lf 1564735) (lf 1564735)) (node (lf 122610245099679) (lf 1080976068271767606) (lf 122610245099679) (lf 122610245099679)) (node (lf 3482023) (lf 720652914447876108) (lf 3482023) (lf 3482023))) (node (node (lf 828750302635278484) (lf 1117009264881107028) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12027736550504384708614) (lf 13690830902) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726957799) (lf 1035947767908483130) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309873) (lf 5682272791614206427148) (lf 3309873) (lf 3309873))) (node (node (lf 123156108132496) (lf 1143997876691894296) (lf 123156108132496) (lf 123156108132496)) (node (lf 5302214727) (lf 139652607492186) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929895) (lf 1117024657037197376) (lf 62129856929895) (lf 62129856929895)) (node (lf 3490145) (lf 7453340371076686266388) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p35857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef403a800906f50f3e04883cea48f305c60e860d18454916036828d01a5490e03d91dba3b607ca91dc1bf010a48ea920c515083948fe07a8530a47b0b8c8cc523b81fe0b8c8ec52398072027291bc3f700c20cdc1be523580c20df2918d231016948ce3e8841aa4631c7c38480768e4b1c9405a522f8db20c5a916c06102b604ea915c5cf076d446628e9118a4531c243ea46f780c21bda173c6f907010b8617382e12219489e38d80b4a317462c11b5215a42a02d241dc857107619f2912c30716f5488e030803d00e5488617b8312a43f1c243bd521d80c200fc03a521b864a0aca90cc51d083946f632482bca33301848de87f90eca08d40098007233146f6030870d0e7246f290bc307199d4856390879b904e1e6a8cfc0b5233e07ca8d1c019016a468c378476f8ff21dba12ec08f04b9484e14886468f6721043d952118cc2447a907c10323c11f0e3cf87c2a41b198415e47458ff21d123aec75d01691c7638e80b4a23302d420e91190e35482e14886628e531ca408d5209a3b607b2903c20f235d481603080d7013201d4901c7090e29092e17b824aa40312e421384cf094545f6036917ca3ff021c12551f18d1a47c28fec307064d47ee432878d90ae1e328fcc7350ea547de3ed879f0e31472e04580ef239547d642387a4847b0a3411e51f38d721b54422885710a946ee05d80c7237545f6146917ca3e31a5435c51ef90ca1fae42b87eaa2e31cd43b6478b8f16218c8b848479092211a391c72301691f7642b87dca3db0c9c381c7030f151b7e34f84d30dbd47ae2d49106a3d30b0c18782faa3cf03b48c0486190c621848b647298e52214438351e581e205bc03f51e381d61bea8f0c06b03ae05223b5c0b523461daa3b4c84f0ed1477e1068575047547764208760a3b71d4c384c8410e11476603180b5237205028ebc8630f15475606783228ef31dac3bc82b08e272144389510d8cfa1b548868838a3a7473c36f51d18d1a45b48e7c6d5221a21828e6d0f71005464633e91911005472e02b80a0a37f021c032820d237e09343af91c990a21daa8dac065237d1d7638d884f0e211bee045804d01411be63e180b50df61c92377c75d0eca1bbc37c87050f8246d28e3c71f01691bde05a871b0e3e1bbc37b87050f7a46d68da8076a38b0ccc05a837d0e3e470e42087bca3831d943fc87c0a37f083411b51bd80e6001409c477990a21de28ddc04f00fd46de8db80b48e6b210439a51b98e6a210438f51b78e42161409c477f8df21dfa8dac00906f9460604591808e63213c39846f380c61bca8d9c063007a037c0ad91b180e6460e05a91830e0946be14c91ad80da08f23a1c8270e8546568ca875ca35706f409c51a9909e1d728d3c06900fd1cfe428873e84bb084412e47b9909e1ee28d2c0b50e7e468e428871ca3431d3c0f7519fa3061d3a0cbc08d032d467605d82b48de703fc05a871b0e3a1c7c37786f30dee1d3c39f873503de063c267813aa337040c0a447378e6e209c3b15199827201cc8cbc731232b213c382519390a21ca28c8c863107146260479188a273024489c518f8df21d928c6c8651037215c40d518b8eca02d437c8722a3130a5412c419b811a066a8c3c20d0469066e085819aa30b02d43bb9183909e1c6a8c0c055014145fe05d80bd064545f6107823c9067196c37fc6ff106545ee1b4844ca2f302340cd50f98822144a18ec69521f10c6e18e80cd063545de31286e68f130d9422647018e021e228bac21904361a2a8b9c5bd0d7945c63d08328a2df062c0d5516d8d2a458237ec8470dfa1e94193516b81a214423fec6d50a4e1ff442a5169842a00d2381c7030f41459e35086dea2cb0ca417691638f421e0e43187828ffb215c3fe51618d8e1b7a8afc13505d9457635486e6a2b71fc440087928fd3218c3f451598fd2218c42145b98b721af28abc0f5056945562e286bca2a7062c55c483d8dfa1e1c17647ed894619f43f688491079454614a8254a29f0a4c12b514d877e0faa8a5c6c70db619644308863105945261088254a28f11a42308114a28b01a4079807e88ef0d1423b51438122102c1a283cea2831d7442787768f2f213c3cb513da25a44f423a513f8f7e161641387368af715ec2c2868aa27b073c89686b10a1d44ee36a88071092216210ac213042a1a2a89cc40d079d44de03786bd0d561ab41c8513581e2072c0b781f8a26710540695131821210ea897c67f0d0a11ca896c1cf0a1544ae35586c2a2530b4c345512781e201a40bc807e8fe7213c3f9512582d2040c09742038172031c0ff41fd840602ec0fe51238d521b02890c0cd03fd447e07a82bca23b106488dc7b92233213c3e8450d8522191223bc09108160f1a238c4770d0211c2284c50d019e142288bc6d5064e215442b87a2a22b08b41158034a227118c0bf5111897a1b2c1d785ed221f128436a87e9221b218c429510b852e0962884c21704a9441e34686b90aaa4416422880590ae2012881c6cb097a17ec13791018daa1dd441a885aa1ff1b2c25e83af094943f62ca8244a1f712e425150f98d721b7442190f790c621820cac1130329398687b8e6108fa3a2287bc481090e392a87ac42d085e00d2879cb750bde3072878c5f50552197a877c6cd05860c0417c4245842e0a4c12250ed89721b2c2678427094143ae15485f504dd) (ReplayFast.packedGroup 6 0x4b861fd8800a5bf01ac0eb80d2a5bb00e403a52db8d6213d437452d980720f6c03a92d7a406026a94ec1cb25394b560ec8148a5a7458c19352d18c6a1b92967c5e5116d4b3600e91a6a3431cc48d052cb8a7a157a964c61f0bc505de0278176a58f0a44906525b80d6496a93dd27b08394b161479156a5870a0c8e352c187fa200295fc1db063144ce0ed9132a57b150c2f252bb88521e2295cc52508314ade199837aa56b188406952b3851e0ad2958c10302a14abe0f7809b0ea31c4c3a852ad846e005c1be52a5882a4a92955c2790ada194430a5133853a44ca954c53d0bc94a9e3958714a54b1b8c94845598ab21a2a394c0d70e514a8e1ed809aa5431c1403b522ba4561c5294fc52503dd4a760b881f8a52f200439287050f864a5a94dc215045d4a66384807aa52f01dc004837aa3f3146c22d81ef23f204ea94ac45f02814a4e40091a0a46720049195291853a1912947c447023905de0bb91a6a4fb49f418c528d8dc60c6a945c33d07214a26265924ca50f115c2b48390a473038491c528581c201ea941c051234d4a06371831ea4ff0c6c18c86b124fb0a74372527b8a2a080293cc33306f949de35886e4a4eb040c0a452738f561b52938c29d24bf104c069477984ee1de412652538fa21062428c03910a1493636a92438f560ca21a1c34306821a2a91dc1c1100148e632983fd083548d6358922d89ea1b92394c72900e948ae3ad8226a44f03c40ba921b809e469a90cc70900ed4816128876d23ba08d28d5c15b235547068e0837ca3d303b40fc44d9838e1362379c1c10de5477e03092428ebb020c3ae518b80ca462a8e9c6c723a547460749252a37f0ffc92646ef80ce1bba8d9c1b72365459e032925e8497021c12550fb81c61062431c3fb2431217e13d921a90bb0224915485b850a48ea42bc06723bd215636391d090a3020c902431d8d8e0c72427c1b7245921261fc92349083020c91c483584fe46fa415c6cd23d120a6363916680ef018403b407980c201e203ac06100e901ee030807a8bab1b242ea45d78d92175a2e9c6c90ba5174636485d089431b2c250423580ca08d204ec08301390936043824c831f02140c74191810a06421bfc06706fd0df6033837c8133020c04c43b581120ed21bdc06706f50e0e03383828703019c1c0423b80ca08ea11bc065046d08e603282388283018c0a0413b80c604ea09ec063027904fe031813e8273018c09c43b381120eca04dc0830135027e041809e88931a442244251810e09421dbc089076d1ae634686b88db71b1c36d42f98d9a0be2252c6cb0949128e36584a2904f1b2c87d42fd8d9a0bf217dc6cd05f51b7636386dc849f021c12745578d1e155a2a9c68f0aa51556347855480ff01ac03f478790921e1a403c849100d208642b88548ee7215c3b9401990820062409c84110251f8e42087e28eb721043ad472b90821caa400c84f244d1f1642788208f5b213c3e247ab8f5a1eaa3cac7ad0f291d363d6874c8fff20043ff47f190021fc23efc8010fbd1f3e40087ce8e9720043a5481f906a207a407c835101d1f3641a87cc901320d440446f590c61bd240cc86310311e7e3cf882a902f1e7c40b47fb8f3e1fea3f3c79f0fcd1f6e3cf87da8f6f1e7c3db47f98ff220a240ac7f910291fde41387f68fcb209c3f24755904e1d52378c8510de11ec642887b08eb321443ac46d590be1b5242cc85d0da9215642a86d490a7214c36a483f90b61b5241cc8590da919f641f867c8deb20e433e40198dea0062378c6f1003101ce06f806100e549260329248a35703fc03191aaa4df03ac02691a6847b01b411e52018d96480236fc6c70dbd479603491e4a2e71aac8b9526d8d5a1b028a7c08f229d45460479150a293023c8a443c781220f1a053c08b014d43f603690fc879302441e443cd81220f32120c06d048108fe036823e848701b41214255811e095212bc08f04ad09660478258a213023c884425b811e096a0a4c06b0291053e035814e82a301ac0a840a38116028a052c08b01490536035814c829701ac0a54195811a06520c9c08d032506660468198a41f05b490745b98d5616e2122c06d048949ae0b381eea41301ac0e58171029101ce9048072a337072c03581692335490e2929242a4d3152401a4775906a1dd2933c1cb03f1028604580a0a4cb01ac0e5816f02913f9635686bc9f3b3e740cf819d1ee93e767ce81a31fc9498e13d80e5064a0aba90ac05709bb022c07680a089b313648ec814109ba1ce43b2831689b3136c26c9215062d498612f8226872301bc1c85221839e144a8c3c43109691e7630f86ea8ecb1fe43ce4761850a01940df92210ec2461a3a2c7450ec9497e14281bf05ee461c18b87618ec221043cc47cb8f3e1f2a8a2c051228901fe027807e8e7b213c39e525d80620dda92dc1cb01a54966107822ea2170e3423a476b8ed60942390c08f2215127e24f849b221902d639080b4a4af0144893475d8eba0272560cac106162b5a92ac16f00d6052c00e91e480ff05ac03f472d904e1cb2929c6530835494604391d8a49f1ee4382524d80c2022437c9236906f20dc3d687ab065d492e8fc81f2a49309fc8c347c790a21f1a8dcc08f0516034a1e5c09107951c6e03080b50e36213c3828077000e462a3dec0b5237204ea38fc0b50e361c7c42788410e0a)) (q (ReplayFast.packedGroup 6 0x20fc4aac8090aa524de045808f011a3e3481a81a51fa124b6180891c92570ffc9914929a39e1b72493c96f255225b2490c091011a10c427e84b69237024404792c890e721cc4d285f5122521ce2f485ef122921c62d688fa8f0f1b349ed45cd8b9a17c42f589a48b9b26742f4899e89bf022c04682f18b9a24820d5c0c10052054482081ab05e2137a2e6d06b1fc2068c7cd44df919622cc493869b058604c406180c101160c644ab830127c60bb483582fb0f1a1e12178c0c1005205440d5935b1196030c045808d06320bc4453891b03164f9c96d8937060e3f547c881a52072482482442f1805203040a4815302a20bc4180830f10e24f92178c1310b9a062c25f869b058602440458081011e02347de82fb1faa410c7c8878f0f2601040d287870fe24f8c81c82f112aa21cc4ad913504fe109496d8f3d0946259c06b80750802137c8c145cd8d360b0c34686cd0122023c45788ab084a12ec18082ed0f0a1e3441d882121de14cc2e692ce907b20f44334921a7be40e21ecc5f310b106ae06080c3063206aa134c4f50a5506ae01480c102a241049f582690356241c048808f0bde17e4495892c84d300a4060814902d6466c0b688cb02a604c4134818b07b206aa438d2db12cd06ae060802903560522134c8ab0d360b0c34686cd0122022c047808d0602412417690a91f6243043c3849b107209a445241ab82560304014815120824fac8cd814902da045c34688cb0d9a21c44538921123612fc0c5842510b21d2c3f881ab094607a4266852b125121c634686cd02620b0c34d8871115e22ac25d8301107a20e2438d04110e212fc4ad92db0a56259c266830f10a94fae8cd8029018205240b68151124e22cc4388956a09b13442515041812202348c343d98122022c047808d206e41347c790411e760f6406c826927d300e403a9203108124ae954892aa7cf2484243892892b72554243895aa7cb4f942438955060224829f2c95b060224a29f1c69b05860c048b253e1900a208433b8554a7bf3f540d28f90a0d706740cf8f6e928716ec15e487181164f7c4a1830110e225024a1cfb1033e419a438d3df031221c422b809101160204184830b12a24b6c4a181e91f3241ac0d1849d1fbe41b40b584691e8641a406b833707fe1be41bd53df811a40dc82481e906020c2c4a192db12a14f7614693d4a7b717bc124885323ae0be29ecc21d043e1a2a9ebc08704ee1c8a9eac20f047d4f4e1a084290b6e0dda9e8c57507014f3e07f87bca79b4e1c1e753cb8112100440053c9850a071c8e353c782be04fa9e2c51909d541ee28c852520f54f0e34e86dca78303d40e680d2a77f03d49dec1cf01a54eee1459148a50703c494153b98be24e22430c8611085441688286b8a75b01ac9d653b787aa0f4c7b8522da45a0bd29dac2a9222d4ece32d86ff109548b6356922ca7633ffc1bd53af82be3d7a8f7d1ef09454eb60378470a63f03b47bb42ef87f24c7c1c042e985d219d417747798b9e1de29d5c03907aa026a9d4c49d07654e9e2ca823ea45b073418c922d017a08029d2d22908354a3e024928ea747023c14a80d2a74317848a1539f822245e427e831aa73b03ec07f8f60a737073418c46f18de21c1a9ccc0bd06311ef603187bca72f017c01a522d86320c6c14e922ca72b02fc05e86e30c854e4e13b820904be09329c8c4070ad60df29c7c65305654e360e8810b02a14e2e0e98295063121ae14682b8857f1fc443587ef103e18042e886710db50ade15f80bd056d4e2629a8554a70f10c425853858c021b729c1c36508a94e062e1937f889a1a142af537d88561e229bdc42b08994de614b9148a6ef0b5c360481d900e20729bac6ad26d94dce41f86ff0cbd4dc635e936f8cfe15829b6c2f30d814dae215844ea6d30efc98253378bd64cda9b3c42b08a54d962e0855e8bab17bc42988190ba94d8e1b49361885211429afc36908a94d7641f881f0bad4d6e214844ea6b30dbc2b25357820a064a9aac53d0bbd4d4e1df84aea6a31d2c42c534f8f621f4a9a6c5410a7e00d29a5c42b095d4d260e98192a68f18b40695345a3ea0ca29a1c1df0a594d0614e8640a67f12cc34086e9267b074c97d533ba3ae1d2299cc53d0ac14cde044808726654cd60f481aca66714dc2eb533180ca1f048e1918f238e003c11b532f8112100c400532d811603b4069532b80b2028a994c2f7062d4c9e1e583cf067e0fca992c7130f754c8e19b932186fa4c7e9278076a63b0724254431384f60c94189531b807e4c660708076a62f150c2ef475d81b60f5c022875ca62b00fc1be8fffa49e01d27ded04f1ffe068c7de5313809a028a932c10b24c94c4621884aea61f07440858192895312a40ca530d8c9e15ac30a475181321d440f7530b8222064a984c1c305c604e2983c55d089e0dda982c43109da12ba981c18502914c0608292ff8392064a97ec0dd008a0f6c04e52fb8326065c08984ae8ef3097c1048778a53b03d494e520584fe083417b82e324094be60e58200a5ef116c0a052698a9649a22c8c031020e04241c8858b8b16164434552f58dae144a979c1cd25e303d40fc52ef819a07e2976c4f50a514bae07a81f9019a0ad21a4c349068e1a2a3b5c08705020bdc3b552e9a32a08da973c429089945c68b88250a5cb18ac372519d819a4672971c4110721) (q (ReplayFast.packedGroup 6 0x75425454a3852644221e5c3cb079210ac19f8452a94315d4377549f817a02fc12b80330791527620a829701a5526e42386b8a933083c8d65497851a090a08fc447023d1c7e38f800300224ec2a4ac20f0481524e2f88552a923056ca0f548f829e4ac40c2526384be498a990c40f052e177432046efa6421bba72ac20d1ca95236358843109fa11baa45c4fd270d522625d94889b1f16b42d58d8ea91313242638b02a90f03d4297548581e60af287cc46121f1520e292841ca62703ac9895481809e040c0b5812ea8ff0844117547d885612c2a3dc1d526ad45be25f916ea8f3151c01a5477866a0f4c1d954758bba4f328a7c217229d51ce025854f06ad51c620684ab0a1d51be08591e0a8db15241de85dea8d7166435981508c7f075c190463d8c7a034431f546980b202829a7c3db008a03741fc8333269e4adc3dd91c30f621f541aa848908314d3e1ed804501ba11fc2418355269e10628d1c08501fe06f48d1546788fe120c2428e628df30214033845903821be495b53ff8bee154a974c6970a6a4ba435c475b8aea4ffa114c7150eb608a2a32c2d50ac9518e1039402a8c318742ce545f88761a2aa2ec1c528b7117c09d545985520cbaa2bc1a501b2026aa2ac0c70046064aa29c681089d4a9e02080d9254d5146342845288f31acc23c544f84d60272a26c4cd2685512e27387fb0e7551261038234a88f092487754458e761fec275544381c209e440087bd0e0a001403a5441841a462a8dac27f236950fe06480c7063150f612390ee90c321848f8543b8d521af2a1cc15d036e07caa1bc0c901720af2a1ac5dd04ad50ce3df91c30b0a471c006813aa86314ec2b0542f895645e2a0fc28524791686359941e8b3b168433f859ca85b157411752a7834a4a9aa15c6950db550a61df85dea81f1abca075427866e0eca9e7c1bd279d4a9e04d92a702394c8600b80072641509635486bea84700fc03a83570f621c1a992d32501354c561999314a843487c158541f80de01ac2148474a83b1ec41aa541b82ba3cdaa0cc1551e6d3f7e7ef815b02c23f227efcfdf02ae4042a0bc23b0e6e0502868d0d10aea4372a0ac30b1052504e19394118f5621b2a07c06f00da18942d0540d85fe4572464c301119122061808880a81701bc03694098a76167aa03c01f2359501638587bf06f6002403a431383720c4aa01c27923151bbe3778236a2cb06f40df9164a2c7458c1945401840e4ffe1438236a4331064016d2190fa9009e0108027005a00cc9fed0f508a14fee1fb83d307660d543d987c8a7f3150c2f353f78c62150c2cc53f585320c8a9f9c0bf017a1b8c32353f187d24fbe19f83c6a7db03f40d1818ea7d745d48d653e7893a0642917c1c7051248ba9f2c1bd01fe05029f1c063038a1c8a9efc34d0d154f6e0b4814a9d3712ac23b4e5584fe08ea6bac10f08ca054241ac1c302810aae04485cf041a462c11b88350ece0aac3cf8614875b0eb430a4675a5da19d2595c68b12cf103c2ec834d07911e4e98784728f231e4425d84bf163d1e4672a84c9166919d634b86990d263a543c98e8109e21ba437282ff0bfa18bc6ba8e9b12ce1b4c33a842b1c96132459546758cea19c425884af030e0e9c17d87910ba1259e34c86750cde1a349ed8c948f271a5c34c8e950cea1a4c339867127c635d43c986e50bfa18bc4b3479385fe13349ef82fb0f261fc425184bf16554f8e34c86710d2619d434b8e950dce17f431789671ae91fbe40f87ee92cf3a6c9ef896719294f7e0c58b2aa6f30e9c2e8532380da08fc01580d2a5d3211440285528fdb12fc36582c303161fb2967c625231b1abc37251878a6e154a33cc1cd27450afe2f484d1057e19e433985d1231a1b6a15fc4d10bd20afc8c352bd8a7a4aa49bc85dea4bb0efc1f850358a7640d21f3c5fb012e20fc3e683e6a30f12e426884a0a2ef17fc29c85d0a2bf0d7c1b68034a217007492e50ab86160ca2841c059014d41ae048808f2579410e84590970b9e427a418c807106123c62d588f0a0834ba403b49518d8e1b244a8891b128d40e626685269f7342ac7dc8261216940d62db855ea0671a9429c910ca0171abc8bb4fdb85fe1b9a2ebc5ed0bad3f5629a868f22193f4e87b86dc924f17ec4934fd19fbe3f4c0cf8f6c9f9f024404785f70bda243c95489129f87132c25f896a914f24dc26f82f7114d3ef6359910a875b1fe439143a987520eb48d14f918d1a0c3c18e4f8b91d616a44784f7f9efe3e2c1718f90914f022c04688a709bd3e7e132825f1f593e6e7cf826121053e56048808b07dd3cf612489369357024404684f1096524de04789371356067c0d18fda935724dc045808f1ed206747ca49278122023c2f785f9124d2486048808d12412596353915e8baf14dc12483af0bad248621584b4914f3cf41718fc3201606947bf41ab92ca06ac4658029018205240a880c30632229c4908f9b05e622ea2bcc5790d15248693688bb0586024404689210f2a0bec0c5918713252486046886d1242264c0c59048924302440468431124212dc4d584cd1051229e01480c102920544453893324da3e6e0b8816d09bd25960d588cb005203040a4815126ea259279ec08b011a40cc7e781a51f152596499830112c9267e41f86ff0cb1259e2f7824905fa174c3c8c81f0f2120ce419883e92b7) (ReplayFast.packedGroup 6 0x56960a982f4ab470e341cd4cbf8bf217ac65f55978bf2565aad0d1f70831567e2d682a90df956363128662a9c317e4347882110a6538441788190cb6097cac6559d8b52300aacdc5f90bd6320aaccc48b08fa295a7e9c6a10d4e3a32416cfd31059503605a87f709cd203640688050f5620bc193940d0cb547be34f842709b647bc8b055978d1e4ed2acac4bd17e5564e26691d2ab2316f47f2558f8d5a4552ab0c2a92ac13b6676c85e90bde17ac6584a5589a2134c52a558d8a6e174a41bc6c92276461a32fc8370cbd3ade36586c91d6d1416282838908e1562e206850aab131fbc2e8525f80de497aa80c033087538cea808e32ab0f0d241c8558585364faaac1c0bf0a2156062e1943a8f4f1bfc3d3557f8b863f92abec6af0dcd50362fe940caaf70aa45d7557985522ecaabbc2a9106555d63f484a2aae70aa432d557196da0aa45da46db9042219436d556f8d8e1b24778556d881a0f22ab5c53b29d555a63158662aacf0a6c8d65565871a0e8aab1c53b0ac553ae1c694eaaac307ac197555faabe17ec2f68c82aabf382c2f78c68aabb1b2c3648ea2a09b1094826555baab617b42f78c6eaab738b42fd8ca89a831a5434d86971a81556621494dca1c702fc2855075aab2438c2929074aab3146c28c9072aaaf1a6c34c8ce09bb31b2c3648dd8aaab1a6434d8d18aaa7554c2f685ef18f1554e66085fb1c8132f665e85ed0bde17a463a5551aaa23adc2f78ca0aaa317a42fa8c9e9c7b38f42f785e91985553eaa785ed0bde31daaa7ccbf0bf638faaa6c5ef0bd230e2a09d4130db94ece9d991f0aa97532c1859412aa9320843d1832e87c7105c04b83e2aa8b478c1cf4e3d9dda17d465f4cbdaa8a38f42fd8cbcaa8f13142618b0aaa8b17cc2fa8c729db33b642fa85f1195d3b6676c85f91979550e26284b9166555062fc92e8aa7f2d242fc8aba9f0304d47c0553d89b61344745553baa763a9c25f8b42aa7712e42628b36aa7312e454e553795de12e45785535869e4412a99c53b0b66157aa98c6b30d152ae62f585ef157154662f595188a43148458784c31685148626584c51c5d145e18585210a2e0ca4a0888289c5338a426184c5160d54bea978daf09962bc2a97c4c3098a2ba2a96c4cb153d38a671484cb167554aea958e3109962d12a95c4c3098a2c42a94c42b00be016c22955278616445a728ce51097212fc58b4e519ca2131458a46fd8dfa1ae2a92c5fd054219a2a67d4cf08dd44162f59105230d548e2fc8820aa431094a8fc4231d052cbe26484bb09822cbaa8ec60d0d3a1b6a4ffcc3d193204d44ff551b890e34baa8cc5ef18b9545e2e286c4aa2b130456651eb8a6a1a5c8f554cda99a19a2905d20b0cd5484e909866aaa2703bc33355118d660e34237550f8b76198aa86c6a90dc953be34b94eea9ff53fc1e4550b80ae029a9efc34b27bd54262d994f30b3a45f43335507830e12c2a82c47d090e3a12a80c5eb2a0153fe06880bf29fd540e29c860d0ba13b0628e8ec09c6738cc2fc85f718e538ce65785fb1c6554062f785ed18e153fe15a94f084e3440413854fd812e1f3e42c87cf07c953ee2e085609c0b53ec7028aff09862c5a702c4c509963812a7dc4c7098213245824e0f9642132c7074da99b52132c57554f983d24932a7bc30b249953d62f685eb1c6d53ce29d85b30ac153c62078668a9df16a435c54ed8bee4ba2a75c6b30b3153a61a2840b0791539e1cd80530745490e921886ca9cb341c1858e58a9c711f459354e18d9214dc2f58555a2761552a6fd19b08e15376358868aa9b707a40f18a6ca9b31acc2d154d78d3e136c8e94a2f945e2bcaa6ac1e9138945668ac84a4a9a7456c17e54d183a60c7aa67c6850b315336150832ea66717ac99954cb8d420c2c36e47df88921f7c40554b3881e0a5ca5954c98d5e168aa63c34d067e157aa59c25700660f3a433d4b310cd53161b39034a98707440cd54af8d8e52baa60d351036142ce29a85a70be2256a858c69d0c0a1b6a82dd0b120b614748594b5583d22d52a5fc4350d153a1e26d8e86a97b136c86254bb8bd63782a5cd273065552de87b93c2a96b0d9c2b254b3908e47c29e1c605278552c60e480d2a95f208442291f0a6bb17a476f4a2f83ca28ba83cc68f20f147ee2408a44a1cf0c3c415907ba3f61b7283cc6c90bd614dc9ae50099dda17c476d4fe9a0121464292907b088e3fa2804d00921ce146c83c5009888e402428d8fe6a433038c90c43e789960f9a983c05f260d1d4606c8750a607076498151f9837647e23b5c1bf0ed5477e07191de823f012408f547581c6520aa02c40f28e91be620286f8a5d316a497453fb81c650127cfc33527f53e6e7cf8f9aa71f03a49c753c980ca4f22935c0df24d54f161fd93c485df038c177539f83b64e7a994c28126514c36203930c8b23104c2c854ad87fa47428dfc0e3237d513e021944e857f180415f53e783824f9a97bc1c525ed4f4620393d0a547037495153c1851e4f0296cc0dd25b1092e140824a90c7039c431485f81ca217a42bc28310ad0c76346831ca8ef0fdca3b547183aa51c2a55c1d5285d515e0209456a4230a4490853db83964f6aa54c1d727e945de2f4917690d703cc43553b98b4e4ee29d3c29b274d529e18588289083035c42054a5852a45227e7c5fb1f9d254636689508953)))) (q (q (ReplayFast.packedGroup 6 0x85c2c1823eadc74f648a8521fa43e0abab70c75503e55b7e0878150adbb0b0c17d56db83aa064ab6cc1d9029d461613e9185271d5b5e5218e19026a3402902cf6f1ebe3d847b392051ed1492e0db924b02715b5613b82b2967b425417190be8f6f1edc38c49c3967a270c0f58af4a53f039c94f51bb820646ec0a4563d821658f275fc0f10401399675f8e65090e3b5ab69c40b068a0e4240bc56d28021d9c40b85aeada3004400b918a939327246f48a3703ca2bf24e4c9c9168a078c53b49c983d607a44e456cf8bea17bc30a55d7abae12d425885632d9b0cfcab656cb8812186ab64c3bf09695b1e27884b0ad8b05b4b61c10302995b0614d8242ad7f075c0a756bd89de14a2a10c0e1284201dab5dc3f708355ae635686c2ad6f132455756b582561142aebc685096212d41a6956ca9e31ac437284fd13df10341e3486993de575a310d4f10c42177a407c80f10d15ace21a8474a39b4f0c8e693b8a66b12fc41047498586131499a83010e92475c17d515b80be58ba251d15b094520f6350883d10515ac62fb8e3ea463018491856afa2ea0902b2cc03b01fa067406f818f2cb201d2a39c3d328e55ab60e2845b2c515aae20292b6ad530fe422e92b6ad4f03c429856a5868a450c9d0854307215a8e047829301a55a861ff833706f55a7e07e81b5031d087e12c8255043e177ab4ec51b037649aab4dc10b29555a660de813aa52b071494a569786665a562238354ad2714f42f056918c3e1782b47c70b00e95a363d98356ad1701bc0358471124924661838918ad1343242ba90bead0f17741e4568583164802b41d4ed111d5a061b49364a27744ec9ff46f18de201dab3fc2c306020baaa28d4510ac959f601f91b0a06b0da481a567ba7b2095a9fdc3f927f54e3e13e938ea65306fc99455cd82aa59ea728c5eb2b992cbe5978e50a9671774a5951878bd6461aa27c0db289d59263639648ac971b1cb2553db82064f6a819c6c920650ea604483a8893f1b2c24f44d980c613628dbc063236d45960da91648bab1b242ea46f3810a1bcaa19c063286547062ba91c10eb559ee0db9628a763056c9fd8585109e005400293b0a79f02149e7567980a245a2a91c68f2a454f8634793e0acef12f441c56758256113ab39c6a926d959c617981f8a7371b94374829d27354d169a286b8acdf1694331566d85520caa9a3c62b268d59ae14893beacd313c42965213a426198ab33d6671dda17cc71f56678bd217b4721566589a220a2321c0bd017e190ab31c5e12946168a1f8c08b01220fc2b30c08d012212d2b2fc401093a509ab2ec6810d060452b2dc53f06c6157a4b5c4bb098e25aab2cc73f0e0d595e2c9868aacab13342954a01860e2802b29c1db063d54f60e4917899d754f46758ea69a8f351c70056518a8253eab27c6232c8219a2137c24904dd506627693869fbf3f7c7a194191e5d593612f8326ac971b343648da0ac931b2c3668d86804f0d8c0134d5b8bf617bc6ad56478c3a1782b12c5fb0bde36c2a5fc6b3297d41fe12396249f4f58243334f9b9f36428c7d3826b20fd58be048962e984f0c2c1838c26ac8b02dc06182b4ac870a2c12c563981a258e2b20c28b05221782b1fc28b04a958f60e8814aac7742bc7d8826b210d58e605f82b4a547011495156378422096ab1ac1d12c67042c0a45631869610eab17c33f006958b62668860ac5704ec0068800ac5303ec09d562786960f1a08dc41d0236464c3e955bb817656eab12c5fd0bc1588e14e8646ac43117c9e74d479b4e0c046a3561f860e0ca2b0ec2f7139d547eada951f1cad580e2fd8bd099b33364b01561bac1a1a2ab0cc3011b41585e2fd8272ac2b20642e9561397262eac1808bbea44b581c9128b7cac23043c345560f8bca188c12a560d858a0b1c01a560b83b2060ab04c0bd017e191ab03c30b061e2e52b02c29b047d0aae14382aaa8870194a2156039aae0c3c6775601a18614948334ceb89a63a0a674cceb0c1a33a2515ca2b2bb957fe2448bc090cf133443355fd860e0c2c6664a278602289aafdcf551ff605848334a5594aa299426d8a5694d729ac2678a628e3f019c38f55f99a960c3c66f4cd986160c1c66c55f79a9e136c6a655f5820e042434555c18d2a5702af9c1cf0a2157c60868474abdf08343b555ed860e4f0aaf0c4bd29ad50ae279852e90cf219ca1555ddabba370a515d5e108fa57842458a2aabd70a2c15c55e985220ae2af3c6950d1e441422194aeabcb077c29855e388220e8a724ce4908fa122c52e4a4f890a293aaf0cdb5090a28a2aefce79151a11fc74e55dd9ba211fc51a43b987de4c9c1dc9138aa6b54d422a4c7b8c020c2c18e49ef93de11f424589f093df31ec24289ee9c9339242428a4cabb7109425d9574abb31acc2cd55d7990e325c23f89fc88df11d496a846eabab0e8ca7391a6aba71a5434d8d44aba309ac42855cfa44e0e72ae6c5370ba1572e26694a6ab930c2c19355c7884a108c6e355c5869e4ba2ae1c2ff25b555d6aba8852ab831a7c3508d22ab7f504436e55bd8616490ca6555bb817e144a8e7c30b239e4f0aadcc8650db956de9dc8df8ab6b10942138e4ca1ff169c2ff94e08fdf1fbc87f55b38902391aad8c6b30d1651e62a29478ab5f0d941f555ad8916276aad5c36108a556a6240848718f5569e34c869b1a2d) (ReplayFast.packedGroup 6 0xfc4ba180950103125c0d781530186030405b8091011a0aec18c81ab0baa232c1d5808116ca241c45283af0602062c82743ab91222422040c091011e09240408971125e0ebc18090ac812b025449088e0812b02dc06182b5012a0c0e2d2866a812b3e5447081af02a6031434680c3018202dc2e6974305760c640d588a30baa232c46888c101030924048808b0102023c04682a9012a24b485140958492429481f901b1f4a428c1d581bd01fe02541818301236d228e4be897112c6252449789a5122a131c443c2c306021e1a2ead74311e51736455896d098e25d4062895d0b9a121c2ea45cd91521734062868d012202344d588f109661a5418395928bab03144cc85ad132d06be0d788ad110e03142d288a3297a17544c785ab2862262a451c8ad119615344d088a2835f232c4d081af115a153445148b3849222be15491ec9147228c4608f3d111906be0d788a28bab22b444382230ba906be08b86cb115a5d0c44380c50d1a00a400d84bf031604bc43988590e9606bc1f888c1012e234a456c88710e122ae062897d0b5a25e2454d6f10189221e443887d018a122c49088d8912322ac4b0895712a623ac49c488791223e5444388af1182243445988a9116a22b445b8249075e41e2486c951018a1a34493883f103e2304469890d13122514475899c921b238447985d7119523ae1248894915f023cb2389a8910f221c44cc5a51f9d2256048808b011e023404b8fa91f1a0ebc0c58946910f5d0c4d08029003604bc44388b3121a250449b488793423e5400d8029025e02dc048808f110e21d445488ad116e22941d782491fea41640b091a71e9d221e4d0808b011a24dc44a8887113225ec4b789471226046404b818b1ec1226649d83af16c922464578891012222cc44c84bd2b5e22b2457c9211133226426484cb1f2a25a244cc8af098e3e5445648919f2a3f0a446c8f32e8623aa443c0c5011e223444383af11325d0c44848958122022c0468f9d1fae40ec0d28f9291232244b2385a911293f5e048808b011a3e747eb4fcf86d24dfa2e6d06b0b990fc61b783f092db03144b885ad12d93e2e1b492e693533e2c0624927924e3f3c5b249a1818202dc0fc495d818a25742d6896292eb03144a285ad129125ae4b58975097a25a2478c0c5135216b44d045d5ae86031434688e111e623ec46588c1049223c4a6288d3075e440c25e86510ba921c64758871018952f64908029003604baa12d75b12994fe6095935ea76b0d3c9734fed82564d6a7a4c3af0bda56242504f2984ca09847f648ff8122023c9fc48dd8d061a1c2cc477184de0924b0a8770918f17d49da46bfa3ae43ba26fc1571ff5031647f88cb018a228c46388d10186030418083190d7e237416c84de91bb030405b96708d7f030c060831911a2231c18080b7056a5d7446040c58b4a509435f86ad2eaa0304062851301860c8446888c7120a232c47088dd060252f2793c4c50d9a07a4aa4498d86ce0fc24a0c9410492263249dc24912820ebc49d4f259e4e3d24792825f1e513d2613082651e915d76045808f1f355d6e1248916aeb3022c0478f691eca097c7b557579eca153c7b857558122023434084b4aea7067c0f74f4da3860df27a3c0c301820c62793cf271e8e09ac7a6575186ce17041f98567239619aa570c6c90bda132c4104adbaea22b842608adaaea313142648d64ae9f00c421b96db896a5b6c2574af595f22bf49e18af4ae9b36e42628aeaae972c842608b42ae9313142608b18ae8f5d1c25f84bb15b55d1e56f84c91ac55d16ba28d7b098a2b7aba2c4bf09722b82754cb39098a3aa2a9bd537098a12fc6ea5743811e02449545543aa862cfc25f8ea2ab7f0c1cadf961e90671a342d58832ae831314410573f86a2461ab9ec29d0bc15cee2768528950716a4541524fa49e5a82a77d1f529dd46468c88552ae73493c03c57378f721ebab9ac4692da54c9606e96a107aa4c92b99c1c32c515cc62f8972f8a6a256a9a2c0e3243913de0fa84f70a5520de2f588369cbb1a6c9a24a7994f216ac53e4a4b9cba1234525572d890e122c5374e6f9cd216a4737572bacd6198ab4bc48b14b129de0fb853094d70124b4b4a5594aa29ac53b518581d24612a6cc38d29b15ca62a185e0a937150c31785e08f1f526c3c75727abe211bab92c295257d5c8e14c93ea86970d2c25383ceae4310ac227971f896a51ec2574fdb8bfa3f6ab8ec055014d5c6e1b7844cacd71054b3557198d62141c3745717882a103498b57158d5e18bc2cd571398ce317c9e18c62ae23038432b96d4ae1f14740f8570d80c2038413b80b4a43f487c9114b478b5a2d1ab82d35b00ba1132b7ac30f05860be2b23c5432c8d3e3eb8296f51f1d5c2e3309320844f1d7c3ac8226ae13041408484b0a297169c302869d22955c1e30e9316ae0b06947c75703850a08e2a50c40729415c0606b8076adff06e40738724adfb18f432084150dd147b6877830123d95beea0890aaadf31a442648820adef3dc47b38f73080e081c19991c09f1f3e640ce8f8eadeb068c81b56f39816304461085a71831302eb798c0f0b56302ab79c5a90b5a305ab78c8f111f508a6021826b0452513aa0dc16728353cd60b3815d1e695bbe01c8098addb03fc09d56eb81fe063a9ecd3d904a95ba620684ab27dd5b9e20693eeadcb)) (q (ReplayFast.packedGroup 6 0xdec8e187d50396194c074927a9f535a847d2c45708ba3d7c0e592549f3b038c03b4f8f86f23e3c1cd4f9382f23db27c7c0531f1b449c7b6482381d2195c20e47cf84be0ac226ac407109248dc1c087cf1eea13544118f789f0710341a54f4f866e0cd47b983951ee13cf6032872523161f2c00b83b69c13021ca204d97a4ae3db24ccc575080e03a43298d791e463db492b8f63121a1f548e1837d07020cdc3e784591eea26647bc4d818aea101c8e191dd06fa005c3ad4d7981d20a1ca504d51839e3de26a3c0e50376096266cc3f91eed33466688f69236a1d9c3cf86150b92173c7ba8cd38956450a668c41103b601a49d180f11ec606dc9878f5e946f02a42b691b50ece1e7c66885cf146e3dd2668d2ab18f30ff47bb42598ca215b413c8c79010e003c7b48237052a1d9c12c879f0b92185263cc2792316518c1068f65294a3da2468c56d1402234251bc6510ada02c40d982791eee0c347b9806f08160d1463c8cd11ede28dc9d18f69236a1d9c3ed879f23a218541e885c9079133460e381bf1ef212ac7b04c79868a102c3288477079e0f442e4841b25561fe43ec4a379eee0c347b985fd054216943338651036628dc7b081b5037a07047b18f5f1ef211a4b69814f02e207dc895936b185339846104a3789563de40e28f5f144f042c9a44a039ec603dc0dc91331edd2806001800f208126960e7841100de16047bd80811402269406949a981120fdc38d49a581e23c8c2ca8f670ad2073c5018f6f134a3d7c4d482e31ee25c0c8ca931a94070e340788581039e10443718511074a07dc0a789a8940316047bd85951ece09e42b482970c7618cc7b48087041a46d48c587670fb6073c208838d0a2214547bb865707ee107c7ba83d129d126a67af85951ece01bc2c08f7b010259ac7b582791eee03a45008f6f038626a2500c1cf053a4a024d4cf6f0b2a3d9c0e789a513420e5479149a5871a268e0a88d75021a162a4d0cf5f275e48f24ccc1b7036a26624ced69b1ec1263e4c78f6f037e070c4cccf612d363d7a4c7c1b32501208e1fc899910461f148e187d106fa474419983d1131e3dc24ccc27d0ca603a41fc86150c32172436b899906fa470c3ea841d0a2a51c47b081bf037a3dbca548f5e933306cc198913909563d840df93f51edd265e36b8510931f5b9c2558f61037a3d7c074898d93123db23e7c3371eea0ccc7b8801106620c347bd827d0ca603a41fc80670e4a1c8c91987db0f3e1dbc1e8841d0f9e18542b485751ece26347bc96e7094e4c1c7b29393048a3da24c6c0e90ca6146420e47cf89860cdc1998ef91df617b43e7430d931a0c349c74815864a3dba186c98d0ad609f432980e907f2019c77c8efb0562263c1be87c1238620543fc87d50b5e16c498686192d9e474420e84c32a46214c4328819266e471c18684d722d9263e329827d01d22634158856b07f2019c008898f07021f048e188150ff21f548e385b10c325b3c8e8841d061a135c2618854931f0044329827d01d22634158856b07f2019c77c898f0faa208c8e391d1083a1864b6784c309aa1a7c18691d2931f0ccc7b880170012194c13e80e9131a0ac42b583f90e1247744098077046e16bc2d88f231ece153402992591eca097c7b4914f0b924c343e287d1090210724c6c56b04fa194c07483f90ef61ddc3c091c30f8a1f6c9c88381261a18648e8841d06620cdc26985c907a23dd4ab68f78931306cc4c48f63241205c4085814f1ec206fc9168f6e931306d40dd81b91ec23de47b7938d08c611ac4c497231ecd26269c6846927163da47b9963502e63c8c22b81531312262e9468f7c931326249e880091ffd2626203820d238125f694e8f6292f725d48d3801d0291209630c93c50fee20924bac1731ed925c63278f7692df15d41998407070525b610492608af315fc2bc491d8d9224724b5c5f90bee31e24b4c48b091a396a4b1c487194d257e2438c2c92bb3e3c7e849579a7637cc1808d9692a7254c673830f1aa5254e185830719a525464a88c29187e0c3c6334951984e30f41808c50929311842339174928f22945138a36914b229450c49459e86057c808494185361654121493b99b2351a49ccce5061e354249bc15f02ca059c7e2492f925e099412f8f86925f3e0c1309016925b11b4345491d8d961b346c04915922a401c1eb8f76922b0f6c1e98f7492270bdc128402d81c600b44694911836e117409f490d87f2520a483c3fd119523ce02f837691e3035c9f448e187a6234c2e788d98fa61f1c1da48d387a65aea468c2870e35232e071841d245201d245bd1f7083522d620491b2915b1ef4a1988ab802a0dea454c1f50a5522965008a028bab21c42ea48a3860e0c2c66848738982131454c487190e207ac0f28a9490e32ed40f18a9e8bab276c4e881e91359173614682b48757073c10042bb9a2a35ac1808dc484df35e469283011ba506be26484cb1c11020605b80c3056a16943358080818b10a4a9840958f5647f2040c871012a5d0c06283d101010316ba180c512de531415d40c5818a25c4a6288a8818b02540d780c50baa0eac2d5974310e61b2c34685a50b9a0aa4429883f1196475c3ba824904de43bc111891d11230d9c2b345d5892e26344b543ab818a16ac1d589108b9b254ca62895e875753145b242bb818a26942d589a2835f) (q (ReplayFast.packedGroup 6 0x21ac7b5401980960ccc1fc80670faa470cb5492b706fa3d7c22b84590ad23de412281d91ed2021c104801901f205423acc7591f1e3dca3acd1351eda1d647bd881700d203c44128f79039e020420880d305363df49228f6b0ca25a8c7b492571eca097c3338b74904b365c4128569102e3e941204d97902e3e949d348259efa102440b92f71ede1b641448f5f03861d647bd845b1eee193c412496fa78a3dda40bcf670eb23dec078896f1efa365c7b58f93228a469c7b280532eae25c440b4d979f263e3c7b987591ef6194494183951eca5d5c40b496f9ece1d647bd896f1f1e3dcc6cb8f9325060e54bab92118ace3e327c7c7591f1d25be14891568eb30e5c7b9896f1efa1d649088f6a8eb31d6489a8f5ea5ef3db414c9407224d365e20980f100d2023c33c82971ede034c92d8285039e07247af8f7905c64e7497b8739231e51246cb5271810215bc2b68f7324e23df26cbcd971ec94c1e2b492f3a53a3dda955c3811ee54a761498f69010e0a347b5829b1efa018c13a80d1019a03a41fe86530e4a1c743cf873f0c2a18642e786d70db23dd47bc8513092e12ac7b0939d25030bdc0c8527b8386018c171800d238e47648ee801304750036006800f282d499632980e904ea0a6414a8f671ed226647b291b522821f3a173c4570ad20e347b9806705cd498613a828d051e3d9c7b7820d05c608ec39b93e48557100c15550078b2a3dcc2c18f7b01aa02fc05d80bd016e401c79180f122063ddc7b18f6b0cae09dc12f82b10f021f6c48650078b063dec06a803d00ee1c1438690070efe3dac13b825f056248ce32b8f76a00f3ddc80383f907fa3dcc2ca8f7ca00f03d47b18f7701aa02ec01e8569010e48cc7b982ef08ae401c14082831ede3df42c6859324823d7c22f9259a51a3de2920c151247b0434b08500780c246cc4008f5f036a401a919c0f51ec63ddc01e8f9d0ad21c1438791a90fb648cc7b385950b123df47bd864f28e948ce104827f046d268e7bb80bb07ee0fe41fd83fd1eea3dcc7bc8f7d08d2268cb69498b81e63c8c07a8f631eee035405e898b1ece48f4919823ea47b03540798f231eee03d47b1898b1ece02f49208f73247a08fa920c0f51ec603cc791815b036e021c0308f7701aa02fc05d93b108be488c22b8f790e0a1c3c38488010fb6428c1418f6f1efa4a9437186492482144291ec0d501e63c8c7bb80f51ec6262c7b3803302b606dc03080bf0722115c4a492231ef2149438287090fe6428c2758f6f0dae45fa919c3f707f20fec7ba8f731ef22524b69498b810e056c0db827f2366507c1fd83fd1ede262c7bc520d88ae3d8c0be852508d23de41fd81bb09d5481e22b845f1f9d47de0e281c103763d7c7b08f6324ca3fd67fa8f22a3db1ee487e82451ee615a41c051d19ef6195c15080d503be03dc8ca807d1ebe51bca51814f1ec23d9c04281b500ca09e488c91c188d23de288cc3fb2231468e9038f64a32b03c47b18f7701e63dac03e83971ef6195c0ae866b13c1462e3ea87d10e6a58aa8b6c09101023dd47bd8f77229f0e5c80b8f72a20701a407980d2a15b06e413d8800a14b064c7b050a3810e0a048e3507982e23db282cd19500f5413e1a19396a02f039c19b806707ee0224034904f1ed640ec80b87c90faa471c0dc81bb036e06d47b78f791ebe3d84486808d07ee19243298f7d22664e542e483b7092e530a827c0e707ee0e649db904f036e06d47af8f6125721f548e196a108ae4e32827c3991ee203cc073833700ce0fdc044904f06fa470c3ea91c711a609d48de504f87324edc07980e7066e019c1fb808925721f4c3e887c710020ed413a860f241a3df2820c1d90295405e8e196a108ae405c0db81b51ebe3d844ba963ca02f40ec033808907ee039c40087d101ce0fdc80b92b8a07709d413b827904fa3da47b396e51ef93ea6103827907f2019c0748415081e3de47ba80891f523d8c0dd851d280620042b787d11ef60fe420c901787324eda7d4c08907f2019c7d491c3238e07140e08f5f24ca3d827fac0671ed603a401e80770e0a1ee47fa8f6704f235e47be8415081e3de47ba93cb2d4207140e084571ebe401e9c68f609feb3dac074803d00ee1c3c3ed870d0efe1c143dc8ff50ad23ffc7be8415081e3de47ba84592d413ffe7b580e904fa194c12282b104be3da27fac3f501d248dc7ba840f1efa194c26ac4d508393f5e078931f1e463f4601e8f9c9f9f05447af4fc387fa3df27d2c20f042e0e5c7bd821b072a158cbab8f8d10d625043314f8d9ed23d947b5825f16dd25b610d82171ed2088c0798f6b04be0e5c1ca8f7b0ac65d5c5b747599f1a3d9c13c806707323dc41998f6d24ae449c7b28037040e3ddc1fc80e92d52468c3dd87c11ec21d648c7823505c63dbc4b6938b1ed13e364b78f7d0536160c11f801f1f1925be2fe8fc31ebe3e947b58f9312dd3e967c983991ee2101c7d292b70f82463c0789145234e3d9400f8fcf051a08fc2dd911e9f9f3d9c1438575040e08ec17192f31edd25be07891a701e20e647b88fa5080e01a401080511eca25bc7b392b71eee1eec8e1865301d247243ea841b083a0f4448a85191ef2073c206956d2d4617249c98f6892df25bc2ba87c1231e50027e1cf7702de072c7e192f11ed53f1636c93c49f873df42038fa501e205bc1cc8f710666) (ReplayFast.packedGroup 6 0x4e0158f6700ca3ddc42d80ad03660a148e391dd05c608ec009815d236d02b67bb885b00563d9c04280ad1ec207440e981d51ebe3dbc7bc845b24f524461c98f70902f3ddc42d80c500563d9c0d98817039207347918f611ede0214142871a90b7038c0738f8c818b15a41338f731eee00ac7b380cf019a031479187591ec60e5c1ca8f7b1ee215b42928f7d10b6099c7b98f7700563d9c03281b312225b4c22b8a37016a20043fb87d108320f4423b849709fe139c7bc4a3784ce3dcc1a2802b1ece0a1413f8f6f1ed2074c0ed940492233ddc0158f6700ca06cc0668f75122a0cd420c87d50fa61f443d987c7100251cc1da827f1eca172412e8f68818b24440158f67050a08cc7b7931b1aa20312488ca372356000c938485b810e02240428f691eea3d84b6985dd03a65c64323483380ea00241be42679eee0fe41338f5f03a23d8404281b300563d9c03281cb1ec6039c0eb8f6f050a02d43fb91c7238607647bc80cf019a44643248459278a0e049e886d70ad219147be42679eee0fe40158f6708ba099c7b18817039207347918f611ede038c42d426788ba3ddc1fc802b1ece01940d98efb01ce14940ae82670e761cd43e187db0fce0dec1c093d1083224342478493002217cc26391c704f220ca133c15d00563d9c488826724c54c6e0e681d71ec6056c7af421984fe08628d5c02b1ece46ac7bc807b0e0a1c2439893c91ede075c0e98f5f1ec2116c9ce9698a4e328dc0158f6700ca06cc8d880851ec207440e9927091a30a1c46851ab80563d9c0d981d903b6073c7af91ab1edd49c64d08f6ea4c70b8c7b7521fa86a3dd28d5d4911ec5038607280e11f1b3d8c3ac8f2284cf06cc0eb81d303b63d7c9ce945b1ef103160e681d703a63d8c7c68f5e805700ac0628f22805728dc133802b03963d8c06f806103b23de40eb8f6f036601d438494a31ed2428c173c3fb1eed099e066803d29323d92015cf5f00563df40628f23146e0b9c13351978b1208fa6a8c5850e1601ea015c0cd005646b25bdc75902ba3d8a015c0c51e4600ac7b18b7b1aa100ae7918f5f03be056c0be802a96f7083c7b2803d042e3da404381b31ec607347b782811eee038c489c3fb24610dfe7b48f651ed6097c5b042e1880a244a133c0cd235a3d8c0e68f6f03923d8477c8efb041e085c7b28f6905ee273c0fa8b9f152613140d8874d0daa099c5b042199ed605169dd8f68818b1d647b181b30176033477c8efb048646b4a5194990ad2007c102821b04323e947b48f65234e3dcc0a981451ebe11748cb81db03aa3dbc7b0939d05ee04ec5bd8a9317361ccc39d81a1018a13fc8e487c317322e74125837f084a099c19d82e0a32f528c06691ad0176007c8d38fa51ee605147af845d0eb23d8c7bc84710a3614bc5f341459ed2075c0e881d9028a3dbc7b08f7905ee11645cd494192ea469a1a5c73b0f860e02015cf230366083c7b2803d00563dbc0e681d703a6076c7b18f5f273a3de406f845b00ea465c09d402b842e3da40158f63039258747b0402b842e3da414082ff1e46083c0438f65007a01840d980df00ea46c4386877f24c63dac4a0834b1ef23dec0ec802b1ebd250620289411ee5444e51b8f2302a61d647b184cd0a5e1752884c4592d5613ac3fb87be946f4ebc0b381cb1ec5244e22f83808b0f0af47b542e78bfa02ec06691ad2946090c1078f691eca021c14189130b0e0b9c7914913a9463da41418087019a46b41078f65048606cc4898fa51ee6101c22e93371159244e791802b23663dec20385891ee50d2e05d92c6805728dc0158f7d1e46037c7b781b3019e0334030917d1eca00f4b6091ad294601d42b485930b2a08147b487050e1245d47b9828121461da449584051eea3de41a581d50b92244c7b04f8da3563d8251bc02b1efa03347b58f231ede0c9413d80df29323d9401e921f04be3da410b90fd048a095c7b985690bba24ac7ba402b9e46037c7b780cd00563dac328885f0ef6526438492231ec900ae79180df00563d840ea8a371ef210248be8f6523660776a5180871ed100ae51b81b31e4602140158f730ad6101c37b402b83be04c40c381dd010a28dc06785fd1e463e34019821b041e085c4a48f650722165c8d99175080600ac7ba4f8d819a46b251bc0cd050644247b449a980de020406993a305320a3c7b48f671ed6021c106927101c228dca0144d7850e0fd4208840b0c323de47bb8f7501c626a426b841c9aeb00bc04081d70532086c10c820f25be3d94986814907ea00f422b81531f1a3dcc6ba892c9f1b15acb9c8380916b038c9184587839a076c7b188b51ef10b9e10b820f0532151c1738f730b120e547bd85632eae0ad47c642e7803e1d647b191a7042e3da47be8283010e151c017856906f2101c98d838126923d7c0b981d728d64c342c391751eee444c0738f7903760b9a9a4c1530eb23d8c0db9433266f039c7bb531b805e115c98692f6805717841a54025842e3da41078f6508ae00cc015802505063df44c591331ef2117c7b98595200f104c1c8498b85063df413b8f6b200e262a986c1d702a13e3e0388f8ea5ef11747af4f93a9463da27c7c5a506f20e8a2e6c0f30b99365e7ce8037007a00fc7b28f71041e50b2435c3f7066a0ed2412c3971ef5012e3ac8f6301ce0de41cc8f712dee006448686490ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c1db83371ee611b480351759ec2446425883cea23301942e485dd222757bc7b4497da2263de420284011ee63dd4496d00712fa24b2889cf8d19b23dca7c6c469200d3b0636c896f02163d840df8d751ece0194042810f021a280c05a82e71ef23ddc1fc83f71ee63dd4234858b2da51b6636c896f90b63dda419c5c904ae3da236ccf7d02163d840df8d751ece01940428a031f1a442405a91c70fee470c41984570db24f447b946d988ae042c7b081bf08d23de436c896e9067042c7b08085140606fc6ba8f6700ca442439287cb0e461fe44198f791d8215d42b68f731ef65b4c7ba83931eee1274a3b8f709d831b6450196cb0b923b02419d10900624b8c7b98f6d1aea3d9c2ba806502163d840428a03037e471c38491c32db2054c0b988331e454426086810b0812101c2018f791ee63dd48a396d29f1b3df46ba8f6700ca042c00985691f1a1acc357814f1d8231e42e485691efa3d840df808514061c8c05a87f90e861d5430d86d91ef25c5c0a981bf01f2008c014801301a6144c28884970a2a07dc0c88f63060e07ca760c10b1ec206fc6ba8f67140600bc7604f8d8ad23df40858f61037e35d47b3810f021a280c017868b0a863b0612b8f6918f238222cbc58f0b2e1a2a501c275005e46b45014d75805e46b251bc58d2cad280e7b382851ede09fc7b4802f22a1260e372867f0bbd25f620785d92799242e0a98013275e059c7b68f63245a053a46cc51907f6216c3ed87fb0832208c1e88f7b08ee0e4c24b8f710df2139a286cf230a320fec42d88d91ed614347bd83931ee2487437c87050e1e1fcc3ed84e721f6125c1e884768a1b216c03d840b07f6216c382870f0fe61f6c20e84190c92193c1e88f7d08ee143424b86d709c92366791851907f6216c46c8f7107263dec03d92291045236679180610a320fec42d803f243a236446587091ede1be4324865321463df49908f688df301bc28c885b038a07040dd81c71ebe3d847b18f6f011a042c485921d0e1e1f6c3be840b27823dac37c8457071a2362485c15328dd2366205803f0a320fec42d921d11961c1438786490ca61fcc3ed8f7d21f64a441e886d708ee125c27246f9802641e40a5456380c214641fd885b0026471c40087090fa2487487d877d02a64ebc1e88477092e503422b814e8437158c4a48f79043614647be82171ed20a0c04383fd10b60e4c1cb8f711e4601842f393a1086245d42368f5f275e0714b3e45e787fa3dd448a877d0b9e0cd446c456380660e44b699007017e0fd42088f751efa3de404486f91ece085c10d8f690bce173c2b1839707263c8c7b893b70a320cd446c90fa8ac7085c7b48283041e3d9410d8f7910b63dec2b18f23007a244c0e281c71ebe35d47b745639ef63de43ac83951ec614bc2b197571d811be604484111ef20fd442d820500ca0a1c37c8f7b0c9e135c79187591ec6241e0dd911889af15b414382370ece1f6c3cf84d68df30e5c1c98f231ee24edc28c803f243108ee0328f69010e1c144008f6d03373dbc0e18f5f037225f200cc51d03763dcc1fc819b0ad215d47b393dd1eca442400c860510c5066e28e81bb03be13347b9833307f2216c009837d0f7e470c3fb87d510c6193c7bd852f08b24424273860b092e08ec37c89831ec2066c23848159ee23dcc19983f900ce024442d8013081a20547be89071ec60e7403480f3220649148dc828f1ece3da47b7857503723d3485149078eb20e7240bc1530401205620680130522440c1ce48138ff61f0c7b8852510b616bc7b9806707f2243419996a9256e1924329837d1ebe115c22c8f7d0ad23de499092a51ed23dbc04381b9064a42b43a781f302a65b622d7c52510b616bc7bc83fb0376218c41184190ca63dec1e88f7d08ee160424b96d308ae139a2d7cf710a4a16bc1cb88131e463df401f81670ca6241a2d7c34500de149442d8f7b074a195c411841f07fa0f447be896708ee16bc2538f6500a22054803960d0b15205603784672cf20b1c34548138a4a077c42d806f05420e5c1c98f2301ee3dc40b3921d0e161c3c3aa87db0efa02445019133102a07ca3bec85b1eea24541fb84188b5f01bc15082230b5e0e5c1c98f710efa0244bac83ed122a242a3bec1df05421df22d7c1df00de0a847bd80810b5e1df650188168b5f3dec040822300de0a8400983951ee25d5c2d78f6f2266474490845af8cae149442d832510be1dec3be878110261d543ed85af2872107c2b48f5f2e6a245240bc1df05423c8c07b8167226620548ef45878826004c14891030102209227fc0df04cf059c03a423b90b6019c3ac83991ec63dc40dd91c4818b50cc1bd40ad87fa02b2015c01304ea09f401540ad836e018c42d85250c9e462c20e402ba2063daa009c02b1ece3ddc00983fb1ef2076c7b781d91ebe0b8c0e78f6303aa4e741338f7307ee3dd41a283fd1efa216c292815d2612492c39d85870fb6192420f83d129d211dc30e84ff200d004e7bb885b00563d9c0d98efb018a205c7b180ad00263dbc0eb81d303b63d7c9ce8f790a3a057422d91f90f7a04ec143873b0fb61f9c3fd88630832124c24793c50be65be434a95b880273ddc42d80c5015a205c7b1802b1ece01940d98285016a1d540098f5f03b23de428e91190c92161c11d81f28b0f02ec06683250b0d08ee0ec91131ef1) (ReplayFast.packedGroup 6 0x1cdc72a44d984963d7c50180f9004600a400980d32206035407a8f231ec6056c0db8139236e0c5e2c280032d1d0b961258f5f005e07140db81bd1ef23d8c7b0931d0222165c11f42ab85563dac1728f6706270a346ba42e584963d7c0e1808700c6280c17182e507ea104420980b51ef23df43cd922e85cb092c7af82e3041a0aac7b581c3010e018c50180f90062008c014801302821db43cc91c704a20c5c3088f7d0522161c0698f2301ea3d8c0ad91988557092c7af81c3010e018c50180f900620b947ba82ab1ece0b8c1898141238e0fdc7bb431387ea104420993d71ef23df43b2922e85570aac7b0811102260c4a1abd3a71ef90b961558f61022604441728f670627165c1bf42e588160aac7b0824b1ebe070c0438063140603e4018820d05c605043b68799238e094418b85c919a649247bc876309c2161441a41418e6a47740a092871ca90aae1258f5f03860bfc12380f9030e0b940c8849706ae0aac7ba91430b924812155c0f904963d7c0e182e50322280c04384970ab20d5c7b382e309b23de4106803105560e4422b91d927ca0ec48b842ab8ad20aac72a8f7d0ec626943cd83131ec51566208840b1ef212747ba43579406092c7af81c300c6091c0c3835727ae1fe401793a71efa0dfc2b4858f0b124e847bd8f750ca2173c30a437f805e09021abc02f274e0fd47be840908063de47ba96a527421a1c8a342e584963d7c0e1808700c6280c3a180b5057e3d9c1ab829b05c90d5e0178315847e1654172cc791ef90afe3a091dd041a0b8c11a424b940603e4018810b021a043c7b080850496191c2bd8f7d05220a7414b829b1ed63dbc7b48f6701c20bdc03282e5057e3dcc7c68f79125a3dd49f3840123490afe00e824b017a15ec7be82911ed60a6c7b3806502163d8414e8f6f052e3da417b820d01c2191c0428a0301f23db437b8f2306ae054c0b8807b1ec61c14385870d064a1da43cb873d10021d543bf82b3062a07cc128819107fe0afa1abc013029e092c2bd8f7d05363d9c36c82971ed20834501801d05223dac11b856f1ef601940858f61053a3dbc17b80e1021a191c042810f01f200bc1bf835703221d0c05a84051ef208bc235855886af092c2bd8f7d05363d9c1488f6b14060194070864702163d84042835719b21c721abc497049615ec7be8291053a042c14b8f611ede3da417b801d017a0a6c7b3837f0db23db41068a03046e15bc7bd86f71e460344018802f23921ec412885c9045e0f3c2a6855d1eea3dc419b83af007e0d5a37bc173234d1b66125857b1efa0a6c7b3806502163d8414e8f6f052e3da417b820d05223dac070864701a2021450180f900621d7c8ee91c90e7e471c128819107fe172436c42e5849615ec7be829b1ece0a5c7b4820d05223dac070829d1ede03440858f61021e043450185690b163dcc1728745046d15ee125857b1ed60a2c1468f691ece1bdc3af871b0ad246d238dc24b0af63dac1468f6700ca191c0858f61010a280c37b910912de1c7237bc10b1ec2092c2bd8f6b051e3dbc1458f6905ee0a347b3820d0c8e034450180f90062472439f8251032217242e786d9892e0f3c7ba457b821e0434017857b1ece1b647b9859704811b662bd8f6701c21b64791840702163d843238085140600bc12085690ded1b6612580bd003a25022bdc0e10c8e092c0858f61010a280c2bd8f7908121b64791871b1ee61d6c2b688248eb71c6c7b987591ec6019407087230efe38247b482951ede217c32888248e3703842ba94631eca26647bb46d98c8e01940858f61010a280c8e391c30e46463c00986d91ee615d43ad8017000e0e0c8d8845702a6053a36cc64702163d840428a032462234401f89111ef515ee63c806501c2191c125810b1ec20214087810d140600c4391877f231e15ec7b786d91e461d647b1885f0ca63dda36cc64700ca042c7b080851406471c12580d100621b646c08f728db311a41c885690e3515ee06880bd00260a547b4820d12f61d6c791857b1ee5191e12580d1017a042c7b0810f021a280c0188023005202a405881c1036a06fc7bc8f631ede44cc3ac82991efa3c8c7b3857b29423dca2bdc013135211a47bd857b0721127e1908f6e8497004c125846d86323dba16fd1bd0c29092e6ba8f6700ca042c7b08085140603e401781bf0db225bc760874304960fd42098415081e1c947b98f791eea1f2c24e93e7066e0bdc41983b684973b043a186d912de042c7b081bf1aea3d9c042810f021a280c0178013049615a42c58f7305ca3da412b82df0b9217747bc8f75080a127479e42e5837e280c07c8031041a0bdc70491b503220ffc3af84971eea47241e785c904a10b7e12b85db0bba1a2c25a917484973b043a186d912de042c7b081bf1aea3d9c087810d01f200c4017897d08da092c7ba911904ae44e47b484972501092e01886d908da3e347b9896f02163d840428a03037e35d47b38065021a043c4be87250f961c8c3b78ec10f361d0c07c802f1df20cdc88982570c8e3da436b86e1041a0bdc994824b0d161dac0c882e505be14cc2f7849ea227019400985c9076e125c8ba868b0bb6444a8bac6e108d6144a236c6d912de042c7b08085140606fc6ba8f6700ca00c4086810f12fa1c943e58ec10e8603e40178f7922ea3dd424e93e705ee3da412b85db0b92)) (q (ReplayFast.packedGroup 6 0x4ec4791910301e610348d38f7502a602243de4313857e00347bc802302823dac0149639277d05060558f7305563d9c2ba896f0322092c7af8a03028206dc7b187591e4635e47bb42bf83220aac7b380ab1ee6092c7af8a0312de0afc7be857524f63dbc1478f6b24ca3dda15fc19105563d9c1258f5f140603e414e82971ede3da40e182e324a10aae0558f7304963d7c22e837f0ad2092c7af80631aea0a347b580e114060a4c7b4808705323dbc0e191c7238602ac955419181563dcc12592f6815b3dec2e6830d1ed50036017800d1ece46bc7b7800d1ece092c7af81c5015613340568f61022600bc12091ad08f24c1a006c24b1ebe003417181911edd00360558f7305563df42ba824b1ebe071422f8a0301f225bc00691d8832306447b580ab1ee60aac7be8575057e13340568f6104963d7c50180f900263db49c583211ed25434043896f038a117cad287bc857f02ac7b9824b1ebe03e4145828f1ed23dbc17184e125290aae0c88f6b04963d7c0e280ab1ee6117c50180f900260a444b7823d08da476211ec02f010e022490f8f688323092c7af81c501563dcc22f8a0301f203840c88f230eb23d8c1558f7d047a0ac60ae87bc847b00bc11e42ab81c2092c7af81c501563dcc22f8a030aea05020c8c0e104963d7c0e280ab1ee6117c501802f028215d47be8191047b021c0448f691eea0a5ca1a419184963d7c50181c501563dcc22f80f9275e1ef20a0d3312da20e0a056c191047a3df40568f6704963d7c0de808501563dcc50180f9004600a4009829112de0aac069910301ea3c8c7b18f7702b60fe4b1091b702823de2155c23d1efa092c7af81bd010a02ac7b9806314060fd420784150e4a3dd47bc87c3066e117c1bd41919ed6092c7af80ad1ece0aac1718f6f03221362155c0ab1ee633647b580e105610646070823d1efa02b47b3824b030e59747af81bd01563dcc50180f90062004c068829d052e3dbc7b482e305ee0afc1588191080a0ffc24b8f791eea0f3c31b96b30a2508f60568f6704963d7c0de80ab1ee6280c2ba8407062615f47b580e1047a0b8c1558f6e8afb0c4c0558f73015a3d9c2ba824b1ebe0a2c7b4845d24c10c4e4b7831288db0b8c236431384963d7c0568f67047a0b8c26c8f6e847b02ac11e8f72815b0dfc01791af015908e637195ba815b15a47b780ad1ef615f42c18238847b101c11e42b181563dcc11ec24b1ebe02140de80f9140611748ec423981563dcc7be840704963d7c0de808500c6280c07c8031005e004c1898f6b01c246b4a51871d0e461c940688f690e7e1fe43e182f70322125c2f083cf1eea0cdc2e793e70706186c7bc845725e902b612580ab030e1694056829b1ae902b6b2e88dd0b321a1408a40ab85623c8c05685690156092c7af8a03047a3d9c1718f6f047202a40de81331ec24e2c7b4820d20b208da2bdc70500f508e61258f5f015608f47b382e31ede08e405685691406004c155831889b3004c18c42ab851e0a547b58f6901c2382211ec239015a02ac1258f5f00c600bc2ca8589047a528c8d68f7d1ef63dac7b482990ca203847b781c305564f5c180877f2da90ac605685690156092c7af802f0eb23d8c0db82b11ede0b8c7b391ad071a4bca158c24b1ebe1d647b181b7047202b4011802900260e2c1cb91951eee3dec069885b053a0a3c14c8f7d1ed609647b342398156092c7af8f7707fa0fec7be8f7904723d9c0a0c2e3027b4a347b740ad9eee04f41258f5f1406008c014885b02823de40568f23275e136405881b7038606f47b18f6f1ec24f047b597251ed20ac41c98f71243a1c3c3ed855908360f4474d89148ab3192432992a51ef9147e01f885b005a106c7ba83d11d350ac6791885b1df23bec7bd807b0cae1c34387877f0fb65c44158841d083617ec28f924c89b300c409e8391049602b479193af10b6115c7af80f9062f354409d40ad806204f41c8845704963d7c50180f900521d641cb839516f63d8c7bd8f71036e1494056813b1efa1cec2c387db0ff63dac2d7877c8283216c018813d072210d422b824b1ebe018c50180f9099a07141fd81411e461d641cb8b7b1ec63dec239852f0f7a462c431851b0d5a23bc2d5899a828300c409e839108ae092c7af8a0301f2050409d83170f7905061258140827b092c7af8a0301f20fd4208840b1ef23dd47bb81c50112216c09e87bd028313647af413d84963d7c208845b1ef102ae1258f5f140603e405583f50822102c7bc8f751eee0714044885b08b64762055c24b027a161438585591e4602ac7b381411ed64ebc1abc0e100f50c561c98f7a847300bc1fe8356828300bc0a0828d062902ae2ac8f23027a16143858739231e280c17282391ed602ac0a04559827a1cec3ed80290eb20e547b18f771ee214943be88131ed605042c38fc28473280c11c807685cb4c6411cc007046904f61258f5f0af63dbc2ac80a9016207140db81bd1ef23d8c7b087590222044c79182e51ece04f411c8f76827b092c7af80f908ae4ebc09e423982823dac501803100260e442b4858b04723df43b386530fb61e7c20e86190a2a265a172c29905c915661258f5f01f215622bdc24b1ebe03e40e18559827213665bd93af1e4505061258f5f00c6280c07c803109b20a34147828b1ece3dbc7b481c3010e05044b791c689c3) (q (ReplayFast.packedGroup 6 0x3dbc8da914110bd147e00c8f7b0c920a0c9198f6a850700acaf48f7c84b3014c8d3424580565b047be417380323dec0158f7d0b0e3dac0b98f770cae09643ec877f0489096614180191ef600ac7be85871ed605cc7bb865701c21d647b18259200e465443184e1a3823d7a141c0191ef600ac7be85871ed63ddc32b80e1010201a400685690b2a3d9c13c82830ef61e048ee87db046e08141038f6500a2136601a8259867a0d1412c8f7085070a0c7b4802b1efa161c7b580191ef605cc7bb86570eb23d8c009885f23a23dba141c02b1efa161c7b580191ef616547b3856902e63ddc32b91b523ba1dec122c4d9232a3d7a0b9c02b1efa161c7b5841300323dec04087591ec601a400980d304ea0a6c14b829d1ece3da47b7820d02e615a411b91dd0ef648cc42f41738eb23d8c0158f7d053a3dbc0dc82971ed2021c2c38f6b00323dec14d8f6700ca09d40708f770cae217c3bd877723ba200492483f707f60b8c7ba8f791ebe0d147c6402b80323dec0408069001a00ac2b4856d0ad63d9c7b982451ed23ddc42d83fd0c9e05cc7b28051041e00d4198833d068a3dc44708f7482e700647bd802b0ad63dcc2b68f670ad205cc05e896d047d05ce00c8f7b005615a42b58f731eee193c1fe885b0ada3d9c1228f69050602043ac8f6300260e547b88525083a179c3ec840b0efe49143e78f6a805700ac7bb40ad84fa471a015c0ad11de05cc7b980191ef6193c42d840700ce02043ac8f63121a1f543ed91c306fa0e0419b845908ba3dd47bc8f5f09c210340158724815b05cc7b985fd003202b42ce425991a63dd2056c019015905ce0b9838b02e600647bd8f770c9e1d647b184111ef2147412c852f1d9109662fe80190cc505ce00c8f7b0102004c0b98f6704b23dac079924484b305cc7b38fa50eb23d8c8d78f6f03720c947bb83fd00323dec32882a10bfa3ddc33388f911ea46120b9c0191ef6020401587591ec605cc7bc81bb04b23dbc2be8f6b01c2194428f885e8afb05cc7bc87591ec606ec20480191ef602040158069002603cc8dc858f1ed1096620480191ef602043ac8f630026351c7b5828f220505ce00c8f7b010200ac3ac8f6302e602c40dc81b51ede3d844b88cd082e700647bd808100561d647b181731ed60384328851f10be3dbc63c82588a3f019400c8f7b010201a4006877b0eee4774997823728023dd41028f65068a014401a417380323dec040802b00d2004c07991b922063da41478f6f0a3e0b8c7b68f5f02e602a228fd1b50ebe1f1c00680130afa165c8b3851e8b2f46d43af91c9041a0c1c12886110b1f25bc704457d801a004c3b0851f9ec245e424b84ab1eea100c7a7885c89b31d647b1800d10be3dbc7b6817323c111b613c83f90ade208c3ea91c323ba4ab200cc4d900323dac81d8f7710b61d647b1846d1ebe03161fc81b702ba11740628011115903160ae80c480331d647b1916d0a3e00647be451f9eee1d647b180130b0e15647b990171ee900661cc8f711eee1d647b183971ee6006480b8f79102a3dd2236cf770a3e1d647b1800d002611b40dd81b51ef23d842348f73202e50bc7ba446d8a3e11b47b583990b1e15f47bc84691029163e3ac8f63229e3dd22bec46d1ed61d647b1916d002615647be839708da3dac1cc8f710eb200647b14559881e0a44881451f801a004c4ba814a89c33d8c0dd81b5133a3de2236c46d09b30e5c7b9446d88da0e647b844798eb214947b1446d86660fe481d885b1eda019c006801302e6052c22b837b2386471c04290a4818b06dc22e80c487070fe493c43158eb23d8c1fc840f082a3dd47bc90170a3a208c7bd404b9ee63d9c1c18f65062a3df46bc830d1e46012c7bd438384f2019c42d83f513323df420784151eea3de404483370706471c8e1845906f50e0e0068013037607147b18f5f0eb2116479196a10f861c3c1bfc07b02a6052218ac2a11f523fd210bc2a11efa103c7ba84151ef20cdc044806710b60fd40068013041e085c7b28f6904ee47dc8e391c3240e0dea189cf6b0cae0384209840b1efa3dd411f820f042e3d943bc8f688437086c8cb42bfa92e10447b582bf0722252412042bf90b600cc198833d068a3dc47ba83f7048a58147b48f7d0ca62382158d3031ef10aae06a807684970034009845708ba3f3a11ec0e1001a004c384807b02a605249d7419190460c52016cf71007e01c42ac802d1eea0e9438787db0e0a1cc413c80e1001a5b4c1c984571ee223647bc84691ebe4ebc0a08f6f0ab2064409d94ab2739064605881bd0a3e3d820a0cf5f0386268209cc53d0ac902ae0dc80aa80f33c8c06f8f6300f241e4054c00d0026052203ccf5f275e03847b5828d1ece0a3c7b782e305223df42b6828b1ed246d48d487050ec616140548139000a01e2099c1bb279502ae19281f280471c2427f400d81563dcc66c800d05623d8a006c2bf02823df411e800d1ef225bc0c882ab1ece02ac7b9824b1ebe018c501802300521d64b358f231ed64a5c18987c10f86463c38782e5026601ea189c0ab1ee605047be800d1ef21d64791824b1ebe280c0318191057e25bc11e92972d42263c7ba42b1857e05047be823d12de06441258f5f140603e40db82b0828300347bc82bf12de06440558f7304963d7c50180f9003a00a400981411ed63ddc1898f63036e) (ReplayFast.packedGroup 6 0x3840098d7900960fe47be80771ed2023c14b80d300d63d7c03c886f00c220048e39231252e1c148ee800700f604d411a4079838602a47b74077806e3d9c00c8f23004a09e41fc80e10dde15a46bc8f7d06f2012c10680771ede0a7403c80a91ebe4b7c04680911ec23dd40e083371ef21b8cb11823d0b921db43e48251031a0eda054c29d002606f47b0808d28aa034a03cc0371ece083404383f900323c8c012827901c2018400680131002471c94b870523ba115c03d823502a604d403c4077806e3d9c106808707f20064791802504f20384030800d002601dc40091c7252e1c148ee845700f608d40a982e300f3052c7af407783863d7c01280e1131900de03c829b1efa00947bb865307fa0a4c7b4808705323dbc13a80c300da038400c8f23001a004c03b8f65041e02a47b980371ef20afc2b4838d02a23d7c0e1929c806f00647918061001a071c4898801006e1f4426c40a9815215a4a4a40a9861a05cc7bd4077810e018401e825f041201dc382870d0ed21dfc9c991ff01520abc1828603100101e603c8f76828b08ec7b6407980da0094150801300f23dec04080d3028a0c4c7b9830d042e08fa0a2cf7b028a0e2c7b941458ad20fd400c8f23004a195c0708013061a3df420a840f1ef23dd491b91c30f861f54387882310c601ec28a88171ec501e601280791ee605142b485831efa05ce0b980191b2e3c8a0b9c65307f2006479180e10e0a1c3c3dc87db09a9051603c8f73004a0a8400c8f2300264f547b2803d1f3a1c343bf8fff047e085c99140a984ee1f3a03cc589043616240098413264500967b580251ef6051403c8f670b12525a03ccf771ed605140378013048a01e41fe83f71efa3dd4148809101a501e67b580251ef601e49638f7c80f33dac03c80a91ed209fc7bb885b00323c8c030819b010e471c8ee8e550e4a1fec122814500de003400981731eea0244069828f1ede0b8c7af815108ae11a47e28f7882e73dac03c80a91ed209fc7bb885b00323c8c030819b010e471c8ee8e550e461dbc392879f041a05cc2e7828f0c3609441878f6e83373db40cd8f6a848b02a47b4827f00323c8c7b68f7710b63dac0a2807900c203441fa84110816104c7bc8f751efa05cc11dc989038a3d7a0b9c5cf010e1c943cf82de815302a47b54145ac723dcc0128f7b00263ddc0b98f69011e49147b3823b0cc205147be417382e63dd47b98f772c7200947bd8013048a3d9c14689432645091603c80191e4609fc8df8f6d03374acc0cd41739ee63ddc1fc80191e46216cb1c8079004a3dec030800d002602449228f6702e608ec7b482bd258e3db41478f7d1ede066c85191c323ba0e0442b845705c63f3a11dc013286e46e20b9d639002602449228f671ee600947bd86611efa3ddc0a2c28700323c8c42d94a081530a2c15a4079804a3dec9638f7d00f23d9c2ba8f7300f23d9c0128f7b258e3df4143801300de0e4c7bb8f71028a46e40b98f691ef2021c0544173802601bc8dc8f6900323c8c01f8f7710b601e47b3856907fa05cc04896d301a611a414793af047601d20b9cf7707fa216c00c8f2300263dd448a85e7066a173c28a8525076a3d8c3e482010e12054c90e41458822102c7bc8f75011202a61c98f7100323c8c37c856280f315a4009828d2c724c8a012c0250ad20a0c0128081002615b42b78f7d1ee600ae148925e804b00940378f7300323e3c7914025804a3df404080191e46004c0158f67028a46e40698f6900f246d48d48705015100ae0b98081002649141c58f731eee216c122802a82e705cc141d4971ecd091600c8f23007a0fd40068013125601dc7ba8705081a1ee47bc9207070105ce0128f7d0102006400981452372034c7b48079236a46a438280191e4602a603d815301524eba0a2c28700323c8c1fa896f0dde3dcc7bb864f09ae08347b493bb040e3d92012c08100323c8c00982911eee034c42d8413081e3dcc7ba92370f82463c012892b007a3d949ee8f67236a0512012cf7700323c8c2078f7508263dcc91b87c30e1e470c04484151ef20fd442d82910c7200947b38f9d00323c8c01e802ba2fa3d92012c0132792127a00cc01300d200647bd808100563df4122802502e63dac14882830c4e034a0b9cf77004a09142b481731ee600ac7be80191ef60204034801307f2195c2be829b01a6103c18a8f750faa0cdc7a64025848a00ac7be846d1ece164c2c680191ef603cc7b58f7702e63dcc1fc8569002600947af847910461f548e1838108ae4902012c46d1ece00647bd80f31ed63ddc32b81731ee60fe406a82450ad2019c3ac8f6300d200340db82b310461f543ec87d123861dfc1be83830702217c00883371ee23dbc4008f7500a60094b1742b3848a11b47b38f7701e63dac06a856902e63dcc00c8f7b0eb23d8c15982771f250ace0db83f900ce0acc3dc880100220df2159c1b70cae0fe43bb8811056616c40f5848128660e02236c1731ee600642368f7a848b05cc7b980191ef609147b3851f08db03cc7b58f7708f211b228fc1731ee600647bd82451ece15bc0158f7d01021d647b180690026147c2be8f6b052215647bb80d31eea0fe420a83371ef20df488d88628afb3d9c0b980191ef6020403480130afa034c0258f768afb00647bd81731ee615bc0158f7d0eb23d8c14b829d1ed2)))) (q (q (ReplayFast.packedGroup 6 0x4bba2c3c0ed014915f636688208ac7170499c416da4fa1ba20a4d6c502da483cb8c81488a3f10049d4450d839a4e640ff44eb9072138633b855289b34d448b744d7820a54f226ac0550145127e21c8437222911e630f846d8d621b9a232d5fd19c10ede2fd85f719390cae18090ef0e060caa1bfcceb1da90dc6019825504b60a5ca364357877e4b2218ac02f003a08ba189c4170cb10c3630f86e6860b188c95a42e78b864dbc36142e586a24ffa171c37108a50b7e33b9106857f078c944428d89961b520ebc699051a075c91a8be48567016c02881808557132c2f9883883af075c1464293871a5022146c69517fd075e14981d70556189414682b31d4617a42fe8671057e196c417881b0ba635ec1248c9a857f326c1548dd485674bb4ad342b183ee14ba157c2a92cda1e9c32d42ab8d2e3a8434b86990555075e34c869703ae0a3431282ae83af1a6434b82af17e61a4c2d285ad05660ac427d86e903ae569c1c684708567502c4c342b18c7218ec04085a50d320ac427a8be48563034c5f2852f01e25592157cea105574bb473f42938c5e1a5c5fb428d8cea3a92141ccc3195a105c63b4271a8ce09c4245848d1c8909feb968a4a84f3024420693bc805b00b47d78fa104be3eaa138d4671d16519c2448e4c84a339fc2698ea08497072475f423b847629d4528847b14c109160ea958a847b08f47e481651e6d08f60af81591e5d08ee11d9599148d08ee24391fa846b3bf477f94c0846717c42d385350cb220c42a9421b8e0a5c0210cd41b1289085e214971a841b17eca7e42098bf6025c265827083bb0da4228868526c9066e2fe969283231cac08e418da672575a0b9c2ed08b620a20a2c2492de905060ed8510827b0efc2f24137814202f48a6825681c35d2c26484c51cc5030e36586912bb502b62fa85ff0a721dc2054c3fb038e200203cc10522f1012e07280ac806f22944a3830b061e286a016c02d214e0994842402d84d60984840401981ce4b82009c0592c5d003631e8645081e1792003c0371ece00347af8013000e00648be8f6513163e4a00cc019005a012a01bc037002609e415b8f6a806f00347af80191e4600b47b1815b000e035401b8f6524461c3c3ed8013050a3dbc1438f7d1eee19244319258806f004c13c8218805b004c00380f51ed609dc7b4827d1efa09e47b380b3005a3dcc01b8705049647b201bc00701ea3dac009827b1ede09e47b38fd7234500b600982771ed209f47be827921fa3d9a009c00d000e035400c8f23002600dc98f83fb07fa00b47bc8f7d1ece050409e4037803200dc025c0f7000d00de00980b1001a3d7c00380d500323c8c07a8c791eee3d8c7be83fb005a056c7bc8f67251a507c7b7402d99b23dcc1fd83fd1ef23df42ca82be8027004c00380bd063200347af800701aa00647918f6f038600dc7b580f51ec6056c016941f1ecd00de00380d500323c8c030800d1ebe3dbc0e18037238e47744008705005a3d9c17182e4805b0064791802d007a3d941078007017a46b2016c00d1ebe3dbc0e180191e46018400380d5006e2004382802c806f00347af8f6f03ba3d9c17188c4805b006479182ab000d003600380191e4600b407a8f6302ce0032012c51d09d5003601680a9001a3d9ca4b86b3006d0036003802d01ea3d8c054800d1ee611a47bb8525290e00941c68c02804b001c01680f51ec63ddc054800d1ee6149423494871ef2009422b80d500323c8c03085690a1a3dd40998233170d003601287b9000e00b407a8f631eee02a422b80d500323c8c00683f927a25a841c08f7d1eea15a42b78f7b2e163da413f871f037626241584037804a1ee4003802d0152115c05e94970ad24fac2328f7313460e02012c705004900b600c8007001a03dc9048f6c804b0064791800701aa0034009837e801f12042438db4800f009407080071ee6003c0168411028a3de2016c0191e46030c9d780071ee600647918025006e3d9c00780c31ebe070c7b7804b002606f47b0808d00de07147bc91331efa26a47bb93a31ed206dc01680790e0a1c348d4877f249246d49c781371eda15a4b69928b1cba275c7ba83ed276e0bcc70c40c3805a02a6006801302a101e600c8f2306ae0092016c0071ee60e3403c8f6f001e3ddc02580071ee601bc00c8f23004a00dc7b380e1002602a47af81bd038a3d847bc808d22664ebc7be89a900f63dec1c9802c815301e47b784571eee012c0038f73004a038400c8f2308d23de448585190a1a08f47ba87d5083206449db4079801e001c7b981c3038e1382007cf770096001c7b9806f004a00dc7b3827900323c8c070800d002602a47b4808f00f23dc401f807724622804382870d0112003c2b491a90fe61dfc7ba96d3046a102c9d180d31ede0a5c1718f7d1eda3d7c9c7814924120c2c906407981523da4047804b000e3dcc0378025006e3d9c13c80191e460384030801300f2471c0448f750816034c14b8f7d018615a450040c3800e3dcc01b8f67072623bc2b68f7a8153012c01280371ece09e400c8f2301c2018404391c700f30064791823d004901de01f8f9c80973ddc1738f79004a00dc7b3827901c20064791804b02823dbc0038f7300de0ff41fb8f7d1eea0244899404b800e3dcc006801302a211a41738f78800f3ddc1bc8025006e3d9c13c80191e46) (ReplayFast.packedGroup 6 0x12fc2be4f7d80de01b42a1862f29913deea14868526a53de6095936a9eef14d42d385529eeb1a3c85948dd8d321a6c492459f8d0e1a0c344859f2b0a23727b9c06900d606027b8c5df0bca0a5c9ec4971852a25c27b7c3670abd083e2a0820f0ac13db6ad48c8d08fa31fa728c3d5108120768c3881d1ca13dae04694b09ed30ff4204840321d13d9e082942e9ecb129c206962686970d2c09d41338a3a04ca7b1c18b23dd3d868328faf033e411a203c40707013d7e34786911cd5252634c89489e9f0aa454742718b5a2eea11dc27104753d3622d845d21c1114609184509e93065c08a4f3d884e36da21cc459204510de3458439086e00d279bc48717bd3cbe6a18dff0602368a795c6e70a252bfe57f8b0f08fa2c02794c47d090e2f9a791cbaf08fa2ec277fcc2116ee0aa45de4efd867e0d9cb4983c89df70ff4329841c9df314c40e785288bff112c8984539897a14e42ff8f489de3573c2984eeb8d9612f4b984ed5819e0f1a760c4c32a593af60fb80f69b4f1b1c3668da6862f057c18b44df89be3d52527c47d149d3a9634691f29d47103cb434e9ba25e576273fc08f29393956042923a9333116c409413387ee039c0999252931726644c58ae69c9f1714a1d4e45955216a45514e0f80a60dda6eac43108e50c7e0c38dd5063e1a14b63831a863f061c18f82952e79382670784c9098e2c3a6eac0f1039a07fa18fc0f1039a07fc07881cd00d235d406989ab063d35d61e18d749b2f025c7c44d819b02365c50b847d1411365e23f848b1a4536065038d05090a344a6bccf29000d35d627784b29aa311a41ce411f8e0e464c08f4d478dce59ac3744d25a27e204a66cc08704ee471a3accb871722121c5c047458eb21d12669c66b07de03bc63c4cd1a4864f0a65fc45908b640aa648c6830d0e166a63cc3ef28d20faa5bdcb7b1c6e17ec6594b7b8bf217dc63b4ac1997e32cc2f78eda94c717e4528c5f716c91bde29886f70a51292e2fb8fd4948f103c9f74a1b8be6214a501d71b0d0a4d62500c69d09a245824fcc5f11fa920de0c5898c904f05c40fe467b8d1e20da17dc78d0fd60bec33d882693d307540cb40c383161b34061851b09b11e2e180878b131926a630e950e932b0d9c96549818b6e50c24a7c5290a6213344d448bd929e24d44c088bd132a279e18084a29353077c3b049a5860239724d1cf3102be3f2a4d0c15d1e55267619491f523e1266e56b84bf1a9d128e264818b084a128cb6e49999582262e4c58afd061e2b0a4cbc4c529f1263e180924c931b0c04b6e498b860e0c0456a47938d5a10c4a0c84ed0f252626ba684c909822bc24c3cbc90be22f324bed4bb1bc925ee21884fd29161ac43c949758dd2074c0b642859ff6419c0aa902085030a14140908a8f9f1f3c6f28b3f03c629c24abc1d32615254e4a9895692e31a0c344967a8e6f5b7417c88130e6e46d24b7c10d261925b6a3d92ff0a5d252634d86951a4904a66758ebc8247048c0948034902b06d440a49478bea55ca2cbc1b50b2d05260818148818b039c062490d81ce24321ddc3bb2e9d25162f8914a9287021cb86494187fe509a497c3d310d524b61fc92b683af14540eb455981221562495c5432e29245606b92dc922705ac8dd491180725c02485c1592d5923be22c96aa91b30674b4f48d188525c12456c5eb2bcd229636394f690df01a4b3c485d8d9253821f1c4c507c5216e36490fe90af059c8ef483b86d24e0241ac4bb209920cea25962890631464861482581da4caa122c4ab0489205e02d9168902b0364ba94813837a5bb2408c2612ddd203e14b85dd04b90e2e313838b2a111f661b383ea8f9f1f3c0f281eb15ed1f3ea6a8a328f971a3c79347c38d9a52e23e0c4fd291a53a49a547b786021e023d3c7890d024552269c4d30f2d1e6e8eb96dc8a0314049724799874a4a2c1d1479783d21d82189c5f306251e0616189648efb0d74226477b897e062caba47798d660e34a6747778c0a0c723b8c68d295d1d9e3d595c88ecb17d441c47638b8219aa3b0d6fb294d1d7e2de912a8eb73aec0c58b5a8eb31d64774860d1dd91d6630086051dc91d167758ef30bfe3bc2113c20704d6010c113473f8bd617e46304739a5f612ca139c09709964404139472386ce4d9238fce4f0916298a38dc5e50bbe1c0e14b86448df3181411946f7ae5619aa2c9c593125e3e12377c475020611ba36cd48d07264dea2bbc6052786203c2bb467da0a640640ad8f4a85330a6411f46618316078c180916f26765b7232dc68126ed1966a5b88028c77062cb6e45d38a6a0b9221fc63b16ce11ec244843f0ba64dd42e189f68ba7170c647443f891213042d285d305e6279c2de89f9087e27a22e9d26d0be211ec24485a513e20bcc2de91231922174c64c46479e0e49ca31dcb77090e2d9a31cc6cd189d188e36682c31075174e30286c709821a442e9461b899a42c230cc5fd0ca640e4376443f8d4a14d42f886910d9a0b0c4299731087e1bd22e9c821133e21942e9461189fa180e21893528bcf1b1c8e745d38a3242c22e7c04506aa1edc04d413d827a1a14b6445cd898e474a2d8c3f9276116be0db81ee8b2f0584b2c45958a6a1a8c33e41378a7a04f409c925d0422015c09b45838b065b022c9c093125e4054135901a8b1f007c017812e8b1b0a6495f4589817a)) (q (ReplayFast.packedGroup 6 0x4406215971e962b12f458a46278176560a2ccc6270b3143fe24690fd8902275a225c44b0d1543d68ce8302a1d310ac345504d8a8e114a4bec68d0dba219443688210f560c9c5d8848112f93ca6794904ca1c356cc72d504d97a612045eb4547825a41322a2c5470d0a151486ac123089d2b7656e84db15bd433633580ef0771430e57085a1162942ceaf28328a14b0204840c5a50ded1c7e38f847d090a294a83cc4150522034a82cc6cd2a4529ce82c8e89090a29ca82cc48d0902297a827c48b17b109ce2fd8272a09b049401a5039a0722fa27cec7ef1f393d8e25f8f62a077121423e8a48a07312144ee5033ab760ac2817c5f30b4140ae3638928a04730042438bd8925724ac80dd4a32935405eba484c9167540563648c0ca01f532ca9295c8886710cc4ce4fff820a04ba7fac6550c96552a17dc30f2cca13440c582fb10c93f5e9268fcfa89a474a7e4d1dd236920f609a82c3061e20f44b24829861e43dc8eb8fc9105120f63c2883d0f1a3f262668fc92db93f2e3b0878b099a3f260c3947c9f8b062c25f8fc4812b0aa404a4fc590a6475c41546338d4220848e9878510ca133417582ed0dba08c409885fd1d3518c6318863301a53f0e31893f708164c5a252c24909493ed626787ec9f6707a411ac09704693eae347895a9f53142c0b645d78316109c2eb44a5875e109c0c594d309493e962628ea48fdf13ec45445d78fde175a24dc49b2665222618688890dc93e86b7e86e69f3b29dc069432b85520caa7b0c2a91ec13e3e05e91209f1b1abc31786ec9f13072c0a74f7d817e033c0fc4f739ee63df41ea83d31f653df686583db1f693dce7db90d507ae43327b5c4cf0ff91e0618081eb22c61e02034c06927f939fe0348e7e9e9b01a47b5443780d210da228c06908a1205e03488169a8f01a46a3412380d2048a37bc0690ded127e034849e84f301a413c4f3580d251e24cec0692b612646034961a860b01a4182401380d2004a4c2c069209d25fe034915a92ab01a49a6494b80d24d1a49fc0692cd524f6034962e926b01a4b06493180d2457a33cc0690cf1249603493be923f01a49d1491980d24f02480c069265923f6034913291ef01a488a40d380d2034a01ac069006923b603490f491d307a4a2c4357a8b2077cb34421f8c3e0efc1ab9429043e19fc472c2950619222e30f879d0dca1a0433f84b127165a422ecc61f09e2222c2ec879d0d025a449c596c691bb0844b4848db8d061a1c162830d22a25a42466cc79119a028246ac5290a620ee407684dd18f2233601091389193150cb31479b83161e6a461c2c306021a6cb3f847d05da122c39b48bf8d363a9245ec2c3206522264448295043e2274b714889a5922224b48481d875e207245cc67f0619227e0179500913b1a04b138f6525a1226e053908300ae04e22ecc4f10d0a19fc25785d91115225e345889380d249a2447c4f10a51222e27886e4911315244f7419b848e066a442c62f2319220625f957490f31b2c887436186c211320a5c10302951dee91e814a8c8f0ccc1aa43a187a61282065c4cf0ef503267a0815f201d02e6792815f0b2501b607f806c80df0fe41bd406d892e063a035c68908a501a67c6806911da01ac2de88fc80d71adc06582f500d901a67c6864711fa16941d085c511d214d445f88f7019202e415e80cb10f201bc034806b0f4620141ce834f29250e8632383a10b8623f21d0c64711fa01bc03483a106d2032c7f2887911aa11fc46d4647819621e432394370d2e23dc2d586b9109a1eac45f806b919a01ac03482a91e6a5162323c647110201bc03483a10b8223a2440c647019621e447483690916235243fc3012c9a43ba323c64700de01a41ce4647869e550445f45a18d9659da224cf4d205d0ab61a7937a8407191c19740cb9186032c466806f00d601a41d185a5040605f40ef88c91cb9080e16b806c819723f4179806c818f17dc29a913a80db01bc034839d01960ab4036889d08922224101888b0d320d3c1b48365111e2214a768893018e3e247be889b112e16b488240c7855a01b4065889d08922224101888b113e031c43f4203a5764b9c2d08f8b110a0d3cb41889280db080c7b9812b00da22f4440406d9ee604ac22488cd123e50fc03683011279220622480cb12fe04ac7b94449855a032c466806f00d601a4440889d11ba23947b98183022e077c45c84c9089210942118991130a13b4238444988920ca23eec53512a9112603780690f461f74224834f073923960658881055a2274101c2031f1d237649883011295220615688cd090e2374472888110fd2396472890108fa222a480d3ad09ea133444f890110c1237624388e5087a11f445ec06900d6060c466806f11ba22f423889192d1522f646688bd124a2466180893e917b133417f81df25b613b445e8761123123760ef88cd00de01a47ce83290f4a211c35c899d1cba2374b4584f512693e762d283a29f270c041944f8f80d601a40c14b3d837607ba480c5a51f19031e46680c9018e0c2c190806c855b054c06380b903f201ac034821880db01ac036845d204101b6037806d00d62cf2065d1231202230c46686c50b7a171406480c7064223dc065864501720af4185806f00da01a485790c9217e3d5484882a5055a528259ecb3d20553e36037806907453e262dd940e9f0b) (q (ReplayFast.packedGroup 6 0x223c75b4a9b95363712527ca4f1c96122c52f4b519d0e121c2468a068a832d442a08d0896a3121c2408d0496372d442d48b4a95ff522457f84cb097e380a584cb0916362a5a705c4b916092c6e25e8a9c9613132c25f8bc4835f2c6c0d78b08962b2c5458e84c716152c5626484cb1c152bfea448b1515fd29668db8a58a3f72a842658bc8a3f3346c2428a0e9a4334842428a14a3ef30142408beca04716b4811512182e6302a881d2db268248d2859ce6908fa3a3a706c6990d3634826a3c9c1099628fa58fd02102be3d5252cce0d09962c7a3bec36507e5048e227877d0245159e0f188a48a0f141c93b454188fa3462236c5a914b105ce0b9912108da150404085a525da14a429895690f3213ec07892271296034c22786670d020a3c6a3446da24211b497685a52ad205cc881879888db44c489090b308da02f405d807d0ec603d418c8f290b4a1ac437483a308d2159c0be446da24211b47944567824e04842b3822b227111b604085a508da4acc335446dae32252c23650e18d9a1b245d250cdaa0a4382859c173224247dc8668e332356405c34691d90d9a47e436a8b810f5611f485982ff25b62e0a881c0810b4a19ac905919d220547e63668301225f44bc36a50cd8b4a43328fbc1732235347634b8d1c9d0f28342458d0884a309442688e86a3eb1a1c16282c723db24c49b251d9974216a45d151218b4a05cc89d866a9b7b36f42458a30963706bc58d49c393864932883c3f32da655122a0c1730a8244847f69106a3572edc2d48bb88a8302042d28540a35334c42438d0ca29710c49c384af261e53a423850f586d60d7449a4fbd8d660e3421486ef26b53b06344972699f3476426284cb19f138466d48b23098e2c426d4c4c9099638422cfcda90992131c5744599940e13244d84387a35634242628ac682e705cc2d2859f070e0e2c29885990c4a402c96286668b3314c42d2859906050e1e04085a506ca56bc1f991e3073e0e1c8a1842b26ce04b449a80a10b16544a2cfc173202e452c0b94143810216941c684310b3e539c0a18fbc87173b045e384c5152d05ce0b990f5010246a41c590350b4a59bc3148f2901a648fc3354a9b9536315261bd1ed186617ac61b51ed8bde17e469b4a9b9a9605146df497d86a20f9a39fc73f2a3237b20b9c5a52b1a05ca319c05b006905ce4be8ab92c962aac548869b0d1a16944c58a9310420b0c3c288650c6605cc54d497d8b4a563418191ed0b4a25f429885998b32455c095858892fb0a84346897d177e30245bc8bab1e4e17e42f78edc92fb0a84b2591ed0d2a4894b3785fd12fa47d495d8e32a3db47b418151f58d1a1a549128928a3e711f45f851eda14a4674b1c8f29010216941c6956501e6440c92286290b39477e35b8758a3bb07a43e14ab9957254fa8eccac509862b328e8c4cd0ec146c6aa38b3e8b334dac29885291df2113c9ad922121f21a043428598a2c3566c64085ef1ccd457e8af8cf309962b1a8afc4c9098e2b1280bd1610992457a149c6b30525396eba490171cb5452e2d290a5229621ce8d8887317ad452e1b295af26fa452a0a1c14313394336331862d0cd6455c15a852d2cd243328e7caa309962f2a68ec6990d363472750c4bd09863a828e2c30b118d388e21788f6961b388c58684bd1669388e26584bf1c45470627891c08ceb19d4ae9475b8eb636928e0c9570dd133de26584bf19ed2cc662e8ded0492354a583cb31097a2c1a8dfcc5d1bda05146a951bd897e38728ddc30b2b9250449c251b986164e128dbc4c9098e2c328dac4c9155546a6a79822b2a66017c040853b0d6646a43458435130946c626484c1153d1b7691286dca35f13242608b44894b0b0c25251ab899254528d4c0810b4a167c1c78934a34b040c8205007a00e4b8c37251a3a2a24666b4992a9232f18d41e35195abea04ba8c9cf9d09f214a28c7ca95172a062c5d94cb9a2061e6265bccb70b5643ca65bccb71971355636686c91aa9463627e9310996f17a42fa8cb6a30b1b1c3648eeea1ab23b486a517d954e16ac551517586ce1f64965914ba2860e6a8a3d14b248e18048a3517197b616ac5ef516da70a491c36e5169a2ce16ac5ed847d17d5459e5ef847d17d9458e8b18bd3090a27528b1c47d0916275a8b0cbc109962a628afc4c7152d3b8e79b85ab1dc53cde79b8c04a29f453c5dd42b9819a02ec15c515b93be16ac4f0514f8b562ee28a5cc1d0b5630528a3c5ab18353b8e88c8c0299733b8c2f78cb8a283580c5bc513f9efa14b22a0c3692d02596c3428541209944eeb1c9212a27302042d2893112aa157a2b3c0810b4a159cb288930a26344c45eb848d13a944c624395ac88a30da42284d659ac212046b2400f801e372423e8db89f4f556c243955e962f538c58b4a6f86ce4b2c44894c5045a0fcc05091cb1f4d270e4e181e303d229ba228c5a52cb602042af86850a82114281dc0bf019e07fa669c6632262334a6b8cd71090a288a723d03b2d2e391a899c9c1147e025c4fb4b09898e2c22898c5fd26f144be3d590b2a24344842d4959d091a277a890c9dd091a300288dd0230b52567488cc48717b544560198021045d44268848c12a20f441c889cbe909023002883d59d0902441a887d47d081a4402884c5a91835441e2d48bea92d34f641e385e284ff09fc2d4896913b9) (ReplayFast.packedGroup 6 0x211440288c305f24b9c1a7918725ce4aec1ae8e33227e2c1c41042f982860be48b484851735230e34d81430d722114246848511861b240a192bb1c662bc47148e2095e31a6c9da910491871b246468a49164e17bca9184bf11864dec73e42f9891a121434d81430d1a1ae442288050f1a2bc45a092e7069e461c17c4af19b924aec6d78ae115e126ee3648a490bd644141a7937b13763a9426284bf14c926ee4df8481137545a634d86b910861e0c161830105da057472e516396e6416643f8ba49dcf312c7018d9c9be72e04b7c8a9099d333a44224a2f83c628ba6adca951aa75be45d74d4995ae2b846a44ce98d921a3454a8bb51ab62d8a598c5ef2df12bce1b1893485f32bcc6a98b31237e0b0c17c82fd1be60bfc0c3818b1bae5b1c27886810dd12d3e6748cf095032d3c54090231dcd39066aa8ea4961729045858e409d8317bc2f48c629a9717a441c4a9b8bde17b4629449b90361e3462a8a9b1a96092482c933309360e9c8c643858d063b041c2893499ff17b467f515b8d92457c410914f8bde17b46155147829e5b640e5852c9df74dec5054e0b889a0fac7c185289b5733dc56285a11595356e2f7974096831b2462b8aed1b96548c57084bf1b564df46e34b039ab6312a57cce0b1605288e4fb9447144528be57c81eb168127064e094db145e3782171c68905c503a60748efa9023035c40842df8cde0b7a012c3fb00492cee0738b3a962f039c58b45b181be16c279ec6831e7944862db956a852716dc1494f7783a6065a2ffc5f11eed0d061a085fea21f0a3c88f4f5f8d1a3d7a856c42d2b5513ae34784ea89b31b3426c504f8d8e4932470c3f711c11bc603086f0841b132c106503980c6462a2cac68f0b290b7e36782de9ac30394856401983760062012c1bb00492cee1fc92b8962f06ecb8743e38bf60f8a4e0caf3138207ac59d4b13962e121c2408b12943f358423e848b143d358650e84851ac12c2e5858cfd2047078c85549c59482132c4e25015a2020f240679357221d3cf634491c12d8d3a061a1805d06ed31ee63d8a589acf254c2fc8950933b0dac22648d188524d6c468812513391e3e2988e810a523df491046f582861e3c68844418d1a14dc88284410de934466b38d109d53397c2628b1c9b0f2b9c25f8d86968b3aa425c84bf168927ce25f89f29d1312fc7524d079a0e132425d8aca9a0f341c25f8ac69cf71a24ad582e29ce72b3c25f8d2892eb10ac27889752d8d392e57984bf1bad2ab655684bf1889388645f8d2e85c70b142a382e31269380e15483272b92586224dc2c3288e092417e849b1b6d148e878852328b136d66da96f915d931ee0a1915f162a167c63d8e109b333cf46da4cb789e24e6cb344bf997f22ccc25e8b0a97f312fc2658e20968f3a9434c869b2aaa123450448c382860d3c1b2855319f238a434d91051133551c8d884cb1c590dae1b5835d0a8e23b422745538d1a20e475288070ce21a6434d85531a350e26226838908a911461c686b308521bbc9b04389885a151a134cb750b562dc20b9cd990b52364a0a1c173071216ac0a188c3171505ce44c8143071216b45c4414382e6050c1348fed08a20e242d69112949343fc6004451828609a41c485ad0d1a05cc7bc812b1fda30345f48bf52706109c5e491bb222105ce1c48173028609a42d68c0b1f7a40e20a1c269071216b480a82690712408c2288269071216b45a38a4917b212ec23e8bf502862fa2524c269071216b48278a48968f09a41c485ad17b2303423e91ad176d292652484c913811146890826984d240d4228426988a209a472546438526559cab54451871216ac0b98269180612348ad845102e609a477145059cee35ac6e29447191109a665b8899071216ac0b985a50a0a230c8be8c1522e21b24b7c8865229e45a413491472996306a282c3890b5605cc2d291630a0a45c424589de8a0b4bb4321438987122fe40b98e031fda47da1c4c38902e62e3a1c4ce8917f23fb474481730cea2fe42d286b7118609a4b7988c302e632dc8b8914f22fa13245a34269a2060e2428283a302de09a25a3c68d168e1b2442990f702e6308c185916c9acf39cc73d8c85028a359a744cbf91d1205cc35b96f3118604ac7bc9383089e10848db91bb899a14a28dbc173179a2d1c346911117f53a260b98899118645a270bce890986385a321d56b071a190caea4bf9a36e22645fc4cb782e632dca628cbca36f2fe40b989e10d6e5bcc7de848517d934ae25f8d2a9bef37bc2d48df6a27f13b4982913f07913c8e0a696c31d6f10bc2274e959d1e16a474a4e81a6f64df4b5e972106ba0f22682ce8126fa385a541ca8314f92fe60b98bdf0916278250acd1109162852461c56902e61a347258d05298a32f475b8bf9202e1b543ca8f2311862e045ee8b67288e2e62461c68d0daa1e54380847d1706230c5cd4eb78b4a3ada682ce4b1a0a16b45fc8c0d17b22a845c48bb7099211f48d6cbe916de1a6c34682a9118e46ec17f92db182534160b98d05154e13245ef4d0582e6392c6828b8f0ad21a345dd8ed90daa1c043ca8bdf11862e9a725c5a51c963adc7945185aaf62d9a75bd56b05263a1e14d820f2359392e8118e0382e63cda5a3c17318392c6e58d85ab168d2c1e58384cb237934265b39459175d2fe636586c92c96223c5fc4d05a30a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a9417c84d9163212fc24d852885f3050c24c869b0d92062440e8979136e458475289bd03121a6c24c81430d72211440d881d136e458429b9105069e0be442190f70f1a14148dc8d10937b14c429481df09e2397418097468a0b050c34d86b90a0a21124ddcc8908fa326226cc69b1cda13641859385216526de4bc812b26d623524dac5ef288e2b6c45f49799e5222b60959382903b062445693f9103a17bc2f6955f08fa31aa40ec18912f222b49fc87c1103925e60a186c912f226ce7d38e05117d25e61d888ad8d36050c35c88450d92062471988ad12f2405c4914979900a1b24b7c8978915b1b240a1812b2a6a22b24bcc47d12f22c024d8ce6d08fa3a4a4bcd73f1651252e34d81430d9232f475249238286557c752490983422ac2461d38b0dd522b67bc8b07028638cc752488186de2176115822d00d120760a186c90d6e22fc57f888f18f51686a6283670fb20fccb6991e3073913664bc8531201e3be40ef81f71cda252ca66449b89e2394a24cc69b0936126426c81430d72168442247cf89762bba2d0ca951d821b246a944d98312050c7bc812b09b211541b7868d0d7221144238d490b423e145708dac8b432ba42d08aee8933126424d87c18b8219ac905875da2ae14c224dc75d1b96126c23e8dba85f30be4669475d8bd6126c364869b02861ae44228baf08fa36d217cc3eb07e6478c17c4673ada60e722ccd5c71b31126e0c4812b08aa3de434d834f0d92050c8828e4b093513662f78a9b121212861b78a03215a388c229449b8e7e3a9224cc69b0286114667486b887634fe40c442f9873a16ecb69418983120be450984850916347c68792bb25ce3ef467e8f8b069e34f4a768d3685f306240a1869b05f228cc35c8843109a43dc3d58451076229342438a7125da2a2c855944d294d0ec6228818905f21a6c0a186b9108a2014423868d25760ec47c58a7a88a31a6c0c4814305f21ae44228805108e1a3452e8e49090229c44f98a41076229ec1b4937b089a299c342902f2d022a1a1d8ca410bee29044e285a109d60ab453342f98312050c245848d05f20ec46df8b1d1cbe078c72e82ff06164b6c73b43b185f212340c483b108a24b9c1a792ed0d36050c35c884d0f564aec7de8f8b16162a04a768b4920463b72228c69b02861ae442687ab0f9e2cfc85592bb1da238b43e084cb2aba556c45f43b183124aec7de92e71b6237d47c5834f29da37b217cc4850312050c6e691691ae506260a186b705f206241d88d8116a21144507859909362d4435b8d810bd217b450a84991409126e3b892ed143111460c482f90762281c5a886b71b02050c97688ad14310ec617c81890d92050c1d8849b042e28142f689b109963a9434b8a1106d2114224dc3b105f20624364814314121a641b4937b089a282c34296811a4217a474489b087630be40c48143141e126c4d883b10d2e1a545088a1925da28342628451069e19ea24dc2f90312283c0a18a090d3226c41d8c5eb0d924414752834f097e3bea0c4c2f902861adc24581891b02337c5638b5103c60ec42f585e90bda342c50a8cf309331704b9d917487631b241d88d0725da13b42188d152a22126468643b18d1a1dc492695c31a29062624282f903120ec47c584850d1a2b240f1935f06d2045c9bd844d1a2e1a1425f96811a4217a426c8ccc87633e2c6704189891a121417c8143103a062424d92e7069e4bb434692bb1f7a350435c9105108a2b3c5708cfa831312342428ac91a32078c0c484cb097e33d49be8d16831347e42f589230d921a342a98ea510422164926834f0ce634744a487a30e961fc417f937b08aa14a4abe832f2016345c08b84cd0bfa09ec690888109420ec40d8885d03121d7240ecce119ca339c97392ed25763ef41a7835d19ba2d3c89f881d19c512668f8884321ee211440d860d2a06547418e83a709324c14a72449b9a5e34642f58fbd25ce571469842f98d92050c34d82f90936230c35c88450f1a272c2f794471d4a26d426489b2936b1e34a238a1c9187126c4da82f9145213244f585ef1163050c34d86c91d49126e0a182f9093622c4461848b02861a6c35c884321ee211497685052376529a282c78d0a09230e245848d17ad22c68b48a1e8937123424582f90d361b240a186b7145636e462a85ef0d723a9424d88450b3e36ec40d92ed0fb253146e283a72a0636f224dc1430d361ae424d884485f30be44588f8b0d36050c35c8845108e1b24346836926f6230c2f788bf089a4d7c084842d136e0fc44d7c8f71405230e34d81430d72211434689af13e22b8424089ed1c1627d2458c2f90d36050c45886b9108a20143c688c3085211341a791871445230e17c81430d3626ec36488c30bde22fc4de89f386ca382a4dec6b9108e21143468d47220a0d3c9bd89b7936e2b8425f8a3a936f26f42d089b691871a6c35c88450d921a344d789f715c217ac4f688bf26fa27ca458c9d105f30be47c5848505f2230c0a1869b0d7221343d58845108e1b24346935f06d211349bd8685021210b49b28b270bde3a9445881e315c212fca2c8d04916322c459288f70b42280c5804b278d92322c5598c95097e352a578cb27097e39f2461c2f9090a1b240a18f8b0d361a3462b8369089a4dec3428dc726ca373c35c884715da12fc3b242f98d361b240a1868d0d72) (ReplayFast.packedGroup 6 0x115422685291de23be487c45d1945a12146e345059c2a121451f44f788fa372a24dc49b099612f455a449b955e12fc63644418882132c25e8ade8883356425f8ad88773126c6d684bf15d10ec654e84bb15310d5e57584bf1b6d0ac61dc8528842f2d2c0c58eae83af12fc25e8b0483272a7c25f8bf28313085c5c685050882075c10b835703121a641d8836707e613dc68384ed28320ac4050801d032511060eb82170762457a0ebc3570d32075c9768505042e1bcc3648143298a350422041d7842e1bcc32183570d320ec428286c902861a348ad883f1d4a1dc4417881f0cea075c6a08cf1187a44842fe957683af19c491a888f0bfa075c2e883af0c3233741d78ce28d3314141d882170d3216848af469986ae1b2410b81430d1a1bccaa68ea50d261a644a495570cea30bc4638fdb2aed1bce1ab87c10a090ec61d885048c8717a467f4619928e30aa2f6ccf7158a12f456545058286062410b83570a0a17b430c92ed0de61b4c364864323e11bce68a84c915a918660c4821706ae14142f686d30d92050c30c89490d72190e6f988448c33223c68345ed8da6050c3468f79025611541a78e73230e201c9c18daa8b97479c298429b85361b9a282c357042e050c28292ed0b9634ec61b87708b970d5c9768217028617ac3b88b928a0b141410b85cb1a3611f468545cb8d92085c0a185eb1d4a1a645c14505831204ac22a834f1fda1b2410b8143186e154a275cacd097e349a1abc2170d6e1d642758356888355347524357842e33e41ab821723bd0d5e1ab82170d9206240a1812b229e3a9422093632aad11069b18ea5129207742204357842e33e41ab406b80d60b721abc2170d6e0d5c3ac44c192be30c21abc143042e1b241ab8ea503123fb434c82171705110ea8d8d0a88831a3441c88470d721a64349883f0dfe21643ff95551c1a33d45648417062607a44cb937305fe18621abc5eb0bda33ea10bc189042e110c1ab844109422f742648aa488830d5c10b8189162a3de45fc43578982110c10b869b0312050c2e586b9108a21343c687ab06ae128428286430de611047018ee70dea592cb7c8eef21de098c8fe46f3888613041ab92ed0b41190e250869b02861ae4422878d1576320c3218c4b131a061c0c5955108fa506464943578d36172c0a186b9108e130410b868d0a0a32f441c87710d9a368434d8cbd0d1a050c35c884710722dcc366884d0f5636741ab891c8c871a342be8c4a8b97085c630869b02861a3435c88470a0a37ec6aa87648a0b110c3e084c18886085c0c485051132128475484c109922cfa282c21708861a6c0c481430b96190c35c8845109a1e343d584a10a0a22fc39f8d8919520c0437990ee8e7f121c5ee44a187e21282321c5cb042e06244b084431bca12842438dbe894304ac25045cb842e1a6c0a185cb0d722114426878d0f56141445f8b032ab60c048778329064e07a41318aba8b97085c34d814318c258947204443842e1a6c0c481430d1a110c35c8845109a1e343d585cb169232bc3218d91060243bc2be86f384c60c9a321c4c9097e399c7bc8eac8b97085c2e5869b0886050c35c884d0f5621143c6880503121cfc37986430e822f7425d84c908822ccc57184f106024d0c1944741825611541a790590aad1cfe34d81430d7221343d5884321ee21143c685f915723b646258301131a403c194818b1982077cb348c9e8de7085c0a18505117d190e55d84c9097e320c7bc8c9e8b97110c10b8c0d0d36050c35c884d0f56210c3c188450f1a190c2e59543092e1bcc1618301131a43bcb3f832905da45940d080ff1576063c43f874123d63f22379cae3098a3622321c1430bf22ae46548c4b0c4707a44d245cb8d36050c35c884d0f5621143c6916327c114163668ba48887085c6f6873f08861a6c0c48143115a36fc57b84c91c8113ae45681888887085c6d8869b0286110c6df84c706a2114635c8845108e20142754443842e36c434d818902863de46ec849b1d49110634d821702861ae442687ab10861e0c87b88450f1a06240a98ae316ae262c161898d21de587c7c894a723fa0bb413b80e508121bca17cc36928a1085e34d845102861ae442687ab08860be40c48441042e14142e58623090e2db2311cab118fe310c0f48f928b971a6c35c88450f1a1b244da444188a2110c17c86c90d3606240a185051fda110475285eb0bde258c8b044418d361ae4422878d10861b2472d8adb05860c044c694470882242472e45378d3614da228c1430d36062417c84430a0a11422d9c4c90f9d14de4c48ea48a0b14c4b9d852903ee23341dc44998b6e190a221c2f90932110c282894a8887126417c81891fda1a6c0a1868d09b2206c22186b9108a211c40e85370d36050c35c884d0f56210c87b88450d921a3445f89230bde17b4aa98c6d2996572421285fd0c1a172c1508623189216cc332481d8d36050c35c8845108e1b243468e33117e14dea4485371781110e0c482f91fda167c221481b89da452a29bc5ed218514160c48fed25da31ea26cc4f511521ac427a816c8937132c25e8aee89330be4364818902863fb44d94443953622c217cc81d0b421a6c0a186b9108a1b2417c847d08862ca45988c8e88871b242f5910508863a9217cc4990286062440e8979136e1a6c35c884d0f56210c87b86c922c2)) (q (ReplayFast.packedGroup 6 0x3b222a0c6cb0d9a281417e94ef1afd003e68e90cd001e15047308f6d160223a209ec98d027a43ba578cc470bea364a56fc6cd11d3359423e84871add0bf636686cb13f631146a78adf11d235ea12fd389082e0bf412f9372959b1a5c34d91a894f337dc2d685ab1bd529ce76185f5194d299671484412a5d288e36586cd1ada12046bd41739b1e05ca282cea5117e1a5c66a42bf8ba227b468e8a230a0a35c45838ea5163629e42428dcb0d1a121415f83011a35288e68e85d113da288c7528a4988820ee2511c5ad1446121474a45d18d961b3451084851ad9110624d8b0d08822c042f645239492347453985f10b5a1ae4422884b1086213437f87830f56148ca9b85d10d962a6a291c52315361b2c36689fb14423114ab08d7a8a471a34ba28523098a3e145788a650f6e349a291cb1b159a12e455a852316692b365788acd0f6e26fa444c61f11112c06180959e95632ac425d8ab495ef1a34acf866f118d26f652681e914f526de4db89bc938b27142fa85f91bdd271663185f118b924e60f581e3168520f641e8b2c88430b0c350868f0daa474c7ea8795099a1084a8396dc91472714451893894ff313c4fe8781192d28c653f8d391b2a1e0474849c98c3a270e2a194ea8de717dc2fc8c6e827b091c0c3813c8a2f0c6c4e48d410aa2270ca97952b088233e437985170b52075c8b48a6493871a3475285a91386378c2468a30945328a455781eb16852bceb048668950753d4b58460d9ebe0624560956f1db638dc7358ed71a723b84541860d098e1a944944aef9c7217ec65a4aeb876e3872574c5f70bf2314a573c6c7132d2b86347972e955f28d45148afa828b06246fe8cef028a1804350907a9503587cadf87a30bfa1e34a1e969294770aa44a391fd2b92181466a487f8d8e17d4154882123fa5d1a42dcdfd10b6319204ac0951dbe3bcc347887e812b24ec6d380951dc22abc663409590fe1a3c51d8d95196637c404a886c90ff24ec1bf8da715022b8441088390daa1a743c287a310ca201c3ca89292786330c6ff8d431b4659fc43f856d271106be430831d099a17f47bd81af0c0a2962571c4cd0bfa3dea570c6c71bf23ba469f91c519751f7e1a887df05c92b6e35c88451d4a548c2f88cc495032a0c5408cb295ab3c1c4104145831237f46778c65028a355a567ce75190e35a468994471b852b260f18abe957b2af40b3815d1e712af67a2815f20252aee85b84471fed2ae625d8b38954b2a9449d4aafab2e3802552c037090a09ba54dca73149216b45a34a8b857609bc23e893a949f391c2d68a4e950f293caef4a199c2228642cf4a839be234e41858ee08b27164c0ab8f24946f150ca518a370bc12a0676f88c71be128764e38a8d146a3d844fe499b931612fc4cd8ddf1b0e0c04696499b943a0c2c187899a943b485c671437f86fe330c2f88cb2930b28744e347dd930a0b7233dc83f0fba19ea332c61d2c8e58fc3324a7b8bf217c46554a719df207e429849f7825a26724dbc9b70be227da1bac37515e5299e414884294bb36541248cb2949b17c42fc8abc947f28fc6ae4a41a0de05748124a3f9b66340463b94471c7d19ee33d8ee48f9f39d43e78d68877b3f0487283db21bd0dc62a48371077927166c68de9060234d2232c0bd017e1912137c26f08ca0c3cafe8d4c8db71b1c36d425184a227123b2c7650bee17e4634474983161d223b2cc810bf6381a2d9c7651cae12fc59043578b660d5a51dcd951dbe37c477095ed1dad0aee15d95f9060e0c2c6654a338d8e1b347808ae71abe025c62845518bf225ac2fb8aaf188230ac63782fb18d90f862f2894b0bbd09b613683e10aa231c2516c139127a3dc2515c1290a123c7c82890031f7e068c5968b5d29ae2cda514c1e503c6379a511c5ad1505287e2f885e6939307f436389c91e152676476899c943b29d40f48a3494330c2c8af4a15941e2c3a509c1890bad28462628e1a941f35746808e250cc236ca2aac68f0aa92836b0785de93eb00c44fa45d79512271c5308a69144a29fc52185d713f9282e31a86ea878b0f1488044a3894639aa504c6cb0d9a3612503c5f50be227dc6408489194d281636586cd1af927ee36586cd1b05003612a800c93eb0f14b6d43bd877a17924f8c4770735056e7ac906f02b640924f6c9ed0bea17cc2f88c7093db27b465885fb1c6927b62fb85f918e909461288eb5099e3a624e2c2511d9926f64db89fa86ff17d42fc8ede825333ac1bf8129099e3a7a4dbc5f50bf229f226fc4df204126d673f93549367025cb0b44338a8652fc2198034934b4fbc38d48c98c3a232240ec9e3103a2e424bcd47f2c8d258ea5185832d2522d60af90188adf22d491880d71f6d15ae2b5856d0ade434a2b5d0950ad6427a4b0c54b045d257ea3f8922801b00342f0494b852e0952491c5e10bc60244449490980ba465206cc0d9233d233683e8fa304ca422a458c031004204ba454c03b0072001a44cc0df03e5207e04b8f86903b04d45f7481bad7e5b6437443af979e0ebc5fe47cf8492321a3b2c4c909762cda251cb4d1b2a34e42518eb08e8303448ea432383b6050406883228e7f3f94214935b0d5a4b9c1c986ee8deb14c477c92f08de73a8470f84b91c551a6626195948ceb2c8c25f8e588c872ac42658c68856314c41588ef923d113de27b8dba8c33) (q (ReplayFast.packedGroup 6 0x14fc1b883c1257a4fbcb698ab8845f34245ef405785ea0b7402b823d08a608bc15881890a72175ca858a0e845f062417a82dd11ee5d442e0950b0cd6451c905822f228a455c0898fdf12ba271a229c1890f9e38f434887b6847b015c0c482f505ba4d7c18a814d13e614c42eb9283047908be3359147233a3d2202bc2f505ba114c29e854b045e014402f80570fba0fcc56847dd8b8e0e92229c45305ea0b743ee8a31045e0c5402f805708761a2c1f9898294630bd416e84530fba28c2562d6912c9e4522518d2bd2da628c455cc39d14ff5a9c5384a3186ce468c50547dd805e084421d85e10d161b84294445385ea0b7451886850cfe14f42a58453062a1f72518c2f505ba28c49af822f00be1152518c2f505ba007c017821111ca29a2195cb4d1dbe32cc5188ec51be2365469c81e906552976af295488f6f577436485b30f6e577a521cdb3174a290a51acb4b1469288636586cd1441229e21894dc8bd740242f5935c8f9f35a46898dc3190e39e43e788ae847f0b1411f8e7a906f2b047af86c901c235a46898dc30f9e1afa29cc5391b8508fe11f88a68187282407086d501862162251ceb11d22128c2678ec49013282441f86d510121e5441b4887960a159231dcf5f06fe20fc404863b1be237e49dc8dfe8c773d7c1bf883f101218ec36a8795110e30a49dc8b531a7e32ec765830105524772443cd39027a221a31dcd9b1b2a4ee46d140c38fe21e5431d8ab914ba030c5a38a7e95732c84596847b1685030e52e8a7f0186062c4c68d3294ff3a0c23d8ea694bb393472b96851cc518ee6b48d7708f6362a2caca091dd23a746d18e791dbe350c31d84230b2920de31d88372b6e37c241bca1b106e297231dcb591b463cbc6a1863b1d7120de9dc883716b9297650d8a7f27122d32251cdf114ba128a53fca1b271220de6ca8d39106e3ac2472d38306ca172c1f943738d0e24d41b985648c5b29fc632452d944a239437244f5a46a4b6c27a862d063207342964a2f86fe3d7c50485b32bbe57743dbc9331592214c59287830f6d285e50b8933167228ba546d5e30f310a7614e8af0950729dc55c49a5ae3e0f24ab680cf26ae12c233dc68f0cf5003600680d113491b9630f86e50619286e6cd8b531d6620dc69f479b941238dc6f88d951dbe2d3469c8eb114ba1e6c50d4a5d9b2a0c0469c48879be23b6c6ca8d39110e32ca518ca5d1db50a6e81d829a8c731b2c3668d4e85070a0c4a386388e9338dc6ca8b4d1a723b147588cb3012e1d224fec5e50bbe18dc8a4494da02a4f7c880485b83fa2fe23c2ca31150614840fe86c9022e5c7442d878513f923ae4d388bb129a245c4b988eb13251e165188a7f0f0a2cfa544cac506022b62542c0bb017e3ea235fc6bf10a529a649191970bc924ce9268b351e5d229e0d58f471176253445389328a7328246898e571c9a39c47358d690a7256d42cac2c30f2a165229ccd131cea321ca238d68853744b49cd4299951a290c5428a6114d229d45448427099e14e211fc23f05320a6a5f9c1fd18ca2bec6778bf31b652fe64fe8a3497e7374455780971f0129fe61d8a7f1959285650a852103fa2b9449c8234941f283c23f8b2c941f04640038661012e283a572cad3165a2b943c08b42974b38bc6ae8d010f0238625c6cc6515f633bc6d98dd11aae0ee46ee84a51bf91ede0f187b696bb2d4c2d38b4c93fb14844fe8a43138e3ecc53a4b3f967e2a32599c1fd0a422cca3c2c68f166a548c0f187850f6f2b4c59687b715c92d5e7768e431a863a746618b59161a3ae42528da296a307f434789c11e192d3e34096c6969737442418de68d931b343648d9e90b737fc6f8885b1bf12cc696a8b30944b1c848c486e6942f29d44e38b25132d22ce5128a8d13fa285c51a88b3151128c65188df09693440c96d84f5019e49fa58ccb1918c92cfe59f8da2968f030c6f34b339666319259ccb3915911f7e21287de9593231c564924c8507267cabb82829683368c5468dff167f350c74e87811da51bb612a9151019a034431b86ec96732ce459a46ed9e561bb259cc93916492cd636a924d0f565164627830118752cce57d8db3155e08d2330cc65189e27f461d8abf0cc2328a518ca311d89260e010867f16022ccc4c185e1164e1baa599c021003e18dc31a8255078e1792598d1e10dd12ca60cb81d303aa1ba2461c8c309612c9e8a88295063200cc76a4b25944a0c0450b4ac9959227f258ecb591e5e0bc258ccdb315f633bc6ab8ddd012e2c6258dc5fb0bea390a1e0c3c10c6a177a372d2bf0dc92c660c58f7e962b0dd4aac4b0b9af23faa582c34328bd2c0e34486831ee20cfc79e83c72dce033c0b64b018dc227bc2ef4a0b878e5b9c5054aef860a17824b5c96b15dd2bc6a68965309612b4630f88890cd219fcb1f96908a8f0e6422643c5878a151a566c5310a520e7420892209573034c558c1f50a6129ee6e9847d1b8921fe33885548ceb0d5c53c879110fe085e33a84c9157105ce10b85f502e5293652685f10bf2062c6504a799562132425f8c7c94e719cc1f546119a562b420b9d1531939003e0c4800f0c2215040b988e914e6121c64085f51cd123a62f88a7b0bf2121c642444395e217c42fc8c4c82e72b3459786b70d1a1b54752879502e629e44748e65088616ac10b898c91d316b42d48e6f090e) (ReplayFast.packedGroup 6 0x1a3c40440cbade6030668e8a230c6902b60569751011e02b406083cf0312553c0c486bf16ed03060ee80ad811e03dc16e8027018212840658223015a2ef431587988197062431582fc8183023c01388dd011e4d7c06081890b322d5a060c08f01ee0b74116935f04564af40ad803127be44e4349817d0a721e64065408f81ee0b7401381ab062a023c11782b3196e0304b3442b38f9e2352117c02701ee0b740d5808f222a0c5411784f10bb253fc99f96da845f009c07b82dd03562064047c88f011e0c542988a770fde14a490a8c7902a213e413c82b3264e18dc3db408f911e542cb7985c7056e023c0c496371f722dda047c5c7222a023c47983a513e201444b089fc835706ac2d0822f0a820624475875c845f26ac3ae41ab81ee0b7411181ab031202b60568c208357009c07b82dd2e864af411784f1093e0f0c0d58637150508be2d0822e87833d3c54a422f81ee0b7495e97430a7a009c9af822d0456056c53b803107824f7c3f780d302a244e4349863702fe5a4c0ef86790dd613341178749177908be80b86b9108a21343d5822f0d1a459c23e80570afa2e6a35fc18901c21b2435f8bbc81ef009c07b888f11bb3de4461cf291173301c5f7847b17c1177e30f92c90bbe19fc296483792aa47b2413c18921c2307c5de8b7701c217bc35f417382e614ae1bf852a8f970aa45b0452b980e30445de8aa917523bfc3e544a383123de45de852b184105ce7bc8f2881ef03dc0b9882710ea22040c493831ebe128c41b9521113a377457d8cef1bf237446ab8de70d4a14d47da489d83121e62440c61f0cd258e48ce850b0f3a0a3c18c48758fba21a630f88890cfe5a442ef8b270f3a10344f7850b0066033412a482781ee009c3e788d5004e03dc40cc7cf0fbb0624252cb7717fa2aa425f84a48f9f246c30f86692c7214c47ce92c5117259020b9c0f72ea205ca3cccbfd180e2fbc267874882e705cc07b83cf031254ec5bb84a597fa307c5548bef17222ea42528bce879f0f3c2b141738b4205ca3a4cbfd17c22aa45c889e7175105ce07b874902e623ac2e0866b241655a48ce8cb88ebb170437b46bf983e2f845c88ba904921a4435f47498312150630f853d2c9e1d7433441738c3e4d54b49853d164e1e74b73946481ef03dc0b9837f0a8254ec22985b3177a4e0c29585948b672ef4a9d837f14121d24347893303d22aa22a0c17301ee171c01381790b2a2ef42d98f5f06fe2824af28b3482f3113c34087ef02da13e429881790f3105ce07b96f31a3a05cc2a0863527062cbc752879191d2433233bc9c52a6e3a9231cc301131a397419381a11e9d18d64f68a651d4905ce68e80f72de618d49c181730c72370423e8dce8c7327ec3c886b91d4a2114221878d216617e4526898d187105ce34686b9108a05cc31c8357138a20820b9c6b9109a1eac422878d02e619dc53c8ea50d961b346224677abca51620b9c4430be205cc2fa898d186518d6013818901ee5bcc4f6808f0ba3347457f82e58d723a9442286cb0cee1b3450288051ac60b946ac408f889e1a1444e85e50bbe023c31b86351f3916662958c650bea032a295cc0717c22aa45bb8ba91dfe1a442fa8f2685fb062429e89fd074e0ebc68e86b9108a1fac17e8bed17f643b460243af8b4a265217ecd1d165e1ae4422884d0fd61eac17e8ea50bea17445b68b6b16d25a145b0428386d25ad2056cc1f18322ddc5d48eff0159032e5048ddd1b862bec6e88d571bce166434880ca82fb381435c884d0f560bf47528c290bea3db207bc2d5004e14ac07b828306ce159433f8a8505360fcc05091e3003a05f40a8930d019a3e82141c52b01ee0624a9d8e3d123a2e345ab82f90f9e1a4436a885312661e5440c8a1b05060ebc8bb428396aa3b3a07bc2b72e8604e499c85a50732258c9af836706be381444d91991e52282441380f702fa4c3c603831326aa17f431b863525be2c743ee8539107e1bfc1414313964e282a141c53905060c4c6d948278a72282470281df0a1a209c7c78255005e066458c89330fbb1a445f0452b8b421f740c4935f0f9e548434885b31c7a24745c68b57166a1b540ef8795147e14ac2668c1f22222ff23eec13914ee16841af85291df246644f789b48f6f0c544af40c1a5fe2d3a013c0c1004e223c9b5823a8c570efc95e41ab91865a4a060c08d0036022c05b80c1035607e48d382f51fbe257443a45d78b4a4b2c0a145d1956e2acc8768ab48a7f21a454385f50ba23a9229ccb1b18ee17cc661445394123a2c75384271a663b2c6c58ec50d4a0b0c7ea40578bea17cc5b2402785ea0b7402b8027047508f630f83cf062a08f433491cb27760fcc02f8922879f14f45624299a4de0fca0add19913de5294a5986ea804f0bd4013815b08a614e418a81990a7e56bc14c862b079d14fe0c481fd2a162e34509895d15c914e6115822d06d201a2229c61f047a0a663be91cb0cd108f64448ad10cfe23720adc02703fa0bd411e815b03121b2451a8e3d05322d5ca9d89391e122ce2013c027222908f611188812de6171c5a885232a760dfc404415b85ea542c11e83152de6171c0a6819902b60144449947f14d1056e15b81fd02b6276c87e8a1c847b08ac11692bd233201a4a528a0a80af0bd416e8057006600c488a853f004e08f48f68452847b015c17a82dd222a)))) (q (q (ReplayFast.packedGroup 6 0xa6e95d800e84bf08fc12485f504d21b34007825f05363b8c2fa82b10a6e2df212fd6f30d1a17d413486cd0daa1e5441c880705622df45dc8bb5231e2eb45db82c304bd0ac634685f5104220bc87888bf170e105c5bf429b885214f4ba18b1529ba04e4169935a84d35d145d18b9d0b561b2c282424984d22d8c5478b5f16c2188c5b6423fa5da003a0b9c173166e12f45874173899612fc712415b8d360b92007c00f02b6402c96781db06320a3c31285bb0ccd056e0ad8173118506ae2fa85f116dd056e007888f02b505e6342849f0ac9056e357815b144a06240d5417382e605e4007900b259e076c18c80d1047e142c7bc82f52db20bf211fc00f02f24b3c805858d1e8e1894357823f0a8a16ec2cd423f82f2003c967900b03b60c6405e8a70841f2ea45548bfd103a062c8064179841e05e40b982491ef208fa124c20f02f205cc11f812b2706129211fc8b3044b301c2418bee841f003c3578179144a05cc4ba81ab96520adc5bb8c1f17522aa477f8bfd0492062c81f4179801e1abc0bc800f02b61abc31790350a8605cc1bf8b77184230446038ba917de2aa434784c50d9a20fc42987cd0fd25a145fe842b285243a45e782c707c60e9cb6d417382e606220bcc52d2c8d05ce007862f0d5e150c80d85a3125605cc1c9831308a905ce0c4815b910a13ec317957d06320a54b9440f78312599c7048be12a3e1a440c48c1f18322e4445e8ba8818f0d4406340e1a1ea5ad2060c1e90f1502b60f48aae805b00b469186a31a7d00b635286a71d2d003e0078689005a02b4060815b001e1a0c0d5802d015a0304070818901ee0a6c168823e81c31a24070815b87765984171882681c30624195868f0d922b04a9d8bfd08a621643f88ba917de5a1455440c1815a00b40078f3d11a902b601681ab001e0b14343868311b60dc41f096f301220efc17186ed0bc23d7c2fe80ad165e0384504837f177a1654abb8b76815b003c1628683005a1a1c1f083bf0dda0dc42f0863701220b8c0d588db23260aca016c1ab001e1a0c01680ad1c6603040ad8501104e062416386892db60f2c166812b043d056e060802d10e9030601680ad0312148436481ab1c665bcc19587dd0d1e19ec429834f23ae28fc1a88acf26ce3de43c240ad805a06ac0078689058e236c05696db012203040b988b8818303044f696f30b8e34740b98e0502b505ce16283c521ea4d9a060c17305e902b6016800f11b606ac4f696f3018214842d98452805b003c79e87dd001e3cf40d582c50d061a2446d86ed056e171cb798179041e2ef45bb802d089e02b42ca402d85a65c74016420f8356003c46d96f30b8e0adc1628f3d0d061bb4344820f089e0b4cb8e812d005a23044ce420f8356003c46d8f3d056105e60d5800f11b627b4b7985c7056e0b1479e86830dda172416381990d125abc16682cb05ea05e47af85d115fe2ef450485950f362ddc1549117166a55dc8429373211e429c82380e707fa0894032876a8357003c0d582cf0d0e52d20d5c00f059e06ac007820f065d0db60c4889d17190cbe197882686bf1f7425182f4865f0624343856506ea2484475420f858e0b1434386830d1204e41b68a2c835706ac167800e8357003c0d58f3d0fb906ae3438b03027105f62fc85fb1c29003e00781aa80af08ac41b40338482258c107402780ae2dd42fd8bcc801f009c0be800f02565b0c01982fd83fa175440e9010843f18b40fe96c3022e5c74521885b17e62b9449c80971f3100ce007817d004e00cc17e835f0256062468e821f0c3e198c33485a505420ec4197952f1d4a1b345ca432f9a3a1ae442687ab0baa0cba1d8c3b115d237842408dca87631ae442687ab064e0cbc4e085f70de607a4544435f924204b409289552d010bf617e852b062704ac0bd42fd856e2484092812b05fa06243648e3d168218b418983bb135d0c4e08b971d1666148450b82a91e290bf649083c5045608be1b481388067009c01980f70066009c007812b045e0d943be95af24de19ca117c1172e3a21a40c48b8d0cc2553c50a885a806700cc0d5c027118500ce013817d001e04acb6181fd0066171cb798b51148228844db8523177a54ec50b4033801e00cc16d8a028067003c1b4822f0fb9009e447800f0066048409381ab0a6214a491384f9004e3e5446a8f9d1126593a013c0270fb906ae00781ab0b8e14c491382bf951a14a2158c9ed2de61742019c1ab00660acc15f82b10c3e1bd433442bf835600cc007858f05662b443ee42b3ade628bc68e80cb0a7d00ce4728032815b0aa485a4033801e02b43ee88891236187c2ef86810cfe27dc2f0844d00660c4a056c00f2d8606ac2e396f32e3a0afc05641ab8b4206ac44787dc8357223c0d5423d86ce04e2117c2db027106ae00782db0a7a04e41a0868b06be2c04294417d85ae003a0bdd0ff17ce12144ed40f79102209a070cb2f0f22347456f8ea481970ec425f84c917a902b640e8bcf16ee365c554408fa44e14c2013c91b0c3e177c44985e12da62c9c3ce96e70739003e01380f705ba023c05680cb001e209c18a861f047a222c3db850300a205440bd8f8f22ae19a2007cf5f0446171cb79817d001e0dfc07088091e3a18ea0bed6f30b8e22e470289ed1a3a056e78e8ea48197032c9c18f7910e9032e9c18f79044627b40658c110a42) (ReplayFast.packedGroup 6 0x2aac25f8bfe83bb04ac00782f5041e0624b8e89a912921a3417a831b2c9227b415b8aa5204258ec24d89ff15363f5c189415b804200b40ee85b726dd00b6010800f005a26040ad8e09047e16ec37b88c2847f24ec6d3823e82b706240ad89a904d3405c0b9c949151605cc132c6c7047505ce7af8ea51e52094c7eb817284a729ec4dd89b115ee459a0b9c27109ed056e0c489a913d9030e2d68c22805b0b7417a80211ef200b2056c09715f500b6007831b2c92066405681731276030c5bd844f0d02056c01684a482b70adc77f8f17222e37747008dd12bc236ca061d4f328a20adc77f853921063eb48228f171fee068c88b8afa815b003c4a48189130202b45838a4928a600b2056c1891292113c340842d005a27b40c4802d0a861a34b248ea5104216944328fc3078e4c5c2f285fd048e1b74019cc23177e2e4c5d588af16f100b646484772e0d008600786b5015a030c0ad8021005a38cc30681891c1224ec132402d8186003c35a80ad02b600840198253005909966d38c19175230942108b90805b2ef4007893b1b4e38240168f5f04d1094e007894906361ad4740971d043e28cc16b90bd210e3ec40d7d01704da3a9484088c282f30c6cb8e814d0b1e0bd4093893b025f2074810412785ea0c6c10f90871f620b34b1d82652c7e42a2019c00f0129008600786b5015a030c18d8033031224ec09796510656008402e8179134900ce00786b5015a030c0ad82fd0066049c195832f04a6230c4b68d751505056e09690e911262532061c0ad001e0b74061815b1ebe06bcb2588c3031200b4704893b04bf097c5de41af815a0b74061815b1ebe003c0d7802d1c12369c49d8bbd04d3230c12fcb7b1fae309211dc6cd1755089688d8ea4835f003c16e80ad0186056c4a4831b012a087c4618225035d05f63b2847d02fa298c64741af94661bdc29485a5099a2184708896b1d4902560d78e09012906be4f696f30b8e3d7c18d89490d72211410f8f21104206bc708421f84de11f415d415b815a0b7406188c3015a003c18d80f7031224ec3ae812f856e18f477f8745217503de00786b50a7a1a2c3ae853d001e14a427784a70e35030e7bc82f4815b087c07b812f015a045c00786b502b6030c12f81270475087e05680f7025e003c09582f504d22dec10f4269a2262a9428b40c38a120c6c0c4954f127604a478f80c2825f03dc056800f0d6a09a40ad812f024e1f7412fc89306fd04be007812f009e0174566415bade627b4065825f02b6459a134c00f015a1ad4095812d04d21a2c449878e84d3003c1a0861881ef02b400786b503ba0d4407b87630b8244ea0eec12d12aa112c2b240ad8332003c056828b015a003c35a81dd06a20db20eec0ad03ba09a2145c28b08aa230a145c31b069e420c145953b16f624ec515428bac92444c2a892e90716154c5f584812b3909a616e800f0d6a0d7c17c8350815b0b741348373015a0a2c3ee800f05ea1ad41728549206614c40fa8529060a27bc2f142e58d1658c42f2428b84d20dcc05682dd05ea113c3428ab10a6207dc57787dc84d3003c35a8373015a0a2c13482e506ff1a2c21d889f27be2832172c28b0a96176cb1f866884d30b7417a844f0d0a09a2145c7212c8619a2134cab10a6207dc1bf8305051619a2056c00f2de627b40568aff012a252417240ad93da5bcc2e3800f2c921154112834f04d202b44a4855308822c1a1b9c75d06e50dfe298915703ee18840694373801e1ad49af80f706a314f4443432f92aa088421b42af8bea0aba195c955086d0c4e4f5848518ad0bf629e89090271096e376825a859f0fbc4808530859b2d9c5b4847d16ed0b2e05d90e2844b161c298417b82f608944f142b395522f3c04b8b768563278420b89d2847f2ddc5f08c21047e2ef214dcb69052b11f45b34269856e2ddc5548bcf1dfe025c7d7425f9ebe28245c88ba9179e2f845fe8c11183214d421286a50586097a11fc691118d02b65dc92e9176d003e00780ad09b209a4413800f1fda02b6056823f001e09a427a882684d308fc00786b10dca11e430f828f0cd102b6007897b001e4aec00792ed0d6208fc1348189180e247417a8b290a5a553c14a8aa903fa02b481b90571e12062c17b89971bb90a560c48ba884d31ac4444425f86a24642124c487153108fe0078249047e097c14a81890d9217ac7978b59056637fa12fc23f001e097c6a18da316b237fc97682b084bf003c124825f0a761ac40c4862f20365a4c13485a284bf08fc124800f04be0a6c6ff425f847e0924007825f052a062436485eb1e5e2d64159cedf0d1e265c9768ed285633b4c06081870316522c75c425f847e003c124825f0312308212fc53b0d6218bc80d935504be168a11fc23f0492003c14dc189052b150c317901b29b109a613482950a0e0c62134c38f0c5e23fc2a186b11f1a1184a6e8991045a0dca12fc38f0c5e53c20adc25f0d1a056c5c58b81170a2e245bf86cb018d097e2f98986849309240c48c21001e09245a4818904bd09261248c21049208fe11f825f856e2ddc6038b9117522aa477f8bbd0bea0c0426281e90f863c142868f16849308fc124868d17762e9c6028b8f154e1b340f48301132e397415880268493003c4bd823f0492032c14d838a849308fc12485f504d21b3412f829b0eb222fc158c3af2de5)) (q (ReplayFast.packedGroup 6 0xee424d8b0d0bda0c2cacf41e784460ab42ab40a78b3e089c52c8a192b3d011e056800d04460b7c0c486b7001e011c0538d03162222fc6d484bf23d6389c71d952912f1029e006822323e21dc442288050aae0b6c1a78a97014e12fc9b38bc4815b17dc0f385ad0b5206241188221015906861d382470bc9003635b800f063600bc0d08953001a243cb22975c847b21b4a6542378bfa19a20d0c189046e068411dc5ad0b522f344d48bca834308dc11d8b7f0d362eb435c884d0f5621143c68a970d6e003c5e88771215606844158b96847700bc02342378bee079c2d685a90312088401780ad046d0886265823c815b16942e486b7001e08ec11e82530482097c8848c09044208fc24680ad1ef2279212fc68d114a07a447188e703c1094e61188f911ea0782120c24113524422120c69b0d1a22941858fce847b2a9c4d48aa284772e3c4d48b8a846f0624118d1ab13522eea0f3c6b703ce405c26584bd15222a74007869b15562a4c53386b883cf17dc35b8771001e2e4c11d88be83c31a3436388a50616445c0f081e70226215413e8409075908be34684510ce219bc4ad42278c86131cb5b42258d322be2110c5bb1391075e25c81d6843f10b41b0421bace6003a0f2c6cd1f8906c63478eea835f1a444be41998072086a0c0c0e7120d05f619a88e082f31b347ba40c38186304a0b9cebb16b63e146d2417183ca06c20adc2df10fe3a920a2cb6f0b5a2dd209cd37b0c3104be03e8ebc822b1a343b881151041049e8c28bde822b1b2c65241138d1a1a5449440f789864dca070c4350d6257c4a6e409589960f92035c1850302072c0a84033877e50a42328c78805f1adc010800d047a0622010d743031100360068021001e00bc01986d3202e47ec7f692e7069e4ba47de91ce8067489434a86c703121a3422b8033008e215449486d510a613342fe87ab0e021e54035809501c22df45af966f118e2e3a070c5fd0b4a115c16182eb05da08c42b681310e6e3a6c2458bda812b489434a86c70d1a02545be8a912c3e265c0ef8531170d025641582c310520bac176918f0ada1cdc0ae961e80d716944e191d880671a5436391f11d4a2114019952314a100be4b581890d1a2de45df8aab17a22e4c5d584cb0d360c043668ea5118e169488489c91845008601780210312405c99c85a50ee2158c013402f801e00847088189267216945d586cd1726450445f4021845e0622006c021005e003404a806a801b008400682c70d12003cb3a893b0636053417a812e805f003c01080e11c1201ac00682c50d0e03dc8fa893b0636369c15b8eff005e3c5c88b889b028a37fa07bc00f1b4e1b44aa785390aca28341a783a715522f3c1068b7681c3003434383750ac901ae010802d801e3092010c00d004200b40358047001e02b407085a5202e1b1c0c4800f12921a343438a8b125217f464894a30bc103860078021005a011c05380ada3e62f8a035c04700d6003c4a4821f014e169460591ab015a1bdc70240ad8d8e1a349268fcf2235029e80b877080d7003c10f91091c220c6c4a48ea505923c6a023ca6300672dbc2fd8bc8805b00b4006868901c100b600682c7001e00b40bc800d058a06240078021005a00cc0ad800d058a1a1c0c4800f004200b40198a0d05ea0c6c163814d0482087cb6990bf00d642f41998127210e42441038ffb008e408407d858723c602947ef8f5501aa21ec378406ba106049a016c00d05a20bd487a806a8043003416382c5031224c409c400d801e00b4006802104410256ae088c31ebe003c49d8da71c12097a010c00f00420074053800d005a38246d3831b127600bca7d853d0eba209a017c2b71dfe14e478b91171f5a31940568db2801b00b4010802f001e0624006809502b627b41344095805a003c04a8e051c22457c4a7859e812b003c016819900420484006910b012a0074053831b043e28cc4a480f7000e3fbc0d78ffc81ef003c01681990042003404a801d014e0c6c10f8a33129203dc37b817d044903de007812105ba025400e80a70636087c51986b51292169475285a52216062418d8153006225ac3b2831d10c217f420480f7261e044c08a8497088e11f42439029038a20ca08ac197019a033c4b440f7803a029c0b881150d0a03da0b8c1710a620bc458940f7805e1784b278254812b06244f68173012a2bfa006c021031200b4017800f0a7a04e499c94fb0b6e003407b88c2833300b4010801d005e003c0538126805b00840178125085e0b7409182f48043003c010802d03322604110cc252b822dec7af893b1c12474c2668529118506660168021202e0624007898103321b1c4d489ed12923a94545868d22ce0a6c2d688c7176d06660c489a91c222a2c129415b8b761992019c9ed0e3e405c5278770805b00b4b8e8021001e04ac0a6815b033200cc6128ba916f6369c18d82f512763ec48108f192dae088404b84cb187620a44294221938e20f45694033806600840eec9a9031100ce010802d02b604b479a8033220210ac095971d0ad2003c18d82f5056e06241e289f5040a28dc1108ea3244a432484890871f6242bc1438227046d00ce010802d02b610ac0968f35001e06241e28a370442091c01941998b6e4ce4ab183632029056e010802d025605340cc815b03b908fe30e96472e0e528c23b859c841f) (q (ReplayFast.packedGroup 6 0xdce0a58ff086e340f4987901886db414c7a5867d02c249d47f843638d4a0c2c302941286c323dc01742ff85fe1ba437384cd0bfa1ff4192865c86bf1b1ca934357981e13245d0868d0d8e0c1c4638b6e86a3431422c90be869312ac4f742bf9fca0afa003c593000e2c2a043c08725850ad630783b48477125c284417f825605fc227418d856e42320bfc68126d9033e11d8bb681830244a6380c1079a0f1c05f80cf03ad030633582b5031a4674a63817f261e061c9ab80c082ff4b2cb1c83c88183156c9dd8349298e58e41e48efd2c8215648ab82d502fe3f7c060430d915201d215ac56112ce198a0c6c2b50ac202440c6849f09610ad6a6386850a7a55b4258418d89563d940c68349061a0244331920b12ce157c19f805f13220b6c47b82b52cba11ac313434981221bda10ac68b042a04444bf407b81be01ea1a0c2d50d890c361a0830d0d52003a1a0c341067e0d342af85bf001d0d061e4956d081e1baa199c1030686205a197d5e510e1053e0a7814d01764b32195c16302ce3cc2194cf57093a3cea089c6c702250c660a186951d490c4e34885cc860b0e3435986ee86030f6c88e838285fb02f405d831881b7036c66c42fb87ee0f4c87d42f98e621ee422f840511565172175c03f00ea4d1406f905485cb24dc172815902c63cca172c93713423cb2171c349200d0b7e65f844885a30e7429484112b0d0b368318f9720be4d3c83042ada44a584a14dcb6917620aa45f6428b934609c60b281591e7109a64d684c913a9097e347869117b1094e26485e684a302ec98540c1939a27444e789ad0182276a123d425134d08ee5b782a9181d08be4f089cb05522742112c69d0aed08863658f6a842f435447683630899083eb69934a83cf53143ec8367220d078661085f516ed077687985f50bd22dca0ebc3050cc505ce2f885f916e9001e0038d7904d63fca0adc4d117e1031e34784c7018d051630286da827b19642ff4123905a251a08ac699044a075c50840c3ae6e191a056c8ed0245029e0c588348067011c35b854d03121724007815b006616b42d480c3171e2eec47a88f9154e029c5fd84bf03c217e40a240a78d6e1534b798543018616b45c7823d174d00ce35b800f014e02b412f8032815b1adc00780a702b61a3cb2480ad022a1a6c35c88450f1a04f42f8820f104104f66d2875b1319045605386b7001e2e4a056c6b7001e2efa019c6b7001e056c35c884b0dfe21143c68047031200cc2a194290bfa029c056813d177d02b66a28cf1128e30f2053c0ad23e221343d588450d2a06240198543008e41ac35b800f02b61a3c2a68371022a029c22187710cea266c55682e310c2234456e95f7097e567c6c14115815a47c4422869502b604540ee81e70c22567c5af40ad831200cc2a186b7001e011ca1480ad0bfa10ac2188a8b063900ce35b800f0066056c6a086b9109a1eac422878d0312011c3478bbf04a62e4c10b964902e62b6c31c8d86842f1ae4422878d027b04f45d541e78d6e003c0ad898b060e0a6a0eec68f19c633b46648ac30be23e1208ac15b03cd00ce0ee86c70d6e003c0ad8d410d722114023854d006619dc10b830b1cba08bc4de823b0229085e0ad822103cd00ce3638d4103120efc019868526a65b2426681d510c209a44518fa51315077610b86b7001e350435c884321ee077418594a7289a39720eec21703ba1adc007815b1a821ae442687ab108643dc42586ff03ce18444cd8a3b278630d210bc1dd0d8e1adc007815b1a8215342e389c516fa0adc35c884321ee062418d8ea513360a2c13890b9097e55e46ed41dd808e1adc007815b03124da4019868526a61334430937d1515056e0ad81dd0b521adc00780470a9a46ac8848b8b15464294ace911b0f2e4aec9be825082b706244d482170d6e003c6a086b9108a056c1238b45055a2de2123c2170d6e003c6a086b9109a1eac42190f702b60b348078217008e091c2608c312576120461742cd8d8e1adc0078d410d72210c87b88452a6e548c62d8c5f18b2254450042178d6e003c6a086b9108a056c023823f2c920b3410b952316f10b3602386b7001e08fc6a086b9109a1eac42190f702b61534166900f1a0e1dc46b38861289a0ca2166c6b7001e59246a086b9108a0d5ca918b62855b5924a91422f8326548a0adc189008e0efcb83815b008e06248a683bf069e1adc007937d1a821ae442190f7108a1e3463c80bb055a0b3409e826d17c646bc11785f918a10b36023937d131208bc02381890d6e003c1df854d0bf209a463342ad8d6e003c0c48047077e15341c38247045e09a461e42478d6e003c2fc8b93170e091c548423d827a50a43ca85fd047909c634d86b9108643dc57e8ad704e22bd214dd64919ae336c66785f10d2a3a22145cc67187e5c4c138c543014d09b6a658ae3294d09a66b3962d0e7108c61188bfa84bf1a6c5c942538d9e1b4c56d4247898a1dc2120c7ad24a508fe1b28138844313ac26282208327064c2629538847708ec25c84bf156d08ee64d84c5156908c617d8ba6844312e456541e7a3e2211436395230ee217c461c415b877e0fbc63c80ed0a6102b6a1493530bfa219a053d1f1108a1e347c8907f2de9011e2a680ad008e08ec0a14047815a1adc0078bd1001a088c02389ed02b61adc007869523e2211440280a703ce) (ReplayFast.packedGroup 6 0x3e407f8897203211ac0b59040816b0fe403385250e8e1d0c39e87db016a1d3c48682a503e1002684c83f901e2414c0758fa3000602ec59d87d50fa6470c3e3871328ae3fc4057800906f6115c22e901902d6052a057c0eb1f4603c482994571fe2035405d809b015e067c24b824580f240f2102c0f120a603ac7d1909907b6011459d87d523861eccb54864714d6406421e94811fe10046846907d0022480ca27410ba07a036eb749096815f035405d9457013625041dc40a988ae5a82025c0ed20a603bc84680eb1e96426484a83f900ce035405f80bd007e02a498a80750ad21c1438787090f5a1f6c02586490ca6427c9528641212217240dc90a3125e422c2ee9096809742643dc892d08ae03b482980ef211a0fe403380d511a6107484b8515048a40f404281b51ac2012c66c9091213e0e3c84540a981d60d3c1cf4003a132426c28c800280ef426406a909d1222195c9d2402390820f3438a4003a13602bc84a80031f46008c82980f100ee0ebc84b407781e23d2c01c807721320fec90c80f5211a03c47a5808300ce42641fd80d5017e02ec1e883db02c2424c845833f04ee0f242e480a90eda47243b787090e3a4f8c48a81c12032054cb19903c8153098413b8067049a4e4c102907d12fe0f3406d81c1038a40f408590188047020c033909907f603540dd80a9030200648e387d1004610647a583db01e6424c846865702670e6484e40a980ee42641fd80a91e9603cc8468277211604cc3ea87d323861f1c3898267212e0cdc1ea96a10a3e0ecc22f903d092e530c80c4267a13202f42ee8161289e097483e416187a20f6c751833f212504ce84c80d50832107441183d107aa192484e8267212d02a60dd80770bfa42641fd80d5017e3c4478980230faa1fd420c83d107aa0f741ef83db212e424c19f93ef1d46125c14084e909ce1a7c49440238072008a03bc06721320fec06a909f00ee423407a80f320a63d2c0549097066e0f5420c81330faa1f4c17087c7056902a684f8077211a03cc7a580f520a6019c84c80bb01520c0443187d50fa21c2417087f3122a184c01281530cfa058422b8372860301dc84680f520a606ec0798f4b21320fec06a80bf0c12182c180909305c21f543fa841909d20f4424b93ee85c302ec8e18709080e0b8448a84572032054c0b0837281533d2c01c90530106426400c870509fd01de041806721320fec06a827d01d21f4440080a91caa071484883752079000e05790952136000c84b80ed20a603bc84680eb1e96019c84c909b07f6035403b909321060f4420c81330fa609ec3e390912cbe4cf481e407787f600fc1e9921880233d2c7e8907c800703b482981bb01de4234033909907f6035400187050e1e1c243dc87db19b2004420c80e921160cc41e88ea3213d000e0769053037603bc846806721320fec06a80030832107441180e907a2192484e909f04ce422c66c807723860042133cea3264215fc9ef407781da414c0758f4b001213fa008d09901de4234074909f07f6035420c83d1083a19240769053037603ac7a580bf01760dec424845708be15a480c932108ca422c36b89430fee13a424b83c700620542001c0ed20a603ac7a5806721320fec06a87d50fa2470c03b80190006395400881530cfa40f41bd84572c7901de077908d04fa09dc84f908b0bba527c0758f4b00ee4262057d09921360fec13383cb212e0d140578fa301d603bc7a5908d04fa09dc1dd909f21161f54751870900ef0fa403b40afa136099c1e5909721320fec05787150e321c243ed83bb211a03d407983e0815f426c13383cb212e0d1405b80af1e9603cc078908d20a609f413b909f21163a8c2ee83d12286513ca2b907d1fe25c241088632815f0f2c84b909907f60f9484680f5015d0f961dd87d5079b1c2448840af8796425c057909907f6035482983cd0e0a1c2c38787f30eaa1f6c20c841d07a211dc24b84e709d2115c30596d3213e162c256969d07c7067c81e43cd879a414a1e5d09907f60f143ea87d30e121f1c1e5908d01de03d40798fa307c3414c7a583cd807213fa1e5d09904f609dc84883cb1f460f348498911079f0e547a543cda8ee125c24e8f7720790f2e845909901d63d2c7e894a520f901de03b9092878b426406a841907aa0f4c7d1909301de0f148464267a132426c1fd82671f4603ac07780ed1e9642341e588230776427484b839305f6424a1e5cf4b20a6426406a816700050eee84c80d508320f441dd400380c21f543e887090032000c03a43bb88ee426406a841d01d2208c324909f213a16044b396d3114e1192133d09921360fec06a808304ce406403181c510021c943e887fb08320f441ea909708ee125c22d84e684cf020c84c909b07f60354133905301e23d2c03083bb1caa02a481e8a2721210f1641183c3872642721ddc03901aa4a821d7cf4b007242641fd83d52431099e041909921360fec1d7845704ce00640308f4b00fa053a133d09901aa1c143e8841907b6424c1ca8f4b0072099a1d7d09b0376020c84c83fb01aa0eec400940d0fa2125c20c83d107aa0eba1ddc1df0a5e238a1dccff107630e1c84b43af88ee425a1d6c1a5234257321c7c5dd12e23e0c2bc93f2871b51fc8454387833e3d9c81e438391e2513c130907d101e422a1bfd03d01f252aa1baca272031))))) (q (q (q (ReplayFast.packedGroup 6 0x41f49c9908a80b709ac02d40b1922a1c1c3898003017a23c4a27805b84c241f4845821304a9008e05b80bf017a249484680bb12023e8c0788f4b00061a0c344909901aa0f6c058903d00464b6447881a304d63fc483e810700b6205c94d83310a9a508a011c0bb017a02fc4808fa301e23d2c05b8925211a002400186870d06054c3bd901902ae3fc4011826b05a641f2011d09907b6008a058c0bb017a02fc4808fa321320f6c05b8925211a03c47a58077016223c2057c497028101de00186830d1202f406d40098006426422b8009212602cc0578f4b268a1c1438787b90e621eb43ed892d212a11a480c80771026424481e973302223fc406c90530297135c24b84ab028351dc84b40d98a4a0beca559096815f02cc004909308ae000c84c80d5017603ac07880af1f46414c84a8469203214940db83ad1fe2036438a8735102604be985903c81b34264951819f28f640f2059c0b301e2414c057909508d2057480c40af8012424c0758fa3008a42641ed8457125a1eec3e38713015d02ce0a980030166043496a40b39e9602cc00186830d1211d2059c4691169002622b9099001202cc1fc83f7212a425c1c9846920320e547a588b5213a000c3418689213202fc05d80bd016e3d2c06c9053120224947d1908d0072195ca1080db84c24f6484540d99e9602ac3828731109e204c1bf40ab80f63d2a008c21d04a900260088f4b0012059c45a816520a6466c7f8401180061a0c3448011072a11d2008c0030d061a24086846900fa11ba004c00908ae42647a5801120a61494055901908d242549fd87e509261adc007917e8157004482980770b0a1c2c03d407788ae000c409939f2079004622b8003017e02ec05e89011f462454382873100224064409895720790046001810d25aa07dc286400988ae000c34386830d12426405f80bd016e42440048fa300ee414c07889251e96423413d80ab037e070c81e901908d2425405889150e0a1ee403796a10662425c1a4821507a20042058c16526023fc2055cf4b0072020c06a923080ef424403b8f4b01e64234192827b037200247d1909901761494055815302c605747f89275203102ae04180d912b204bc4414077837200247d1808308ae426406a8061007214940b3800509fe1c14385873110021d541848815278e0dc2004d09901d603bc0768f4b211a414c19281b910ad0016292816723b613fa001d09901aa000c0048f4b00ee3e8c07780ed211a414c29281670162424c0558141000a036c27f90910e160c940dc96e082830ff41fc83f7213e425484b846108ce0fa459540db815601dc7d180b1212601640048f4b01da414c0b390990a4a03bc846800301aa001427f88cb0e1e192432986570fb6427c84e8419254a0f449e98578800b02ac22b80b1212601dc7d180ed20a600247a58003213202dc002803b007a3fc483e80db212a16c480c846b08c60cca06dc0ab08ae01dc7d180ed20a600247a5800301aa11a480c81b7062d02ae00480771f4603b4829909901de423405d80db212a02ac84f827d018a523c80c40ab80ee3e8c0048f4b01da414c0b3807b213201dc7d180091e9603b482981670a4a03bc846800301aa1c2c3aa8141015642420a0c0bf0dc614c40a040db8162424c0048f4b00ee3e8c076905302ce426429280ef211a000c1c9909d0cae4a14386870f0efe1f6c42f80e92122036c84f40b180123d2c03b8fa301da414c0b390990a4a03bc846800300960bac385870f0eaa1f6c07482fb213e425c1dd80b111320c9484880db8dc645fa03bc0091e96000c84c80bb00ee424c06d8153116a05949a78ff1212a11a40a540db80ee424c0cc80b7017e000c05e80db20a6249484680091e96426448a88f10e0a1c3c13582610f5a1f6c83e908b2472097484f85c90bba24bc84b4077833202dc05f8003017a036c8298925211a00247a5909903e22454478870f04d609843ed907d211648e402f947f04ba427c2ae85dd00ee09061fb909683e3066405b80bf000602f406d9053124a00247a590990176054c45a81651fe2052c081846b08c60d0c40b8010833302dc05f8003017a036c8298925211a00247a5808300c2133484c80d51e220f441ea83dd07be0f6c84b9093067e5b341a485c9207a066484f83fd04fa194c0f889150e0a1f1440086170c2a06fc34e91d283e300247a58153116a05941208ff083330f44001909907aa425c1ed9093067e0d2481e96cd0b925b9c7b280b7017e02f406d9053124a42340048f4b02c2259c845868b04ee098437081f1049e1da40cc4241817649d20f8c2f7053a424206dc0091e9600e400190990a4a13fc0b387070e161c3c38987550fb6205481e81f1212609041e883d501b5090684c80d50176515c04d84191fe20fdc1d841f180123d2c01c84ff0e1e1f6c38387132132149400180bb07b64a8c17d9457077101e61c38ff08013000c84c80d5017603ac0788fa320a614940f8909307b600240d2819f1fe240f41c38079040b425c24b83f7048251da004c0eb1f4642640f8909307b6002484a80f120a61494079908d01aa4a8c38c87db083e195c1cb909c83e3002405ac395212900260758fa3010603c482980f3211a000c84c80d5016e0814849805300120f441ea9097067e3d94b6696e70692125c81e819f036a02d446c818f1fe2) (ReplayFast.packedGroup 6 0x24b41ce87bf0fca123c292851920a6426c0ba809e80b701b40239099087a00041b2835d07320e4c7a5909500ee015600489150e161c3c3aa87db00aa116422e909b20324f6c8298525102a2cec81e83d50692425a02ac009122a1c2c3f287050e62015424790970a4a1464829909b27b60d2402d901880db011c03690952576115c84c843d0012000426a8fa3013a424c1ae83991e964fec02a85850fca425c24785250a32414c84d81cf069207ec81e81691026406204ec92d008a0f6c061406da576426421e800900020e5c1c98f4b21264dec01f934508ee135438390971ee61ec40364073a3c60fb2023c12b21320024000809d01560da405780bb072a01cc02385250a32414c1d5909a808f29b40238a7480e7448c8958073151a083a05dd09d2132002484a80b11472295c20b8a5f0d8a298401a9461028502c622c845d2136469480c40af813a02ac1b4843d00025754000932b1f46115c00483951e96245438587e5092200cc89940aba132002484983a526f60e6c23b909707a628f4292851920a6426c04fc1cf1d7d02763c492bb26fa1a0403986c3001d01ee9a283d3066a5074383407987b601de26a8fa280e700242848a55213501b619a835480b7204c81e4055a49e2452027d3cf203100d652d846d14c1004e891800e80134264004905302a600040fc801302a649bc0049053039640640098f4b02ae479c7f84013806a004c45a8f4a8027004c849815300020962025c291081e496a01ac00920a6054c00dc00124cd005e06e88b70135004e009815300124bac829401380263d2c8468fa3079a0f6c38a87c90faa2104a2794ad04c241f484f908b0422203c14b8257212e172443540139f460f6c022801300360144027907d1fe200d484e854f00964234a2782290e2a005cb46404b87b6011400490530046012c3d9844706b1012e1ed80dd0012414c0a987150faa4a8c20c81a30a2a092c81e4035872e4d3c84a401382a6004a011c3fd07f6427c49f909a8013054c00081671e96002480c815524363fc2009c001234d00461ed85ce801300240b18ff08013059c7a5800100fd000e1ea8418800302ec01a80011f4603ac00980011f4603ac7a580ef211a002484d803520a6426406a80110006422a008c06103760fec66c870900f5000e00180bd0021004e0a9836c8003002484d803520a606ec84c851d07f60354041804b08321f4c3e887d70e261d540098b1703de026c0a98001008600e400c907d1e96451484682a3013d004e0098ff1006a414c01180bb033e0912025d09907b6012c8494013a132002484d803520a614741fd80d50082069400990930096568404d404b8046426405f83d107aa4fbc84b4035800602fc05d80bd120203d47d1908d00b600d438a80bb017a02fc4808fa301e23d2c01c80232132035497e8e51013a424c84b83d127dd00d601a8ff1017602f405f89011f4603c47a5870902ca245201ac0230012426c00184d7207a070416980bb017a02fc4808fa3010603c47a5803901ea423484c800921360fec06a907d122215bc135870704fa09dc389909f2116394404e8161212d008e00480030d1212c4128800280270f6cad092a28013000c84c80d50012008c82980db0026424c0368f4b006a0bac01f87050e0e1c2c39e87130eaa01e481e804b254601cc0f78fa30a2a03bc165908d092e0c940c7909101fe0362025c0132126008c03680351e960bac38787db0e161d54001800920a6036c84c80d500ee3e8c077908d00960b2c28a80e903e6427c19282392121012e03b8fa30046414c03c903d033a3fc402a80030026424c036803500963d2c17587050f5a426405b849728ee425c1a2893480f3004c849802300da00d47a582eb0e0a1eb40019099017604448bc94ab015d01de0099093004601b401a8f4b05d61c143d690530006426405d819f00f240f484b811122f2125ca3b406d8046414c00180bb01d63e8c0558013212642640758fa307b603cc84680030012008c82980db25461c4438c873d0fb652b484f807712de255c11c901900da40f203bd09901d63e8c009909325461c5c3aa80f3211a000c004802320a6036c343868301aa02ec848832500fa2bb40f6877b203204d4561401380263d2c0758fa30006008c82980bb00ee02ae0cf812e80ef02ac0098f4b01d63e8c00180090046414c06d9099253e1d5c3ed807701620cf419f9095212e0f5459d4077a13202ac01190530006002406d852500263d2c0758fa301e6423403b8750820f0f5419f909681b706e40db909101b325bc80c40b181d63e8c00186830d1202dc021804120fa3fc4083886e8157008c829800900061a1c34180bb02a605743bd90188027008c82980030d06426405d8071006a02c480c81b70306149406c909507261b0c055870b0e1e1d543ed926b01b6425c03c8fa300260fa4109800d13c501e60d2807881b742641fb83c481b311742d84013800602fc00993f1020e044424b8ff10167165c81e40b18006002405d810d02a100d6011800900061a1c34180bb02a61dec33e40238012000c3438683017603c47a5802302a61dec45a40238046424c05b80bf017a249484680bb12023e8c0788f4b00061a0c3449099122a1c143b480b107a20f5484b833f069255b481e85c900ee21440d18ff1020e017401a8817043a)) (q (ReplayFast.packedGroup 6 0x1e40189481004500c697393db0a61009684c80351e9600c4082903d004a425400c9093001202ec9a283fd0e0a427c398859108ae204a01ac0310002048490d4031806240f40de803520a6006484980030a2a0024000909900f2039c8c08fa3008a067c95740358032424c000909900f2489c011cf4b0046027a018d30128f614bc0014029807e13fa012c001013e426400c90930006145400083f900f2037405d84191e961f5403f91c32d52406200cd09900524254004800107f200943ea87d10e1200d484b80311f4624547a5807f243605d480c905308ba06dc00c403187d21352012c029212a00c401283f900ba000c28a800900e23d2c07180bf00aa10647d1909707a224541bb870b07461d543f2855d001a124c22b845908ba426c80c834927b640f440a905280e3000c000921b02ea14c2012c3f900020cfc4589097006a1f5402a8f4b02ea0d6c829932b004a2cea02ac0030a2a038c05f8025083100d600491c30e125a8422b80ab1e96245403b4031a12a0fe4001851500020154018833f043e425c9958fa301ba0f5401184191e961f5401a91c30151015621e90950012000403880351e9602bc07183f90006145405f84191f460f4402a4035887a42541fc80030a2a0024055848f07321b141b283690fc21f8c84e87b90faa208cb508381211a425c2b4856b006a15645238175285501c621e909507f2000c28a800908ae123c3f087e30f721f54b50909701b213b403840d9a9be14ba038c40d13de4fc41e88fa301ba1062014c3cf0052426201cc081213900a60388fa3007200a419e80030a2a002448a870f0fb6008c1e883d5212e0244205847729d20364465864901b6427c32783c281b714540008393213a208c84682910572034a06cc00107f60ff484d909f09da13cc31883908047002448a870f0fb61c2c3aa87070e26035c001851508320fec1fe83f72136427c84b94ab01220e0c81e908d102a008c82940298006145400080291f4613540369098817f426400084d50006145407180c480db00241ca8f4b01c601b4062402982064064082903d037a02140318029000614540048001072a0e4c7a5909d2132035c48a80bf0e0a067c39890531332204c84d8457039e10442c880d3213e09d496040af8faa1c2405740d5a11a57a484f40bb8006145400480ba818b0f441f482410831011e06b8009122a011c385909b0eaa2cf2061d08b1022423205fc1bd0072035c00480b1122a0f441ea87050e1e425c39e87db2dd6125c9f78a4707ea427c327841c8163245406b92d680ef01c47d1400587a20f5c9898fa280074264001852520a6001403b909a8007001484d800300ef073c00081fe804b0f547d14003804a424c84c80090002414c0018395073201fc84a909d203211741fc80c5036e09d400c87d1121a208c3249485211900663dc873106f6005409d4003a132414c073800521360094849805d00123d2c0388fa30032245402381830e1e07643ed8387212e0fdc001407180024602023c0e7001200e448a87070e161c4c3aa809b275620541e8810a800b42641fd8519099a0094849805d008e00240029053224a406422d807700e23d2c1ca817508e2295a038c00900e101de22d81c500121cc43f9899909ce40f424b84d680e3038c2bd4005a13214642668025212601740238009000a406422d807114ae3ffc238903d072a02c44cc4071a032116c0ef8519099a060c1ca847117cd006602380091ffe0f8c4df40058376426407383fb0a3200948498009000201fc7a5806100e2218c20c864907a24cac7d1808300722454002870500ee0062038c0e7001201b694c87d4804b4264004800100da426c28c83fb00e2414c012901900fe3d2c05dd3450e1e1f6c05f40258376039c1fd85190012116c061802509ce125c06a903d13321cec3ed80ba81ab0024082807922f210640e987d52072424439a8311027d030e07387f70fae02ee03c841880e34264036909b07f61464004800100e2406422d80bb038a40f426b81c9092e07ec27381750fea3d2c3849344817701b484d909900e2406422d83fb0a320d3c02380090382266405d873b0b0a42543f387fb0e16124c2739345092e12747a5909702ea0e5c8a18a57213a568c965827e80e300040b492f880db01c4829922700020d3c0389053018640640e7909900123d2c9a281fb0e0a1cc43d6814b207a204c22b801300d9030e9ed807f1aa101c61a7800100e240640ec807f073a11a49584071a1321494073807900e240f408281d5295608148bc40718002002403890990a4a205404f4071a13201e40388f4b0a4a039c3a9875723861f6cb548419083e42541fe83f70c920e5c84f9097213a195c84682b90ab101c609890990a4a077c00480710306276a05fc07921f502ee692892c80f300041e8807881633d2c00480010b0a1c2c057c915013f46047d1407784ea0a9415e908c80db142424b80091e964d1438287ad28ee425c20695f32c16144202dd32b1f45011e84c804700da016c849937b013e42541ce807701571174058816b2031027e00483971e964d1438787db013a0bec84b96d308ee16041e8909f07fa43ea03bc05b26f6424c0368047213210f40048077212a0e5c7a593450e161f94247809d8a4a1464829909b082244b203bc05b2126426421e800906f2) (q (ReplayFast.packedGroup 6 0x424c84c8015207a03f400080a100063fc4004804d004900660088fa30002029200ac015007d005e3d987d51675005684c80111f460e9c8f18f4b01c60052008c0031fe2004400c90528023000c7f88017207a068c0084017874e00d400b909b09563d2c0229095039e103406b80031fe2426400881a7032a5a6c89e8041203101161d38035002e426c0e78f4b008a40f42558196808b0d140018ff10346011201ac035072a424c20580031fe2426400883db034640f489a9019007e03741fd845b00a900d684a80031fe2002484c801101ba068c0d3903d226a406402080472136146401a404789561034254913c8083000c7f880090a2a00d401fd09b095627a201ac45d01f60fe40e282f9069600d43e887e1083a106424985ab0be61dc2015c0031fe200660d28010802f3d2c06b8015a12e02440018ff11e9600ec03080090002426428c83fb00ea232c382870b0e1e1ee439887c50fca1f6c485841920320f4401580172126111c477848f212a115ca7484772da6172424b936b074a15a42c08015213e034c13a96cb09c600644bb880080571fcc3dc83fb0a32425c0018ff10012102c2079095213e116432784070ae61814037848f0926182435c84e50672111472a9158802f426428c8f4b07f600240018ff1007601d438787db08320f449f784971e9642640018ff1001200ec03a87050e62242c80c80150e1e1f6c3f987b90a320fec4658017212a0e8c22c85a500de0e0427384e50676071c112401780560f0a00ac0031fe2072c0e880b320a5004684c803f00824234008909d0cae2a9a008c041211a005c7a58011002a017c004855d10a209841c64041802e3d2c008801500be000c7f8804701fa40f404680fb2032002c07c803f213203740208009000202c448a83d107aa1c2484b833f127a0d24108909b21160fec02d90530096443c84f9091038e021a00bc011007e42640008399213a005c327865701a9005e84c8011002a017c02380031fe203ec80c8395212a0fe48f29053008201c40838016802b00fc049800120fa0054466826b2bd6423200ad09901ba000c7f8804101321c548e1805d213a00440278053008e03f481e808d01f6406400a8009000247941ca9053212a14943a883f906fa06e40dd856b212223f484d405d809e0e64008404f807e013c7a5800910a1011e0018ff10082002402387291e95013e049800100ba57ac466404780220e5484c8011008e000c7f880410012425403983d1009e0474393872f0e7a1f9c03b909b08b214642474077867e000c7f883492dce55b481e849711b24fb482981bf063e4242027d09901ba00fc0238011067e42541fc80730732013c84e80770c9e195c84f908d0522521203bd099212a0fe406e80031fe20104004811a809f0f4400480010a2a149428c847b20a6426c13c81cf069209d4100903d02de013a039d099212a0fe4008804701ba000c7f880410012000404d80170e2a1c648e1872b0fb6047420c8b3b0a3211ec829909b070209e41cc909d0cae15ac148908c808f426406e80031fe20104004909707aa026c38a872b023a004400480031fe2010484c909707aa02c47a580dd01361c643ed83f7083211ec99280b480234264849800900063fc495187150e560374223928f002a004201fd09901ba000c7f88041001200fc84984472546004438a8015032100fe324909900063fc4020803f212e0f541fb8016807f00fc324909900063fc40208009008e426c28c83fb11960f3a023c03f213201cc8298525008e0f3a039c03f067a0f3c022c09100063fc40208009122a02c41e884770692125c022903c807f192484c80dd00063fc40208093001242541fc801707a20f5484b8091067e01c4829803f06923d94b73956d207a113c24b80731e9601141864073867e0c7c70785c1018100fe84c909507f21924004800121361464465841d1e961f4417c803f203101c61fc80031fe2010400b83d5212e0f4406e80090a4a24343eb875503de20540dd903d0692426a02ecf4b20fa0024ae8908c80b7000c7f881a50a3a011a02ac08300063fc4004800101f607143de962904ea1ccc7a6871328ae414a022c0031fe2068c07e87050e0e1cf4389818f00063fc40d18001038206fc84d9091081a19e448c80c2807f05bc12c403581f6117ca22945c803300641ca8035003100e61e883d500b500d684c8f4b01c6000c7f8803b0a2a0024000839300ea427436287050e161c3c04087310eaa1f6c01a802b07ea0ff494580d3213e18c43148143052242748468657184100ae0408001083a208c327908d0056427a01ac51500063fc4018909b0a5e242c0e590188063000c7f8800903b2073c0ea901920a640f40ce85ae80474d1491482fa803314c400c901900063fc484984470012008c0e781f52136116c522402380063fc400c901901f6424c84c8009004600967a5811f2689008e1cb80392126000c7f88447072e4274362802302862f82011d09d2132000496581d700022f7cb79864f0c62427a00cc0190396495484990990a2a00247a593450e1e0e943ed82fb212e5b4c2c085bb213e03a40c640198a5e414c84980031fe2111c00c81851532000c7f88001034a06747d1903d009a028cb4d80728033000c7f880092c7a26e40ce903c8007000400180192126009480c81032132) (ReplayFast.packedGroup 6 0x126363868f0092274c2fb885321ee14a4ae589cc80931b5c43e856908ae00c629880310a5100d62fc89ca806316247be81cf0a26249453882cf077e2bca00ad26d05ae4d6a008c015180a00d44f08049006230845c78bbb00224aec2448bde80932eec5c7803513c200546028bed0f022e9a01acbbb171e00c46108015180a0bcc8918c2300922fb423d8bdf1ef208c4553403180622fb400a8481180900c65dd8b8f0d6e003c61180150096278479b842900660a0c607401591f62eec5538b8f006a005461089e10d1a1a6c019804f181e2fec365800f005e308c111822b045a2dd4185821717be00c419382730f4a2f3442386b90b4a45d201ac03518460184ac0868f181d018601a8c23111e2fec5c792ed17da109c3538aa722e6560460b8c0f0a6a14a426687ed174d00d65c78bbb0096278401a8ba680bf45cc15f405d8b063a1a02dc6a1150101662d381b080af08b402b405589860f6201ac04f17f62a9c0c584bf171e086c1798c2324da00d45f6404f971e2eec553888f18461b1c18586a11ef22f7c34884c9174e0c6c161804f18421e4c1798bed0d8214c4211867f0d562dd4b5e8c170f0e307411e871b179a009c2c396d3012e24a488685711f75013e3488bbb111e308c3638b8f154e1adc0198189181e14f411e802f179a088c5ba803104e50056610801509162f7a00acc21009e30840078c23002a00648f8401596ea00bc115822d18461b1c3468aa711f6211c00a8bcd06de0b6c034404f8066303a025c04b03c62a9a025c04d180a012c5ef8ba70ec23f2c2688bfa809b4744294404b89123012008d58f179a55fc60786ad0092308ca1d91232b22169460b853505e627840258bfb097a1cfc553801117bd012e44784fd0db23754a468c0503fa2f7c0a483931fd10126936958f0d5a0bcc024894f180901260248797154d012626684d117f610c46ea96350961011e410924d105e0bfa022c41701ed010635286050616048a005c00b007500fe35c884510961dcc37f90eb0336251a01dc2090342083201cc36f11da413201ac30f23dd00c677f8189006217e401380cf0a7a00d42d28f6e806b3bfc018826305522e3c34d86b9108a1e348778ba680630aa45c78eff031200e40188eff098e1dc401a403985522e3c77f82a7054600e45e68035098e1a6c47a88f90d1a1b1c1858313114a044c28d81bb0812122c0c09293035e0d5c00583e6807316940c48033132a033a018cbcd006200d60078c2280631a6c35c884321ee1dc413684bb17f500ae1548bbe804b1d9c42640238c0a16ac9d9400796ce001c4ea401b8a7a5a0200cc3690bad005e2f78770802b132c2fd8838802304643ef400b869e175a004c0cb283221ca002c5f50b561dc2001c30b282500060008011212e006484990990072002400b8f4b00063fc401d800b0032424c84c80e300ea1c3c3ed8011212e0fdc1c9909d000a414c20c841b0a32426c0e780148033000c7f884470012005c7a58011212e00ec03d9098802f002c1ca90990016004484b80031fe200248498049066a0f4c22383551f3e1ebc3da84970f5a1f9449785c9072e42740a184950922145422b809c80170014829800b039600040ff9095000a414c0058011212e0ffc28a909900323d2c0b78016803300148298011212e000c7f880090076038c011807521261c3c3ed841907a20f544128fa2802f001400d90528017425480c845d0022425c84a901900165a840018ff101f6004484b833707fe002400087bb0f7e1f1c2c283b528ba204cb99909b207a424404688fd2716410a005d09907a2004484b800520a60f541e98fa3104a424a002c005213214740738011212e10040018ff10016424c024833507a610643ea87b32d29002e005909500563e8c00290990a3a0004036932a801700ac7d18005213214740738011212e000419b80172126116403791c30015005e0089097066e001484c851d01ce10041e984190faa005c8e1806e80171f54005401788b200160089097000a0fdc84c4005800a427c00b90910372426c00890970112000c7f88001004a3d2c01d80df09fe006438582810eaa39fc018852521310096000802b0df63e8a002c00500563e8a00cc0610031001600b9091051206e400890970112000c7f880051e96018401d80df0033460c27f4005800a424c00b909105120e5484a80672132004484b80890002039c29280192dfd002e062932a800b005c84882890372004484b808900063fc4004844700523d2c00280630016406401a8fa3004a004484b833500063fc4024800906aa1ebc3da87ad0e5a0ecc08e8497033a530c81e403587ae4a9a002c017212200140739098800b004484b808903720a240148f4b066a000c7f884470092471c3d9800506a900a603080df230600a2012c3d12625005e008909700063fc40048001213200ac07385251f46005c7a5803b004613fc849870f003301643ed80c50145005e0158fa32132039c84d8011212e000c7f88019212a009484983d3002e00d2012d0990002426c0158fa3011623f484f80e7003242540089097066e0094099403587a629aa012c64f2722470c3ea890c8033000404588fd213e076c00890970822034c48f828f21164234329817d072a424a00ac0810002195c327908d20f2427a008c0031fe200447d1801907d2)))) (q (q (ReplayFast.packedGroup 6 0xc2c34d86fd0137169433185fd0b4a0c2c2b4869b0d6e504c150866b2de502662d587768127528cb94408b8ca219540894089860e4932043c5a7008102162f9828c81071b2c99a4081800e0ab203fc5bf06824dc2033c48b17c500a6033802880f7019ca21407980ce4f8a03bc0670e4900ae611802b16f101d6003831a80e755e45b54071800e2e145ce830f17fd01be35090e680db01b449083f1122e22ecba1899312e6091c44a406d86d201bc096812522f62554216806c80df0da442e945080db23dc2b24067919e228403381df03d214c44734067914202140418067035a06a425f84c9022e237c9b588d680cf1d2c3d488c52156001c48140618b8a1bda02cc48d0061013e0038c088097049475b4049977a2aa46128ae7180d01165148984807b104497185bd226d00d61a7844d10e5004e53e84851d1d003e1a78139000f004c16a803d043629c4007803d000e4bb4354821b0d7a16f402295811e4616944478049016e02f429480350a621334162911f01da03c4168834f002200c4025804f00b22e245b78aa1179204d440f4059801e012401e888f0d521af42d2800725da56042de8045016e00d429484cd0a6203c416282d1069e0044025804f161227b4347805914ba2034270405980b22a52027c9ed0022033c0278a95009e01663478bb917662df43518535084e1fb45ca404f96120aa45b88ae1009e1b2c5e2404f80b22daa025cbc317ca2fac02c8be8800f003c35480130d7a0b2400392ed0079001e01e821b14fe004c007803d04360b5c35485bd05c6012c02482b7103614c41ce8a7101da0d0c02783ef2642001a027c013001e00f410d82d7073a012415b86a9111e560440d8377003e096c003c031000e02e423f8b688097003c01e821b22ba0bf4538403d801e59cc01e40478d9a263a01ec00f2246012415b803d00c2012c22a81fd002205240278047006255c42ea80c8809f003c891803d009611540a48049056e0184008804f03fa00c42ea80630191011e024800f22460adc030803d0096004422a8149022e013c9bd81152e3a07f4ac089ed0d52105c01885d50192033c347806716c62dac365804680cf0aa411a8a948097013c0079581009227b4a1d804b00ce01b42d280110062105c2448baf03d6197a036d5ff0061019e0278bc717ae012c027800f2b0201244f6943b0b7a1694024800f002230045da8c03101a174a025c00f0092012ca1d406396ca0aa45d64061801e448c16b800f28760e5c01e845500920184025c04b045d01860fe926f056e00c42ea82cc809f00f414c800f0d52013c40d8b31028e00f46a8816c809f013c01e8298809700440259570809f003c89181fd00620b5c172404b891255ec21f403d801e448c16b800f0d5200f440d943b073207f41728030807b003ca1d839307320d3cac085a500921aa422b948d03fa012c594935b056e21cc0088a07006217541728b3101c214cc0278061007a05947f38fcd1fc63f748c782ef019e05e43e54061856e3bd47a08fab019d013e79f81651fb1012e00782d522450126727800e808b0d9422a808f14e500d61b58388806300c48b9800500922772018c04504d200144ee89df0062278c00785a913ca00d43b8403193be012c02289d52b1e17144eb806113a200144ee803108f6276a025c00513ba004402585d503fa27442f8804504d21a3c11782b70405012e4e88011008a09a402589e3009e27948b9804504d2004400289dd0be21a3c4ef85e71399013e008804504d200144ee868f0be2223c4ec86cb045e2972025c00513ba17c435b85ad001e1dc44f24045800a277402589e313a22734027801122e6277c02289d300bf1e2432d9382809f26b400289dd0d1e563c2e287a70b72275ca1d89d313be27942fb86c7061600c44cb89da8097001401989dc809300cc4f1400590fa01244f1804b000a275c024847d13c5012e4ea935f06d21134084842d06c1012602780490096274c02ac5c30a622244941805e809701243e080110d8e17cc41d89d50d22131c410917310ca277c3028054800b3e2c024806313aa012c03389d3098e278c01787c1002221f4007822d0456272c4f283850d8e0c64002843313bd019e033806313c6050c024804b25da2794134877080cf01244ea806313c64da44ec84bb1396019c97689e480cf01243e08011000a53144ef404b80921f04025801080c7275434880490f820044134804b00923f942da89df0f820044976852913ca133434e814480c350ec4f24055939a532c4e8404fab022792024c9db009e2754024847b13ad0126abf8048809f20ec024404b8bea272a024c0491f1605ea024d13113c5011632480450e7e275a022c0110b4e14d4022804913ca012c4ec937b069e524c40190f70c3614a2025c4bd084e136c4a290b110ca20143f583a10bfd01161e885350d46115c00885a70bee1a3c43b89db09860ac402589d90d96109c2678f750442011402a899f0aaa27e443c835301ca09f43f8820b240204040da83a88097169c29a887b08564dec9b5834f292608cc37c880b0bfa181c30489e50ffe4574a86912328765afc26682d90a8e149c7ba8f0f1dee46cc78140498022223c4ec84270d46115c35484bd0d96169c2fb856915c227e41a782c108aa0b8c77840318dae26b443e856908ae0124265803113a5) (ReplayFast.packedGroup 6 0x1dc1d380948043018c05180850006008c009801503c600c401280a300061a3c00994d7001a59d200dc6c7010a028c001868f00260054025802700ba493434f899703be474cb2a8056803303348b540138026006400386910042006c04e80a3000e022c043402180421f047af80190036001c045809d014644ba010c013000e006c34880488037006c0038093010a020c3e080210bf6010401f80570096028402d803a804300bc00dc021000617e400d4021aea2026a00bc4cd09a2008200ac06d002a4d6c21480ac802b00540518003013e14d43478039010a00b400b86c70daa1eac3a693b51f56391402c935b0a6214a4053811703be45bc855807880b300e400a8429089e045c09580310146018c04c817100b102b60958304810f021c88b4091812202b2024c09d009102d6006844e81672e2c00885a7171101de00680768163125c28940af892e143a002c4b3000902b625a8004815712dc00240a989de0012053c4ed00090296218800480db20ec03640a38146132c03140a3805e00e403184c90025028602e81e90095000e0018c10805b000c016406d800601b2024c0030091027e0018c18813b000c49d409b8006078204cc0030565024e00185388117000c6d3408780063bfa042c00316f5020e001954e80f3000c6ab40718006379a033c0031b65018e0018aa880bb000c55f40598006301a02bc0031959012e0018c648083000c663403f8006313a01dc003187500ce0018afa805f000c5e740278006325a012c00317dd006e0018b768033000c5de401780062e42009c00317c1003621580048007004c0068003000e00bc042822b002e2414476828300b1005e01c80030a2a0e2c00c802f0ee2249c013804b00ad0036006824900050036001800d090e2e62006c00704ca000c00d8011090e000c28a8873000e00cc3468bd917c600bc2e0822316ce003400b8bc117ba14f403c92ca8037000c019801b004a2f640178481045612645e94025890e000a010c6030009006e00191190c92000c34b85ab1f4a17d40138b670d2e16ac35c88450fd606ac2fa8649000e000c1b381dd16f204dc0538004800700cc003801b176e304c0018b8880370624003801b005e08ac111802127f21f040088025177e2e4c5f1869b008216ac60d849923e500963e0801127f2062401d8b6316be0c2c04c8b71298a0094113807080771a5436387c100224fe40178223031217d401d85d723e200fc6ad8844807717d4363802f0446062429e868d069e0d9c80b88210f46017401d8a9515223d3cae4405d8d1a2dfc5d6806306bd00860178223031214f4115822d00661724446800700361a345da8c0916da020c5c386c70616231c00885c10e46157c5e3834f00762a7a00dc021176a00cc6008b6d005e088c0038c090d2a00c45c381890616006c008803f01320064049401b8066300429e801b0e4621cc5e385fb010d00860038031002600bc116822b0f82088c00880210312267404580670d2e16ac02e804106160262033c011000e019c049c68d091646145b38bdb170217d4a62901706bd022e009802f045608b4010899d0062122c5d740138066004c5c440878d2a1b1c752801922610216116802e810702b44394077895e0012039d47d000901c634686c70616231c5b88293052a1a34363830b118e2da2034d2d312c9019686790cb093a412a02fcbeb17d22f0c0638bd2808b45cc5f5403980be239402280332576444c00392bb06ca0fc4a628a030d6a08ac116803911da01a41f5834d2251011645688e526fa4aec003850902520bd402281fd20d901765be803f16bd0106008803f16f1009602e809280471a3c2fc904e80171a3c50f4005801645cc0028bf50d1e0094005800717fe1b1c5d980cb170a2dac011830b0bf2171488b82a10cd5009654e800b000a001c5ff817f00821a043c4802517ea1a3c5d98b8500622c242b34041801600140038bff22aa1af42d2804100222ecc5c28bf7010e2daa020cc9d1bae3abc75580411a51008e347800717fe00445d98b85143e2fda005c00b17f900160058bfd0b8655fc0f3802300222f140398a9d000e2ffcabf883b0d8e2f543488b6b17ca09cc23f8223000a0bcc1734023801601fc5fe400d8b8229ba005c0330016004c694400b80ca002c0038bff153a00445b585f50ee200cc038808b00462fd2005c00b000e064c11f80ca80172c2403b800d0446001c5ff868d0d8e0c643b8803317ea2a745b58bc50a7a002a03cc34f007501de013802500cb01940c4402396d617d40178223000e2ffc34686c704e6008c5e294c517ed019601782230a7a001c5ff868d0d8e4d94391834f153a2dac01d8bc4802f17240a18016804b2bac1db85f918d9004e0198bb70066000c0038c1280070624019802500060a8418180ce80071a6cae49415000617f403285a50066133403b8663099a169435b96f30ef2004a03bc7ab0f461b1c3468ff5010a01da009cbed2166004c26d8f791d5d01960198aa0804b0094185803303121a6c34686b9063a21844228843109a211c3c187ab064e2a8413e84cd081217f418586c70b9242ac0dd80e500ca185432682ab00ef020c5e48f7b17e901963cf87f900ee01e403282e8804b0c2c01282a1013a026c11b831c813b009401980ce804b15a434d86b7013a5bcc01286b8813b)) (q (ReplayFast.packedGroup 6 0x5400182b70022001c0128c2f0d42006a012c00700220adc00a869f0037002c363831b12a20c9c85c8ff71e2e504c3d1803b0c02192c41093391122320c2638c72802b001c011400d80160c6c09a901d08fe0aea005c00700161454028801500161454012800b063641d400a800d0016120c137400d80160c6c83a8017006d002e1568015004e2ec4036801300722fac00d8531173e3a1468c8e8d1c261a3c2fb8fd300c601bc8158187097a0034039800b0c4e012c70b40278036009a025c04b009e005c02395d4804f14c400a8027004b08ec0124027802e00547918b9f0d9a0c6c16f8027084e019c69a82c300ad019e7b18a9e80af005469a806d002600e47e98ec71d9a38c402b8a4a80c7018c032c0470bfa198a031c6050021017e0098f7d0e05014e029805e8037005c0fe800f016a0054003801b0a510006b62800080c305dc000405fa24e000202ed2090001016692b8000809301240004057897212f4718403596e22ee41548010801704f401a800a80ab3e6c9268b6280a3005c0fe404f882200541c8928b085a1132001d57f000501367f28002809716e400140498d76000a023c5c5000501162da8002808316f4001403f8b86000a01ec0031fca2a3201dc2d9000100a600380288067000c7f28044805f001454c402d800a2b1a015c017006100a600b803106360ab4014832f20e500a6014902d226a466c7ad8165200100a60ac815f02ba40047ad922720e5009e001800d089a0d7400a9173007a5b4c03b4025801e02d2011c003177e008c6048017006207ac0128c1300fe00445bc94590f4617d415b802b155607f42628f0515a90096011802717a200e4439868f177e302400b803103d62e4c5bc85f90049009e3478bbf0046302400b803103d62e4c26185f7004b011c5d5402384ca008c5e88027182617dc3478bbf002e00c40128aab03c60ab49264027800620ec5f1957f17e2005c23f8030804b008c5e884cb1555008e5df801700722f8c29880230d22077c13282ad236a4932011c003120a015403081731825006e7be81cf0161004e8b98002801f0b5c0004005975e00140078bd70026134c5c04013800e004c00bc00305e60002009cd15175e003c5eb800514a61e046b5400f800e2f8c5c08003175e0004179803103c60132002c00510e612fc0098bd2800b2f4c00180052afe2f62002c003175e1a3c0028bd7000e003c179803117c62f4c5c081e3114a17c400b4019ab1e000a00bc0032b1e0042009c0a70a510016002800717c500165e986c7175e07a43478005114a022466540058a9a2ebc2fc91610eca30b400b8760800301d4001800501023c6c78c8001001e300c00980152d72563c4398bb90022231c21f40138006003c002800118062fac009803102fe11ec5ed401397d6120c60140058ebe000a000c00324da000c2b480190102001c0119517000219143a0841508260d42000c023003215a412180010102003c003801b2da6001419184110a2257cc86490c1251606cc83382870ada100c85e8029218e0e5c7aa40058ad2008c00d96d3003202040038013271a18fc82490c1218a127400240138046006c00c85690486000404080250ada004c810845b2189004e00c824300020a1cb69800f000e1d041908391251606cc0e981cd068e02ac032801321b6435c8368397080600a41944025a04e116c86e401b803215a412180010102003c00396890c7e0c8c00d40238ad2008c00180190102003c00395170c8a2f9c3a08415005d008e00c8081001e001c01180250c7e00bc5f340238046009600c856904860004040800f000e0c8c5f39689082257ccb0040238ad2003c01196d317ce009428d852521b1009600c8081000e009c864802520e1009e0019517003215a41218001010215b401383971ed200b4017c831218900b600c800722fe0c8415e81b3039a416c8088f43043201ea013c0190102001c863906f004b07341904023803215a412180010102003c00390d117ce5a24000851b06420734834857520e1006e00090d108b610e200cc075000602040078f8f20ce1d7c936801b019a020400780070032431428d8be708b6116481090bf271a5b7cb6980aa8037000c06880cd0102003c00380af00ea43149368012801f0204001801b00461b0435594950d8a1694349868102fe545c2e18075004e014403e8399004a14c42948ef9001e077c05480d3242a0adca3f829f07e617f44f680070022097c80b802120560abc5df40258006008c36280270732170ca8b86c10b4a1aac0bf801b044649b4008802d13da001c012825f0d96017c41f94d700421dd45558bd1005626ca016c531242a0fca013c00300461b142e1800324da006c18a82db00d5009625d84bf1531008e003831b0006006c936803105b6008c0a78f892bf5008e26f92830509006e001926d000e1b0418d868305ba0204047802300362c7c018402380060b9c003831b2a2e020415b86c10d060b7400881ab0b9645cc0bf825f2c7600860038a8f16e22de45b18b6704a62d7a00dc14d2d860b1c16e4013800e004c0ad8be68027133c26d804e8007000c0368012801f02340484003805a003c00180070139003e01c80128007006c36380850146000c3478013002a20fc42987cd21ee00845d8803300ce1a7ca6b86df012e474c03884cd001e) (q (ReplayFast.packedGroup 5 0x2400580630d3a56fc00240118002004400c8017000600640058bb108f62ed4008c013008e00f42944003800e00c4011800300ca003c23f8be6801f07ac23d95bd1705002e0058bae8013002c5ed400580162e62000c011002e001c01882b7003658d418d82ad000249bc197913512260bc41e0905c8003005c018800706360ab4000800f06563f840b28f448003002c003801700360c6cb1a82ad056e008c363800504460044000804903be01747c4801d021e1374017858900121a449ec8055007e06aa00dc0070046489400080410016001c01180170062008400f80750036018c15b803517b64074244815f1806023c7a8402180ea007c01280170062008455e4025800e0004030804108c900862fe82b7000e008c00b80050446077c02f91e71f362d8c5af8b610d4256fa00fc00b056e001c011801700620014111801100020c6c156828b24de0e64020803f0052097c0d58027004a11948d3801f12963e6c01040278016018c3298abb17b5009681881592009006e818815d02be41dc9138f5c800b002c003801b0046009418586c70022000400b8031004e00140f184c90d22334492685e9005a01145d1805b182900b60d58010804f001c00d802500220004013802306162a848e680411545009e003801b004600940088001008a2a8c7a78362804b001c00d801100022a540058baf0992005c018869100461a8436380492c0e2e5416180250daa474c0f2847f0e0213345d882ed014a04c423940258bea2d8a00dc007003600942648a90804b002c5c0401b80162e0401180110d221b1c5be8b5f244a231a006c00b000a2c8a000c02b001a000400d811915290036003800100360464008800d056e3d3c012400d8022054c0038027005a0aa4019926f00b2014c18d82ad0052195c7e090a121120ef4103800c8067004401682a9000e008c03a8c27006609c4000402180160082019c153009a3e22016c01303be001c01180110002006c08c82ad065a1e8487b93c31545009e00985890485009618d898b065e417200dc00b005d0036021922b289d000e0058bd709062f4a000c0110006001c15b804d0026003400d80b3004a04d423f800b056e054c0008fc72d7e0aec7fb400180162ebc00980b3056e000418d901d0616008a012c04d0066169c5f4401b9ff2000480f815d02be41949138f52801b002c0268025024d000e006800b00062ec423f8bae801b004400a801b0552003401383630065009e0018b82801b002c008801b002a0adc003800d08fe00b2006c00b05521b1c0018153061601a433688c710e6451c006401b8016000c008801b230a009623f829a8037) (ReplayFast.packedGroup 1 0x1c0008005176900060038017000200640014007802e29fc0084005802a000400c8005005611ec032800f1761001600980170062001c006800b03d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35857 : (runProg 6 (evenMask 217) (s35857,get4 s35857 0) p35857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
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
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h44 h64 h84 h90 h91 h94 h100 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s35857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R Z7140 u104 104),(R u1 Z3 1)⟩,⟨(R Z809 u96 96),(R (R Z4799 u91 91) u93 93),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1992 7),(R (R Z5172 u20 20) u84 84),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2827,(R Z5652 u96 96),Z2827,Z2827⟩⟩,⟨⟨Z194,(R Z3994 u93 93),Z7510,Z194⟩,⟨(R u7 Z1143 7),Z4894,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2248 44),(R Z5271 u86 86),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u121 Z2956 121),Z5793,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4186 u20 20) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1554,(R Z5003 u78 78),Z1554,Z1554⟩,⟨Z2441,(R Z5462 u91 91),Z2441,Z2441⟩,⟨Z3339,Z6067,Z3339,Z3339⟩⟩,⟨⟨(R Z596 u108 108),Z4586,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1790 u36 36),(R (R (R Z5092 u20 20) u84 84) u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2645,(R Z5562 u93 93),Z2645,Z2645⟩,⟨Z3551,Z6902,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3818,(R Z7248 u28 28),(R u65 Z23 65)⟩,⟨Z859,(R Z4818 u93 93),Z859,Z859⟩,⟨Z2083,(R (R Z5190 u20 20) u84 84),Z2083,Z2083⟩,⟨Z2854,Z5728,Z2854,Z2854⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z4051 u20 20) u78 78) u84 84),Z7603,(R (R Z294 u78 78) u86 86)⟩,⟨Z1182,(R (R (R Z4915 u20 20) u78 78) u84 84),Z1182,Z1182⟩,⟨Z2316,(R Z5289 u86 86),Z2316,Z2316⟩,⟨(R u57 Z3031 57),Z5818,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4332 u91 91),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5019 u78 78),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u44 Z2467 44),(R Z5478 u91 91),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3386,Z6595,Z3386,Z3386⟩⟩,⟨⟨Z656,Z4692,Z656,Z656⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2664,(R Z5583 u93 93),Z2664,Z2664⟩,⟨Z3614,Z6957,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R Z7333 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z4855,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2141,(R (R Z5224 u86 86) u93 93),Z2141,Z2141⟩,⟨Z2874,Z5749,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4124 u20 20) u84 84) u86 86),(R Z7735 u28 28),(R u71 Z324 71)⟩,⟨Z1235,(R (R (R Z4952 u78 78) u91 91) u93 93),Z1235,Z1235⟩,⟨(R u62 Z2360 62),(R Z5309 u86 86),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z5839,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z519,(R Z4392 u93 93),Z519,Z519⟩,⟨(R u65 Z1694 65),(R Z5039 u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z5502 u91 91),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3445,Z6782,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R Z4745 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1909,(R (R Z5138 u20 20) u84 84),Z1909,Z1909⟩,⟨(R u100 Z2704 100),(R Z5614 u96 96),(R u100 Z2704 100),(R u100 Z2704 100)⟩,⟨Z3649,Z7007,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,Z7437,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z4874,Z1079,Z1079⟩,⟨Z2226,(R (R Z5243 u86 86) u96 96),Z2226,Z2226⟩,⟨Z2911,Z5771,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4160 u20 20) u84 84),Z7779,(R u7 Z340 7)⟩,⟨Z1353,(R (R Z4972 u78 78) u93 93),Z1353,Z1353⟩,⟨Z2418,(R (R Z5434 u91 91) u96 96),Z2418,Z2418⟩,⟨Z3254,Z5862,Z3254,Z3254⟩⟩,⟨⟨Z557,(R Z4456 u96 96),Z557,Z557⟩,⟨Z1743,(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),Z1743,Z1743⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5542 u93 93),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3501,Z6885,Z3501,Z3501⟩⟩,⟨⟨Z761,(R (R Z4765 u20 20) u84 84),Z761,Z761⟩,⟨Z1943,(R (R Z5155 u20 20) u84 84),Z1943,Z1943⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5632 u96 96),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3725,Z7073,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R Z7164 u104 104),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z4804 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1997 7),(R (R Z5177 u20 20) u84 84),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2832,Z5712,Z2832,Z2832⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4010,Z7537,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z4899,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2255 44),(R Z5276 u86 86),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u121 Z2963 121),Z5799,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4204 u86 86) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1558,(R Z5007 u78 78),Z1558,Z1558⟩,⟨Z2448,(R Z5466 u91 91),Z2448,Z2448⟩,⟨Z3353,(R Z6309 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z603,Z4628,Z603,Z603⟩,⟨(R u100 Z1796 100),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2649,(R Z5568 u93 93),Z2649,Z2649⟩,⟨Z3579,Z6915,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,Z7257,(R u65 Z28 65)⟩,⟨(R Z887 u20 20),(R Z4828 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 Z2112 121),(R (R (R Z5209 u86 86) u91 91) u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2858,Z5732,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4068 u78 78) u93 93),(R Z7643 u28 28),(R u7 Z304 7)⟩,⟨Z1197,(R (R (R Z4919 u20 20) u78 78) u84 84),Z1197,Z1197⟩,⟨Z2334,(R Z5294 u86 86),Z2334,Z2334⟩,⟨(R u121 Z3045 121),Z5822,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z481,(R Z4344 u91 91),Z481,Z481⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5023 u78 78),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R Z5482 u91 91),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128)⟩,⟨Z3413,Z6720,Z3413,Z3413⟩⟩,⟨⟨(R Z673 u30 30),Z4728,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1873,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1873,Z1873⟩,⟨Z2668,(R Z5598 u96 96),Z2668,Z2668⟩,⟨Z3618,Z6976,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R Z7353 u28 28),(R u1 Z44 1)⟩,⟨Z1032,Z4862,Z1032,Z1032⟩,⟨Z2161,(R (R Z5230 u86 86) u93 93),Z2161,Z2161⟩,⟨Z2878,Z5757,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4134 u20 20) u84 84) u93 93),(R Z7740 u28 28),(R u71 Z328 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z4957 u78 78) u91 91),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u62 Z2367 62),(R (R (R Z5418 u91 91) u93 93) u96 96),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z5844,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4412 u93 93),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u65 Z1701 65),(R Z5043 u78 78),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),(R (R Z5510 u93 93) u96 96),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3451,Z6795,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z733 71),(R Z4750 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1920,(R (R Z5142 u20 20) u84 84),Z1920,Z1920⟩,⟨Z2719,(R Z5618 u96 96),Z2719,Z2719⟩,⟨Z3665,(R Z7043 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R Z7446 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1086,Z4881,Z1086,Z1086⟩,⟨Z2233,(R Z5258 u86 86),Z2233,Z2233⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z5776,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4166 u20 20) u84 84),(R Z7834 u104 104),(R u7 Z344 7)⟩,⟨(R Z1362 u28 28),(R (R Z4980 u78 78) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2425,(R (R Z5438 u91 91) u96 96),Z2425,Z2425⟩,⟨(R (R Z3260 u125 125) u128 128),Z5866,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z573,Z4516,Z573,Z573⟩,⟨(R u100 Z1752 100),(R (R (R Z5064 u20 20) u84 84) u86 86),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2613,(R Z5549 u93 93),Z2613,Z2613⟩,⟨Z3517,Z6889,Z3517,Z3517⟩⟩,⟨⟨Z774,(R (R Z4770 u86 86) u93 93),Z774,Z774⟩,⟨Z1957,(R (R Z5159 u20 20) u84 84),Z1957,Z1957⟩,⟨(R u62 Z2774 62),(R Z5637 u96 96),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3733,Z7079,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3793,(R Z7192 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z4808 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2021 71),(R (R Z5181 u20 20) u84 84),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2839,Z5716,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4028,(R Z7588 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z4906 u20 20) u78 78) u84 84) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5280 u86 86),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5805,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4236 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1571,(R Z5011 u78 78),Z1571,Z1571⟩,⟨Z2452,(R Z5470 u91 91),Z2452,Z2452⟩,⟨Z3372,(R Z6409 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z625,Z4642,Z625,Z625⟩,⟨Z1817,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1817,Z1817⟩,⟨Z2656,(R Z5573 u93 93),Z2656,Z2656⟩,⟨Z3594,Z6923,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,Z7264,(R u65 Z32 65)⟩,⟨Z917,(R Z4833 u96 96),Z917,Z917⟩,⟨(R u121 Z2121 121),(R (R Z5215 u86 86) u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2863,Z5737,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z315 7),(R Z4088 u78 78),(R (R Z7692 u28 28) u104 104),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),(R (R Z4927 u78 78) u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5300 u86 86),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R u121 Z3056 121),Z5826,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z493,(R Z4362 u91 91),Z493,Z493⟩,⟨Z1659,(R Z5030 u78 78),Z1659,Z1659⟩,⟨(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R Z5489 u91 91),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128)⟩,⟨Z3422,Z6739,Z3422,Z3422⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4736 u78 78) u91 91),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1885,(R (R (R Z5118 u20 20) u84 84) u96 96),Z1885,Z1885⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z5604 u96 96),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3633,(R Z6992 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,Z7367,(R u65 Z64 65)⟩,⟨Z1049,Z4866,Z1049,Z1049⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5234 u86 86) u93 93),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z2885,Z5761,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4140 u20 20) u84 84) u96 96),(R Z7751 u28 28),(R u71 Z332 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z4963 u78 78) u91 91),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2404,(R (R Z5424 u91 91) u93 93),Z2404,Z2404⟩,⟨(R u62 Z3188 62),Z5849,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4420 u93 93),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1729,(R Z5048 u78 78),Z1729,Z1729⟩,⟨Z2579,(R (R Z5514 u93 93) u96 96),Z2579,Z2579⟩,⟨Z3470,Z6830,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4755 u20 20) u84 84) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1924,(R (R Z5147 u20 20) u84 84),Z1924,Z1924⟩,⟨Z2740,(R Z5623 u96 96),Z2740,Z2740⟩,⟨Z3689,Z7056,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,(R Z3918 u93 93),(R Z7452 u28 28),Z141⟩,⟨(R Z1101 u30 30),Z4885,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2237 u108 108),(R Z5262 u86 86),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 Z2939 57),Z5781,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4172 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1367,(R (R Z4984 u78 78) u96 96),Z1367,Z1367⟩,⟨Z2430,(R (R Z5442 u91 91) u96 96),Z2430,Z2430⟩,⟨Z3319,Z5871,Z3319,Z3319⟩⟩,⟨⟨Z578,Z4544,Z578,Z578⟩,⟨Z1756,(R (R (R Z5068 u20 20) u84 84) u86 86),Z1756,Z1756⟩,⟨Z2625,(R Z5553 u93 93),Z2625,Z2625⟩,⟨Z3527,Z6893,Z3527,Z3527⟩⟩,⟨⟨Z782,(R Z4775 u86 86),Z782,Z782⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5164 u20 20) u84 84),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2783 62),(R Z5641 u96 96),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3739,(R Z7097 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R Z7217 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z4812 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2052 u36 36),(R (R Z5185 u20 20) u84 84),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2850,Z5723,Z2850,Z2850⟩⟩,⟨⟨Z268,Z4036,(R (R Z7592 u28 28) u104 104),Z268⟩,⟨(R u71 Z1172 71),(R (R (R Z4911 u20 20) u78 78) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2297,(R Z5284 u86 86),Z2297,Z2297⟩,⟨(R u57 Z3021 57),Z5810,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z453,(R (R Z4314 u91 91) u93 93),Z453,Z453⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R Z5015 u78 78),(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,⟨(R u44 Z2459 44),(R Z5474 u91 91),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3380,(R Z6533 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4664,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u100 Z1860 100),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2660,(R Z5578 u93 93),Z2660,Z2660⟩,⟨Z3609,(R Z6936 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,Z7298,(R u1 Z36 1)⟩,⟨(R Z942 u20 20),Z4850,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2128 121),(R (R Z5219 u86 86) u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2868,Z5742,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z319 71),(R Z4114 u78 78),Z7703,(R u71 Z319 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z4931 u78 78) u86 86),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u62 Z2351 62),(R Z5304 u86 86),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R Z3093 u28 28) u64 64),Z5835,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4372 u93 93) u96 96),Z514,Z514⟩,⟨(R u1 Z1674 1),(R Z5035 u78 78),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),(R Z5497 u91 91),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3428,Z6755,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),(R Z4741 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1898,(R (R (R Z5122 u20 20) u84 84) u96 96),Z1898,Z1898⟩,⟨Z2697,(R Z5610 u96 96),Z2697,Z2697⟩,⟨Z3642,(R Z6999 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,Z7428,(R u65 Z68 65)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4870,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u44 Z2194 44),(R (R Z5239 u86 86) u96 96),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R Z2899 u64 64),Z5767,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4152 u20 20) u84 84),(R (R Z7760 u28 28) u104 104),(R u7 Z336 7)⟩,⟨(R u90 Z1328 90),(R (R Z4968 u78 78) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2412,(R (R Z5429 u91 91) u93 93),Z2412,Z2412⟩,⟨Z3231,Z5857,Z3231,Z3231⟩⟩,⟨⟨(R u44 Z550 44),(R Z4441 u96 96),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1738 u36 36),(R Z5054 u78 78),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2590,(R Z5534 u93 93),Z2590,Z2590⟩,⟨Z3489,(R Z6846 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4760 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1934,(R (R Z5151 u20 20) u84 84),Z1934,Z1934⟩,⟨Z2757,(R Z5628 u96 96),Z2757,Z2757⟩,⟨Z3694,Z7068,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z3978 u20 20) u84 84),(R Z7463 u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1135 7),Z4889,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2241,(R Z5267 u86 86),Z2241,Z2241⟩,⟨(R u57 Z2945 57),Z5786,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,(R (R Z4179 u20 20) u84 84),Z387,Z387⟩,⟨(R Z1469 u30 30),(R (R Z4988 u78 78) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2435,(R Z5457 u91 91),Z2435,Z2435⟩,⟨Z3326,Z6029,Z3326,Z3326⟩⟩,⟨⟨Z589,Z4568,Z589,Z589⟩,⟨Z1765,(R (R (R Z5072 u20 20) u84 84) u86 86),Z1765,Z1765⟩,⟨Z2640,(R Z5558 u93 93),Z2640,Z2640⟩,⟨Z3546,Z6898,Z3546,Z3546⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4779 u86 86),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u7 Z1984 7),(R (R Z5168 u20 20) u84 84),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2790 62),(R Z5645 u96 96),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3756,Z7126,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3775,Z7142,(R u1 Z4 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z4800 u91 91) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u7 Z1993 7),(R (R Z5173 u20 20) u84 84),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2828,Z5709,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3997 u96 96),Z7513,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),Z4895,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2249 44),(R Z5273 u86 86),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 Z2957 121),Z5794,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4187 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1555,(R Z5004 u78 78),Z1555,Z1555⟩,⟨Z2443,(R Z5463 u91 91),Z2443,Z2443⟩,⟨Z3341,(R Z6215 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z597 u108 108),Z4595,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1791,(R (R (R Z5093 u20 20) u84 84) u91 91),Z1791,Z1791⟩,⟨Z2646,(R Z5563 u93 93),Z2646,Z2646⟩,⟨Z3572,Z6903,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3821,(R Z7250 u28 28),(R u65 Z25 65)⟩,⟨Z864,(R Z4820 u93 93),Z864,Z864⟩,⟨(R u57 Z2086 57),(R (R Z5191 u20 20) u84 84),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2855,Z5729,Z2855,Z2855⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4052 u20 20) u78 78) u84 84),Z7634,(R Z295 u78 78)⟩,⟨Z1184,(R (R (R Z4916 u20 20) u78 78) u84 84),Z1184,Z1184⟩,⟨Z2318,(R Z5290 u86 86),Z2318,Z2318⟩,⟨(R u57 Z3032 57),Z5819,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z470,(R Z4333 u91 91),Z470,Z470⟩,⟨(R (R Z1605 u91 91) u93 93),(R Z5020 u78 78),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨Z2469,(R Z5479 u91 91),Z2469,Z2469⟩,⟨Z3388,Z6713,Z3388,Z3388⟩⟩,⟨⟨Z657,Z4696,Z657,Z657⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R Z5110 u20 20) u84 84) u93 93),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2665,(R Z5584 u93 93),Z2665,Z2665⟩,⟨Z3615,(R Z6961 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,Z7334,(R u1 Z41 1)⟩,⟨(R (R Z968 u84 84) u91 91),Z4857,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u44 Z2147 44),(R (R Z5225 u86 86) u93 93),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2875,Z5750,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4130 u20 20) u84 84) u91 91),(R (R Z7736 u28 28) u104 104),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z4953 u78 78) u91 91) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2362 62),(R Z5310 u86 86),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R (R Z3121 u108 108) u122 122),Z5840,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z523,(R Z4396 u93 93),Z523,Z523⟩,⟨(R u65 Z1695 65),(R Z5040 u78 78),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),(R Z5506 u91 91),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3446,(R Z6783 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R Z4746 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1911,(R (R Z5139 u20 20) u84 84),Z1911,Z1911⟩,⟨(R u100 Z2706 100),(R Z5615 u96 96),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3651,Z7037,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R Z7439 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,Z4875,Z1080,Z1080⟩,⟨Z2228,(R (R Z5244 u86 86) u96 96),Z2228,Z2228⟩,⟨(R (R (R Z2925 u104 104) u118 118) u128 128),Z5772,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R (R Z2925 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4161 u20 20) u84 84),(R Z7788 u104 104),(R u7 Z341 7)⟩,⟨Z1358,(R (R Z4975 u78 78) u93 93),Z1358,Z1358⟩,⟨Z2420,(R (R Z5435 u91 91) u96 96),Z2420,Z2420⟩,⟨Z3257,Z5863,Z3257,Z3257⟩⟩,⟨⟨(R u44 Z559 44),(R Z4460 u96 96),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1746,(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),Z1746,Z1746⟩,⟨(R Z2610 u122 122),(R Z5543 u93 93),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3503,Z6886,Z3503,Z3503⟩⟩,⟨⟨Z770,(R (R Z4766 u20 20) u84 84),Z770,Z770⟩,⟨Z1948,(R (R Z5156 u20 20) u84 84),Z1948,Z1948⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5633 u96 96),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3727,Z7075,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3782,Z7173,(R u1 Z9 1)⟩,⟨(R u1 Z819 1),(R Z4805 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u71 Z2016 71),(R (R Z5178 u20 20) u84 84),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2834,Z5713,Z2834,Z2834⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4014,(R Z7568 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z4900,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2258 44),(R Z5277 u86 86),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5800,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4212 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1560,(R Z5008 u78 78),Z1560,Z1560⟩,⟨Z2449,(R Z5467 u91 91),Z2449,Z2449⟩,⟨Z3355,Z6315,Z3355,Z3355⟩⟩,⟨⟨Z609,Z4632,Z609,Z609⟩,⟨(R u100 Z1797 100),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2651,(R Z5570 u93 93),Z2651,Z2651⟩,⟨Z3589,Z6919,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,Z7258,(R u65 Z29 65)⟩,⟨(R u90 Z899 90),(R Z4829 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 Z2115 121),(R (R Z5211 u86 86) u91 91),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2859,Z5733,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4072 u78 78) u96 96),(R Z7650 u28 28),(R u7 Z306 7)⟩,⟨Z1198,(R (R (R Z4920 u20 20) u78 78) u84 84),Z1198,Z1198⟩,⟨Z2336,(R Z5295 u86 86),Z2336,Z2336⟩,⟨(R u121 Z3046 121),Z5823,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4348 u91 91),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5026 u78 78),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z5485 u91 91),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3415,Z6731,Z3415,Z3415⟩⟩,⟨⟨(R Z675 u30 30),Z4732,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1874,(R (R (R Z5114 u20 20) u84 84) u93 93),Z1874,Z1874⟩,⟨Z2671,(R Z5599 u96 96),Z2671,Z2671⟩,⟨Z3619,Z6980,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R Z7354 u28 28),(R u1 Z45 1)⟩,⟨Z1044,Z4863,Z1044,Z1044⟩,⟨Z2171,(R (R Z5231 u86 86) u93 93),Z2171,Z2171⟩,⟨Z2879,Z5758,Z2879,Z2879⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7742 u28 28),(R u71 Z329 71)⟩,⟨(R u90 Z1316 90),(R (R Z4958 u78 78) u91 91),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u62 Z2368 62),(R (R Z5421 u91 91) u93 93),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z5845,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z541,(R Z4414 u93 93),Z541,Z541⟩,⟨(R u65 Z1703 65),(R Z5044 u78 78),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),(R (R Z5511 u93 93) u96 96),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3456,(R Z6808 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4751 u20 20) u84 84) u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1921,(R (R Z5143 u20 20) u84 84),Z1921,Z1921⟩,⟨Z2720,(R Z5619 u96 96),Z2720,Z2720⟩,⟨Z3670,Z7044,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,(R Z7447 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z4882,Z1088,Z1088⟩,⟨Z2234,(R Z5259 u86 86),Z2234,Z2234⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),Z5777,(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4168 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R (R Z4981 u78 78) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2426,(R (R Z5439 u91 91) u96 96),Z2426,Z2426⟩,⟨(R (R Z3261 u125 125) u128 128),Z5868,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z574,Z4524,Z574,Z574⟩,⟨(R u100 Z1753 100),(R (R (R Z5065 u20 20) u84 84) u86 86),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2619,(R Z5550 u93 93),Z2619,Z2619⟩,⟨Z3519,Z6890,Z3519,Z3519⟩⟩,⟨⟨Z777,(R (R Z4771 u86 86) u96 96),Z777,Z777⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R Z5160 u20 20) u84 84),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u62 Z2777 62),(R Z5638 u96 96),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3735,Z7083,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,Z7193,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z4809 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2022 71),(R (R Z5182 u20 20) u84 84),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2843,Z5718,Z2843,Z2843⟩⟩,⟨⟨Z247,Z4030,(R Z7589 u28 28),Z247⟩,⟨(R u71 Z1167 71),(R (R (R (R Z4907 u20 20) u78 78) u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z5281 u86 86),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3018,Z5806,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R Z4240 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1574,(R Z5012 u78 78),Z1574,Z1574⟩,⟨Z2453,(R Z5471 u91 91),Z2453,Z2453⟩,⟨Z3373,(R Z6411 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4644,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u100 Z1847 100),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2657,(R Z5574 u93 93),Z2657,Z2657⟩,⟨Z3595,Z6926,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,Z7294,(R u65 Z33 65)⟩,⟨Z935,(R Z4834 u96 96),Z935,Z935⟩,⟨(R u121 Z2123 121),(R (R Z5216 u86 86) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2864,Z5739,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z316 7),(R Z4092 u78 78),(R Z7694 u28 28),(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),(R (R Z4928 u78 78) u86 86),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5301 u86 86),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u121 Z3058 121),Z5830,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z499,(R Z4364 u91 91),Z499,Z499⟩,⟨(R u1 Z1663 1),(R Z5032 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R Z5492 u91 91),Z2507,Z2507⟩,⟨Z3424,Z6749,Z3424,Z3424⟩⟩,⟨⟨Z705,(R (R Z4737 u78 78) u93 93),Z705,Z705⟩,⟨Z1893,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1893,Z1893⟩,⟨Z2693,(R Z5606 u96 96),Z2693,Z2693⟩,⟨Z3635,(R Z6993 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R Z7413 u28 28),(R u65 Z65 65)⟩,⟨Z1062,Z4867,Z1062,Z1062⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5236 u86 86) u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z2888,Z5762,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4148 u20 20) u84 84),(R Z7753 u28 28),(R u71 Z333 71)⟩,⟨(R u90 Z1322 90),(R (R Z4964 u78 78) u91 91),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2407,(R (R Z5425 u91 91) u93 93),Z2407,Z2407⟩,⟨(R u62 Z3191 62),Z5850,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z546,(R Z4428 u96 96),Z546,Z546⟩,⟨Z1731,(R Z5049 u78 78),Z1731,Z1731⟩,⟨Z2581,(R (R Z5515 u93 93) u96 96),Z2581,Z2581⟩,⟨Z3471,Z6837,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4757 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1925,(R (R Z5148 u20 20) u84 84),Z1925,Z1925⟩,⟨Z2741,(R Z5624 u96 96),Z2741,Z2741⟩,⟨Z3690,(R Z7058 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3922 u96 96),(R Z7456 u104 104),(R Z162 u20 20)⟩,⟨(R Z1102 u30 30),Z4886,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2238 u108 108),(R Z5264 u86 86),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 Z2940 57),Z5783,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4176 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1436 90),(R (R Z4985 u78 78) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2431,(R Z5454 u91 91),Z2431,Z2431⟩,⟨Z3320,Z5872,Z3320,Z3320⟩⟩,⟨⟨Z580,Z4548,Z580,Z580⟩,⟨Z1757,(R (R (R Z5069 u20 20) u84 84) u86 86),Z1757,Z1757⟩,⟨Z2630,(R Z5555 u93 93),Z2630,Z2630⟩,⟨Z3528,Z6894,Z3528,Z3528⟩⟩,⟨⟨Z783,(R Z4776 u86 86),Z783,Z783⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R Z5165 u20 20) u84 84),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u62 Z2786 62),(R Z5642 u96 96),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3750,Z7107,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,Z7227,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R Z4813 u93 93) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2053 u36 36),(R (R Z5186 u20 20) u84 84),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2851,Z5725,Z2851,Z2851⟩⟩,⟨⟨Z269,Z4038,(R Z7594 u28 28),Z269⟩,⟨(R u71 Z1174 71),(R (R (R Z4912 u20 20) u78 78) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2304,(R Z5285 u86 86),Z2304,Z2304⟩,⟨(R u57 Z3022 57),Z5811,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4320 u91 91) u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u96 96),(R Z5016 u78 78),(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96)⟩,⟨(R u44 Z2461 44),(R Z5475 u91 91),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3382,(R Z6535 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z651 u93 93),Z4667,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R Z5106 u20 20) u84 84) u93 93),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2661,(R Z5579 u93 93),Z2661,Z2661⟩,⟨Z3610,Z6937,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,Z7301,(R u1 Z37 1)⟩,⟨Z943,Z4851,Z943,Z943⟩,⟨Z2131,(R (R Z5220 u86 86) u91 91),Z2131,Z2131⟩,⟨Z2869,Z5746,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z320 71),(R Z4116 u78 78),Z7704,(R u71 Z320 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z4933 u78 78) u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u62 Z2354 62),(R Z5305 u86 86),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3106,Z5836,Z3106,Z3106⟩⟩,⟨⟨Z515,(R Z4380 u93 93),Z515,Z515⟩,⟨(R u1 Z1675 1),(R Z5036 u78 78),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2535 121),(R Z5498 u91 91),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3430,(R Z6769 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),(R Z4742 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1902,(R (R (R Z5124 u20 20) u84 84) u96 96),Z1902,Z1902⟩,⟨(R u100 Z2698 100),(R Z5611 u96 96),(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3644,Z7002,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R Z7434 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4871,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u44 Z2196 44),(R (R Z5240 u86 86) u96 96),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z2900 u64 64),Z5768,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4154 u20 20) u84 84),(R Z7766 u28 28),(R u7 Z337 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z4969 u78 78) u93 93),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2413,(R (R Z5430 u91 91) u93 93),Z2413,Z2413⟩,⟨(R Z3232 u64 64),Z5858,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z551,(R Z4444 u96 96),Z551,Z551⟩,⟨(R u100 Z1739 100),(R Z5055 u78 78),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2596,(R Z5538 u93 93),Z2596,Z2596⟩,⟨Z3491,(R Z6851 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4761 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1937,(R (R Z5152 u20 20) u84 84),Z1937,Z1937⟩,⟨Z2758,(R Z5629 u96 96),Z2758,Z2758⟩,⟨Z3696,Z7070,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z3979 u20 20) u84 84),Z7465,(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1137 7),Z4890,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2243 44),(R Z5268 u86 86),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u57 Z2947 57),Z5787,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4180 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1470 u30 30),(R (R Z4989 u78 78) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2437,(R Z5458 u91 91),Z2437,Z2437⟩,⟨Z3328,Z6031,Z3328,Z3328⟩⟩,⟨⟨Z593,Z4576,Z593,Z593⟩,⟨(R Z1787 u36 36),(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2642,(R Z5559 u93 93),Z2642,Z2642⟩,⟨Z3547,Z6899,Z3547,Z3547⟩⟩,⟨⟨(R Z806 u78 78),(R Z4781 u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u7 Z1986 7),(R (R Z5169 u20 20) u84 84),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2792 62),(R Z5647 u96 96),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3757,(R Z7128 u28 28),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,Z7144,(R u1 Z5 1)⟩,⟨Z811,(R Z4802 u91 91),Z811,Z811⟩,⟨(R u7 Z1995 7),(R (R Z5175 u20 20) u84 84),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2830,Z5710,Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4006,Z7520,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z4896,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2252 44),(R Z5274 u86 86),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u121 Z2961 121),Z5796,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4188 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1556,(R Z5005 u78 78),Z1556,Z1556⟩,⟨Z2444,(R Z5464 u91 91),Z2444,Z2444⟩,⟨Z3351,Z6305,Z3351,Z3351⟩⟩,⟨⟨(R Z598 u108 108),Z4614,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u100 Z1793 100),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2647,(R Z5564 u93 93),Z2647,Z2647⟩,⟨Z3574,Z6905,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3822,(R Z7255 u28 28),(R u65 Z26 65)⟩,⟨Z871,(R Z4824 u93 93),Z871,Z871⟩,⟨(R u57 Z2089 57),(R (R Z5192 u20 20) u84 84),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2856,Z5730,Z2856,Z2856⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4056 u78 78) u86 86),Z7637,(R (R Z297 u78 78) u86 86)⟩,⟨Z1191,(R (R (R Z4917 u20 20) u78 78) u84 84),Z1191,Z1191⟩,⟨Z2320,(R Z5291 u86 86),Z2320,Z2320⟩,⟨(R u57 Z3033 57),Z5820,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4334 u91 91),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1614,(R Z5021 u78 78),Z1614,Z1614⟩,⟨(R u44 Z2472 44),(R Z5480 u91 91),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3390,Z6717,Z3390,Z3390⟩⟩,⟨⟨Z663,Z4712,Z663,Z663⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R Z5111 u20 20) u84 84) u93 93),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2666,(R Z5585 u93 93),Z2666,Z2666⟩,⟨Z3616,Z6971,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,Z7344,(R u1 Z42 1)⟩,⟨(R Z969 u91 91),Z4859,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u44 Z2149 44),(R (R Z5227 u86 86) u93 93),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2876,Z5754,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7738 u28 28),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4955 u78 78) u91 91),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 Z2364 62),(R Z5311 u86 86),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z5841,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z526,(R Z4400 u93 93),Z526,Z526⟩,⟨(R u65 Z1698 65),(R Z5041 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z5507 u91 91),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3447,Z6784,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),(R Z4747 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1914,(R (R Z5140 u20 20) u84 84),Z1914,Z1914⟩,⟨(R u100 Z2709 100),(R Z5616 u96 96),(R u100 Z2709 100),(R u100 Z2709 100)⟩,⟨Z3661,Z7038,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,Z7442,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z4876,Z1082,Z1082⟩,⟨Z2230,(R (R Z5245 u86 86) u96 96),Z2230,Z2230⟩,⟨(R (R Z2926 u118 118) u128 128),Z5774,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4162 u20 20) u84 84),(R Z7789 u104 104),(R u7 Z342 7)⟩,⟨Z1359,(R (R Z4977 u78 78) u93 93),Z1359,Z1359⟩,⟨Z2422,(R (R Z5436 u91 91) u96 96),Z2422,Z2422⟩,⟨(R (R Z3258 u125 125) u128 128),Z5864,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4464 u96 96),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u100 Z1749 100),(R (R (R Z5062 u20 20) u84 84) u86 86),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5544 u93 93),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3505,Z6887,Z3505,Z3505⟩⟩,⟨⟨Z771,(R (R Z4767 u20 20) u84 84),Z771,Z771⟩,⟨Z1949,(R (R Z5157 u20 20) u84 84),Z1949,Z1949⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z5634 u96 96),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3729,Z7076,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3783,(R Z7178 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z4806 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2018 71),(R (R Z5179 u20 20) u84 84),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2836,Z5714,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4020,(R Z7578 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),Z4901,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2261 44),(R Z5278 u86 86),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5801,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4224 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1563,(R Z5009 u78 78),Z1563,Z1563⟩,⟨Z2450,(R Z5468 u91 91),Z2450,Z2450⟩,⟨Z3357,Z6341,Z3357,Z3357⟩⟩,⟨⟨Z615,Z4636,Z615,Z615⟩,⟨(R u100 Z1799 100),(R (R (R Z5098 u20 20) u84 84) u91 91),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2652,(R Z5571 u93 93),Z2652,Z2652⟩,⟨Z3591,Z6920,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R Z7260 u104 104),(R u65 Z30 65)⟩,⟨(R u90 Z910 90),(R Z4830 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2117 121),(R (R Z5212 u86 86) u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2860,Z5734,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z309 7),(R Z4080 u78 78),Z7654,(R u7 Z309 7)⟩,⟨Z1202,(R (R (R Z4923 u78 78) u86 86) u93 93),Z1202,Z1202⟩,⟨Z2339,(R Z5296 u86 86),Z2339,Z2339⟩,⟨(R u121 Z3047 121),Z5824,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4356 u91 91),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5027 u78 78),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z5487 u91 91),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3417,Z6733,Z3417,Z3417⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4733 u20 20) u78 78) u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1876,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1876,Z1876⟩,⟨Z2677,(R Z5600 u96 96),Z2677,Z2677⟩,⟨Z3620,Z6983,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R Z7356 u28 28),(R u65 Z62 65)⟩,⟨Z1046,Z4864,Z1046,Z1046⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z5232 u86 86) u93 93),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z2882,Z5759,Z2882,Z2882⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4138 u20 20) u84 84) u96 96),(R (R Z7743 u28 28) u104 104),(R u71 Z330 71)⟩,⟨(R u90 Z1317 90),(R (R Z4959 u78 78) u91 91),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2401,(R (R Z5422 u91 91) u93 93),Z2401,Z2401⟩,⟨(R u62 (R u57 Z3131 57) 62),Z5846,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4416 u93 93),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1704 65),(R Z5045 u78 78),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R (R Z5512 u93 93) u96 96),Z2560,Z2560⟩,⟨Z3458,Z6818,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4753 u20 20) u84 84) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1922,(R (R Z5145 u20 20) u84 84),Z1922,Z1922⟩,⟨Z2726,(R Z5621 u96 96),Z2726,Z2726⟩,⟨Z3675,Z7053,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,(R Z7450 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1095,Z4883,Z1095,Z1095⟩,⟨Z2235,(R Z5260 u86 86),Z2235,Z2235⟩,⟨(R u57 Z2937 57),Z5778,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4170 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),(R (R Z4982 u78 78) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2428,(R (R Z5440 u91 91) u96 96),Z2428,Z2428⟩,⟨(R Z3263 u125 125),Z5869,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z575,Z4532,Z575,Z575⟩,⟨(R u100 Z1754 100),(R (R (R Z5066 u20 20) u84 84) u86 86),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2620,(R Z5551 u93 93),Z2620,Z2620⟩,⟨Z3521,(R Z6891 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z779,(R Z4773 u86 86),Z779,Z779⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5162 u20 20) u84 84),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u62 Z2780 62),(R Z5639 u96 96),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3737,Z7084,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,Z7203,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z4810 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2023 71),(R (R Z5183 u20 20) u84 84),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2848,Z5719,Z2848,Z2848⟩⟩,⟨⟨Z263,Z4032,(R Z7590 u28 28),Z263⟩,⟨(R u71 Z1169 71),(R (R (R (R Z4908 u20 20) u78 78) u84 84) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z5282 u86 86),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u57 Z3019 57),Z5808,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,(R Z4244 u86 86),Z436,Z436⟩,⟨Z1577,(R Z5013 u78 78),Z1577,Z1577⟩,⟨Z2454,(R Z5472 u91 91),Z2454,Z2454⟩,⟨Z3375,(R Z6493 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z647 u78 78),Z4646,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u100 Z1848 100),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2658,(R Z5575 u93 93),Z2658,Z2658⟩,⟨Z3596,Z6934,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,Z7295,(R u65 Z34 65)⟩,⟨(R Z938 u20 20),(R Z4836 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2125 121),(R (R Z5217 u86 86) u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2865,Z5740,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z317 7),(R Z4100 u78 78),(R Z7695 u28 28),(R u7 Z317 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z4929 u78 78) u86 86),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5302 u86 86),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R Z3069 u91 91),Z5831,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨Z503,(R Z4366 u91 91),Z503,Z503⟩,⟨(R u1 Z1666 1),(R Z5033 u78 78),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z5493 u91 91),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3425,Z6753,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4738 u78 78) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1894,(R (R (R Z5120 u20 20) u84 84) u96 96),Z1894,Z1894⟩,⟨Z2694,(R Z5608 u96 96),Z2694,Z2694⟩,⟨Z3637,(R Z6995 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R Z7418 u104 104),(R u65 Z66 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4868,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z5237 u86 86) u96 96),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z2891,Z5765,Z2891,Z2891⟩⟩,⟨⟨Z334,(R (R Z4150 u20 20) u84 84),(R (R Z7754 u28 28) u104 104),Z334⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z4965 u78 78) u91 91),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2408,(R (R Z5426 u91 91) u93 93),Z2408,Z2408⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z5852,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z547,(R Z4432 u96 96),Z547,Z547⟩,⟨(R Z1734 u36 36),(R Z5052 u78 78),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2582,(R (R Z5517 u93 93) u96 96),Z2582,Z2582⟩,⟨Z3472,(R Z6839 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4758 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1928,(R (R Z5149 u20 20) u84 84),Z1928,Z1928⟩,⟨Z2743,(R Z5625 u96 96),Z2743,Z2743⟩,⟨Z3691,Z7059,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3976 u78 78),Z7458,(R Z163 u36 36)⟩,⟨Z1129,Z4887,Z1129,Z1129⟩,⟨(R Z2239 u108 108),(R Z5265 u86 86),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 Z2941 57),Z5784,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4177 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R Z4986 u78 78) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨Z2433,(R Z5455 u91 91),Z2433,Z2433⟩,⟨Z3321,Z5971,Z3321,Z3321⟩⟩,⟨⟨Z583,Z4560,Z583,Z583⟩,⟨Z1758,(R (R (R Z5070 u20 20) u84 84) u86 86),Z1758,Z1758⟩,⟨Z2632,(R Z5556 u93 93),Z2632,Z2632⟩,⟨Z3531,Z6895,Z3531,Z3531⟩⟩,⟨⟨Z791,(R Z4777 u86 86),Z791,Z791⟩,⟨Z1977,(R (R Z5166 u20 20) u84 84),Z1977,Z1977⟩,⟨(R u62 Z2787 62),(R Z5643 u96 96),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3753,Z7112,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,Z7239,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z4816 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2055 u36 36),(R (R Z5187 u20 20) u84 84),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2852,Z5726,Z2852,Z2852⟩⟩,⟨⟨Z270,Z4042,(R Z7595 u28 28),Z270⟩,⟨(R u71 Z1175 71),(R (R (R Z4913 u20 20) u78 78) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,(R Z5286 u86 86),Z2310,Z2310⟩,⟨(R u57 Z3029 57),Z5814,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z462,(R Z4328 u91 91),Z462,Z462⟩,⟨(R (R (R Z1602 u91 91) u93 93) u96 96),(R Z5017 u78 78),(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96)⟩,⟨Z2463,(R Z5476 u91 91),Z2463,Z2463⟩,⟨Z3384,(R Z6563 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z653,Z4680,Z653,Z653⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R Z5107 u20 20) u84 84) u93 93),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2662,(R Z5581 u93 93),Z2662,Z2662⟩,⟨Z3611,Z6940,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,(R Z7322 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4852,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2136,(R (R Z5221 u86 86) u91 91),Z2136,Z2136⟩,⟨Z2872,Z5747,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z321 71),(R Z4118 u78 78),(R Z7733 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z4934 u78 78) u86 86),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u62 Z2356 62),(R Z5307 u86 86),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z5837,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z517,(R Z4382 u93 93),Z517,Z517⟩,⟨(R u65 Z1689 65),(R Z5037 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),(R Z5499 u91 91),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3441,Z6770,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R Z4743 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1903,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1903,Z1903⟩,⟨(R u100 Z2700 100),(R Z5612 u96 96),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3645,Z7003,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,Z7435,(R u65 Z70 65)⟩,⟨(R Z1075 u93 93),Z4872,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u44 Z2198 44),(R (R Z5241 u86 86) u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2902 u64 64),Z5769,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4156 u20 20) u84 84),(R Z7767 u28 28),(R u7 Z338 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z4970 u78 78) u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2415,(R (R Z5432 u91 91) u96 96),Z2415,Z2415⟩,⟨(R Z3233 u64 64),Z5859,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u44 Z553 44),(R Z4448 u96 96),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u100 Z1740 100),(R Z5056 u78 78),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2602,(R Z5540 u93 93),Z2602,Z2602⟩,⟨Z3498,Z6855,Z3498,Z3498⟩⟩,⟨⟨Z754,(R (R Z4762 u20 20) u84 84),Z754,Z754⟩,⟨Z1939,(R (R Z5153 u20 20) u84 84),Z1939,Z1939⟩,⟨Z2761,(R Z5630 u96 96),Z2761,Z2761⟩,⟨Z3708,Z7071,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z3980 u20 20) u84 84),(R Z7491 u28 28),(R u100 Z185 100)⟩,⟨(R u7 Z1139 7),Z4891,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2245 44),(R Z5269 u86 86),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u57 Z2948 57),Z5789,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4182 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1472 u30 30),(R (R Z4990 u78 78) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2439,(R Z5460 u91 91),Z2439,Z2439⟩,⟨Z3333,Z6041,Z3333,Z3333⟩⟩,⟨⟨(R Z594 u108 108),Z4580,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1788 u36 36),(R (R (R (R Z5089 u20 20) u84 84) u91 91) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2643,(R Z5560 u93 93),Z2643,Z2643⟩,⟨Z3548,Z6900,Z3548,Z3548⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4782 u86 86),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u7 Z1987 7),(R (R Z5170 u20 20) u84 84),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,(R Z5648 u96 96),Z2825,Z2825⟩,⟨Z3759,Z7137,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R Z7158 u104 104),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z4803 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1996 7),(R (R Z5176 u20 20) u84 84),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2831,Z5711,Z2831,Z2831⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4008,(R Z7522 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z4898,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2254 44),(R Z5275 u86 86),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u121 Z2962 121),Z5797,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4196 u86 86) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1557,(R Z5006 u78 78),Z1557,Z1557⟩,⟨Z2446,(R Z5465 u91 91),Z2446,Z2446⟩,⟨Z3352,Z6307,Z3352,Z3352⟩⟩,⟨⟨Z599,Z4626,Z599,Z599⟩,⟨(R u100 Z1794 100),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2648,(R Z5565 u93 93),Z2648,Z2648⟩,⟨Z3575,Z6906,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R Z7256 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4825 u93 93),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u57 Z2095 57),(R (R (R Z5208 u86 86) u91 91) u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2857,Z5731,Z2857,Z2857⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4064 u78 78) u91 91),Z7641,(R (R Z298 u78 78) u86 86)⟩,⟨Z1196,(R (R (R Z4918 u20 20) u78 78) u84 84),Z1196,Z1196⟩,⟨Z2332,(R Z5292 u86 86),Z2332,Z2332⟩,⟨(R u57 Z3034 57),Z5821,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z480 90),(R Z4340 u91 91),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5022 u78 78),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2478 u64 64),(R Z5481 u91 91),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3412,Z6719,Z3412,Z3412⟩⟩,⟨⟨Z670,Z4716,Z670,Z670⟩,⟨Z1871,(R (R (R Z5112 u20 20) u84 84) u93 93),Z1871,Z1871⟩,⟨Z2667,(R Z5586 u93 93),Z2667,Z2667⟩,⟨Z3617,Z6973,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,Z7351,(R u1 Z43 1)⟩,⟨Z1023,Z4861,Z1023,Z1023⟩,⟨(R u44 Z2151 44),(R (R Z5229 u86 86) u93 93),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2877,Z5755,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4132 u20 20) u84 84) u91 91),(R Z7739 u28 28),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4956 u78 78) u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2365 62),(R Z5312 u86 86),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z5842,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z532,(R Z4408 u93 93),Z532,Z532⟩,⟨(R u65 Z1700 65),(R Z5042 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R Z5508 u91 91),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3449,Z6794,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z725 7),(R Z4749 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1919,(R (R Z5141 u20 20) u84 84),Z1919,Z1919⟩,⟨(R Z2714 u84 84),(R Z5617 u96 96),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3663,Z7042,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R Z7444 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1083,Z4879,Z1083,Z1083⟩,⟨Z2232,(R (R Z5246 u86 86) u96 96),Z2232,Z2232⟩,⟨(R (R Z2927 u104 104) u118 118),Z5775,(R (R Z2927 u104 104) u118 118),(R (R Z2927 u104 104) u118 118)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4163 u20 20) u84 84),(R Z7809 u104 104),(R u7 Z343 7)⟩,⟨Z1360,(R (R Z4978 u78 78) u93 93),Z1360,Z1360⟩,⟨Z2423,(R (R Z5437 u91 91) u96 96),Z2423,Z2423⟩,⟨(R (R Z3259 u125 125) u128 128),Z5865,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4468 u96 96),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u100 Z1750 100),(R (R (R Z5063 u20 20) u84 84) u86 86),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z5548 u93 93),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3506,Z6888,Z3506,Z3506⟩⟩,⟨⟨Z772,(R (R Z4769 u86 86) u91 91),Z772,Z772⟩,⟨Z1950,(R (R Z5158 u20 20) u84 84),Z1950,Z1950⟩,⟨(R Z2771 u125 125),(R Z5636 u96 96),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3732,(R Z7077 u104 104),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,Z7191,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4807 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2019 71),(R (R Z5180 u20 20) u84 84),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2838,Z5715,Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4026,Z7586,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z4904 u20 20) u78 78) u84 84) u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5279 u86 86),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5804,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4232 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1566,(R Z5010 u78 78),Z1566,Z1566⟩,⟨Z2451,(R Z5469 u91 91),Z2451,Z2451⟩,⟨Z3359,(R Z6383 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z621,Z4640,Z621,Z621⟩,⟨Z1805,(R (R (R Z5099 u20 20) u84 84) u91 91),Z1805,Z1805⟩,⟨Z2655,(R Z5572 u93 93),Z2655,Z2655⟩,⟨Z3593,(R Z6922 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,Z7262,(R u65 Z31 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4832 u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u121 Z2119 121),(R (R Z5213 u86 86) u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2862,Z5736,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z314 7),(R Z4084 u78 78),(R Z7688 u28 28),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),(R (R Z4926 u78 78) u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5299 u86 86),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u121 Z3055 121),Z5825,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4360 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5029 u78 78),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z5488 u91 91),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3420,(R Z6738 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4734 u78 78) u86 86),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1879,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1879,Z1879⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z5601 u96 96),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3632,Z6990,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,Z7364,(R u65 Z63 65)⟩,⟨Z1047,Z4865,Z1047,Z1047⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z5233 u86 86) u93 93),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z2884,Z5760,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4139 u20 20) u84 84) u96 96),(R Z7745 u28 28),(R u71 Z331 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z4960 u78 78) u91 91),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2402,(R (R Z5423 u91 91) u93 93),Z2402,Z2402⟩,⟨(R u62 Z3181 62),Z5848,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4418 u93 93),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1712,(R Z5047 u78 78),Z1712,Z1712⟩,⟨Z2576,(R (R Z5513 u93 93) u96 96),Z2576,Z2576⟩,⟨Z3469,Z6823,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1923,(R (R Z5146 u20 20) u84 84),Z1923,Z1923⟩,⟨Z2735,(R Z5622 u96 96),Z2735,Z2735⟩,⟨Z3677,Z7055,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3903 u20 20) u84 84),(R Z7451 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1098 u30 30),Z4884,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2236 u108 108),(R Z5261 u86 86),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z2938 57),Z5780,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4171 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1366 u28 28),(R (R Z4983 u78 78) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2429,(R (R Z5441 u91 91) u96 96),Z2429,Z2429⟩,⟨Z3318,Z5870,Z3318,Z3318⟩⟩,⟨⟨Z577,Z4540,Z577,Z577⟩,⟨Z1755,(R (R (R Z5067 u20 20) u84 84) u86 86),Z1755,Z1755⟩,⟨Z2623,(R Z5552 u93 93),Z2623,Z2623⟩,⟨Z3524,Z6892,Z3524,Z3524⟩⟩,⟨⟨Z780,(R Z4774 u86 86),Z780,Z780⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R Z5163 u20 20) u84 84),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u62 Z2781 62),(R Z5640 u96 96),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3738,Z7086,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3800,Z7204,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z4811 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2044,(R (R Z5184 u20 20) u84 84),Z2044,Z2044⟩,⟨Z2849,Z5722,Z2849,Z2849⟩⟩,⟨⟨Z267,Z4034,(R Z7591 u28 28),Z267⟩,⟨(R u71 Z1171 71),(R (R (R Z4910 u20 20) u78 78) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,(R Z5283 u86 86),Z2295,Z2295⟩,⟨(R u57 Z3020 57),Z5809,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4248 u86 86),Z440,Z440⟩,⟨Z1579,(R Z5014 u78 78),Z1579,Z1579⟩,⟨(R u44 Z2455 44),(R Z5473 u91 91),(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3376,Z6497,Z3376,Z3376⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4652,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u100 Z1854 100),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2659,(R Z5576 u93 93),Z2659,Z2659⟩,⟨Z3606,Z6935,Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z35,Z3832,(R Z7297 u28 28),Z35⟩,⟨(R Z940 u20 20),(R Z4837 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2126 121),(R (R Z5218 u86 86) u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2866,Z5741,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z318 71),(R Z4108 u78 78),Z7697,(R u71 Z318 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z4930 u78 78) u86 86),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R Z2347 u125 125),(R Z5303 u86 86),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3071,Z5832,Z3071,Z3071⟩⟩,⟨⟨Z512,(R Z4368 u91 91),Z512,Z512⟩,⟨(R u1 Z1672 1),(R Z5034 u78 78),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),(R Z5495 u91 91),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3427,(R Z6754 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),(R Z4740 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1897,(R (R (R Z5121 u20 20) u84 84) u96 96),Z1897,Z1897⟩,⟨(R u100 Z2695 100),(R Z5609 u96 96),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3641,(R (R Z6996 u28 28) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z7424 u28 28),(R u65 Z67 65)⟩,⟨(R Z1072 u86 86),Z4869,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2189,(R (R Z5238 u86 86) u96 96),Z2189,Z2189⟩,⟨Z2897,Z5766,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4151 u20 20) u84 84),(R Z7756 u28 28),(R u7 Z335 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2411,(R (R Z5428 u91 91) u93 93),Z2411,Z2411⟩,⟨Z3211,Z5855,Z3211,Z3211⟩⟩,⟨⟨Z548,(R Z4440 u96 96),Z548,Z548⟩,⟨(R Z1735 u36 36),(R Z5053 u78 78),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2586,(R (R Z5519 u93 93) u96 96),Z2586,Z2586⟩,⟨Z3475,(R Z6845 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4759 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1931,(R (R Z5150 u20 20) u84 84),Z1931,Z1931⟩,⟨Z2744,(R Z5626 u96 96),Z2744,Z2744⟩,⟨Z3692,Z7062,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z3977 u20 20) u84 84),Z7460,(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1132 7),Z4888,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2240 u108 108),(R Z5266 u86 86),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 Z2942 57),Z5785,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4178 u20 20) u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1461,(R (R Z4987 u78 78) u96 96),Z1461,Z1461⟩,⟨Z2434,(R Z5456 u91 91),Z2434,Z2434⟩,⟨Z3322,(R Z6011 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z586,Z4563,Z586,Z586⟩,⟨Z1763,(R (R (R Z5071 u20 20) u84 84) u86 86),Z1763,Z1763⟩,⟨Z2635,(R Z5557 u93 93),Z2635,Z2635⟩,⟨Z3545,(R Z6896 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z802,(R Z4778 u86 86),Z802,Z802⟩,⟨(R u7 Z1981 7),(R (R Z5167 u20 20) u84 84),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2789 62),(R Z5644 u96 96),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3754,Z7119,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,Z7246,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z4817 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2056 u36 36),(R (R Z5188 u20 20) u84 84),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2853,Z5727,Z2853,Z2853⟩⟩,⟨⟨Z271,Z4046,(R Z7596 u28 28),Z271⟩,⟨Z1177,(R (R (R Z4914 u20 20) u78 78) u84 84),Z1177,Z1177⟩,⟨Z2313,(R Z5288 u86 86),Z2313,Z2313⟩,⟨(R u57 Z3030 57),Z5816,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4330 u91 91),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5018 u78 78),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u44 Z2465 44),(R Z5477 u91 91),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3385,Z6589,Z3385,Z3385⟩⟩,⟨⟨Z654,Z4684,Z654,Z654⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R (R Z5108 u20 20) u84 84) u93 93),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2663,(R Z5582 u93 93),Z2663,Z2663⟩,⟨Z3613,Z6950,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3841,Z7332,(R u1 Z39 1)⟩,⟨(R Z966 u84 84),Z4853,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 Z2138 44),(R (R (R Z5222 u86 86) u93 93) u96 96),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2873,Z5748,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4122 u20 20) u84 84) u86 86),(R Z7734 u28 28),(R u71 Z322 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z4935 u78 78) u86 86),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u62 Z2358 62),(R Z5308 u86 86),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R (R Z3119 u122 122) u128 128),Z5838,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z518,(R Z4386 u93 93),Z518,Z518⟩,⟨(R u65 Z1692 65),(R Z5038 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R Z5501 u91 91),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3443,Z6779,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R Z4744 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1905,(R (R (R Z5126 u20 20) u84 84) u96 96),Z1905,Z1905⟩,⟨Z2703,(R Z5613 u96 96),Z2703,Z2703⟩,⟨Z3647,Z7006,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,Z7436,(R u65 Z71 65)⟩,⟨Z1077,Z4873,Z1077,Z1077⟩,⟨Z2207,(R (R Z5242 u86 86) u96 96),Z2207,Z2207⟩,⟨(R Z2904 u64 64),Z5770,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4159 u20 20) u84 84),Z7774,(R u7 Z339 7)⟩,⟨Z1352,(R (R Z4971 u78 78) u93 93),Z1352,Z1352⟩,⟨Z2417,(R (R Z5433 u91 91) u96 96),Z2417,Z2417⟩,⟨(R Z3234 u64 64),Z5860,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4452 u96 96),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u100 Z1741 100),(R (R (R (R Z5058 u20 20) u84 84) u86 86) u91 91),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z5541 u93 93),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3500,Z6884,Z3500,Z3500⟩⟩,⟨⟨Z758,(R (R Z4763 u20 20) u84 84),Z758,Z758⟩,⟨Z1940,(R (R Z5154 u20 20) u84 84),Z1940,Z1940⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z5631 u96 96),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3713,(R Z7072 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3990 u91 91),Z7503,(R Z188 u84 84)⟩,⟨(R u7 Z1141 7),Z4892,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2246 44),(R Z5270 u86 86),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2955 121),Z5791,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4184 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R Z5002 u78 78),Z1553,Z1553⟩,⟨Z2440,(R Z5461 u91 91),Z2440,Z2440⟩,⟨Z3335,Z6043,Z3335,Z3335⟩⟩,⟨⟨(R Z595 u108 108),Z4582,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1789 u36 36),(R (R (R Z5091 u20 20) u84 84) u91 91),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2644,(R Z5561 u93 93),Z2644,Z2644⟩,⟨Z3550,Z6901,Z3550,Z3550⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4783 u86 86),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u7 Z1990 7),(R (R Z5171 u20 20) u84 84),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2826,(R Z5650 u96 96),Z2826,Z2826⟩,⟨Z3762,Z7139,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35857 ok35857)
