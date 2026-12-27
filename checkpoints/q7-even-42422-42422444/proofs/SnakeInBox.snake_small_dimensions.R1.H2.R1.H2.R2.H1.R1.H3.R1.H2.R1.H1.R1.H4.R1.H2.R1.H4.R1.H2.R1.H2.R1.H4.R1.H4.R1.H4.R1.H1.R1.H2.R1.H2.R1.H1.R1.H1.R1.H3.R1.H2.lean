import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s41030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 4228128799) (lf 8265105198911463276568) (lf 4228128799) (lf 4228128799)) (node (lf 1414162721943142426) (lf 1144016568390189114) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701903) (lf 96766418878476) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 88255274414891845003001860) (lf 837761897721184296) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 8634058123372137234508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 7305766419586253045782) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 94567329103916) (lf 10134659219) (lf 10134659219)) (node (lf 90067113590792198824411146) (lf 8633995055385167888428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 8634112174264247173210) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994831) (lf 792723700276658212) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214797335) (lf 123154362990688) (lf 2214797335) (lf 2214797335)) (node (lf 132503030800529) (lf 8265123228703135580212) (lf 132503030800529) (lf 132503030800529)) (node (lf 117112082825364) (lf 7305703361494888349704) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204243140798) (lf 8781532989073698357310) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (node (lf 14966841503) (lf 94568469331996) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 128657088397396) (lf 1564735) (lf 1564735)) (node (lf 140202699612375) (lf 6125012668180596998164) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 7527046286980976582794) (lf 3408255) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8412490009117514285188) (lf 8265105207707556298792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973270597) (lf 1144026463994839116) (lf 5973270597) (lf 5973270597)) (node (lf 1108016365720846502) (lf 7010483408616565243930) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 29139004465157) (lf 13690830855) (lf 29139004465157) (lf 29139004465157)) (node (lf 8633913990596238000266) (lf 8634058105779951190060) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 1053967665184194660) (lf 1712209) (lf 1712209)) (node (lf 16175186128) (lf 7305766428382346068006) (lf 16175186128) (lf 16175186128))) (node (node (lf 720660063086346376) (lf 7895909108658213191704) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12282388643) (lf 837769594302578742) (lf 12282388643) (lf 12282388643)) (node (lf 999917328870719638) (lf 108860778528776) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195149) (lf 909834882774548548) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3473751) (lf 11074117765) (lf 11074117765)) (node (lf 123705863938193) (lf 116558702215196) (lf 123705863938193) (lf 123705863938193)) (node (lf 1144019321196232862) (lf 131956025983066) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1585320401457315872) (lf 738671708655091732) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1433735) (lf 954846693215076376) (lf 1433735) (lf 1433735)) (node (lf 100617059360931) (lf 7896017206044386557996) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291179273090748661770) (lf 1026937271326900308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857655943338) (lf 108861986488346) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 6641530511650192507012) (lf 15436177510) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11611185293) (lf 9371999926323713490988) (lf 11611185293) (lf 11611185293)) (node (lf 1080987069898670284) (lf 6051162634893771505672) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1728691) (lf 7010555475006696325162) (lf 1728691) (lf 1728691))) (node (node (lf 120407060603027) (lf 8264916047727113371672) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309015) (lf 954863184614424630) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769429) (lf 6051207673089068548108) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326231) (lf 13556711498) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15235063971) (lf 8855464061865049227292) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 15436021862) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 7010456384819777716246) (lf 15504007363) (lf 15504007363))) (node (node (lf 5436219409) (lf 1035913685262712860) (lf 5436219409) (lf 5436219409)) (node (lf 26940786647049) (lf 837764096744439852) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 8855464093750886432854) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 882793493800976416) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 100615985504407) (lf 981901276328181844) (lf 100615985504407) (lf 100615985504407)) (node (lf 11745452199) (lf 131953475846196) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 7231844327605877866504) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 855780692129726512) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279039888305635348) (lf 117657945423896) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 3691421737) (lf 119859250413626) (lf 3691421737) (lf 3691421737)) (node (lf 12765570287405265141786) (lf 6272613637970259607564) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 1106053) (lf 1106053)) (node (lf 4228112407) (lf 8634058094784834912280) (lf 4228112407) (lf 4228112407)) (node (lf 12550824091) (lf 123158993305676) (lf 12550824091) (lf 12550824091)) (node (lf 69825364418591) (lf 882782498684698636) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125905692565667) (lf 119858042454056) (lf 125905692565667) (lf 125905692565667)) (node (lf 6912860231) (lf 1008918474770874444) (lf 6912860231) (lf 6912860231)) (node (lf 13208400242012121219142) (lf 7453367393773962166294) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 10403111059) (lf 954862086109429812) (lf 10403111059) (lf 10403111059)) (node (lf 96218878664867) (lf 7896161321232462676012) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731147) (lf 9372026973210245202010) (lf 7449731147) (lf 7449731147)) (node (lf 140203773452495) (lf 104464611000356) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214797333) (lf 1053967666459263076) (lf 2214797333) (lf 2214797333)) (node (lf 1080961229026328720) (lf 1008905280631341108) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 47834326425623) (lf 8781442887394336833544) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 111063425695806) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 1409359877) (lf 1409359877)) (node (lf 53328528793629) (lf 8412490002516081475612) (lf 53328528793629) (lf 53328528793629)) (node (lf 11732412989545260630046) (lf 119861129461846) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202699579599) (lf 7305604288900155785236) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 385055) (lf 702645113813434392) (lf 385055) (lf 385055)) (node (lf 1368103) (lf 981877085797302312) (lf 1368103) (lf 1368103)) (node (lf 5973270537) (lf 8634040113371674230868) (lf 5973270537) (lf 5973270537)) (node (lf 9076870067985174806694) (lf 720660608680460314) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516071190675) (lf 14228185172) (lf 99516071190675) (lf 99516071190675)) (node (lf 26941055131661) (lf 8412724198492798189612) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 8855491124144743727206) (lf 62128917192781) (lf 62128917192781)) (node (lf 16174940336) (lf 7674728331454972461094) (lf 16174940336) (lf 16174940336))) (node (node (lf 87971199090824) (lf 702645112806801432) (lf 87971199090824) (lf 87971199090824)) (node (lf 6863008549520194945170) (lf 119858981978166) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 999873890375893000) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 13154058308) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3440987) (lf 13221798021) (lf 13221798021)) (node (lf 1008894837821505688) (lf 125354795368476) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5033730115) (lf 126458870415456) (lf 5033730115) (lf 5033730115)) (node (lf 15101313184) (lf 7231979442191768993812) (lf 15101313184) (lf 15101313184))) (node (node (lf 1695919) (lf 981868290979348504) (lf 1695919) (lf 1695919)) (node (lf 8486285992611741450374) (lf 810742498980167724) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410282221763) (lf 1053958869091172436) (lf 120410282221763) (lf 120410282221763)) (node (lf 876645) (lf 10335485978) (lf 876645) (lf 876645))) (node (node (lf 7822230220957683957892) (lf 983047) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719399) (lf 100067638165556) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898653840) (lf 5534689829625983565832) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147495) (lf 7674701312056231444522) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073901723) (lf 9371720692151699734552) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841239) (lf 1008906380142968886) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865689) (lf 7453160222693544607756) (lf 66526426865689) (lf 66526426865689)) (node (lf 3391773) (lf 13959364688) (lf 3391773) (lf 3391773)))) (node (node (node (lf 6198790635083801870468) (lf 3457381) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12013887651) (lf 6715389554328785485864) (lf 12013887651) (lf 12013887651)) (node (lf 5704818693) (lf 139653681234026) (lf 5704818693) (lf 5704818693)) (node (lf 8634112179769926238370) (lf 6125057705276382412822) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14026940557) (lf 774711504212951080) (lf 14026940557) (lf 14026940557)) (node (lf 92919941079177) (lf 119858310889516) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167996941) (lf 9371981935014948159574) (lf 5167996941) (lf 5167996941)) (node (lf 69826438291503) (lf 936836689329520672) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118208171532435) (lf 116557561659476) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452263) (lf 8633995059783214399540) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 6272631650169745866760) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147481) (lf 7674737344151785357360) (lf 8121147481) (lf 8121147481))) (node (node (lf 88521223397517) (lf 126454038577176) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120623145) (lf 128655343566906) (lf 8120623145) (lf 8120623145)) (node (lf 120410684874907) (lf 7453205258689818394636) (lf 120410684874907) (lf 120410684874907)) (lf 3260711)))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 1597573) (lf 1597573)) (node (lf 10805829783) (lf 8634103130781108699160) (lf 10805829783) (lf 10805829783)) (node (lf 855786745484361882) (lf 131955086458956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862875) (lf 936825694213242892) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 112710479126669) (lf 3473785) (lf 112710479126669) (lf 112710479126669)) (node (lf 99517145063557) (lf 128654135607336) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023044291) (lf 9371972922318135263308) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 7674755344256643710998) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 12214255623) (lf 14161240211) (lf 14161240211)) (node (lf 129205167038635) (lf 8855392013067104190508) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966989007) (lf 9371972933313251541088) (lf 14966989007) (lf 14966989007)) (node (lf 8855513644349823500462) (lf 936838888352776228) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 48930482233353) (lf 128652189565034) (lf 48930482233353) (lf 48930482233353)) (node (lf 3691421747) (lf 1026919679140855860) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 8781505937789120135176) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3318163) (lf 999903577189843006) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 10625473221738958618640) (lf 9371720694350722990108) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 140200551866551) (lf 128657222615126) (lf 140200551866551) (lf 140200551866551)) (node (lf 9371954918371161194654) (lf 6125039689778361270292) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1187975) (lf 810731505138958360) (lf 1187975) (lf 1187975)) (node (lf 88859811120682653817520134) (lf 8855464068462118993960) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352457) (lf 981901275053113428) (lf 5973352457) (lf 5973352457)) (node (lf 7181459499) (lf 792718202718519322) (lf 7181459499) (lf 7181459499))) (node (node (lf 86321931657349) (lf 14362435670) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879686315) (lf 9371954890327439704108) (lf 11879686315) (lf 11879686315)) (node (lf 101553901350691461298487312) (lf 1144040757646000230) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 811091) (lf 891803991590617126) (lf 811091) (lf 811091))) (node (node (lf 32437539397651) (lf 7895963151853741735960) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557072917) (lf 128655075131446) (lf 3557072917) (lf 3557072917)) (node (lf 48934106603545) (lf 130851011411976) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293455) (lf 114362497499206) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3244383) (lf 319495) (lf 319495)) (node (lf 2617548835) (lf 10469965852) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 139653010145376) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 891794095985967124) (lf 1859683) (lf 1859683))) (node (node (lf 2214731789) (lf 774704907143184412) (lf 2214731789) (lf 2214731789)) (node (lf 1384489) (lf 8043600165833586163756) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 8855419057754612645974) (lf 129207314800843) (lf 129207314800843)) (node (lf 925773) (lf 747685504979615776) (lf 925773) (lf 925773))) (node (node (lf 84022336846697872777953286) (lf 17046757502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243499) (lf 112162266251316) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 5682272789415183171592) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 107763548586026) (lf 8523800663) (lf 8523800663))) (node (node (lf 8043618172539944263818) (lf 8633886957998994522136) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135802505322647) (lf 8855473083357955145782) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901657) (lf 6272586616372495335436) (lf 8120901657) (lf 8120901657)) (node (lf 3178785) (lf 15972810840) (lf 3178785) (lf 3178785)))) (node (node (node (lf 106507) (lf 3457383) (lf 106507) (lf 106507)) (node (lf 55528894275619) (lf 8412490009113151242280) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377247941) (lf 8043735291414593568844) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 738672808166719510) (lf 6778560549) (lf 6778560549))) (node (node (lf 11879587985) (lf 1035920282600914984) (lf 11879587985) (lf 11879587985)) (node (lf 96768366002340) (lf 128654404042796) (lf 96768366002340) (lf 96768366002340)) (node (lf 112713566560397) (lf 1144031961552978006) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090831) (lf 122056528871456) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7895918115861830975622) (lf 117656804851798) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11215841098488869093392) (lf 8265096207105371308084) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531272257522516036) (lf 7231871349203642138632) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1720444884563640414) (lf 936845485422542896) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10537361549) (lf 139648178307096) (lf 10537361549) (lf 10537361549)) (node (lf 8120606745) (lf 918836586618650682) (lf 8120606745) (lf 8120606745)) (node (lf 120410617757850) (lf 90169349013516) (lf 120410617757850) (lf 120410617757850)) (lf 3260715)))) (node (node (node (node (lf 1204363) (lf 3244351) (lf 1204363) (lf 1204363)) (node (lf 12819095707) (lf 1053925883742339096) (lf 12819095707) (lf 12819095707)) (node (lf 1482925) (lf 119860995244116) (lf 1482925) (lf 1482925)) (node (lf 123710025162911) (lf 122055186694156) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (node (lf 125905692565637) (lf 918826691014000680) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575395639430) (lf 1053954471044661324) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726941351) (lf 1071939182068957206) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 29139004465171) (lf 12483354682) (lf 29139004465171) (lf 29139004465171)) (node (lf 129205167022243) (lf 8634040091381441675308) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 9372026976508780085344) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 130852890460196) (lf 1974385) (lf 1974385))) (node (node (lf 84122774184073) (lf 139647305891960) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550840499) (lf 1080962874669400116) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 107761266884616) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (node (lf 123705863954589) (lf 100066027552796) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551833759) (lf 123159932829786) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 7305631310497920057364) (lf 1843297) (lf 1843297))) (node (node (lf 1302667) (lf 10201653272) (lf 1302667) (lf 1302667)) (node (lf 127004935774371) (lf 1053934679835361320) (lf 127004935774371) (lf 127004935774371)) (node (lf 1663051) (lf 1008922872817385556) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 8191210137324945391642) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136316053) (lf 15033524320) (lf 117110136316053) (lf 117110136316053)) (node (lf 11611234445) (lf 9371972904725949218860) (lf 11611234445) (lf 11611234445)) (node (lf 132506252353741) (lf 1144046255204139120) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023635) (lf 936839987864404006) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 94568200896536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12148056213) (lf 8633995060882726027318) (lf 12148056213) (lf 12148056213)) (node (lf 8120901719) (lf 7305577262904345001996) (lf 8120901719) (lf 8120901719)) (node (lf 3211543) (lf 122059079008326) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3375457) (lf 1368199) (lf 1368199)) (node (lf 6644097059) (lf 8634031075386093895708) (lf 6644097059) (lf 6644097059)) (node (lf 15235342531) (lf 15301804132) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 999880487445659668) (lf 15772459235) (lf 15772459235))) (node (node (lf 3288473609) (lf 10470088732) (lf 3288473609) (lf 3288473609)) (node (lf 3288670247) (lf 819749698234925100) (lf 3288670247) (lf 3288670247)) (node (lf 8634058124478226456714) (lf 8855446079352376918102) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 630829) (lf 7231979448788838760480) (lf 630829) (lf 630829))) (node (node (lf 84023517546408279781031942) (lf 1080976070084001868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702699) (lf 123157382692916) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 675614716802023432) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 909820589123387434) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236565) (lf 7822257240352062128152) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107989974220161174) (lf 9372026953419035902006) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1558297154224275530) (lf 7453178237092054122508) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293473))) (node (node (node (lf 1155211) (lf 3342703) (lf 1155211) (lf 1155211)) (node (lf 55528894341157) (lf 810740299956912168) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839618) (lf 8043744298613848326220) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369781412) (lf 6494019608349008805910) (lf 15369781412) (lf 15369781412))) (node (node (lf 1204243) (lf 11543863340) (lf 1204243) (lf 1204243)) (node (lf 96768365985928) (lf 7822338316140471222316) (lf 96768365985928) (lf 96768365985928)) (node (lf 114362968260748) (lf 9371954915616207143002) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507192058031) (lf 7010528450110397169700) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1253401) (lf 1008926172627337306) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 8043744285419708792884) (lf 132503030849705) (lf 132503030849705)) (node (lf 117112149942421) (lf 91268592222216) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310257855) (lf 130853695766576) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 720662262378037388) (lf 8265096191712208519192) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1531963) (lf 8855464078357723643962) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 93467883945996) (lf 53332690034767) (lf 53332690034767)) (lf 3244337))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 286725) (lf 286725)) (node (lf 2080595991) (lf 963853891194765336) (lf 2080595991) (lf 2080595991)) (node (lf 12819325099) (lf 116561923440716) (lf 12819325099) (lf 12819325099)) (node (lf 69825364451415) (lf 7231979437793722482700) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 42334217805837) (lf 3473779) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119098552483) (lf 112161460944936) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026937276964839556) (lf 8855419052257054507084) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029808365607) (lf 855766398478565398) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 10403094675) (lf 12080701492) (lf 10403094675) (lf 10403094675)) (node (lf 90068884478223274941366282) (lf 8855355984270085161004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 9371981937213971415130) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 96768029491236) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 48930482233367) (lf 123154631426144) (lf 48930482233367) (lf 48930482233367)) (node (lf 797232803100295312) (lf 8855419039062914973748) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295793812) (lf 7674638242969750470664) (lf 14295793812) (lf 14295793812)) (node (lf 140203706269886) (lf 891817185730150462) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1597603) (lf 3424585) (lf 1597603) (lf 1597603)) (node (lf 8191210140627843104918) (lf 7527046286976412385308) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705591) (lf 131955623329876) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245099679) (lf 6272586620770541846548) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 7527046286980775231620) (lf 3441023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8412526037914533249156) (lf 8855401018067335692328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4765294601) (lf 8043744303011894837332) (lf 4765294601) (lf 4765294601)) (node (lf 1071983720075411622) (lf 7231844337501482516506) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 46732801187861) (lf 13690830859) (lf 46732801187861) (lf 46732801187861)) (node (lf 8633913991695749628042) (lf 8855419034664868462636) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510223439) (lf 9371999957110039068772) (lf 6510223439) (lf 6510223439)) (node (lf 16175186096) (lf 855775194571587622) (lf 16175186096) (lf 16175186096))) (node (node (lf 87971199107220) (lf 8264843990133075312664) (lf 87971199107220) (lf 87971199107220)) (node (lf 12282388627) (lf 112162400469046) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 909801897425715208) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244301) (lf 936856480538820676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 123705863905425) (lf 117658213859356) (lf 123705863905425) (lf 123705863905425)) (node (lf 1144019320927797406) (lf 14630715482) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1585320401054597152) (lf 747678907909849108) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1695879) (lf 963853892201398296) (lf 1695879) (lf 1695879)) (node (lf 127005875298467) (lf 8412526040109193527340) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813212455107) (lf 8855473099850629562452) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207784521898) (lf 909811793030365210) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7822122132367603810436) (lf 15704580202) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 792728653582860428) (lf 1080958476622889004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322190992) (lf 6272523563778688778248) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 135255098540210) (lf 792726998811541546) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 120409073885339) (lf 8412490000317058220056) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691307031) (lf 8486466144289054965814) (lf 3691307031) (lf 3691307031)) (node (lf 53332287332377) (lf 6272568601973985820684) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195163) (lf 1071967769371279434) (lf 3195163) (lf 3195163)))) (node (node (node (lf 92918464454789) (lf 3539297) (lf 92918464454789) (lf 92918464454789)) (node (lf 11476983971) (lf 1026906485001322524) (lf 11476983971) (lf 11476983971)) (node (lf 5704884293) (lf 139653412798566) (lf 5704884293) (lf 5704884293)) (node (lf 15504007331) (lf 693636811892932630) (lf 15504007331) (lf 15504007331))) (node (node (lf 9731940489) (lf 1053928084040663068) (lf 9731940489) (lf 9731940489)) (node (lf 2751766537) (lf 112161729380396) (lf 2751766537) (lf 2751766537)) (node (lf 5436448843) (lf 1026938370838528086) (lf 5436448843) (lf 5436448843)) (node (lf 69826572574767) (lf 7674737335355692335136) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171548823) (lf 1008922873824018516) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226795) (lf 12080578612) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 7305631303900850290696) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 104465416306736) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279039888305635340) (lf 119856968712216) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 3691421721) (lf 123157785346106) (lf 3691421721) (lf 3691421721)) (node (lf 122610245066955) (lf 7010483400919983849484) (lf 122610245066955) (lf 122610245066955)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3309881) (lf 1138821) (lf 1138821)) (node (lf 6375596055) (lf 9371927857734559154200) (lf 6375596055) (lf 6375596055)) (node (lf 12550758555) (lf 125358016593996) (lf 12550758555) (lf 12550758555)) (node (lf 105784551419033653416149022) (lf 891789697939456012) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 81000834017453136398098442) (lf 3408249) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 125906229436579) (lf 123156577386536) (lf 125906229436579) (lf 125906229436579)) (node (lf 6912925767) (lf 8634103159368411021388) (lf 6912925767) (lf 6912925767)) (node (lf 13208400242012121219110) (lf 7674728322658879438870) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 12013723795) (lf 954862086377865268) (lf 12013723795) (lf 12013723795)) (node (lf 129204361732267) (lf 8043735273822407524396) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 1144034160576233562) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 891802892078989348) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677893641) (lf 125353654681700) (lf 1677893641) (lf 1677893641)) (node (lf 1080961229026295952) (lf 9371954894725486215220) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038939215151174) (lf 7231979435594699227144) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 936853182003937342) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (node (lf 18143888220177) (lf 8633850931400998748188) (lf 18143888220177) (lf 18143888220177)) (node (lf 11732696719070564040734) (lf 123159664394326) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202699579551) (lf 7453178241490100633620) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 647215) (lf 702645114081869848) (lf 647215) (lf 647215)) (node (lf 56628540153895) (lf 8855446054063609479208) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973352517) (lf 963886876543598676) (lf 5973352517) (lf 5973352517)) (node (lf 1925227) (lf 738675007189975066) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235091) (lf 14227767307) (lf 117108257235091) (lf 117108257235091)) (node (lf 24741897609229) (lf 8634085127377715462188) (lf 24741897609229) (lf 24741897609229)) (node (lf 7584096337) (lf 1053968764695822438) (lf 7584096337) (lf 7584096337)) (node (lf 974947) (lf 882796792335859750) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 9371648634557661675544) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 123157516910646) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 9127526408) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 1071964470836396100) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7231862348606289805445) (lf 3490139) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1008894837821505680) (lf 126454307012636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5033746499) (lf 128657893703776) (lf 5033746499) (lf 5033746499)) (node (lf 123709957996704) (lf 855765298966937620) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 7600842271574581133446) (lf 1053925885017407512) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8486322021408760414342) (lf 100067101294636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129206375243971) (lf 1080980466855444564) (lf 129206375243971) (lf 129206375243971)) (node (lf 876621) (lf 1071941381092212762) (lf 876621) (lf 876621))) (node (node (lf 7822230220957885309060) (lf 1106040) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228259887) (lf 8264961099116549947444) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 5682263782215928414216) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 855777393594843178) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868947) (lf 6862999526919656341528) (lf 120409073868947) (lf 120409073868947)) (node (lf 100617327796375) (lf 8634103147273783115830) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967257) (lf 7674521151578461880332) (lf 8120967257) (lf 8120967257)) (node (lf 3440925) (lf 122059750096976) (lf 3440925) (lf 3440925)))) (node (node (node (lf 684626317392527492) (lf 3359079) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15235113123) (lf 94569274638376) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 16107110512) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 6272631657866327261206) (lf 1876069) (lf 1876069))) (node (node (lf 10805715081) (lf 11275395112) (lf 10805715081) (lf 10805715081)) (node (lf 97318121824393) (lf 123156845821996) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388872717) (lf 1053959968602800214) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 999887084515426336) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118209782145171) (lf 981902375571374166) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040583343) (lf 8855355988668131672116) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 6493992579054663139336) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 891809489148756016) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805813403) (lf 128653061865496) (lf 10805813403) (lf 10805813403)) (node (lf 8120623129) (lf 131953878499386) (lf 8120623129) (lf 8120623129)) (node (lf 122060489244874) (lf 720652912099065868) (lf 122060489244874) (lf 122060489244874)) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 12819112095) (lf 8855464059666025971736) (lf 12819112095) (lf 12819112095)) (node (lf 1532085) (lf 13691191372) (lf 1532085) (lf 1532085)) (node (lf 123710025195679) (lf 999876089399148556) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 112711552868493) (lf 3506553) (lf 112711552868493) (lf 112711552868493)) (node (lf 125906229469349) (lf 131952670539816) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 8855473095452583051340) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526567) (lf 909809594007109654) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7748434236364146507923) (lf 12214919222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816082649251) (lf 954857687056285740) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 9371981940512506298464) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762365821102) (lf 999889283538681892) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5972959257) (lf 131949449314311) (lf 5972959257) (lf 5972959257)) (node (lf 3959857203) (lf 8634112153373526245428) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 7305793433487435923464) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 12751405118) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 87046200935750735069642768) (lf 98966515908636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200551866543) (lf 131955757547606) (lf 140200551866543) (lf 140200551866543)) (node (lf 9371954918371161129118) (lf 6272613642368306118676) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1302673) (lf 819738704125280280) (lf 1302673) (lf 1302673)) (node (lf 88859811120685952419553286) (lf 1026913082071089192) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477229061658427460) (lf 9371927890719907987540) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 7181262891) (lf 96767358402586) (lf 7181262891) (lf 7181262891))) (node (node (lf 117108525703317) (lf 14630838362) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318390292621) (lf 8634103141776224976940) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 1080992561483350122) (lf 123709085573325) (lf 123709085573325)) (node (lf 679987) (lf 8191246172719034187814) (lf 679987) (lf 679987))) (node (node (lf 50029725442067) (lf 8264898033328603856920) (lf 50029725442067) (lf 50029725442067)) (node (lf 1387137825643986964) (lf 131953610063926) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510288983) (lf 6124985642184786214924) (lf 6510288983) (lf 6510288983)) (node (lf 3326223) (lf 999907975236354118) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (node (lf 2885984291) (lf 139648446742556) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 126459138850916) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 8191246162823429537812) (lf 6913040483) (lf 6913040483))) (node (node (lf 3288473613) (lf 810733703893778460) (lf 3288473613) (lf 3288473613)) (node (lf 26940786663461) (lf 8264961094718503436332) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768067) (lf 981902374564741206) (lf 129207314768067) (lf 129207314768067)) (node (lf 925741) (lf 765699903489130528) (lf 925741) (lf 925741))) (node (node (lf 84023517438318590189256710) (lf 17046790270) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243495) (lf 116560312827956) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 5903633718300100444168) (lf 6107586627) (lf 6107586627)) (node (lf 8523800631) (lf 7453376411968333201450) (lf 8523800631) (lf 8523800631))) (node (node (lf 8043618171440365453450) (lf 810731503863889944) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135801968320663) (lf 9371981917422762115126) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 7010456379322219577356) (lf 1794139) (lf 1794139)) (lf 3211553))) (node (node (node (lf 221195) (lf 3211631) (lf 221195) (lf 221195)) (node (lf 29140078370853) (lf 8855211866882985787432) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 8412670172889455689804) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603336999258325028) (lf 747680007421476886) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14027071633) (lf 1053934681110429736) (lf 14027071633) (lf 14027071633)) (node (lf 792726454291169416) (lf 131952938975276) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912724033677) (lf 8412724223781565628506) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090799) (lf 7010510435711887654948) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7896026202252887867526) (lf 117657073287254) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 91882494582086001678942224) (lf 8412670159695316156468) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1531272257522515988) (lf 7305658325498614562824) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1720444884563640382) (lf 114361021104176) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88521223348365) (lf 7822338305145354944536) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120508441) (lf 8412670162993851039802) (lf 8120508441) (lf 8120508441)) (node (lf 999919527894007962) (lf 747674509863337996) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309867)))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 14966579355) (lf 92369446043676) (lf 14966579355) (lf 14966579355)) (node (lf 1482909) (lf 123159530176596) (lf 1482909) (lf 1482909)) (node (lf 140202833862863) (lf 5903633724897170210836) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 125906229436549) (lf 7896161319033439420456) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575865442438) (lf 9371999943915899535436) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143297191) (lf 122055857782806) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 29139004497941) (lf 12483387450) (lf 29139004497941) (lf 29139004497941)) (node (lf 6862972516324592599178) (lf 963864886311043116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 1144037459111116896) (lf 14966972615) (lf 14966972615)) (node (lf 7584211025) (lf 792724799788285990) (lf 7584211025) (lf 7584211025))) (node (node (lf 88520954929289) (lf 6862891440528599253016) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148170915) (lf 9372026952319524274228) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 7674737322161552801800) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260681) (lf 891820484265033796) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 123705863954585) (lf 102265050841116) (lf 123705863954585) (lf 123705863954585)) (node (lf 860289795624386718) (lf 125358956118106) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690018337) (lf 7453205263087864905748) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1433739) (lf 10201686040) (lf 1433739) (lf 1433739)) (node (lf 100617059377319) (lf 1144006672785539112) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979623499) (lf 9371954912317672259668) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411765419) (lf 882790195266093082) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117108525670533) (lf 15301927012) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879686309) (lf 1035922480349102124) (lf 11879686309) (lf 11879686309)) (node (lf 123709085556881) (lf 5460866824533992112136) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 114360350015526) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897410068490) (lf 7822194189957278826520) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 99517749035156) (lf 8855355989767643299894) (lf 99517749035156) (lf 99517749035156)) (node (lf 5973401625) (lf 7453151215494289850380) (lf 5973401625) (lf 5973401625)) (node (lf 3227927) (lf 130855172161606) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3408225) (lf 1630343) (lf 1630343)) (node (lf 11208532131) (lf 954848890963263516) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 139653278580836) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 9932832788) (lf 15369789635) (lf 15369789635))) (node (node (lf 5435957257) (lf 10470121500) (lf 5435957257) (lf 5435957257)) (node (lf 26940786663433) (lf 102266124582956) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058123378647646346) (lf 1008923972329013334) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 855771896036704288) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301523) (lf 112159515148364) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702695) (lf 125356405981236) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 8191029983444245594120) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 999892582073565226) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236557) (lf 8633913979596758794264) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107986125593821334) (lf 112162668904506) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558297154224275482) (lf 7674539165976971395084) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178789))) (node (node (node (lf 1269899) (lf 3482023) (lf 1269899) (lf 1269899)) (node (lf 55528894275589) (lf 100066832859176) (lf 55528894275589) (lf 55528894275589)) (node (lf 954875284410613892) (lf 8855401037858544992332) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 125909249589412) (lf 765694405930991638) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1543675923) (lf 1026915282369413164) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 7896125292435443646508) (lf 1400875) (lf 1400875)) (node (lf 112713499443340) (lf 8855464095949909688410) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203907735759) (lf 765702102512386084) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 18143619768341) (lf 119856096542810) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318390276241) (lf 8265105214304626065460) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295908548) (lf 6494019600652427411464) (lf 14295908548) (lf 14295908548)) (node (lf 140203773386943) (lf 7305793463174249873470) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302559) (lf 8634031073187070640152) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 1026922977675739194) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 7010555458514021908492) (lf 69825498701915) (lf 69825498701915)) (lf 3260721))))) (node (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (node (lf 4228112411) (lf 9371909843336049639448) (lf 4228112411) (lf 4228112411)) (node (lf 12819325083) (lf 117661435084876) (lf 12819325083) (lf 12819325083)) (node (lf 69825364451407) (lf 855760900920426508) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 80999653353768227677749252) (lf 3506547) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517145063587) (lf 116559507521576) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 981896877006602316) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 8191210135125922136086) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12013707411) (lf 12080734260) (lf 12013707411) (lf 12013707411)) (node (lf 90068884532267570048622602) (lf 918828890037256236) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 1053962167626055770) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485263) (lf 7231979450987862016036) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1677910025) (lf 1144037459715145824) (lf 1677910025) (lf 1677910025)) (node (lf 1080961229026328744) (lf 9371927873127721943092) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761367) (lf 792708307113869320) (lf 1761367) (lf 1761367)) (node (lf 1148553160883421374) (lf 108864402407486) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1318945) (lf 7895981168451274506268) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 14228062292) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612367) (lf 7010456383720266088468) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 253969) (lf 3506559) (lf 253969) (lf 253969)) (node (lf 8412526040113556504708) (lf 963862687287787560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352519) (lf 8265105231896812109908) (lf 5973352519) (lf 5973352519)) (node (lf 1108012517094375590) (lf 7305631313796454940698) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 83417800140907063963435012) (lf 13691347020) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1417261) (lf 981879284820557868) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 1080989262948466788) (lf 6510223437) (lf 6510223437)) (node (lf 132507124760752) (lf 104464745218086) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 84122707067016) (lf 8633778871607937433624) (lf 84122707067016) (lf 84122707067016)) (node (lf 12550824099) (lf 116560447045686) (lf 12550824099) (lf 12550824099)) (node (lf 1108003719927611542) (lf 936823495189987336) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293453) (lf 114362363281476) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 11074183301) (lf 11074183301)) (node (lf 725166411895472272) (lf 119857237147676) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 9371806279240076607646) (lf 139652607492186) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025113761) (lf 765693306419363860) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1433759) (lf 963853892469833752) (lf 1433759) (lf 1433759)) (node (lf 127005875364007) (lf 8633886968994110799916) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 1035944470581657684) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071985919098699946) (lf 936833390794637338) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7822230220957885309074) (lf 15704612970) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1433647) (lf 9372026947921477763116) (lf 1433647) (lf 1433647)) (node (lf 1080978823360118928) (lf 6493884492663606050824) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023543) (lf 96768432144426) (lf 2023543) (lf 2023543))) (node (node (lf 102815008776339) (lf 8855211858086892765208) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307581975) (lf 963870383869182006) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901717) (lf 6493929530858903093260) (lf 8120901717) (lf 8120901717)) (node (lf 3277083) (lf 130855440597066) (lf 3277083) (lf 3277083)))) (node (node (node (lf 92919001325701) (lf 3375461) (lf 92919001325701) (lf 92919001325701)) (node (lf 12013854883) (lf 9372026939125384740892) (lf 12013854883) (lf 12013854883)) (node (lf 6778626117) (lf 131957099724906) (lf 6778626117) (lf 6778626117)) (node (lf 15772442819) (lf 8191048005539336503318) (lf 15772442819) (lf 15772442819))) (node (node (lf 10805715085) (lf 85770967646236) (lf 10805715085) (lf 10805715085)) (node (lf 3288670217) (lf 116559775957036) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921869) (lf 8855473100950141190230) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324327) (lf 891800693055733792) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 118209782161559) (lf 1008922874092453972) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452267) (lf 139650057355316) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 7674566185375712411656) (lf 14698569923) (lf 14698569923)) (node (lf 16577650871) (lf 7674728336952530599984) (lf 16577650871) (lf 16577650871))) (node (node (lf 1279038238836817932) (lf 123155503644696) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8120623157) (lf 125356808634426) (lf 8120623157) (lf 8120623157)) (node (lf 122610245066907) (lf 7231844329804901122060) (lf 122610245066907) (lf 122610245066907)) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 6375858207) (lf 1008889887468552216) (lf 6375858207) (lf 6375858207)) (node (lf 105015911276699) (lf 126457528238156) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195735) (lf 909804096448970764) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 112709673787525) (lf 3424633) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119098552453) (lf 125355600674856) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768159698950) (lf 8855464088253328293964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400238163494748198) (lf 882787996242837526) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14161207443) (lf 981883684142137396) (lf 14161207443) (lf 14161207443)) (node (lf 102815948431523) (lf 8412670155297269645356) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 8855464099248444571744) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762366017742) (lf 108862657576996) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5972893717) (lf 126453166309478) (lf 5972893717) (lf 5972893717)) (node (lf 1080961228892078224) (lf 8634103146174271488052) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038939215151126) (lf 855758701897170952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 114361960628286) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 1409392645) (lf 1409392645)) (node (lf 53328528777241) (lf 8855211860285916020764) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911309487) (lf 125358687682646) (lf 105015911309487) (lf 105015911309487)) (node (lf 9371954918371161194702) (lf 693635712381304852) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 81605370723245044590002182) (lf 774702708119928856) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 88858040197222780681601030) (lf 1008898683561574440) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436383241) (lf 9371909876321398472788) (lf 5436383241) (lf 5436383241)) (node (lf 7449960523) (lf 747682206444732442) (lf 7449960523) (lf 7449960523))) (node (node (lf 117108525670547) (lf 14228217940) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941055082509) (lf 8855446056262632734764) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223377) (lf 1080990362460094566) (lf 6510223377) (lf 6510223377)) (node (lf 974931) (lf 107763280150566) (lf 974931) (lf 974931))) (node (node (lf 32437673631771) (lf 6346436649659320827928) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557187621) (lf 125356540198966) (lf 3557187621) (lf 3557187621)) (node (lf 5973401685) (lf 1071931485487562760) (lf 5973401685) (lf 5973401685)) (node (lf 3244303) (lf 111063962566726) (lf 3244303) (lf 3244303)))) (node (node (node (lf 73735) (lf 3539291) (lf 73735) (lf 73735)) (node (lf 1008894837821472912) (lf 128653330300956) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13356277955) (lf 131956428636256) (lf 13356277955) (lf 13356277955)) (node (lf 123709957996704) (lf 104463537258516) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1187857) (lf 83571944390680) (lf 1187857) (lf 1187857)) (node (lf 8486322024707362447494) (lf 7527091331768779194412) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 129207314784459) (lf 1144030862041350228) (lf 129207314784459) (lf 129207314784459)) (node (lf 876589) (lf 130852219371546) (lf 876589) (lf 876589))) (node (node (lf 1237015) (lf 983051) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 102266661453876) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 5903624711100845686792) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 104465013653546) (lf 8121147447) (lf 8121147447))) (node (node (lf 6862900449933387776138) (lf 98966247473176) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015642742935) (lf 1026920778652483638) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288921) (lf 675616915825278988) (lf 6510288921) (lf 6510288921)) (node (lf 3490077) (lf 14898937944) (lf 3490077) (lf 3490077)))) (node (node (node (lf 756683911430455428) (lf 3408231) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8338730055520019054755) (lf 7822194198753371848744) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 139654083887216) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806341) (lf 6493992586751244533782) (lf 6778806341) (lf 6778806341))) (node (node (lf 11879456905) (lf 11275427880) (lf 11879456905) (lf 11879456905)) (node (lf 97318121808009) (lf 125355869110316) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082885) (lf 1080981566367072342) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090855) (lf 10738139168) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 118209782210711) (lf 1008923973335646294) (lf 118209782210711) (lf 118209782210711)) (node (lf 1450033) (lf 918833288083767348) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 738665111585325064) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 108863462883376) (lf 2089087) (lf 2089087))) (node (node (lf 86322065875085) (lf 131951596797976) (lf 86322065875085) (lf 86322065875085)) (node (lf 3557105689) (lf 12483231802) (lf 3557105689) (lf 3557105689)) (node (lf 122060489244826) (lf 7010501415318493364236) (lf 122060489244826) (lf 122060489244826)) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 14966595743) (lf 1026904285978066968) (lf 14966595743) (lf 14966595743)) (node (lf 1532077) (lf 139651667968076) (lf 1532077) (lf 1532077)) (node (lf 123710025162959) (lf 9395961868) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 112710479093893) (lf 3539321) (lf 112710479093893) (lf 112710479093893)) (node (lf 125905424130181) (lf 11275272232) (lf 125905424130181) (lf 125905424130181)) (node (lf 963883583311200390) (lf 1035940072535146572) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 127008828350631) (lf 999881586957287446) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1220629) (lf 12214951990) (lf 1220629) (lf 1220629)) (node (lf 129204361715875) (lf 8043744281021662281772) (lf 129204361715875) (lf 129204361715875)) (node (lf 13893198023) (lf 1053965466160939104) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762097385646) (lf 11006574628) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5972893705) (lf 131949449314315) (lf 5972893705) (lf 5972893705)) (node (lf 3959873587) (lf 8855473082258443518004) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 7674728314962298044424) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 1071961172301512766) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (node (lf 10625756950164884619280) (lf 8043591149838238384156) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551866527) (lf 14362280022) (lf 140200551866527) (lf 140200551866527)) (node (lf 9371954918370892693662) (lf 7010483405318030360596) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1433745) (lf 837753102903230488) (lf 1433745) (lf 1433745)) (node (lf 88859811120685952352403462) (lf 1035920281325846568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477229060987322376) (lf 8412724220483030745172) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 61030076604459) (lf 7231979445490303877146) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 99516071190661) (lf 14630871130) (lf 99516071190661) (lf 99516071190661)) (node (lf 11611234469) (lf 8855464070661142249516) (lf 11611234469) (lf 11611234469)) (node (lf 132505178595533) (lf 9372026982006338224234) (lf 132505178595533) (lf 132505178595533)) (node (lf 1666396739890462770) (lf 108862791794726) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 50031738724379) (lf 756688308335345688) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170917) (lf 12214796342) (lf 12148170917) (lf 12148170917)) (node (lf 66526963769431) (lf 6272559594774731063308) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227925) (lf 13288276038) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 2886000675) (lf 8633995046589074866204) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 128658162139236) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 909808494495481876) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957261) (lf 810733704162213916) (lf 5435957261) (lf 5435957261)) (node (lf 2751782949) (lf 8633895976193365557292) (lf 2751782949) (lf 2751782949)) (node (lf 8043708269824413548682) (lf 9371927891819419615318) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 827469) (lf 792721501253402656) (lf 827469) (lf 827469))) (node (node (lf 84023517546404981246148614) (lf 1026932874555457612) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7449468967) (lf 117659824472116) (lf 7449468967) (lf 7449468967)) (node (lf 6107586579) (lf 7010438362724686807048) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 891806190613872682) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618172539877081226) (lf 100065759117336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855784546461073558) (lf 1053942376416755766) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909905995) (lf 7231817308207136849932) (lf 52232909905995) (lf 52232909905995)) (lf 3244321))) (node (node (node (lf 352267) (lf 3285391) (lf 352267) (lf 352267)) (node (lf 55528357437477) (lf 774711502937882664) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311429) (lf 8634031101774372962380) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 8191102048734865047574) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14027202705) (lf 810742500255236140) (lf 14027202705) (lf 14027202705)) (node (lf 92919873962120) (lf 11543707692) (lf 92919873962120) (lf 92919873962120)) (node (lf 114362968260804) (lf 8855446081551400173658) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735783) (lf 747687704002871332) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7896026205551489900678) (lf 1144031962157006934) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 97318524526761) (lf 8855392017465150701620) (lf 97318524526761) (lf 97318524526761)) (node (lf 1531270608053633044) (lf 7674593206973476683784) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563509310) (lf 999895880608448560) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805813397) (lf 918817894920978456) (lf 10805813397) (lf 10805813397)) (node (lf 1405152774043533336) (lf 954865383637680186) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1826911) (lf 7453250294686092181516) (lf 1826911) (lf 1826911)) (lf 3178801)))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 12819095703) (lf 756690507358601244) (lf 12819095703) (lf 12819095703)) (node (lf 1417373) (lf 125358553464916) (lf 1417373) (lf 1417373)) (node (lf 140202833862815) (lf 675621313871790100) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 7526974222789667537028) (lf 3359103) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6641602578041397330052) (lf 8265096200508301541416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 1080976068808933452) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 6125039693076896153626) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 46731190542357) (lf 1053944576715079738) (lf 46731190542357) (lf 46731190542357)) (node (lf 8633859947400709554314) (lf 9371909854331165917228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714439) (lf 1035953266674679908) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 96768163708966) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520954912905) (lf 85772107743256) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170899) (lf 1144013269855305780) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 891787498916200456) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 108864805060676) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3408215) (lf 13221568645) (lf 13221568645)) (node (lf 88521223381137) (lf 7822257242551085383708) (lf 88521223381137) (lf 88521223381137)) (node (lf 1144019321196298414) (lf 126458467762266) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332689952801) (lf 720657310145576980) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695883) (lf 918817896196046872) (lf 1695883) (lf 1695883)) (node (lf 127005338443943) (lf 98967589650476) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979639883) (lf 8634103163766457532500) (lf 58829979639883) (lf 58829979639883)) (node (lf 130857656139978) (lf 107762474844186) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 117110136348821) (lf 15301959780) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318390243469) (lf 8855491092258906521644) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 5682227753418909384712) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859795) (lf 999890383050309670) (lf 1859795) (lf 1859795))) (node (node (lf 87421711769747) (lf 7895981166252251250712) (lf 87421711769747) (lf 87421711769747)) (node (lf 1499191) (lf 918834387595395126) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 666609716570521612) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277079) (lf 114362765934666) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 11476967587) (lf 8043744272225569259548) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 128658296356966) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 1071938082557329428) (lf 15369789603) (lf 15369789603))) (node (node (lf 3288604689) (lf 954848891969896476) (lf 3288604689) (lf 3288604689)) (node (lf 2751782921) (lf 8412553061706957799468) (lf 2751782921) (lf 2751782921)) (node (lf 8634058124478159274122) (lf 8486529212276024311894) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 7305793446681575456800) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 100615582834835) (lf 963886877550231636) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819243183) (lf 126455917625396) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 5903651732698609958920) (lf 14295916691) (lf 14295916691)) (node (lf 17114783959) (lf 11409227818) (lf 17114783959) (lf 17114783959))) (node (node (lf 15944730714125) (lf 112160387203096) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974220062870) (lf 116560715481146) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558297154224209946) (lf 693631314334793740) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195173))) (node (node (node (lf 1400971) (lf 3359091) (lf 1400971) (lf 1400971)) (node (lf 88253503491431971867082756) (lf 819747499211669544) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878448541828) (lf 963882478497087564) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 125909249589412) (lf 792716003695263766) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1812111379) (lf 1053936880133685292) (lf 1812111379) (lf 1812111379)) (node (lf 58827831877675) (lf 8043699245025388494892) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362968211596) (lf 1026940569861783642) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203907735727) (lf 93469494558756) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1677910037) (lf 1144034161180262490) (lf 1677910037) (lf 1677910037)) (node (lf 132503030833321) (lf 963869284357554228) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295908500) (lf 7010555456314998652936) (lf 14295908500) (lf 14295908500)) (node (lf 140204243271902) (lf 882809986475393086) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214846491) (lf 954846691940007960) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629418) (lf 1080966173204283450) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034719) (lf 7674638245168773726220) (lf 53332690034719) (lf 53332690034719)) (lf 3309873))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375596059) (lf 8265123213309972791320) (lf 6375596059) (lf 6375596059)) (node (lf 12550824107) (lf 119860458373196) (lf 12550824107) (lf 12550824107)) (node (lf 69825364451359) (lf 104463000387596) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125905424130211) (lf 117659019165736) (lf 125905424130211) (lf 125905424130211)) (node (lf 5839052867) (lf 9371927886321861476428) (lf 5839052867) (lf 5839052867)) (node (lf 61029808136231) (lf 104463671476246) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161191059) (lf 918833289358835764) (lf 14161191059) (lf 14161191059)) (node (lf 90068884532267569981440010) (lf 9371864818334892130348) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 1080983765390327898) (lf 6375989323) (lf 6375989323)) (node (lf 140203773485231) (lf 855774095059959844) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5972893719) (lf 1144037459983581280) (lf 5972893719) (lf 5972893719)) (node (lf 8855234388183685070992) (lf 8412724202890844700724) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106488855) (lf 96766150443016) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 909831584239665214) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3490121) (lf 872488965) (lf 872488965)) (node (lf 18144022470681) (lf 8043555121041219354652) (lf 18144022470681) (lf 18144022470681)) (node (lf 69823216705567) (lf 139652204838996) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699612319) (lf 7231817312605183361044) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 385041) (lf 3539327) (lf 385041) (lf 385041)) (node (lf 8412526040113757855876) (lf 8855419032465845207080) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436399625) (lf 8412679184486756958292) (lf 5436399625) (lf 5436399625)) (node (lf 1108016365720617126) (lf 7453205266386399789082) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 86321931657363) (lf 14227767303) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941055131685) (lf 9371927868729675431980) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965261) (lf 9372026978707803340900) (lf 7583965261) (lf 7583965261)) (node (lf 132507124760752) (lf 7305793449980110340134) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 87971199107208) (lf 8855139800492854706200) (lf 87971199107208) (lf 87971199107208)) (node (lf 12550824083) (lf 117659958689846) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553853078) (lf 114358336749576) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326221) (lf 999906875724726340) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 13221666949) (lf 13221666949)) (node (lf 8264866511433774596240) (lf 123155772080156) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4765294659) (lf 125359358771296) (lf 4765294659) (lf 4765294659)) (node (lf 15101313232) (lf 792714904183635988) (lf 15101313232) (lf 15101313232))) (node (node (lf 1695903) (lf 981868290710913048) (lf 1695903) (lf 1695903)) (node (lf 6715398561535624495238) (lf 8855247897879028072492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129206509478091) (lf 8855491114249139077204) (lf 129206509478091) (lf 129206509478091)) (node (lf 925803) (lf 999883785980543002) (lf 925803) (lf 925803))) (node (node (lf 7822230218758660702340) (lf 16107233392) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719403) (lf 1144008871808794668) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670224) (lf 630578720528236552) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523817079) (lf 7231979454286396899370) (lf 8523817079) (lf 8523817079))) (node (node (lf 120407194820755) (lf 774702706844860440) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642841255) (lf 981884782378696758) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 7231799293808627335180) (lf 5973385241) (lf 5973385241)) (node (lf 3375389) (lf 999913472794493008) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92919001391241) (lf 3391845) (lf 92919001391241) (lf 92919001391241)) (node (lf 15235080355) (lf 1144000075715772444) (lf 15235080355) (lf 15235080355)) (node (lf 6778691653) (lf 15704457322) (lf 6778691653) (lf 6778691653)) (node (lf 15772442787) (lf 720658409657204758) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879456909) (lf 85771236081692) (lf 11879456909) (lf 11879456909)) (node (lf 97318121824421) (lf 117659287601196) (lf 97318121824421) (lf 97318121824421)) (node (lf 42336231399437) (lf 1035945570093285462) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833839) (lf 909815091565248544) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 100615985488019) (lf 116557293224020) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226791) (lf 7896125296833490157620) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 720650713075810312) (lf 14698569875) (lf 14698569875)) (node (lf 1144050110474928310) (lf 882802289893998640) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 88521223397525) (lf 125354526933016) (lf 88521223397525) (lf 88521223397525)) (node (lf 3691323417) (lf 126456320278586) (lf 3691323417) (lf 3691323417)) (node (lf 122610245001371) (lf 7305631306099873546252) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 10805829787) (lf 9371954879332323426328) (lf 10805829787) (lf 10805829787)) (node (lf 105015911211163) (lf 128656551526476) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 111060070252556) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (node (lf 125905692598437) (lf 126455112319016) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393151171) (lf 1026932873280389196) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400242012120989734) (lf 108861718052886) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 12013756563) (lf 1053941278180196404) (lf 12013756563) (lf 12013756563)) (node (lf 129204227498147) (lf 8634031084182186917932) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448519) (lf 1026943868396666976) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762366017710) (lf 909817290588504100) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214797321) (lf 1080992562758418538) (lf 2214797321) (lf 2214797321)) (node (lf 1466419) (lf 8855464075059188760628) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 104462731952136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293443) (lf 8781587032269226901566) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (node (lf 53328528777233) (lf 774704905868115996) (lf 53328528777233) (lf 53328528777233)) (node (lf 105015911309471) (lf 126458199326806) (lf 105015911309471) (lf 105015911309471)) (node (lf 8265145767599913156766) (lf 84672327663636) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1187979) (lf 810731504870522904) (lf 1187979) (lf 1187979)) (node (lf 88859811084653856798556166) (lf 8634103139577201721384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973254153) (lf 8265123246295321624660) (lf 5973254153) (lf 5973254153)) (node (lf 7449960491) (lf 765696604954247194) (lf 7449960491) (lf 7449960491))) (node (node (lf 117110136283283) (lf 14362402902) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318390292645) (lf 1008900882584829996) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965201) (lf 9372026979807314968678) (lf 7583965201) (lf 7583965201)) (node (lf 974899) (lf 7674737338654227218470) (lf 974899) (lf 974899))) (node (node (lf 50029859676187) (lf 92369177608216) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557187605) (lf 126456051843126) (lf 3557187605) (lf 3557187605)) (node (lf 66526426882133) (lf 122054918258696) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 936857580050448454) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3211615) (lf 188423) (lf 188423)) (node (lf 1008894837687255184) (lf 131951865233436) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13624713411) (lf 15033368672) (lf 13624713411) (lf 13624713411)) (node (lf 15101198496) (lf 882786896731209748) (lf 15101198496) (lf 15101198496))) (node (node (lf 1140957193) (lf 1143997877296545816) (lf 1140957193) (lf 1140957193)) (node (lf 8486322024707295297670) (lf 7822239236948668891180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461699) (lf 8412697199984778100822) (lf 129206509461699) (lf 129206509461699)) (node (lf 925797) (lf 738678305724858400) (lf 925797) (lf 925797))) (node (node (lf 47832447000599) (lf 1138808) (lf 47832447000599) (lf 47832447000599)) (node (lf 3154468903) (lf 7822257255745224917044) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 666607517547266056) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 8781505956480817807402) (lf 8523800679) (lf 8523800679))) (node (node (lf 8043492070650799079562) (lf 8043591147639215128600) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802505322663) (lf 9371972910223507357750) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769369) (lf 6125012663782550487052) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522845) (lf 1071978764487606360) (lf 3522845) (lf 3522845)))) (node (node (node (lf 756688309476966532) (lf 3424615) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1351717) (lf 7895981175048344272936) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 17046683768) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806309) (lf 7010501420816051503126) (lf 6778806309) (lf 6778806309))) (node (node (lf 14026940553) (lf 963862688562855976) (lf 14026940553) (lf 14026940553)) (node (lf 792726454291169416) (lf 126455380754476) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912724082829) (lf 9372026971011221946454) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735787) (lf 1071944679627096096) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6715326495144419672198) (lf 1008923973604081750) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695672361) (lf 8043735278220454035508) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972254741) (lf 90169080578056) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438225983) (lf 909823887658270768) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10537361557) (lf 10201530392) (lf 10537361557) (lf 10537361557)) (node (lf 8120606761) (lf 139650460008506) (lf 8120606761) (lf 8120606761)) (node (lf 122060489179290) (lf 738667310608580620) (lf 122060489179290) (lf 122060489179290)) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3162431) (lf 1597575) (lf 1597575)) (node (lf 10671579287) (lf 8855491081263790243864) (lf 10671579287) (lf 10671579287)) (node (lf 1532061) (lf 117661971955796) (lf 1532061) (lf 1532061)) (node (lf 140202833862871) (lf 1071933684510818316) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 125906229502117) (lf 139649252048936) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035941177349128326) (lf 8855491109851092566092) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941383) (lf 10067050518) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 15944596496403) (lf 1035927978913873974) (lf 15944596496403) (lf 15944596496403)) (node (lf 129205167055019) (lf 8412679162496524402732) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 1080987063925211232) (lf 14966972619) (lf 14966972619)) (node (lf 9372022478413690945710) (lf 1071946878650351652) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88520954929301) (lf 131950724448368) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282405043) (lf 8855491096656953032756) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 882780299661443080) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 130854635290686) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 88521357631641) (lf 810733702887145500) (lf 88521357631641) (lf 88521357631641)) (node (lf 140200551833775) (lf 139652339056726) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371950412022486253726) (lf 7231844334202947633172) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1695889) (lf 10200743943) (lf 1695889) (lf 1695889)) (node (lf 100616656707747) (lf 8855491090059883266088) (lf 100616656707747) (lf 100616656707747)) (node (lf 1477229061658411016) (lf 8486511196778003169364) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 131407411962059) (lf 855768597501820954) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117108257235077) (lf 15033491552) (lf 117108257235077) (lf 117108257235077)) (node (lf 95119232770189) (lf 1026915281094344748) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 1144042956669255786) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023651) (lf 111061815083046) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 6862963498122637312024) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12148170901) (lf 139650191573046) (lf 12148170901) (lf 12148170901)) (node (lf 53332287348761) (lf 7010429357724455305228) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162391) (lf 1071965570348023878) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (node (lf 3422871587) (lf 8043735265026314502172) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 131956697071716) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 936830092259754004) (lf 15504023779) (lf 15504023779))) (node (node (lf 2214731785) (lf 819740903148535836) (lf 2214731785) (lf 2214731785)) (node (lf 22542605918217) (lf 8855256905078282829868) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634004080183119200394) (lf 8412724221582542372950) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 827437) (lf 96767761055776) (lf 827437) (lf 827437))) (node (node (lf 84023517546408279848181766) (lf 1053954472319729740) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7449600047) (lf 119858847760436) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 7305586267904576503816) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 108863060230186) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 102264782405656) (lf 1286173) (lf 1286173)) (node (lf 1107989974220161190) (lf 1080963974181027894) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 7305604284502109274124) (lf 52232909840411) (lf 52232909840411)) (lf 3277089))) (node (node (node (lf 614411) (lf 3309935) (lf 614411) (lf 614411)) (node (lf 55528894308389) (lf 98967321215016) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182341) (lf 954875279242330188) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369781444) (lf 91269531746326) (lf 15369781444) (lf 15369781444))) (node (node (lf 7674638256168252833928) (lf 11543830572) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768366002312) (lf 139649520484396) (lf 96768366002312) (lf 96768366002312)) (node (lf 936861435992506508) (lf 1008926171352268890) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192058063) (lf 91270471270436) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7896026205551422750854) (lf 1144031962425442390) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849709) (lf 954862085102796852) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522401300) (lf 747672310840082440) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140204310388959) (lf 11811881008) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805813389) (lf 8043735262827291246616) (lf 10805813389) (lf 10805813389)) (node (lf 1405189058061565976) (lf 963872582892437562) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 53332690034775) (lf 765688908372852748) (lf 53332690034775) (lf 53332690034775)) (lf 3211569)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 14966579351) (lf 6715389547731715719196) (lf 14966579351) (lf 14966579351)) (node (lf 102266662387868) (lf 126458065109076) (lf 102266662387868) (lf 102266662387868)) (node (lf 122610245099727) (lf 8191029990041315360788) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8412526040113757855906) (lf 954855488033030184) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436399685) (lf 9372026965513663807564) (lf 5436399685) (lf 5436399685)) (node (lf 1108016365720846534) (lf 6272613645666841002010) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 46732801155093) (lf 102263910498362) (lf 46732801155093) (lf 46732801155093)) (node (lf 8633913991695816810634) (lf 8412697176895033917484) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040845519) (lf 8855491123045232099428) (lf 16040845519) (lf 16040845519)) (node (lf 132507191877809) (lf 7231979452087373643814) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 720660063086346376) (lf 7822122132363240767512) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550856883) (lf 102266795671606) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553951430) (lf 8191246156226359771144) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178765) (lf 8781541999571487998020) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 123705863938201) (lf 112160655638556) (lf 123705863938201) (lf 123705863938201)) (node (lf 1144019321196298398) (lf 128657491050586) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1585320401457315920) (lf 7231862348601457147924) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1302663) (lf 954846692946640920) (lf 1302663) (lf 1302663)) (node (lf 127005875314855) (lf 7527082324569524437036) (lf 127005875314855) (lf 127005875314855)) (node (lf 99739700883462732043010058) (lf 8855464092651374805076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139946) (lf 891797394520850458) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 117110136283269) (lf 15436144742) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879686285) (lf 1053936878858616876) (lf 11879686285) (lf 11879686285)) (node (lf 132506252353681) (lf 5903588682303826657288) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859763) (lf 11140792358) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 8043555118842196099096) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309031) (lf 8265096208204882935862) (lf 4228309031) (lf 4228309031)) (node (lf 6510288981) (lf 81373255860236) (lf 6510288981) (lf 6510288981)) (node (lf 3293463) (lf 999910174259609674) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2751668233) (lf 3490145) (lf 2751668233) (lf 2751668233)) (node (lf 12013838499) (lf 8634103132980131954716) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 131956831289446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 122055723565076) (lf 15772475619) (lf 15772475619))) (node (node (lf 5436088337) (lf 954848892238331932) (lf 5436088337) (lf 5436088337)) (node (lf 3288670245) (lf 8855274919476792344620) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 8634103164865969160278) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 7674728328156437577760) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118207768879251) (lf 963886877818667092) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040468655) (lf 128654940913716) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 693629115311538184) (lf 14698602707) (lf 14698602707)) (node (lf 17114783927) (lf 1071950177185234986) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888187405) (lf 116558433779736) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653868811560468630) (lf 117660227125306) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 6125039685380314759180) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227941))) (node (node (node (lf 1663115) (lf 3391859) (lf 1663115) (lf 1663115)) (node (lf 88255274378863047984037892) (lf 102265856147496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 8412697194487219961932) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369535652) (lf 96767089967126) (lf 15369535652) (lf 15369535652))) (node (node (lf 1812127763) (lf 1080958477897957420) (lf 1812127763) (lf 1812127763)) (node (lf 58827831861283) (lf 8412634126500250615852) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465227) (lf 9371972930014716657754) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485287) (lf 7010555471708161441828) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 18143619768329) (lf 1144034161448697946) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833297) (lf 9371909858729212428340) (lf 132503030833297) (lf 132503030833297)) (node (lf 117112082825364) (lf 7231916385199915925512) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204243271870) (lf 107764890763326) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214846487) (lf 8043744270026546003992) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629402) (lf 9372026955618059157562) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701911) (lf 792710506137124876) (lf 69825498701911) (lf 69825498701911)) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p41030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c24e47c5842a18da183c7c5060d427631986350fe3157c2f847eb8dde1e0a3e2c7f10f891f9e079854488530d4c028820508521f9c84e47ab87861eaa3f3c7e7110e20623c7c0070f1e1faa899c0fb02f60542898c021090144be03d821b224901b602a806ca25b040c012500980764022895c211019544a60ae8112a24f096c1504fef80fa3fba7fbc03d1fed1ebe1b28716815b1ebc056512581ea448e28880caa19b43340445121a1a208d288fc34f213920a644c8828a23b01f41ac80ca89b301fc26c437f86fe032a85bc0ad216e054a222c3cd0889137603f84dca23701641ad80caa233144431b5117804e0222851d0a301591ece3d980aca22b01340bf8152a1ef05fc87b47a98f5202b243fc89b10fe1cd2889c04d05ae00ac030442987f610a2861c7990ff142be0bf80d705b60d243d5c04d0f5621543f582ad000a000c85747ab809a1e743df90c28f13001c05687ab0f111fce42a87f2a22308741eb510f86be1c5a40fc81b103d433686680aca21b097414e510b86be1c82884c0e70705435686a8230a20f011412d829ca20b02cc1c151038f321e8a180c3fb060144062a885f70bb5425e02c9096a1ff086487ec35d088143ee03a8300a1f32284407c89b101d43de02680d703fe08c40a890d18f761f523f8c8750fe11e963f988550f49296603c80e7067a43424fdc9fb0236047c52c49fb93f6048c4d2478f90aa1e3a034c0b3017e01a23c9c793106d425e1ad9096a1eb152432050f39142211e44d8846911b223c44647b18f6202b2878c84310c22292418c89b106143be15d83d6a1db0afc1eb50eb8a721c9a874c21d07b5439e3a885ff0ee943961f28c66a1c70e5421183fea137039484d489d913e227483750e1964a180c58d50df8a26032a86ec03900dd432e07190caa13302cc05c9098a1b703ac12250d9860602b43d587eca1af221c3f350d58faa1e664438798a1a7013c05690b702b1203644f880c8f4322643d047958f2a22743ba50d18082026a157c07500a2095415783030fca433e44c87ec810f07f40ed80ad010e43363d488970f3d432e03c803701351eb63d680aca19318cc2cf50c78a2e18da157c255055d408e01c90228ffb03fc3fe50c580763ff2861c06100020542860c08506e21e8485fc8990fed01a601c8068a17b01fc85dc50d019542e685b80ac8ffb1ff405647bb910e1eea85bc7bb110e1eb23fec7af204205423c8c7910ff9426e03c81f321311ede44b87b68f2f0184056909b0f2d42ae43a87c48fc742ac3f150b584060542035c05500d542ce02a80688f8722643e147ab91321eaa851d0a30f611f4611880ad21361f420e8c07b03a142c6080816e8f7b1ef443a87e8a15f054403090ad8f6e42ae44b8796854f01f415350a983b6234280cc07f2031429e12990a5876200cc13e50a3855a42863c887eaa13f0d9c1ed42a786c60c7a14fc29f001e0a9a0eac07b03a9427612a82ac83ab04240ea509b912e1ea284cc03f0135425e12d82c680df0154037509580b20d9c12d82c8a12717d432550918e8e1dcc7f4cfe90ed5423e008908d80460a72845c03d1ff942260768386a10f148427a508580f60752841c51b0c6d10fe28d8646887b10fc062843ca1031bd43bf507f8b9614ac81d507d84ca099c3a1507b8a5618fa3c9c793112541e61168640a0ef05941ed5075812213f2839c7490ed541c60da81e0a0df1d1c3ba480191362002836c4cd09f141ae079824aa0d31d54245858aa0cf088422080c90c69419680e80248ea71d4c3ba50638c7e20c444d885aa0c3155c82fc1330af941762d9905b89163eda440c8810e69416629e8726a0af1f2c419c88f1065415642588611025414e4178845913e2112828c845113e2222827c0f1070541362ed87351092223c440504b8b1620bc41dc89f1075412682387429007223c4015047803e0084334504584d60d9418e504386c60c6a820c361063940fe23884f4a07b133427a503b8ed640e631f8549911a223c42e45418a8202dc2a450378b5a40d62a68570a0670034010847aa063097419a831aa05f16642c98112a00b1154802502d80fe145422a84dca057065c814c1010281205e44b8816848f02dc0638246a04f12946d0502580b6125c3b08494a0470154075819d00d5408643a87bca03f02f40618024a03b097c13087428b431d842d0805b0a2a125a80dc05b0a2a125280cc51709b9405e07582110336091280ac7210e520d7c809c51f0195404608385689ca71cdc39e85a29c3f396470f85871ca5093e10a862e8493093c0598248a01f2bd420a8beca01b14442a3500b818a092a804c05501da0bb4036500781e20e22802c07f0a2a13522d3c5a70e721682801c2930cfd40062d185a10ec23ffa7fac07f089e3fd27ffc50f0c63016c22684968c5b18c4063862c9ffb0154077806c9ff7085432285110c653fe602a850f092d3fde02a80ef00d53fd6276850d09a93fce28784949fe30a6c14580249fdf0d9418f4fed84c60c6a433c89b10cd3fae3a08739057e0f6a2f0c6050bc214243b84fe991123f9e44f889c9fcb04440e74fe38ab615740124fe184c60d841674fdf8bee3f762a885d89fb716cc2928fd29fb316e42e58c2a9faf3f5c1f48ba70b6a2eaa7ebca870b6a2a2a7eacc350b66313a644c5270a5632227e9c48b0965) (q (ReplayFast.packedGroup 6 0x11c42c0521982ca485e3b285a8a42b0e5c8fe52138eca0f62908c5570afd483e36d85f50ee1483639e86790cee0124228847aa4170a1c01252098aae15f2903c3970775481626685f0a40717d4837520188e219f28ffc5390c9d47f63b2816507b147ee32c86bca3f313342f551f7906217fc8fac85b0c7d47ce3b281650b4547c632e8024a3df17ec2ee51ed8a9e47ae42488330ae547a61b18440a3cf04ec2c051e58cba196c01251e38ab217aa1bfc37706fd478637e86fb0196477429f864aa3bf1bf406551dd848208e406551db86d61c428ecc12303c9475e39c82190f01475640687c6a3a7212c2ee51d18cb219e28e7c3930801473612e831ca397144429f80caa393146438851c78a9e177a8e2c07901ca032a8bcc00d05393ae6345887d90e221f2732c0430139398626c84dd1b13113c27e420b8416080c6c4420b9cca39841058eb89ccb0824102820d1cc93a1607991789b13081c1028e84869b0d346be83571b1121e6016804f01a2471443c87b70f3d47160ef80849b23197c35e434d869a0d2c6c851c3806e02728e0c35f0e3e144c38851bf8c3e46f62af85eaa377085c08481cc9fcb17947f251b98eba1dfa8dbc3c102a145a60429169046546d610483c502a146ce2af860d0bd546c60d4816ea35f040c10781e7039946b606a803109d60222851c1cd03a204442f5405180e601441a982052145434633390d08d2f1a4434b8742a357154488b858ea35319a43a151a786ba0e228d2c75f0ef9468e30b8646a34303c4122519f88b2115c3a1519d8836050a88fc3c501f6447c3de8150a3373f5423d51998a1e125a8cbc5570af5465680a8646a3271bec3be51918a9e1762889c25122261f8c156518f8a3a125a8c6c51b0939462e02b821d01954626322824ca30f1d7430b8780a30b087c0b751838e0a1df28c0c6590ced45fe37786c0a2fb105c220512b80ae44aa8bdc0c90a8545e6322824aa2ef088421d517585ea0e0a8b9c3fb040a06da8b8c35d04424492809c2212025226e1298303113609fa8b7c7150e2645b632f86c2a15b03b403543078de2032a13ec25306a203f40198307215a09f28b5c10102ed44d610e8057226945a63d087d2a2cf00ec03651659faa11fa8a5c51f2295455e28d9156a2c7113424a43d187a20f243a1501386d6404a8aec51b22b91ed632c86c2824b021409287b50f4545861e190b522bf1ef4159515d8b32126a8abc44d22ad456e28d849487eb0fd488f514b8ef6452a8acc39307f9455e2cc8494a2ab408400351538a1e150a8a8c44d08f5453e011847ca29b4074150514b86d61c528a0d14108754526226849ca28f407415251458a3a18c28a1c43d08761d748a0c36b0ef944fe3ae877c901308743f4c10102dd0fd63f4880907e944f60fb809aa2771dec1b58442a2730f0c899d11f0f7a42d288bc8430e694456071806ca19b113423e50c181d213cc04f50af889a11fa3d2c7a5060542b619281d72195409e0c580609fab114c22887429bd3018485690b4913f1d7430b877c84fb094c1d8830304fa226e3ef87ee9133217c31f489781e6150a447c03b00d5221e02081f71bd10f760b8876507ad0f561ea873b07b9221603890c0910701c4866408781a2021a440c03900d516862d085a2860f0d44183430180ea0c0243dcfd91fa921e60ff913290ef07fc88a487583fe42ba1a7c071222d0abe1a782ae90df12c48134061809a01820dbc073036d0ab602882ac811301c4044430380ea0c0a0dcc073037106ee03981ba810b01c404244c180ee1302246c05309190ac602882b0856b014415a42b380a20aca0acc04f02b1054e027815282ab013c0aa4157809e055a0a8c04f02a112fe03b84be811701c4045430580ea0c12430c88f110120fe447886e9047223c41f481d911e208a3e4c89b0f911e2e443878a8fbf221c3ef47b5910e1ed23d4c8970f511e1e44b8786902b207440a4807903a201a3e7c81d0f9d217e430885e90972184425484390c2210a41bc861106d209e43088268f9b21843e6487190f621c2412c87b104921a643d88688f1b227c3c6486b913e21aa40dc81b10f1215e40d8856905b206c416485590aa21da405c85510151f8642a87e090a721d4429480990ea20223ebc8750fad1f7644c87dc8e6b221439a487d91061cd23c6c87d0e69001e3c680068f171e2c00347878f0e001a86ac0d7009a435288fc051223d42d607f804f2169411603e9044a08301f4820504380fa410a818c07d20613fce02d8ff289ab01fc26a40a380f2028a04fc079013d0b1e02c82c689af01fc26b44db80fe136a167c059059d0b2e02c82ca8593016416442cd80b20b32191c07d06450c6e03e831a863b01f418e431f80fa0c7a7f6c07d1fd90c8603e8320892f016c24b416f80ae05ba0bac05702e905de02b8176813b01e404e409b80f2026a050c079014105ce02b817282e3015c0b84fe580f63f920e7c07b039d073603d81cc83a701ec0e9449980b6126224dc05b0935125602d8494a037115480d4fe180b23f8289bc03701c601aa89ac36b21bd435686a8060a163084402b81972161434633280249c7703941224de981ca01e41a0809a9b7737a40ed81d91b7537a66f481dd1c7542fe1a580dd06e110a61df8428860f01d410283fb060e06da3f6d0bf0fd908c68688230893b) (ReplayFast.packedGroup 6 0x358e39e85809ac335846b2849f1ac521d61e28874a6330cb404453178cae19da98ac60b10ae1f02989c7930ed54c4620b81cea61f3e742578fb4a61b128c2548fa8a61712a42538fc8a613004c0048419083a05021aac35522270b5c88952838eca4a0a97bc7dd0fed36866d084a11b3149de01788829dbf1d7c97b4edd9dba129c76f4ea59f6212c47da4259911620c42bb425784b2095c3c64de78cae19e2043c50b06aa01cc01780869baf1cf439b85a49b0f361c6bc4827896e209c44946a78cae19f2351c6a70e6e1a8a3cbc0270f2d35766ae8ea503ba379a6aec1df03b2375a6a6c5e709e207e26a5c7470ee134fe26686bc91a71d6c4694d3d840649da69dcd3d1a9a34ec0ed8d4a9a7b34f469f81dd1ab934f60ef81d91a794c1e1d88672a60b194c88b5303822a08940cf53018a9a41a26d7c4a71b5d4bfe16982d71b094bee06180bf00b6015c31a92fb0c654bf602d80571ab7155c2d2458780b6015c02a8da91ab6161c6cf52fb8abe16926a9c1871aa5386e0c7818b030a386a97cc775113322644524d8785a6361a469c05b00b21bd435348a991a622a297bc05900ae10c41cf83dea5eb016402b839707b54bce32b86a4a5e30a8c20c82a0a22f1d5488b9068a5df1534834863f107621623d5c1850f554bb639e874104d94bae191841506394ba601e806ea5cf004400b801d004615fe7f1857ea5cb407c24b52e38cbe1b12222c36708894b8622784d48fa308043e852df81fa07740dc52dd8ebe1dfa42ac5e5210920ae83e82c689831304375885510554b6e20b809a8377175c0dd4159840603fc0ac52d98ac24b5e22e8742a5ab065c0b852d3808e11f2968c10d0b2a05da967c4c5237d4b3623b80450cf94b2e04c84f8a55b03cc324528f8a321adc22e84d69213185c44f918724124a3c956864721620f242ab859f0af63ffc348874291bb204c42585da917f398427c48af8a7211f2454c8a9117e048c45748d39212234c08f88dc9213047408d8908a5930164164801b019541361ca81b520994b1e37a92c58eb61df2961c55725831d943a152bf82ca1d9495ec55f0bd6120c2d452bb8426494295cc7470ed548be32c87b5245e1af295bc4cd09f548a633c8677009248a295ac65906161afa959c7650b3d45b60128fe30afa04b40958244a26317ec2ec5081801a44c2779c04301453a2e03f807d22d938ce06780271105372e1e08ef29b8f20ec2c6498780fe01f4719497f8eb64202273c07f00f617ba270c4e71b9613846e344e789ca139c7454979930e25e42ff897e930f17dc3018986a563112c3c452af8bea17ba956c5570c2e1d742d148fd80fe01f43da8079003a002c47e52ab8e6a20dc2b852a98ae64a9641b87349c671cdc36149898dda1c8a479c07f00fa1b0c4c488f3121e0a4c33c48fd88fe13ea47dc07f00fa1b5436588fb0f6a23f26fdc32b064e37ea6f6cded06523bfa711c07f00f214e427c4db585fa36d26f0c07f00f618442f74db580fa388c6da81db03ba38ca6dace2300f201f46da81d91bc1242e25d85d891bf153c2b948c180fe01ec95248b191be242c45881231181242e08e811b1215237e45588d5023e237a950c42325414a9e4038838a54b15642f852a3804e0182950c5f50ea53a7e950894e9c4701e403e807b1ba23a7c0ef8e2292af195c3a1495580fe01f436386d10d9e255c3da89549d430bf475745f380fe01ec2af86210be523d647a86cd121d38d603f807d22fd23fe47f898f0da623f247fc6c70d9a23fa6e9c07900f636de6db8dd29bc7392c0ee8e049b6f36dc71a81dd1bc5374e6e98ea0a54301fc03e9297083223e436686d7128a1ed449e529f8a8e13e294ec5fb0bb54a6e75b8edb03b6381294cc07f00f61fc294bc91507ca241294ac7930ae54a4e03f807909f14a4605e80af0a8d4a3e30b86489c4b1bbc3934dd39c4a077c6e94db783b2076c6db528d83ba37aa945c36104c60b22944c35b04b60b9c16452878086027a942c72b0e62162a941c1650aae15ec2d185a52503146c318527f84d209ac3a1527d9fbe16d42fb927b908e216c32047b180ea0d1c3d85279a45a107404e527781fe42da93ac74f0ee549ce07892718426032a937c0f124db0854065526b8a3a126a197c359065e49a612e831aa4cf084c92a52658042492c7f18142a4c7498c6c382dd1e39498e16c82e51af1227644e8888a4c33f4479f86871f69497e2b0859708b21d0a92ec05724b943ce87985daa4bb016c2d3525b8a3a1df292cc045028d495e34d82cea4ab0d7421d4085a2060212929c0db09fe42da928c07d06c6032a85bc04f216d493e0248024a49b185c21e524b8cc249263b187428fdb0d1c1b887ed21f5491e10b810902ed491628d849a8907145424150b983fe42e40ab52438432103c1b1843aa483103c821438d81ce027a1c2c38d016a0e127a7c2fd0dbe3d3a739c3c11ce548fe2a685ab0ae548f6329878ca473153491c523b90be229291cc5ab21ce15cc41988a2a46f157c2f6414b820607320a2c14b001a051291ac7c910b548ce39e8676a46315642bd522f86ca40c2241c455092d11e623c8011090548b6074809ea457010c2789229889e11ea913c7370cf1489639f867ca44717ec32052218ab215f290fc4cd236548762ac8580a41f1d1c32c84cd0bd6483c35e521b8ab2))) (q (ReplayFast.packedGroup 6 0x255e2af92b30eca255c241547f818a09123f9c0fb0fe551f620a947328f73154a3cc6d715e14f769ee83b2a8ef119c2bb54758a72192aa39c6c9082a2e363668aec958b2b1436b8b8ca8e314e4323546f8e821042a36c5390e4151ae1c0837901955126a248b64a8af515c64554698082028aa33d463082a519464552d788b64b5aa32d463082a515e3649456a8c74fb4a2a84d6a8c31b343658abea8bf03d41c1545d8a421ca2a2dc519019551663b193589917322c36b86d51601322e59986d91915515e36686cb15fd515628685190e412da656286d916d1514e23d867ca8a33094a27d40116a551365289395a72a28caa25c3ef151551263728b5ca88f1b2c3648c8ea88b03a404e54438e9630daa20c45d0cd150fe1f48a76a87b4eb426b543b87de2a0a9d6c50d275950e62b381cb0bd950de28684d6a86b10c4a19c75f0f0150c61be8728a85f0e7c925542d88aa145426b542b8a321c5aa14c36b0e4d509e276850d0af6156c2ac84dca84b1d743a154239116211c7ef542187e22792a0fc07f1fc615ec2be844f283b04b4012541b89ba143427e536380fe00940a09362a83304ac8945381a70229222a4c6410a921daa896c07f0af615f4227912ca82f17fc66751e788e6479aa0ac1030281504e8d78648a823240ca07c94b07ca244aa06d0550801502e26e80c702dd502610c8440a3eb211c8fa540787de2a22a02c3ef152d500e1f889dea8030f945d253ff87e2278a9fec3e517514fee1f889eaa7f3158401253f7846e032a395c72b0ed54fd622e84dca7e310c49f853f386fe1c9a9f8c75f0f094f9e28c836527cd4fbe3ad86a8a7db11742278676a7d709ac12e8678a7d31d8c1eb53e78646008c26e53e582ca169a9f1c73d0e6e167a9f0c6e121214f7e10b8109039d4f763998572a7b7118433e53d981e6151a9ebd3c70a9e17048f552d9a5b213729eac5bf23da4f1a9e9c28f0cfd4f463a786e10ee14f3e07a838aa79b10bc1ec53cb86a61eaa651c5fb0bfe328a9e4c6df0dca2e529e3c54f22614f162a791310b82414682892b8a78715c42c5849f0c7d4f068088742a77f00941d393bd8ac61d0a9ddc54f238e414c2b853b79a1634c49db8cf0a77304041ed53b7891617dc7d953b58ac605ac90b53b3809211fa9d8c3e915214ebe29c8e60a75b146439353ab8b8215da9d4d16b034d4e9e1988726a74b122c34453a388ce40da9d0c4610a4213f29cfc83711264ae29cec4950d514e6e2908726a73305342c65397905e3f9c9c740a9906e02a29cac3e514714e4e23a9391853219f29c7c6e124e94e361078244a717083c065538988ea13f285cc04f21714e1e3638d24a70b2a341f78c58a7070fbc5485381845a279a9bfc3650e494df662c937b87ca2eb29bcc06d033d4dde1b28722a6eb098c1b08322a6e7040c0a4537187aa1d9a9b7c20f04954db636386c914c14dae71e8e570c7a39629b4cc6726cf0f945d853659a661b3c690534996be1b245ad51b1a3622e343638b8ea3631b3c3648b9689831424260516981a245a26fdc21f2361221606988848f570b743d54ded9bf637b288fc209223d22060778880a27b1cfc89e53198e964d22987c02f26314c36986930e8377081c0dd527386ba49ca180c35106014cbe10d932ea1f7086c87d433381ce0cca96ac21125a924263ae8908888b0874222525786d2495a89dc221227549e607492789d0b0854742434f819e0d3a42ac21b10a940c61b1903091f71b6447d5115806e44527f2c21b1fc9411635c90449fdb0d847f65363889e16029b0c47d0af5070e0e185eea6bf147c9aec36501954d6e0e19338a6b30e7c1eb513d88221054822502782020034010920908fd1f8e072913c8f37096c16540a9912641ca052c73f0d4900a61e1818505ba03ec014879b02a202a405282b30fc601823cdc02905ba1efc81090a10f360acc0539026a6af1d041ed509785ce425a8b5c17522d606a29aac0e901414d4e28c83650d761c429a8c51f04421dec319534f8eba157c310859ea69b188491b534b808a0522663ccc726961b443678c8aa697331c68f86d5192d331e36386cb0d923232638cb0f0da6331a585cc710db22c2a9a4c5af0a9a163a6f1cde31d6d4c764cf85c513514a3698e928d1d51386e70d8d5902fa353a9a3c7550e961d4469853459c36061c6a4c18d1a914d0e3b1930b8cae1a7a752c0ed071521be7528da710de36aa752d30b1d494d060919238810b009c04250838b26420a42ac11110a94cfe3de81568463060407f81db01a208c28e1c25106a60ab2071c0e323854cf601c81010332050a99dc25d05414ce62ac85eca66f086c0a5450381aa140c44153358e863f54999c66300493fa63a38fe90ee14cc611f91dd0c2a05c2820c26320810216067808500c146de0c780d700c108c60ff8231236d469622091a508754cbe28b85e70c654cb633284cb0d791c3e12d82ce8e1b1c34064870ea657094415682810fba1f92199c3332653010c04d53279a9e061470e52f785be429497b837092db16c42db85bd1971258e01e806a92bb25b44b185b512b925b62e085af12d94c963d187df04fd4c8e2a78570a643222c2a79320a1f7179c0e75031880640c23f9c1ff01ba42da3d8d0fb0fe61ec2990c8310ae14c7e2b48742a63b077c0ec8ddca6371d941ef4d658cee) (q (ReplayFast.packedGroup 6 0x1cd2aacc4850d3d555e05688530c15555629084f8aaa71d442a8860321e61dd2aa8c8470bb5553e39685da96672ccc36386cd0d922cd2668c5fb0bfe3342aa6cd09220233ba4ffc5fb0bfe27faa67c5fb299d552e31284c50bdd552628b862eaa8f146496b84dcaa8b008c2b45543aa465462aa0d19f093954fe2d185a50a3618ca7d0c4631f463e842728e08aa7b0da4415553b8cee012414e55398eb21632a9bc0b70c6954d60638542aa67122c7da55318ac23fc2a97c3e9159554b61f989dcaa570fa44ea55298eb61dfaa93c5612849421e25c9086a3eb47d42ec44d98a2e1362a92c5610e8547de2df91f7206d418e23185250b7e418c9915523909220cc99155218bfe4f42a8fc51709ad54763a59313206d546e2319036a8c3157ca624bb98db61df256ac3e517721b643658ad497732ee43668acca15742ac0034c7598ea1b643658b0e98eb31d43668af896d351845b455198a9e176a98dc1652635545e007802308f5545601e82f2a493195c924529d8a9e4a72a89c2950cfd54462e394fc98e331c436386cd162150fea1f8b48a7131974143867c812b02549c4550f8b9632eaa86c5bf1791542e8589000aa13172c60d550796e22e242df8b7696e3172c2e28b70977f17145df5505aa02540e5da83e1152954061f783e514f54d169a28e1aa9ff0fbc4d754fd941a16fc4fe54fb87c62732a7cc511098a13d2a7bc3ef150953c628b8634a53f01e403f80af017a4a7aa77d4f10b7e172ca77496da9e216fc2e589fd12da32aaa78d4f70b8a53c2a7bcca50b7232e2a7ac4950d4553ce29e84f8a9e316b466d54ef8b6632aa5e9c7470e9a1d245e94b85a20217dc8fa4b7fa9de2e142fb8b7ea9df17fc2fd8b78a9db491c0cf424f8a3e093aa75c557284953a62e885b91401539e05b862ea9cb019c0cf54e39db63e2c31e8f90a9c30e941d38024a4a701dc92954df8cba09b21f1d4a9176a0f8c4f7541ba83613eaa6ec3590639536e064862ea9b31d0439c843107b1535e22784d699370e9432e874296832d0436586cd160d2d065a086d9193534d669a86cd0d8e2d12a6ac5f723ea3f7a580cb010d961b343638b028ffb013c3fe535ba6b61b343638b42a9a7534c36586cd1609534e59f86d9193153462ff85b51132352aa67c5ff185143b63b190eca99b197432b92e4a997144c2a354c98c06352aa63cc4f07ca2eaaa62c6a50d42525e28e8494a8f717fc2da8fe8a8c7407414e535b9a661b4c59f4d359a6a1b4c5a04c978eb64cd259ec025074a4cd2580cb01192e1b6459e4b018da21b4c5804d1f8b16208c4244b339a3e1b4c3678b329a3f347c36b8b3c9c7f00fc04d4c8b882a322c71f947a9917525c20a8e3f26b6518c64554278a1a4da69f684d6a6b738fc9b494271c7e255c9ad84c5298a1054a3d54c58ab211c420a93170b0213f401f809b016a039ca61c7170e49509ea138956a9830de417754bf858210b41ea54bd8cba19daa0bc5fb282d52ee529822d13e152e603681a6a21f443c39054b786b61c8aa5ac73b232552ce3b194b18cc61d0aa57c4ed0e4152b601f80e7013552ae30185fb19b552a61f283f113a9529e5758ae91fbe2b9aa52c5250c7d528e0998d64a8cb0e7c9614e3fa8ca38fa66bc60319ad51ce32e82870cf15196a39895728ca11c491854a1882a2af2a4ec3f113cd526e3b08742a9330ae4331826ca5a715642bd9221089e4b4aa33c3eb169151663b19334a8ab156402493af808a16024abc957275e3082a11c551161140e681c92b894570e7c20849579456255c9b453d78a9e2b0e2a68cd292af2b0c4ab9496a69309e413b8a6a95874d24515943528cd297ea11876a9457255ca4b93af1586105420b8a2b0dae297a9eac5bf08ce15c2562c50d15894ebe4ab8e3fa92e51ca691c6e50e9e1dc25c6c2bf28b12cae3648b8c9587255ca4b8ac2958b14e426c4ac383ae2b0c25c8957082a2b140918d2328aa137426c80230042004422782a502924ebc29c8c55165609e42338e3ea75f12e49d78c550dae2cae0918b2127aa2caa9d7d455275e1362691cd230dae2d02561c957292e2b0c20a93d6a75f192ca2a84dd29364eba9ebc6c90d9a2cda561c1d729321054561895709721b24a4e851909ba00449f68c5b27ae14e49d7864b293f039404d53d782464f5aa4ec9571586526420a86c9292e048c25c87210a72316c9ebc6cd163e4f5c594549992ae5262a15d3c32855526e00887e2a933515426c4ac392ae10545619497a7da515426e54958bfe1dc2a49c1c9086a17b4a48c7390f01255e4ab841529224da69b48b5ea923523ca1a86cd15ea0f94565548f8d9a2af2a46c89110e21a229b4d43526d1522e1c887570f19519e364937ca4170e043944ac38d921b345614cbd8caa1b949d24957a8ce32f44ab807f287213246128b5312520fbc542920b23e319fc33c847523e132f620a8957197a2b9265ac5cb196932f636686d719794f0e8858728a21f443c394484390be210c41b87510a9a17fc9e14957a8ce51c44ab5489873e521e3b183da92af255ca3e94818d9a319aa3ec41515e9255e20a947d2902520ca438957290b1b3462549578b820f943668bb1073e255ca428c30a90f2bac2e083e515960e7c4ab8ae7290b17fc7e6548398d21b3457b5481882a5202905c2952415520655e86cd16bd) (ReplayFast.packedGroup 6 0x1bb435f5671a7da136ab37c72f07fd58fe36c86cd181d58beb17832f2c7d4ef63b093bcacdb17c403d8024acd73fb4ac94fab9f563df2b1bc07f2c6d59a690685eb275a4da277dcf771c2a0cb41948f152c823d726f7cdef1e8637fc1958f009bdf37bc193832d1bed37be6f783291df5599e3b78f12accb578c960566396a64c8c5ab56618fe217bcb2fc5110c69597605780bb07053eae7d3876f1f5552bea57867ea8c31ce4a3055938d46564c80d565b8382568ab2cc359063d4b062af92c0a9eb564ca7a56438192590ab2bc35906be1afab2ad22923f5594e32c84172c7758ec33c565186b20c6ab27d317211a379aa9ac0b32a695936af28b270e45592e10b8170abe3196433c95f1009219da882c0c522094236024908d08f559267e5964786ba0e0ab22c00d026256c2b21c0b70705590612e8320ac7f584cb1f962caa771cfc12f953aac7f1bc49d691faa64f4c9c0c5817d1ab158f610b810902dd58ee32c92292c2558e610c9084a2f3007c8bc5637889e0092b1ac44f275a1352a29c00f0046514ab19c0c9063558c607d8152ac5f196435f86c30de258b69f684d4ac57116c26a562987b60f5c10e8170ac4f1604099961e977f172c5df5625ac2254c6afb9530ab0f02ccac354bd9826310c5b18bed18c2309423183930e9e153c9554ce7a68e339a7dcc41b1f7252f433f562382ca559c909962186ce0b22b0fd5bd2c3b53fc4e683f314ed52f620e8fb9008252f414e54f1a9e217c2b0dc36b0e2d58662458f54ac2f146c24b4c0198022d1ab0ac5a729dd584e32c91fb0d860974af95611872e4b02ae6d48115e90f761ee83d49ed32ea42fd8baa9ecb57346524d839b063d942518f68a193031406484972191560e2b381c12b06583ea8f85f0ab0717ac2f684d70382407a561d583158632c29dbc62d276d261695c8fe9111226147f3938307de348c54747f380ee14243f9560ba80a25f4ad38caf2bf20fbc5448a832c16418ab06c6ed23f5579639495e50e45582e54585fb151158263b19607abc61d0ab02d5ef0e85580e22692e4ac03577c53d4dfb9bf6067aa74c5cb29d157fe95c888b106257e42b8854d2bfb2d54afdc3ef150d57e6a7b8b52abeb0f6c885c10d0e853f2e05a80b30881300669b82fd18013ee620e90c12bea039c88583829b5f3ee46d78fcaabef1d949de55f5883a430439455f38d861bcc18d55f18cb21b0c8868678abdf0e6c1ce8024abc70e84af155ed80b20304ad255eb964e1c9a860c043218157a610f81a696630e4c9554b27816a02dc38b4b1d96622c9c2fb8b1cabcf3f447c9876f1f9957962898542abc70e8c01255e18a22150aaefc42314fd57761b482c8abb73d747c983fb1d9157662888724aa231dc43a78c60a9fb0da4167544b97da108c5da544987b651241eb4cd38a4a190a651c5ff19a528066518a0099735444a7e85cd197151261b1821d08812616a248b5e92fb512c5ac497582ba0f522dec98512fa17dc4ba45b18b7a16c2a02cb65280a31baaebc1bd024e08dc0fc55d58eca158c1d18742aba715443019068aa1f3f8c012812d0af932be6578c4e999b33342e2950eaba305948f985a70ac2125a9dbd3b71a35573e2fd9542ab9b30542318c26ab9705941ea55c9a5661d94ae3c74107ad57164f88c6f07e22d92a86d50d1781570ea848c250b7e313aa84c5c52a11333666685bf1a3556ae63785c5184d2f4e5e9876a995f56e4ad54ca598de318c6138c4514174c848394a0780d60bba500cca50c0632ba4ffc9ff140e180c5004a05941617dc50251138692444aae0c7670e8556fe023847b028e0e5c7ea55bd96c62a541f689ee87cf2ed454a83e713dd56ee5ee84231749485e0b69216ab73310c2fd8c4e97bf2f843018bdeab6f04140838742849b02dc063824cab6b0e8c1eb53f7847a4fdaad9c213088143a61eb90e9088156c684281f8ab5f2e8c5d29063175156b612681f8ab57304c6219063184953fe1f894feab530fbc549544ba896313aa81c5252a05569e5ac8b5716a22d4c2fd9062ab4b015c05f844107a9568e2b385ecab432d5c3018b54ab3f1d246745501a87e5402a81c4630b7e3e8aa80d50316c550fea80943e8b7b16f42d785bd0b922782ac8c56509ad16f660b85bd13bd16c6ac88c350b6227ba261c4f91cc2130c80c559d8b8a17444dd559b8b7217444de4b09961216bc2e489bc96132c242de89baab3317142dc8b08995317142dc8ca8ab2f16e460b55958b8a3062ac9c7610d41564665585bb13f946162d291850b3d53ee95c94430ed552a63a3874b19dd2f663a3874d17b1519ea54946729f5339e3a78ce6ab1f09e413b8a74ab1b113424c558b85ee223c1785589a6ce2d7a614c54f0a9a30a29d2c6dd274943ce3a886030aa243cc3b85587816e18daac2c4330dfa1dfa8f0d1e10ef9508e2a79422ab07153c2a88caaab0314ec29980caaaff4dec5ad557d8ec21d0c999c661266555eea598024aaf311ac2c055778aae1604abac04908fa008c15050f1a1e21632ab9c761266955c639985daaadf26ec1f58aceaadb05341ea4dc79b8e22221f1c3e316c555ae1428291004955a65b283e5176d559e3b29076aacb158492555638dae1b2459f5561a7fa2d5aaafc6f5258e1c8c8b887208f630d1c3d84b0f8dae1b24587555d90762222aadc7590722)))) (q (q (ReplayFast.packedGroup 6 0x47741f190e91eca45f45b48f538cae3bea5b4c41728e643a4190849916d2310c61a8af518ce31846098bed0976122c17e8f5296d350441f88b68a823277436589eaa3bb52f403c950ea2fb105c4c2947321d20c84126969d15aa1114830950f017202ec8be894f23ba174445d51dd80f6576c48d50e98cb258bc33c409f930a093420b844528e65a7456a809f0cae43a41f18efb2586578c47dc8fb124943a620b844520c23bec74f950e9df71d8c15f94c4888b57b4a08409f930a09342229473082e0c8404f964d07020de487496972ccd2b5632d846f0ced027e126898507c6418409992e7088a5044b4e947315aa59341c0837905da027cb3394ed017a031c8b64ad5849a0f8c09986790e7a15f2222c985049a5a74a3986590cf2111420b96132bda507a222c24d130a111446086590cee11bcb4e94732822543a222c6590cf2105cb17424d930a093498b865722a248a4b068ad4849b261412684452a563bec8ee96812b5f565cad3d6451849477620b95ed2c7656bc20b838106f2027c87490332d26477277dc985088a105ca9595ed2c760934ad38efb2b621c8c3948b270a6e5a34ac555b1882e4834a3983792b6243a40f590332c6e17c277dc4452b4e261420b952b2bda58ec126823f2b62572439196690db617d4a698fe91df62bdaad8c41728e60e041bc809f21d25a4481996372d0d569ea958985088a105cb1d824d2b4e56beae487230e522c9c29b87172c36031415d83d505ee562c0ae819b033256c2ad3c24d130a111420b952b06f243a48198381013e57b48ee8985088a105ca95824d07020de4874809f2d2554ae20b963b15ab534c56a8b68888b594c222964c9683531c5ac4445aca62d044c2844506f2594c20b920d070243a4126847b089a54ac89782e705da0de4a7790e908c221bc290871f23ef498460f8c4923ee30baa95d52b256511164c2824d06f20e04b298417241a51cca0895c3088a569c33b865b1eca560cb3655a7a06611ecb1b83a9003a3f54b278766a25f19fc33c865b08f50f8ea3383e29ecb4da4b389583203d11167b294d32b4e531c1f28f692b5d09364c2947300120a54a898043007a011c17a82f906b60b3c1268417225d09364c29473052a544c01e82f905ea0d6c16783810cf2196439f804700860044006920d082e0934b3e81a529de1114b4f871f2bc2589caf38f64ad3f1c848c7886ead3b11dca8954eda9da07e2874c67f0cee0b9c874569788ee11bc4c280bd0186578cb4b80c308de11dc05e950eaccf1c5cb33569b87aa0b9c33c96998e7e1cdc1ec56978cba0a1cb4ac2b704d957ae03582f4ab93027c91695eaa66305842204ce78e8e339a34cc6990e85477667b912ea32b002400b847aa25f5a4c1bc8381225e08e422093310cf21cfc39b919b001646548ee5331847240cc14a82e708f60f5400e844d02e24cc4ae4569386f20e0481995ed2d2a11ec00e865b2d260bb433c569183f201ecb4881f8ad2b08fc005803d008e067c0fc81612d2242128cac537232944be3278649225e07e2b49c23f0c9e069c324821f23955a460df80cb0a6e183c325568d85761c5ab1dc6592c7545466f38657057e581c14a9150ad170884220567d82ca484cb3bd5b3033d0936b3b8717251e54ac2f5824cacef599cb13824caccf150c390564f8bd617c48df821b0195589ea9587210bd614342a1561d889a578ab03c7630d49543603380f6977f2efca864985883a261278bcf072cce3c5aadec7631fc6581aacfc65d051219e2874c73f0e6e43a2126c0c7049a56c267bc047028d328ea558ca319ed54aeaf087210a3e1c5aa29c65d28a554961cf95669f731d94a924b3da68e567a4c2c41b130a2cf4238962708e248ca59ecfb9130a5014b458b3d12fa105cb0e94bd826608fc32481f910aa15f259ed61d20c2172c9d092b90a4a224c42f863f0bfe57f24c2c9850836379c98b80490cae5404b2791792a760a743b182c308da005400d83db07ae1a9435094c502da165437c8b3d0881261620d8984a11b1b346754a7ba11a29ec1f589aea11b0fcca9549859f7254044c295c3082e4234ade8c25047e193c324853f297a59162d68c34a97b08fc30681650c32069cb22806ca11b1714afc4985a80a3ee484694bd0a722614ade823f0c9d261629c84f909fa1184afc85392c3a4ae411f888b0c9620c42fa9323130a1334a0354bda11a105ca0296532c3e59f411f968d184a319c63096770caa46cca5e568da80a26142fa8648acef3184b3b8c350a9a40dc41a882f104a20ec7e990692127148484953a1a8762d42846d4051f7225f48468c252d1a4e84ae6568f8d9a2bd29d0d5f109721334621854f0bf6548c9d091f4aa47548c9e3568da11a5a2e57a93c58db2304a846c97d2a02501484693c52c3e5a2ca0389850bea17fc95f95fcad1750144be85fb13094f16afc897d280a57c425c84cd278a501ab05c29d2bff096cab35407a80e2d5a846c97d280a582c846961f2d1a57e44c295ff0bfe5a2ab46d4052a024afc2fa8984a11b19648e8908d0ced5a2e2318c04ad130e5c9255687808e07bc23d84510be15a1637996570e4d5a0e37986bead031834b3f81eb0c91565e2e29596acff183491b55738aae55cab3ed3692cf7590c9d6567982664882b3bcc2508c6304ab3ad32315d14b9e23792e6ace7) (q (ReplayFast.packedGroup 6 0x3bac0f381f31d8e384c067805107e2231a028c5b50ea249f4320850510b23f9c12b877507de01420f6c0c3017e18d4b17892f1206161c2ac85ed126e015c0f6964511ca593482f81e71d2a23340bf8eeaac8b004c00481d7028248d605f80b100ae0154470c24b034d07b62c387510ab217b40d5811500b6016402b8055002600242da8fb31e7a3a542c4891703da075c0a081a7044a078491a864083db016479e805b1f663c842ac85ed017e015c00981ed20be0734470948911ad07b602b8e95002600240a081e703da3bac709817f03fe009c1f790d4ac5f591449b48b3ac5e24dc4a585b5120624bc3b287611165593649b895d0b6e417c466562fac5e252ab22c5ff125d589eb1388b8ac5f240cb1789372c8a24bc2ff89510ebe503ab22c765281d58be02c805712060f94489875f07aa2544210889cac4f0fc4481560d8d7e0bec8e755f789721af2af5c6bb09ad575e0e685ecab9f06d488050f587260ffa878c54d0b153c863438fe8922f245c83783c321e125ae1e08f208b7b24dc2de85ff0bf625aa73ac8cf0bfe230a48bc05900ae0f041df8e74916724dc02b805507ca0fc448b88b3034e497411285f50b9643d483955c9824615daad8c05900ae1cfc39b83daab5b0e4c3c65295a52a1daa4c0c6ef23f5259e418903492bb16144ae89670b562602562cac51cc1470e34d95dc8f1f09443c791c28133026427d53e78d764f9a987c0d3261d4b5608092d4a4cb008c932517586be45d269ec0731a79568601d9064aaa3185c325552b8122130aa91c0472066050a02fc48b00be3672385c75b0e161dfaa86d55f12fd53e6023847aa9db019c06554e38c3a192aa57c0f321bd528e44581b52aa1520e3bb8726a3bf1bec8ef544f898a17aa82bc54f023a15cc82b9070a1930d7c9374ca58c22192a4c2c9851a661b4464c49858d8e1b2c64e489d913a4ae2222c5fb0ea5093605a80b70e2505a635f8fed0d51027e20d841d082e11144c2809f02d214e471187290702191c3278239202905a64c2809f1eca51cc20b816908e22b5433b873d0b0204b40de8445004906f603c807f09f505a620b8445037a261404f84171eca51cc12693170cee1cf439f87370cb632940b490c927c60094b2d94f90c6a087c1f1906707b14f8e03d807f0be1432694c8dd7004a05ac1f14169813e093498b89850cee196c6528659037a3d94a0d8091226e05a4a778cf7a61a36aa0b4d4730cee196c32c941b00f2009465287370e7a19fc86493e3276e375c80c870f2b1605a489284f4994b120c8cc84f4849b06f44c2809f1eca51cc236824d19ee1cf432c86570cea45ac652965b0382585c2f884c5276e18d40628717295d4ede0b58dd6994b1cdc39e824d276e53bc3168ca52b89507ea0483d8a2d745ac05a837927fb01ac17c53b7a19245ac9b5c16b0b4a585c2d1516b859e57ac1c082f099ef2614a39809f1eca06f4236824d003219e467b85672cb607042f884ed098a0f8caf1966522d618d424c80b3111e21ba67bc98528e6027c7b281bd08da093400c83e32bc657dca778cf6a2d73bec7b4c763057e05ac1ed4cf7930a51cc04f81bd1eca11b4126801907c6578cae295f70c5a32967e689ff19460fc4ad048f587e22d72443d5e32bed09f63b283e2849b009467b807b00f202bc05c95ac837b027c0de8471294506f620b8445130a027c7b2947304fa19dc39e873f0cb606f447a8025203e07a603d807f0172427427341bd930a09f433b865b0e7e1cf498b9473049a027c7b2941b00f2009409381bd03d2044c0ae815f0932221cab493b6910f18b45a094cf1f9907a609386770cb6506c08481e9034509f64c2809f1eca51cc23688870e7a1cfc13e88f52c6e59b247ac1272cb6070408985f102be056c262863484fb221c32b809f08da105c4c2824d1eca09f400c80b9017602f4a6684410e2e18cc9f194ef12a602e405e86332bcd09f644386750cae1cfc39e809f08da118420b898528e6093419082d123e2049c0de88f5022605740af815b087a32943168f69044a45acae681f9289e2d04ab093fd09e6533ca71936b2a46507c7898f5b0d6a09f2a0fcb41299e3fa247ac7370e7e042447a81ab0cae3294ae693fda89e2d04ae79560837b049c39b873f0e7a53bc0af953f037a044a4bbc15d07b523d61ed83d905765022443c09f08da118420b8985049a19e4443807b00f201fc05c80bb017a13e422085212cc218ccae188f512ee47de4a7897987ca24524bbcb69092a3bec38b872305ce3f344bc91f712ed2da60b291f30e82484a443c9850cf2027c2369473049a3d940128b69024e1184a768887283e53bc11293fca83f07e40d484f305da1ca2443c12702be507c27988870e520bb40cf53fd9ed2578c0ae917d034a0ba41ed4f69a9065734a278b411ed2190442d88312cc64c8c9fe51f7a9de47da7b4c5fb1ed20f945ab4b698ace07042f8922b09da13149e18b68a9db049c08481eb0345507e093815f22fa158caeb953ea3bb0da4391517d8e721cec089424d813e196412690e988e219da7b2c4752a2509364c2809f082e51cc32c86770cf211d4b09922b09da131c126844516d301fcb1b95d701964fdc1c0950c849b0de43798724813f10744c29473049a5a7456a8417088a027c460950e813f261404f9473049a5a7456a8417088a) (ReplayFast.packedGroup 6 0xcac6b5570b817602e421d40a58e7602926bdc07d00f610c45154d6980fe01f4361423383b608ca6a1cd431ad20cb46bd56c58eb6197cb6257098dde4e9c05357078906466427c5705857e0df41784d6388e2358c90054b18eb652c2b81c0210aca5c062f896690bd55bfe23584c909f55bf6262860f0bd55bee03e807f0f694e4623b9390adf319741449200adef188489f56f58d52406c35e5103a2060d3ab79c2a905dd57eeafd8c3482ab03ec0aa4e6589e63992b78c2cf05dd5bbe11d86190c915bb63149192add714fc50256e9998216fc6874cb58b8a32d251bca5b023e28dab73c6fd0e455b961bc82bb05ed5b8e8648720941f1be43914a058486193a4ffc9ff140a283ab70c76307bd5b7e8c785a8adbb197c35f56db8cbe5b6637f86beadaf088431756d5887205c2b69c45b0bc61372b68d5b700495b3e1eb83db043a57d49618170ad9b1564b65c57d2d9317c4b63d3370bd55b1637f869ea29f003c8a756c3807e028ab60c28f0cf15afe238857a910f221c01250c98a3e4322b5ec4cd03855aee3ae862b0f0151663ad86ff0d4141eeaf194589e3b157cb154d878f0217d483d4d5795de317417e8be685af0b5c6c38d6e85af355c16d82d71e05355e77b82e11e393546026804f00a6355a056c04d01b20d1c056406180c20b846a854198ab20e7c0e59418ad73155cb5bc76502ca1692b5ac5fb1a9540ee3a585f720755ace1fd86b517d15ac62ab91f2ad5f4824b56c0470af5412e81a854d2095242e2a8890aad5705940d247fb8a3e1feab39c65f2ce55aa608181070bd95a9e29c84f4ad4b1bb46c855c7877e0acaaa7c07d06ca52ba6e7c1df03b2373a159c35305654ab639c95c68f67318c5f38423175d080610080df0f653f1638687110a3e1e0279bc36506453a8e287849a9c6338c416a82df1e3938c678182d91ded38862fd8fe7108a553c3b84de5a55a191a6eacf371f5a1a1c7e24db99b7207740ec8de49b7337540ef8ea29b6738846dc4a7994f236ca6decdbd1c5a076c71e4e299c4e076c71b4e219c72076c7144a799c42076c7184279956629e413c8a74a64b09cc13a8b90a61f00bc1969325261d018601580608ff70dac38947d78fae1fea3d4c181031e064c6ac448980a612243d456a3803e0502b50c01d08f9054e07f8152ad2f1964b4b569f8e060c5435f5697acae4492b49d27f06355a4610c840f21455a3628b92e0ad0f0ca41a38370ad03114c23e50c3a4fe410a6a8d0c306e106460c88d5f02fe398a030c2e100c106460c881831aa159f605980c70a8959c60868176a9af1434a6b5653801a594ab36c39507fd59a610d81ccaccf087c0ba56638092009423790baacc319d485d47ed84a60c9c3f65653804211f2b27c02300420ea47ea415183fe060489081509cd30efc734496b878625aab26c03b0cee0a8ab25c0ef0a8e44542a0850d09f50d861318361058d5916080806902dd58be076835b071557fe084964aa05300e481455a58a2a115424e4a438bfe27864f0822d148552eea5d8c508cf711742f885ed0cf6113ca8f40098d6200229cfc6110bd949f60808172a37b0da4166515997460f945a8512382ca069a87bc6f50d3d435676f95e32acd42ee02482a4a16b0b0c14e4f3d8526379a76fc66109221a9273ac54d0b5e4e7c2b94e1f872e57fcb114de9852651cc80186790776114c02381290049117639e85ed0be21174a8f49718eba1df4310895d8a2e135248bc7410e76168a43ec87d0d11239632f86a091c313f42a384c709f5235e9d686f10d79233e1b482f0919b0124b1b48c78c4246f2461cd210daa32622dec20f00f603cc85d45b7841e0732003c449006a001a2c4d07d0595161e03e8079068623a212bc29d0826410a0f6c0ef00aa088489141e780fa0d8406541d7863e0c6c13586bc836f03a428684ef013a004426a41478cb21afa028c6ef0e450006000894a80530a3c33e40018002240c49788b3126e016402b85b50e960f944898edf07aa56c41ed891908421d0401489470ed6222c407884721ea45640d582fb0d8e250c35f86c30ef612e47ef80508053000448183e512263b7cad880c1002a00a420e88f70636029c3668942814f1bbc35f40298002240c1f283ef12263b7c01488ea80a317b4499402980b2015417b837d083d004e4188820801319bc44d4001818602fc31a893700ae015400081a5001225c446685b7264d002602b8055034a002446185cf264d002602b8055034a016c02c85b5264e233c73a85871f663cf474a8e1f1e4200a2000c951018602fc31a8937002600240008149028e24bc2ff858712ba015c74a80591e7a05e402a81a705ba0f0c0f381f31d8e384c001c0cf004e37a2000c92f03da16f406180bf0c6a24dc058805700aa161c0008003119a04cc47040038b6e061474a40019206161c3a88937017e016c02c8057002600242da8fb31e7a3a547908589122e00040eb8141039e05e476390b50f7e42841f791610562029c0018de880031d4449b85b500b23cf402b8e9500b63ecc2c489171206030405f8013001200040a088d7039e05e4763820301fe42d43dc87c3036e0fe4ad240018ea224dc2da80591e7a015c74a805b1f66162448b8587026601440bf81ff07de43dc00090d480a31d4449b85b500b23cf402b8e9500b63ecc2c489170b0e))) (q (ReplayFast.packedGroup 6 0x4a163aa92850d195f76837957191423bfe40788472ae20ffa5b7c51716dd21d67258e471c3a353c71e88751c853a260e681d3043617aa73cc4e11d1139ae0408dc11cd60cb473c4d7d9dfe0b8c6be57dba33e1252becc00f003e050abebc36722ed51fe05a947eafab011c8b257d381ca0282be8c04322c945068a08780af9f08741b3843aa2e703743f6c3fb0fd942ae0398253215645cabe6c50d09a95f2e28a84830b2a16643a1865f2ecd06c603b81b0af933dac2cc8f74a7f3041c9fc57c78c2a193428785a6a91b16e4245948d20e55f1609c857d0e82156c2ae956b077555ee1cb96892af55f0eaf196b90aae5f0634e9566ad8f5b1c3f857bf8206073aa22c03f28895ef6072803f01395eee8cf8498af73159c2b28ff0a0ef1d8415f90772b960594a9287410e7e168c2d28fcb0a36088424880cb2c120d74032979d05dd5ede37791b8af6b1b6436a8b1e990b321436c8b24a4f717ec93d85da9af3328c68d4d6f9af20b7416a8d6eaf67008c18d832106ca4cb2bd8c4cd22fd5ebe3339786af5b007c00682a0af5700ec03757a9a3a201248c057a78dde1dfabd2c5570ab63beab73c3792dcd4f360b0839f27990c1e3798306af471cf414d84770cf95e862398580af3f0e5c09a83ba992f155c90496b90af604dc09584912bc6325a1fec2fb07f95e76022803b03495e6e2098440af330e5cab3545b872e195cb128de6a4db104c7e54efd868610549f384f896df113c26e4a57804200440a04a35946a295c08d8b6e946b047408f8a3493f701fc02c836928b527464fd89d09bf301fc28b926c9be33bf47008df1064e37e2677c5f719dd33d667a8cd11a11552610d9548af2f3fd4b468646848f091c31a57958e721d041ec579389161a3abc8cb9707e234cabc7c0c505915dde65c84ad1b395a068fd96810d795baeb9596eb0195354e02c977686e71e7c3fa834f0a4e0dca3d4c7a91aa55e362ab96be8cf7474433d578b844218d2bc4c3110d855e1e26686c2af0b026c05a80e9207a0c72bc1c0251fc655e2bc0c4f52eff13ecbbec0e901354c9e39f873707ad49c61478de69a934c9c0c381951a913d161b592709e0727544f8842313ad3bf677e8f4506563c0a77ec32d06523bf2bbdc35f0e3e0e22bbcc70d0e2a1464361577784b6493abbac5b50b82305a3f0c4ed0a891e763f0879caee7016c065801d092d5dc683e82c8aedf14641af9754aedb196433e50df81ea437abb5c6bb1e6d5da61b4869b059e12741de858502b15d9e2f684dcaecb1ddc3a1469d8d2a1a743a157638d36125a34cc6930d315d8620a904108215d7e3be87370d794cfe3b182c30d41437e1af90de85670f1499f82b2aebb1c7c2a3575b818e02cc2a357598a3a12728afc21d02ed44ae078912a902f01641e587431faa04347f185688f7b205c21542b5a2be055a12ac255078a0ad43de8158aeaf042c885575580aa03b40655753882a3cdaba8d19f1fe5493e7ea924eae9f087c0b842ad84b60ba41644005800a0ab2ba6c25b25e15b4e28b96d2ae9705841ec54d789da535aba4c4172109576606591df2bb2464a6cbc3810e5203bc17c4cb99972365c2538fa29973127c2518da493f332e42e285d10b9627e2b97d72f0d360da428e8483092e008c22c82cf0d8610e438b49dd93ba2d441f88c12ae8f1b5c36a8b06ae8b309c5f78c4520ae294ab6fc5572dbd5cbe34d84832e5d5d0e1708f14ae832eb42118be4ae7f2b2c56d842315ed164e2c9859720f95cf6b9e82cc9aa7354c6b381851ccd354e0ca8d529cdb512c6374dc58ca61a326e0cdc106560c9c6e24dc19b820ca4736573d8e1e0be2b9dc5c116b217040918a46ae733094528812316c55cde5728aeb0b822bd2b9ad5e324255cce0b697318eca168ab97d72f0d3649aab97c69b06d21474b5d87170d861cfc13382cf02da484ab96d021000d470e28e91c30d36008c24e572b8c36464ab94c7b9219e0c02aebc0490901255e26b951f09b6031c4ab95d6ae4f00fc0a45725808e0522b91c3d90432044ab90c03d00d95c7e227847e9def1bb44724d799dee0b8c6bc571d84761932b8dc23b0c915c66a9d829eae2f5c5c4d751eb8a9e47ac2ec56758dae119cb3a5717951608b450d57158c6607a40655713821e07328fac54f23e929de53b934915195c46b2b970f8de61c8ab86c1b521e55bc62028fcaa5c711e494bc47f089e13e2946d22908f107d60fa8db38cae1bd43ad8db30d3d07d632b86f5258e1d6c0fa869ea1ef23e436689449d4f4a5c4a74e2b8aae526a4b7cde72de1243e48788f892cb02e4057824a92bf257c2d785c112dd257e4af85b512c937d639e873921ed376615f95ca9ba335a439e93e29b7715342d78572923b153c08e8572921f236c4a28935124a246c483c2fd00fe01e403e807b010637d46e884bb036a247246ac90d11aa241c48784bb1b7536f69468dbc9b7701fc03c807b1b7638ac75381df1bb138ae03f807900f636ec71552b188e206f28abc94f11760fc448241f5817202bc98b8de70e46455c80481a7034a07d41254ddf8e7a1b0a0f4c0bd03d136ce05e801d0dea227c24a4d6b80fe01f49714d5d8e761cfc34f498b857e0bda3c4c6cf0d8e262cb7d89908363141495841ad835a06c43c44d4583ba377a6a1cd5d1b6535066a18d6b1a820c9c6a24d6b8652) (q (ReplayFast.packedGroup 6 0x612c00a983c86131b3c3638a10802b4b3c20e84152d0e157c9f184191f320f8ca80920911660a0c2bd94132d8e005427885a10c42188c4ab834304c60c24a7682ee9f334b3c20e84152d0e1064c2888b32c3e105420c841d2d0e4b3cc2888b30abe15ec910984f1f325b1c2419027057e5a1c45987650abe0f6c39f83a326065c04af693632f42515401c82f4b0a3157ca598497309d60f620a841d309660f2c27d2210abe1d94b5c85a502023e62c1ec55f307961368ac8c12b097106420a923108de612cacf88b2b09748c423884190b7a27724abc37506f65c522dec419082a16f44ab959f15aa612c459c55f27c64824a09977711664bf2c25c5bd12ae137c9108ad5082a106420e855f2d8e1684a8f86592d82587ac1ad835189516862af923723761682c24cfe1059e0da40a3495792ae16f436886cb09be1054c208c6492af16f436584df083210544ab93d330822f428cad28f0bd5255e2de84df0abe107420c84152066545c8ca9701119a113c8e88956b08f15dc95397fcb08b0fbc53f5425a54e0eca981c55f0c424d343ae8781284a0864b89405d88c6149425b8cd3275601749815843acfe18342db864ab083196433c9229245d2e1e5248123183916f62de84190daa2e1c0b2983f98b25d06a4e8b5a970f10649be8b5a96e75d0462d45bd8daa1b4462b86cb18aa145430f855f27c6188c20c860d0c424bec1bf98410fe260fc2698b730b4a125c37685bd0e4d2dce20c92fb06fe1b542cb87650e46137c23c8419060e2dcc07795c319ed2dce9be84df08f22e1ca818b72a5f722cc97d58418a2a188c310860d307e1b5420e8419082a06ac99b91bb2e262f9436a98410daa316ac20cb5b188e292460e8393204a438c1ff8bad0842484a812c8130f9a0784112822d0346279a28ac55f083a105491b85eb2376169c2d184550a2a4092c1fc4df0abe107420a983da4424b4cb635413acfe1834a0958258dde5bda2dec6ed0b7a03d439145bdace60c2c26f84932d4a4014745805b0196454c311967f0b7a192292dc62924b55f3e08781d2af7b1544301858aaef717fca52555d8e9615442fb876b2aba162a67cc5511a3e242a643d77b190e149467c577b8bfe149463c4d0b9946342abbbc12b026e009283dc15d20f508ce0fe8232ae0703ccc1248438b5a210aa4ac75129295a1e26497029b8b034cb4340ad8e92371203ac0750159462610a9188aabf007caaf54618e7a5182469c8d312fd5d7607a975caedf0f34be756ed80fe5dbab57c0f52ef51fee3bd87faac5f0bacb175029833240a2a2cc65f28b15a7e331969eacc30984b30564583325912b18c35d2b653b7e3b08ede83cf01640f34ce78eda339a0f9c1f32f7957d63ae96ec842f155cb5741d5842e0752732c0e91cc9499600e9264aa630e5ca9855bfa06656faad0c0552b4154466a59510ab070e8cafa555f801a560aa30c56528c1234e469955e967b1d1c59e54cd8cb65332a49c627292552ce1d094b2aa934c54b18535d8d7a1b0c28e935ca6af558462151b58bce5522832c04520c908ce0688232a1af0d6c9374f9982820514023923082a7080c0a940058f76435c00291b49b37010c22784f108f91f8628687e09b2b179c80c4d9386ca1aec8e64cb98e724d5a254cd93197212a425284a11b29364ebbb8d93095e12ac6cd4d939f3212c46c95777aeee3e6ac1dc7370e7e5eeac1cd2c72fae25fac1bc40521fd60d64f5822d149960ce09c92088e5721a4449872b0ce5421e31f90870bb160c62ff92f883e317c40f884f8a83b11c456a86770e7a19742c091e7283960be233904ab05b18948c953998a964e64bca4247842a091ac15c2c304d9371e6e3876ab0530aec15f8710b04f4f7cbb058258a263d12c11d6b1304348242ab950b0af5607e24c8fb4a5b751d429c823b0486477c3be87830e4e1d7c1ae92db0875607602187e2a5b751d429c841519165a9c27c804301ca4b6a8a8d151262d606e2ad8a572af160662389316b02f039c26158158ca61a22c09c093098560461558f34aeef5ddc7d7580f8ab251548a653839bca151432341e182460782684c47908fe010c27c4a659a1206d45324bd198ce4e0c5af4b9796c22ecc1f28c6a972755a45cb86df0dc24d9c5c94b97972e4f2437283e517a12e5e9b38b96aad355a469686e51a6555a636f86e11a5534deab48c6e8f2f34c469c86dd1a6d01c6038804d019e1e5abaec5132eb960363b085a4a8f31b24a3c580b984e048c529580994921b3c52758078c4e17bc2f582190e721e129f8c0cb0c4a1c142f785eb21461ce439e93f10f0a490c36258058dfe3642b6ac75f07ae5b541ed58038cbe198c191410b82160ea2ba9d75306855b8e26696c90ace050c023803f256d436636186bd06ca1c52735d6e30e51370e03a90d89b8339ac6e08dc2b00345e49a5550b8c8e542c32457ff8b4a04048c257fd87260ecabfdc3d907b60d9cbb857f986ce0b3ab12c3972c495fde83e95dcac170594847979d2bc6582a1fec42107f95fd631092beafe71884bf8c55f23f15fbebc3873d24095fb686886c2830705fc0c18d46afd7046c08f8a40afd3295c3349047001e0502bf3c559099a5b242c057e5899a5b22bf1d3932cc918062e585230c0240e2bc2c6592f0e5db495b825d00820cdcbc257e18eb6186cbefc7090ef9) (ReplayFast.packedGroup 6 0x5420e81d1083205142c28ffb1b7a01e40db833906820cfc73280e901f6032c1a2815506d21b040be8e2d1c96397472a96b31c8905f60bd81d91db63b9c7698eef07f61ad44e989da82f73aa47318ec31d623b2c0bd87f282ab05540be8ea91cc63adc7578eab1d623ab40bd82d3223d05f603981d901fa399c76d8ee71d9e3b547708ed1009e112401983c505a61e3a0aace3d1c5a392c7208e451c8e390c169917281f7051402a8059115221d2003c419083a05140c8891d002a161420a832512ae191c32488b7018e0844109817d045601cc07d8e831bc6013c07f8153036e0ce41a08e6520423e1c7a58f071efa094c00340fb882a06444ab8647083a192445b80c70422084c1928419002a24740be822b1ca6245c2d381450eda3c0c1de876507be3ee4bb180fb1f9e39640ee8e13036e0ce47df86bd1eb61ad44e840fb802a161420e876f1cba3a640ee80fb02aa385c3dc81b706721f0c7e18f5f07f606ea115ce53122e169c3b68ec71d6e1dbc7818ecb0eca0f7c7dc976282fb192445b8211028a08ac731817d1c5908ae32488b70422169c1098647028a161412a81b504562d5a12ac9d31c9609545f049d3823604745a742559cb238743b785d71cba39549f39005205a132c0db8e452e0e0d44340869b04aa390a0c8c015083a10540c886470c9222dc112821104265aec4f886072e8906464e9891d002a107420c84150c32185c0e889fd0c9e2d2c81789f1023631140da8e2d028a155c2bd82171fee05040808190a05f2d2c4fe8415002a107430c81d10c2e247475481b518892d2e20a861717dd28de28285091dca3bbc34b8ffe93fb005420a8617083a18644e9891d0832091407589fd17dd13fe27f888293fb186430b822503a231144f881b502365d146af8e2d042e40ac0c28e6293a710644e9861716c9274e20e84190c9222dc10996bb16c9247620e8419282522de6f282450c91181e2ab90010af5178641888de8457504c2f08c43184a16f4807894913de06d42a7891d20ae20bc41c82270456211440687cf100e177c2ed90f523b25ff4283842509d249da2f0d4130e8e0fc44f188b713be275c0da854f024615cc41788391fce211440687cf100e177c2ed85e121ea41c48ec97fd0c0e1094274802f01a2220a4abc41d1bca4e3432445bd8b7a28dc08e811b16ed16f64fe89a90246274a2d0cb4d21c62d2228ad1e906850226068808889df3c941578f4c856708241594309ae2641240e643038d5e0c0a00ac5a10eca157c18481650b4a105420e80150a2a13bc3f884830832409430692fb0c46187c2de93e312ae4814c208b4b06fe26224abc4150832107400a85a10a2a183431183090eca157c0b285a509de1fc44ab873f0906115481292fb0c3e4f8c26b97e3205e0dfc39487230a7a1be4b8a502f947a3e624abc4830abe5f02277c6230c3e183481287650abe179cb8981cd2582467c00696170cae197c87c869722ca3f2c87f87230a8e13d466343098832587c20c85bd13ba1454306841d0492106400a8145082a168481292fb0c461d942af93e32d0e13bc93894b3270a28f44fc895726da1694184847f2bc6009427d932f205d0c26938841d08321054006828d2e0243ecb828dbd06114db6938841d083210548dd816b1b7a0094146970506130c249b6979092af168427782bf083a105428a860d0832409497d86230c3e255c1a0913705e513be20e84152d0e145430684190b42187c00a87650abe125c2d291bb0fe209244fc814509de36f4a09d413146513be89b84ef245612a2a09c99d07e229429c2c55f0cbe4814b8992c0a6eb0dfc3915363983e1b94610534f96a250ec609534d8cfa5db422e53038d922f4290fd38516b543e634e83de972714e43944b4b98161b3c6084a3d8d9e1b1c62a49d98246277a4cdc6592d8122ce1bf8728823f22cc51e811f133522ce091811b13b1168620c8415064a2d2c2d08753a1f22d322d0cb4b1166105420e85bd0832487cc2685a10ea654043f893d306fa13b439445a19696105420c841d002a22cc90f8423204a10f42d09303269a196438695c317263e529a6c8b308325b04a805303883249c4a8050e5a45e47425a5c419169200545d2841d1472105420c85bd11662d2c5da95010b8249c45d79073111620c4ae48c9188c24f4a5a5d84d0b42531c5a545a1ad0e46cc30685a097d71834a3848b391664c0c64884150832157c5ad8b49169a1b243a9920516bd22ce648855f116648145f5937d0d9243925f5cbad0d922ec2459d30319224b3c20e8415083216f400a8beb0abe4f8c9a68bad12261b245d891f90c460dfc459534d864a1d4c87cc3e5201d1d4e20e841503565a1c2af842321c6205445387530bea43e2981c41d082a106490fd0251a6d43e62d085eaa04b157c310934d0eba46ec2d14c91883216f4c264beb97d61b3c3638c911816157c60e980918aa2f945d68b5b099a487c90296c7188e06ac8dd902521c5324664890f918b532462af9303192143e696786212dee1d74bf9934e97d72fac87c53038c425bdc8ca9302a69f1e04981934f06d61a4438850f998da3044bf98f9897d7157c5f58c1117663e64211920523f206ac813c5f521c643e43a94f9998ae1b246324a178d3a0f6a508d1e926ea0f52184c30914261b2450b48b38e521c8c29e8306802b))))) (q (q (q (ReplayFast.packedGroup 6 0x34f43028fbe811742f422a902d06161afc3819198809f01cc2eb85072aae34f40268d58806b384c92e8b692a0234dc9ab82d10ede175c70b8e0d2a9e27ec6fb84291be500ce03b800702f218e42c28419082a0c9430c86170c2a1914045803503fa00cc0278dff01ba08d43ea87d90f761e440a98dcd02ca10f4a808e0505a242fa027c419082a0c9419880f51bee43f470283fb009e2d341f7900e809f0fec214891b02a900ce00380770c8a022c01a81fd0c2a185c30c85f502f218e400a841d083210541928079036e0ce41a0833f1cca03a4082805501960d1488a82d1009e5c9c0d18165087a046c72397c91ec23d0c7808f6701fa00cc0ec8053088e42aa027c34503fa05e42c280f902be046c73e804f01f5046e06e83710fae08d201ac07302f200542c2841d08320c946f581b706720d0419f8e651dce3b4c7678ed51dc2094c16f80350892041408d9727205203e4733804f22aa054a08dc073034638f42cc80fd214a3b943ed80530f0d04160d381a902be5c9a07dc0731e863c047b78f671cfa094cb968152815702ac529408b8c8a185430b86190bea01dc0038639011503368199724811705e400a8585083a106420a80fb0346069c02a803901de052400c8021020a032c08b80cd02a61efc3c8834508320c94a28950126ae0b441ba808b1daa034c1b841178eca427cb9a40fb8832020400a81ab02f21074192816502be3a7ca28950126ae022c07d81dd1b7a47acb9284b909d213ecc2640fb85a2015c20e8419064a02146b3902901de38f4065802d068a0dd44428ed48117076c0fe80d1046645a43e9802d0f4247ac274808a80ef001c00a841d0832105419285572412608c8cb812b0c32399403b805702ca166c74f964f2eee419493f80d7868644941ba950080ef465c7328ff53046191490493370c3204ac484855702f216140d3908b05a2035c7318ea91d8637740ff80d100ee165c7ff868101f63ab415983c31d6e045c15a407780ee05e42c296b91d7e10f469b85051d6e0f0485c8425173d035e8cb9209304624243228ff5034e422c16880ef1cca185430c85f50256155c0bc858501ae37ac6e68e0d02a61efc3e08791103e046cb5c8e0b087a34dc282844b091a3814a2590bf07823c846ff891502ab446c6f9411b85a216142cb8fff0d0203ec6f982b322c2045c70240d7a32e422c168920900aa608c3228619025624242ab81790c72161406b85971ffe1a0407d811b019a0f5483b811f8176110208dc1530f7e1eec85087d504663b44ae391611db6045e1a2844081f741f434e82bf0751035ec118645121205e431c85852d7203340a987bb0faa08cc77640cd887a3a0c7338d3703b628ec055c4231471009e06792a2800f18e400a8585083a106420a832503221db400382172412465c0a0930914ae007c00c80f90202041408180ab1cc6009c7fb81171abe3aa40bf80d710ee07fc8904027809e465c10b85570c8e193c76286190c2a51fc8b691c5088249bc06680eb1bba3adc7588d5f0696082401381551d864b8426f88830a0614047658ebf0d2e125a055c41d064a106400a891d000e482498480fb28fe06443b682170282040408b86470c2a18648e284150882056400f8a57003245b4075926f020a465c2ab86391cd602ac08d8fc11cc24b8426f811f092e35447c98fc91eee38546d58fd10696009c281411f882a38acc0196dc82371c5408f980c815703343b684b9015609348b787150d7238aa055ce15023602ac1a6817b09ca0d3c3d3882d0a621b8c7e8417b9f160d2c7b8411b8236056610282031d05047e34b8714823736ac026802702aa3f2208bcffb0c0d03ee90482170282041408080f90032465c2ab85850c92193c30c8ff51fee399407d85971ffe56dc34b8657219a137cac08345022e399c7738d671bd6013c1018a371c65045e03981db03fa37347068e171a8e060c28480d7216d03ee90482170282040413e8d5a800f06443b6891d002a107420c8415064a051400386190c2a074407d80570b32045c7168e5100e6014c08d864f1b7a38f40db833906820cfc73281fd1caa39147208e471c9e1414225834704a600d406e81ad0f61046e0298415083a07447168057064a51fc3228245202e47142208e57019a03c46a78de31b7e14047238027040a0d2c0aa888302fa395208bc415083a074420c811f02b206d475f8117044a046a08bc053082a106420e811f02b206d445881d1028a193c6de81b706720d0419f80e901960d147548ec31d623abc75580dd0066094c0bd8227022e06c20bdc9d91399056651a89f70246273a07dc415002a1074003861903a210640a281910eda24742c280fb087a3f2c22091e906ba0ef4122834506d6193c6de81b70d82056408f817b036a076451a8a091da63bbc35a8ee682b338f47168e1d1c8e397472a807303fa03fc06e850921a503ee20a8015083a001c30c81d10c2a10640a281910eda24742c2832501f6193c1128245019a03ac07280f11bc6046c7168e1d1c8e395c6a78dbf03760d2c72183c505b605643db83728237047c115811b13b108ae5ab89cd20ae2d4a08fc9d3023e272a0ddce2d1c3a391c72b8d4f1b7e0814027834b004e055472a817d0a06220c1a78e5d0a021e8c72887bb0b261154bb4417d89be13ac9708e4e82ab139427f40fb882a) (q (ReplayFast.packedGroup 6 0x4e5203bc3e5146501d62a781b52fba176c211884d16921f3c0f0404f836a5f7201bc6c30d821cfc1b4931a8067105430c8617019e059432782430c2a00cc22091c5019637e4b4c84f900fa249436186cb128900ce30c864f0c2e1854121807702ca069420a80cf0eca107405d80e10b4a00dc0088455089a116427a806d26ba038c15d837514220f541a1836b051e1c9c6634007802a161420e8419082a0c9400381792dde00cc323864f234617d430a8243009e1d940b280cf01f202ac8078b4d010a01dc03a80d5308a169415d8cb8810b02ec0b28217232e5ae422680848157105400396ef0066468c02780cf015503e60e891c5019637e446d891b126a13e40da89251d8a138c76140cf82ca1d9402c805b018216942208741263502ae00396ef0066191c32791a30c2a090c0278415002a10740e880cf00ee05943b281a5015603542d280e1af2a0d9c65c40d5817605941de8415002a10740e88179006e004422a845926ba01b450882d105763cfc7648e9722663d7201bc165082a022cbce80372c2e0b141ea96310a2902ae12180aa819f05943b28243042e465c97e96b9089a022c055c441019601f4aed408b81760216af1811680ef1054af6841d083201dcb18844123d20d9cab383a32e4e4d2c1a1407782ca107420c96992b9657540f381492e4e4d2c00590d7068501d60e88bdd1476246448d8b4d17c2048c0658e2d1a9e387472b91eb068a06cc0d79252809f005420e8419082a0c949ab804f00e206d4a2640718ea62e7a030c0ab1475013e20c80072a020b4420a96ef0066193c00a841d03a205e41928ec5009e0d0419d8335051a0a3c6ee8eb11d5e03546e287f90fee1e643d092a3235a357c75d819d24124b8a027c007082a5bbc01a8015083a074475b80331d8a1064a80864f0486191c30a83251d56013c757833103ce3ac41778ead01c20d2c0ce825125ee38b2027c007082a005420e96ef03a23aac01a8eb700663b143278179064a0d44129804f1bba0cfc75880e125ee0184716819d1abd013e00384152dde00d400a841d03a23adc1a882fb1d561064a8082d1064a0204017834306fa2e5c026c6cf0d8e226a019c033082a005420e80072dde07447644035a49a450a019c00702f2005420e841900663794324925d2e3600d403a9187009a05940cd8077009e3dd47b08f6f1b0a08340db90bd2a024d5c69b8dff068a0b440384077800e00cc0268165006a005420c804f01f63dd2027c007006601340b28e9f00ea461cb8d925d0832437caf38d36809b01d401a800700665c6c92e8de5035601dc0bc8639002a161420e8419064a169c729820b0a1e022c0268331067e0cec0aa834506ea0ddc042804f211613ec9c14085820a3e1a027c1ab041602140be825301f2054c74a8dcd1ab2033c02740f98f721f048678857060203e47c841558b4e143c92e81790c721614065800b003205247e68e5b1d2e3f042eb85072a9101d601a800700665c6c92e86491bca05e431c80150b0a105406991430b4e394c8f9850f01164aec361804d2c620d7444f91c10e3e3fac9e7404d9eea3dbc0268e7c806b001c019971b24ba19246f280770c72005420a803501a6169c729807501163f02069c1651d3e44d444f843c80eb49740bc80150b0a106448b85a70a1e4aec04280d31d2a081c2eb850701f2213c42987c300ea35640ce8e1d02aa4b7cab38dcd06ce4712069c58502f249742d3850f257602141a38e5309721b0c00a841d08320c9410181530f721f0481090cf0fba215c07c815902f634f403a80d31b52384c0ce803700da0d0472c82d1214e05f20bdc509097a3f3c1829703036a238a0acc1530f721f0c10180ff037205642848fcf2e06002c00c8961121a05240918e5882b3054c3dc88292042080c1a38d3d00ea034c6d48e1301c6399426f8fa7089212fa042cf5b1cf60136103817a806b001c019864902f218e400a8585083a10641928035036e0ce41a08085040a0134082817d02b23d6c0bd8e7a82fb3c4c738817b8bae141c98a815282b305e42c2825306021fbc3dd81531d2a175c5b49356820b3d647878e9304a65ca40a9404d8b0a0594858819b009a368c7ac8f0f05ca03643f6404d86960814082804d01b2056472c8f5b1e26094c97b415980e6175c2839556810b3e447c38f4b040e175c283860b10a2214c3dd807502a6363480b8e82806b001c019971b24ba19246f281ab02f218e400a8585064a00d47c88207010a3a0c2d38e5302a6022c3e08f8710ae03e62eb85070c150216702817902ca42c40cd8de31b1a0b940424035a30e001c019971b0c9237940bc80150b0a1064192803501a62da407c815902aa42c40cd810526ae0b942eb808503ba39620acc34b02a61efc3c8950105a20dc20aac0fb1d2904166d480fb8bae4d5a07cc00701a60d2c102836d00665c6c92e86491bca01cc0bc80150832105419280f902be3a7c0cd810501f6143485e81550ec254043d982d106e21fe43fa8799254612246ce4155a4ba005420c859f0e82158496c830b0686540408dc283051a009207dc007006619240cd815f035616742ca80fb0e7e1164be541059f7e368c69b935705ca01c6302807081f7106420a87430752540483e901d05dd03e600380332e3649746f28179002a161420c85a71ca6022c7498d3726ae) (ReplayFast.packedGroup 6 0x1c00a8077022a306c60c8929125a5fac60e8ba513be1d940b294f72b861b3c3648c2318420df40aa8c272f6e1bbc21b84390efa1c9caec80f303da067a0aac5fb28ba40e208bc6ff25ba0ff4b6e40ab882a107420c80aa80ef105420c841d00ee02ae08a8a3b169a048c9048bdc80ef106420e800702aa5cec03b80150e9a0ef45a0935707ca28cc83f876b0bf634dc3ae889310be222c407812316b22d5c0da966d0842361a03bc007083a0ef408a841900ee5cec08b4077800e005420e841902aa01dc1de812316b22d5c5b0854f015634dc21181598bf6013a055c1b50e9a0564210966d015620442fa888d258e41cc5ae41598eba25fcbdb878116ba2d7c2fa8655209905561de81150832045a0a9d3ff16ad045e9049450820b0a3c1be867f0e46567c8e8872901f73994ba940f984264502071c6192e65035e220835d285103561b5844081a3143c21f40cf85924a2c1ad8342810b374c4734075804200440a440358e7e1cf40b581128013107486d4007883a106420a83250012085c904919700ea001c48c891b006201c2003c075082a106420e80150012021420c8009121200d40038d36806b00d41f780750012465c4849209042e107420c84152baa4b0caf683a1006258dc03e801d11da1b0c06796c11279001e01a83e5000e1da403a8419083a00540049209022a465c2ab832507c6244ca858979287e4d5c51c89112dde17d40da97dd084e109406891cf05f603543e7880720e20794bfe8225010209bc327834306ea449206ac84d114e17743b886b309721b6c35e936681a306d44088813102a200c3e6884b114e5ff483881e50bba1dc4274802f01a214244414085a32e482448482170aae2944621894f18de252c0da80312a162ed4a2590268063575496181410062578a03ac035082a106420e80092412242410b873f00ea006405c80bb129e050422091fd12f101d6042866700ea002439b92fd232e114c90482170aae0354012408580ea002439b92fd232e114c20a8419083a00544849209042e155c04280e30cd25fa493f901d2dde608c07c8d5b2d7240ac3278e6501ad03e6c11919708a6585a071c73725fa155c8f280d58202168c069d6171bad021603d80bb017a236c48d893512a625044a28717036a1b94766407580121cdc97e919708a600d4904865f0cae198c0428075127a1b244a240758e6e4bf490482170aae01d2067c6c927f62514bbb40859f321b3c62c893d2eee527201ac4150832107400a8009232e2d5c5a680cf010a197c32b80352361021620c841d0012465c20a801516ae2d340678a33036a2414484890316ca482410b8b5d010a2d8436786e116b6479432c81030e1a3b32067ca33036a2d8c9048217019e0504aea83e2819f2414481890916ca085cc1185f52fba108c5a496b92c3a4b0a042d1972412085c20e841908a6021481581010c9e479445740858e6e465c2ab85a31bae186430a8fff116500d620c8415083a00540048b63169a24144818b57232e482410b85570ec200d403ad3330202168c6eb86190c2a1a449ba40358ec228cc0da8905120624245b29209042e155cadb8141304617d4bee842316925824018c44d2d7100260188419000e002461285d113be00d42d3816528a100d60188007184a0024323841916a617444ef850f006a5744a004035806210645a98c25280200c4004800708322d4c61285d113be05948f98feb29ed00c60048649083a106401888b70422084c48b921307c500c6b7784150832107400a800700121924112925d1bca191c19280750b4e143c01891f30b8a253c07080ca806300d40184075844a05940698031a30e17140184037976e0fa454b40338e063642018c08518dd00260038015083a106420a83250bea185c019800913c6171c60c400980122d4c4ef83f118490026a0980370012171c4eb40098a9e06d42ed8849109a200c41987cf102a01d43a385c92fba27342128393024647648e783b310c215d401883ef001101d62de89ef032641c201bc9f10b9231ba019c617000e56ac003801500665654621403381aa01d40b287650bea1074071854b0e66153c2d28c25148206d4bee842101f2177425c8075184a035420a86190c2e033c01985f5006e100440a88a71a961b6c3568c210d7a364422c9198806f12e449686150c2e186417d86b318421b0401b91cb22dd03e620c8b53184a03542fa884d1096205445291cf1a960bec35786db18425b7424186c081c7035420c85f5083a038c6128b5314821d1c1c981b50bb62124426884b10c220544528651239e352c17d86b10db61afc61040e381aa106403a8415000e186430b80cf006617d420e80e301f214e407d81b50bb6212441985c52e72304c231857481f7171452840f98b8a31aa071c6190bea001c20e85c514a2253c0da85db0da21b3c363884b1826316463388a52b024ad49e8870318c1035620a8007064a403c2e28bdc80eb005420a86170bea107420c83251a6e54049ab945100e20b44a26854f036a176c424884d10061f3c40a90e30b42473c87a8bb50726048c8ec83510e8e0ecc430802f001100ce30b8419006634dc019864f044a005420e8419064a01d404240ab91ba59b2042d00f14a22d8c6218c25176a06d40f091d521c501d611285f5002a107420c8415064a4d5ca28807100ea))) (q (ReplayFast.packedGroup 6 0x55844f18933126a2a240b2802f187a06cc15f8feb2b9652cc210817b21ea3064408846710664eaa017ca8907260c94839888b0f92200440781e52ffa0ffc8e7808104de00bc17d8351009a0d0c1be8c40811301dc02e8031035a172c1f883e507de0e4c19281170306022442d888b0ed64ae4839872d0e8a318c5d789e9036e20541ff84211b0e06c2044c3930f922004407907103ca5ff41ff91cf005e094c1a8827f11361f7c36587a30111060e2e583930daa060cbfe827104f606e444587c9101e41c40f283ff239e1b2404483510f4906e61c985cb03065ff413d86d507e20f943b592b920e61cb45d789e9036e1f3c40a907103ca0ffc8e7822901120d443de879e836f213441c85db11be17d4b588c1e83071ffc403880d112a0ffc95c90730d9e1b242108c6318be5edc62e411780ba01dc01881ad08320c940c181170d0206e42e586d507de06dc0dd842121ea20444098803111a20743e6884b2ffa1dac83881e50ce209ec39680890bb61e8c31e8799236e12da0ddc7610efe1bfc36493671bb24fea0dcc5cb0e8e17ec30092b9113a3fa483f888b0d9210943758801101e21ccbfe91cf219e09c418141b79a6e254c4a890772b89045e0c1805d00ee00c40d683ef0b960e4c20c88ed11d653fca8081b7058605eca7b811908ce1b244179543152220342fd8117280906dea7f81651972572ca59842102f643d4a7b8811106604620c1c01500ee10740d685cb082a06dc938937d293a060c76441b780ba01dc01881ad07de172c20c88ed11d62a34acf8de70cae09bc33b846129fe5404c23817b150906ce61d9271151106c620e8a8f18be041462941ad806201dc02e8007002a106461c81b5127230e449b81ad036206ccae185d113ca325c5a041b3927224dc1f894c712fa279415f81651972572ca59842102f643d460d88111066237a0d8c3f1187227940d894c718921d249418c1b0a9e4a520d8d5c30aae15ec0d796b9168106be3ae844d24b6125a0d6c939187224dc62883f1298e25f44f29077035a4a0cae141ada572222c941883111be306a0c8c5e1111500c6003841500622f8a038c26f2e0900c60188015082a01dc02e8419064a2f845ee85c10232611441b8071112606445f39271057e2f9436492b917d251645f74191882a005402e803117ba17045f080a9023100c620a841d00ee10642ab83e507e22e7c4eb96b12d7215ec94089191236155c904857b008e00c432b865f17ca1b245f4417b8aae4824b5c9777015711342bd407781561064003805d002a105403b817907c62d345ac8b570eca173c11681b520e21f2c3e387cf111a20344319079244605ea03bc419139a001c20c841d246a241420c8415169a02ac00380150832017403b8b4126ae06d40d6950728a2237c417884503224a743ae8d36835b02ac20c801500ee4d5c0da80071682107420a8557241204ac2bd813703a606b45a48b5d0b9641cc445880f2cda16841df8d371d5a1d7483e964f2eed06b62ab857b082a005420e81d308325404168800716820c9434087612ae649c41d4826524fe2d6c2e586c91d5a0abc757407780ee005420c8b57000e1d94055805d036a064620c950716b22d4c08c882f106e211440688932a324a740bdc5f516ca1e04210966f0ed504662e088de8157106420e8a3280ef155c90481372d725ac428d857b089a5f0c24b405d800e107420c811902f62dc451980ab03be07640c4822500ee1d940bd8007002a106420e8119022a10545ac8b5716a627340b28183033e01745b290512539017620c854f120a240c5ac819116ba41cc4458891112620c4423882510be4c8c8e385db00ba118425c85f516a213d43c0877d01de10e48ef94ca832310640c88b5b08ce1b249dd8b5f097260120c8c419120a240c5ac92712a1a44545b0852b1bb6422cb2540ab8232106400a8b57000e2d6405581b502f62d4c2a7927b16ca240c0c88077035a41cc3b58b5d0e5e06bca868b60835f106429586430d8e216c5af880f022d06b644588930f92211c42f81e3238e334c3218081097255545a8419381d6459a0c8c119083224120bfc1d3022200840bf4183af9e074410c91fc80ef01dc20c8119169105fe3b297cf03a24f7c063821b242e086487c849682fb578c01286672585055600596a08233045490481188243125c90b4119800e570c03b817d174a1d9400a841d2fd6277c496892902aa10540c1854b0232308432c90e502fe1d0c22795e3272625748029218823302ac0038015083a05540be8c1b183229040c181ad0aa6152c03b8ba50eca5fac4ef83250232064c2fa91f2823306d408c8121124e24ac1c990f5080210841a882ff03221e2c2ee87ef1032212c4238303114a216c6a58641045210aa0d6c41d148206d41c98415097217548728c2103261acc20041939026217c31f86c729ee1484a188c22830710740be80ab002a306452081b502aa0e4c0c196c129ed06462fa85fb0f02309a0c1c6510cb230840c186570e92307a0c1c8611022212420086b30bbd05fe20c867d051e57e20bec41d02aa02ac1c98007002a1064b9d8123148a153c1f78a1b24e20a3c525874920e6222c418887f264619449ed4155800e005420e841902aa15acb9d8123170e291c522854f07624f542338835106e1caa0aac15502f704549044155883a) (q (ReplayFast.packedGroup 6 0x12520a8c25b00760ba4159806d016a0ab40a8869304620f2c209803b00da015405783970ec6140428487431fc603bc05b91151f965b142ce88bf2335167601d83c689cb3ea47da849f1f9112f66208c4d0bee30ca1e5c0550076096c174806d02a202bc15980b5055a1a4c11883970a621d8c2808817078f19dc97842a3ab92048ca12423180aa00ec12d82e9056601b405780b5055a054434982a309ca0f1c14e841504610f1e23795bc8463096c174803b00da02d4156815109ca015415997ab015e1d8c34983cb04625eac0c98115034508c62ce80550076096c17482b32f5601b405780b5055a1d8c0a8869309ca0f2c25e8193222a068c13e8e971dda38547ea8231078e3e4a2cec25b05d200ec03680b5055a054427282b3015e1d8c349859d00aa3f54927874304fa0444717459d807601b414e80b3015e0154af1841d2e2601d4717450f8b5a309225ec0550076096c17482b300da02bcbd580b5055a1d8c0a88693032612f427283cb05460a742ce8fd50a1d1676af183a303462b5420e934a87970f2c0b28501102d12f63b180ef015e01541cb85310e863f8c32794ee82a3096c01d82e9056601b405a84bd055901ce03987fc81ff178c28b962a81bb03fc06e81508b2b06d4aa9459381725e6a2aaced71c02076c75945538eca16946eb87410a633ee44434515974e30d41f48a868a1f09f40d145098ec61412283c1d1022514161cb83d88a07154460c45018e8613fe2b38565004913ae5d68c5907d22a3207eca1b14720fa4528402d805a03f2272c03b0546195cb26445b88b65a22270c4e11cf237242758e9089c71dfc31b44bf8b5e170455044bd84b64d0c8938419054512de1f48bb280d30664080806902e1123617191b68913032411a444b820e4d2a224c64f042a191a223c659087f00cc86c442b8af24042214c7810c925c0c3234427a6965c9433e4425818e1352206c067048603da200cc6b07ff27b41f88b6087fb14fc39343fb99da122c69643a99a1a33842ff8d2686e7122c6a14371856e0bba1b6c667061e1afa1a8cfe10d7d0d3e9888410869b3fb415383d686971464af5434783960d162b38112866301f49af430584321034b8943039716180c5bd430199ae344217fc6650cce5dda169cc8b23c50ad61e18dca81a7034c72942b380da02d4163427f87863a1a13ec05500725b4213dc1c70c4648da138c7270efa03bcaf04265824e07e20eec55f0b45049659b86cf168503f607e81dd024909563bf90c90f010936b8997cf017e5a1caf7423581ea151a119d5690f2d08ae29c872909f2039c10542278622051a106c73b0e7e1a82105c4f9265213d2104c209191e1b6459b42098dae1b545824207aac6081659b86cd1a4107fe6f3833b0e51004e2d69037002612ca0fec655255507b618786672d29079e3af86110f01079603382ee83c713346c841e1afb61aa20ddd6bf0e7a48020dcc5b30aa217dc88b41b7874644a20d8c6db292905fe18780fb8cce09b2044c6ef0ef901de3e69071044a068a017c74f0bf61dd200ac17f0069001e0178007189e01dc00a802f188501de01781b118d606dc03b808186fa0a3c8e880810e4501de0178089184a01dc07d8a9507da27bc9419504836f00bc0448c250aae15ec0178c5900ee1b2463381b118d610745288325201e06d400a80fb08c206dc391872106623fd436041b798c2194c36d86ef036e31bc13b8e2110ca19ca0dbcc610ca60e4c4a4894d0db61bbc637874f0bf6544471088a111462194407887f1dfe20fc33990e30aaa154c345827b0f1d06c601781b103671b3c62c41b1805e022461286c70da2319c609847123010226044856b000e570a044c0fb005e107420c83250112403c0da8a50835b194c23392aa8113153c2b5900f14a22524b9c808911be43d48e7882f10720d4442287cf100e176c8e381e12ffa17e42fe86b3045e094c6e14183a54e237a08bc22d0b86415a07dc419005e2d8a040c41d051e4f4c394959f01f501de017841916c6001c017841d002a01dc3b08419064a403c6218c4f072606d40409739184a02241ff8421022e546442488332b86237a08bc5f52b721e0463740899022204c41987cd1096237c0f0863b2a3102060178325201e01dc00a8c43036a001c627808118de022463381170dda31ac36786d118b25e346094117adba364417d84b9239e41548f74081805e0c948078077002a310c0da87610102108487a88130112319c37f877d1b2217d425c91d281131b243658c593032304a040c97f0efe31ac37f86c718cd01de0178071883a294202ed657279d013619c83410cfa48ac36140318aae52cc0bd402f800e005420e841900ba01dc018802f11b2236c5238a450b960fbc50d804d24e229241f29413147205947f594b302f62904233984700e26022026ca4b20e6222c1f29413106228e494188df148100be00a807700620e4c02e8419035a172c1f783f1005e06d4544956113c6013461e90731116222440088312ffa020461d9283183232449d540818e9224d449986530d9219c43c68c3f2756152c60c9209025604dcb5c80ab02f9013600a807700ba00c40d685cb07e200bc0da89e3083255840b283ef151224d449981b31fd652cc0bd8c1908ce611c13786cf2e0a3102017c07700ba00c40d685cb002a0fc41f784190112) (ReplayFast.packedGroup 6 0x58e2385c4370e1524468f3891093b73fbc153878493b308742d449d785ea42b417845a585ea0bc401e90ac89e71cf4bd241e18e7a1d040f0405ba97a417c099823f0b06193c324804309e6215402d40a181ce0282000c0010b4915fe000857e8663000419843cb80020f2a2a9c0010aa51406000850089ff000427f4429800210a2298c0010a610bfe00082fe82f700040bd4031800200c20bec00102f9095600082548237000408d49d380025dda045c00101152746000907a939f00049ae49cb8002582a4bcc0012e0525ae00092da92c300047354957800250724a9c00128d5254600097ec92970004be249478002516a4a1c0012f7124fe0008df8927700049fc493780024cca499c0012af924be00090769257000486a492980025812493c0012af5247600096ea860f0004183491b800242f248cc001249d233600088cc922700047a2491180025e0a486c0012e69242e00095d892130004b0449038002479247bc001277d23ae000969691bb0004b3148d9800252ba45cc0011bd122ce00091de916300049fb48af800258da454c0012a61229e000966491370004b1248958002543a443c00123c1221600095ee91070004ac048798002578a43bc0012ad521d600094e090e700048f84865800244b2431c0012669215e000911c90a700049324851800249ba427c00124a1212e000927286ff00041bf483980024712419c001239520b60009012905300048b8481f8002405240cc0011fe1032e00080ca804b0004012481780023f8a409c431230d20463329526901b57fc1ec4807873e10c48fe48038c2247e23ffc611273e56442f746e580021bbc71a84cd2f621b943fe980706160dfc82c93f08ffb1bbc26697b11a7e075c39b87f986c65e9a3fbc75f0edd1b9600080c9016e031c37247f58dde1fac3be87390e6e1d7c2f69243014d1fce000875f0f0210e48f047ef8dde18443a987870fd61ce43af80a724864e7a3f6d0a30bdd1f7e26698048faf00043eb47db8002388c29c861d06fe1c9c377981323bd1f66b2e87228faf5434b85897e8fab097405347d38e761cfc1cd87cfaf4e410c05347cd8caa4a92191c3231e6e0d8c3bf47cb84161f2c04d40e58a7251c432784c301ca1f8c10587cb802240620b4c65f02d11f2629c87c78dde1c823e1d01b02d11f06000972b23964fca3dec36303ae1ec486146e3a2fe1b8c05347bb80021bbc39080511c6a5d7c35e91710e6e5e9a3dcd32320a617623dbc01f2a891eceb62900530091ec639c962b01fe460a3d3c5af25291e3e3d387390f1d1e9e26686590d86102c902440f800248140e591f9099a103cbf686c1202614f43d2c08d09f11e8e20585f08f4311dc96685808f3f028c77980412ed91e663cc840f24091e6626697870d82197c8a54797a3f25af439e87908f1f000420b96fb0cb21e3cbc24791899a5e1cb4885ee8f1f5e1c23a8319080e14023c6c403028d1e2e91485ea8f0f184439e87370bd61adc3a947758e861dc600090d08edf00043088de108521d4a3b4c24319491d4e308877c8e5b0004142956b0cca1402395c24b27511b9626893f08dc719944ae46b38dfe4b12358c6110c911abe31085a28d5b11ac2bd469d881e074234bc0f522351a4e08081708d235d5c0b8463d828215f231dc4a31e510ad632a93a484ff0ad47348e6e8187128c77140c18e221df205fc5d309a902c63a0858080b749e40fc405988c248c202ac96b1d01000602d80bf000202c4060805900aa0bdc1c4828f127600043678946817f000406080b100b20154475838b24c5016e02c805505ea35bc475405787820efc73b401784fe3c92000c0c1017e015c0008913281e240c20989190876005c4a884231d0e0004a0789031226104c48c801712a2108c05f80c1087601641e18f24802f0004a078903082602fc060843b002e5e9c4a184190d9a23da000c0c3127e005c4a580c1017e016402b805507b60f5465c92f52b620e3c1cf89032c4e11041f788eb00b61df40008943014e430c1be833505dd000632a80010c2e48d4366841d11ed00062fa892f000216e488b86110aa224ca02dc05900ae005c1ed839f123203041ea80bf08824bd44818421071e32e44a580c3127e1d2402d86db0dde1dec4a185a90caa24bc000848b0d1221f44368551101e24cc87a81ab273d030e00b80c1017e016c02c80570186244c1ea94892b62110437a86a88187252c02d805900aa0fa447582f70d461c7c43740179296030c02c80170e6e18ec49f87631226503c1f4890311d63cf4a7a893b0dda1b244a1463b9296016c02b80550c7624bc3b28913281e0fac48188b90836069c92e8e8510dd18ee4a5873700b2015c2dc863b0ebe0f544a895ed0842424436d86e51286100c35f463b8916016c02c89131e6a122c02d805707863a3a305c54d2555181e69f873d23f118162d790348bfb0b846bb45f9836a2e122f0c2331f2d177639f873b0e821a94a9e8d5c8baf1af436183652d2517562388d648b9f072c20f45c981d65c842c145c39f2e3e2435a8f4c8b4b56dc2bc90648b43197412d86788b3f10e4b5d459da99e50121e5c07b27150c0e5bf830317010ba6301890a85673a6c7788e1910f2397a156d74903f108c66f3847e82a3015401d825b05d201b415980af016a02dc15681510d2a167422695e30a62)))) (q (q (ReplayFast.packedGroup 6 0x140c60b40f98c22329407c8780a1bf156c62f50db8db65562869c2b921a5333e46f8ccea1af1d6c28050d58ab6206283bc581053641da1c6c33d071905ce0b9927d0aba15f2549c02109ad12de25b8a92a1a70c3413650d18eb61dba67cc5f719f1433e0918dbaa19b461c8ed889e99ab237c6dd8cd48603505c18050c9843e08743c050bf8c5644fa74ec1c90be1373e64585ee9a8b5cf417b41c5874e10d40e2841094f329e46e78d451d3942f6b5d88b3237142e621a96ba97871d245e150b7975e0f945ae4347874e0d1a856c2f905ee477438750aba11619fa620c6a3285a17ac39c8c40a14f0fac51c50a18486032a84fd4791656315253fc3e914fd4216bce82a4a0f71cf4b644bc38e961d345e150798a7211c45c984fd14b219fa809c737202541de1458816a0e3157440c4bff97fe2eca182c61106092ffe1f589ec94cb29945ff4305860a1e02835c619304127f62ab86ad13a648220dfc9fd037e18448a05065813e107a2efc3950bbd416636d8722a0af13fc0e385f0994f16e42e28ca6a0ab10648285053816a5782828c3e516b52f7649b8bdca09b24dc3505049882610f2817c6f709261a8a815c25b0591409e06294da94ab1b3452a50219ebe1d7c4fb891ca02b05744bb81510349404e39e8611232a1d4a807c0b70711402e0918c229c9f3d7cb958e4f01953ffe1af82f69ffb0dec03382f89ff710e4ba54ff19f3219da7f1c1470f6a3f1638284d49f8756dc0a14fb9821a0f627ccc65725e61134a624f898ebe2d3c7c4877e9f2f58fc57186cb15e13e261b483de9f0f1cfcbfd4f758b3e57d47af8d9701953dbe2b18ea89ebf10dc37e92dc9de311bc7784f59902e15ea7a2c55d1e413d0e32b82bf25e63a4c77d4f3798221b645794f359fce5252794c4ff0bd53c86a39829500493c3e40b8dc29e0f06a4845864e9d63196c32e8c5e95371cdc39f873d2ff604040b880c5043a3ac225fc4bf15353bfe4bb88189de3195c23b8a9c9ddf278c3254b53a8062d4a773c55701c51cce39985709dc708ec0cf41ffa8da2e4c29c81ff1dc61464887833b23a13b8e29c833f09f107fe29c81fe9daf0c1c3924ed18cb25752763c2210c65000e3d489ff00053a5689a87229b53300c36c8ae48007384c6d48e9500063b1a766c3d51d974a2caee86be86b30c741ac937e983357fc60c4ec58de24b82761c16b2ff53ace16495dd296d3ac632e82c9264d2de616495dd25692d9e0b0842f07a929765b386d915811cce2a7854d16f21ccc2a7854d05462972757c7630df20b143504eadaeea30ac2d78c1a9d5756dc0d24ea98eca4daa74dcad52d3a205c4e98879004a05740898e9983460694033936e9d27113433b4e91aa3e322a747d53520d539ae39f8e6a9d0f11dc4814a1b87e6286a740c47124665afa735c7371cd539f601289031cf711b433b4e799032196c44d48738cfe11b44394e77aa7619e2738d4cf189139be0d28193034539ae1ed83d90b425882734ce5709f9399e72b87289cc72b5423885d50cee19744e940d38cb6034a730cfff231e1c8272fc5a12acd395e29e85350195395605b80c70495394e82395b693ef1d7c21c89f69c9f254c4f4c53f0e5123d647a89e880b7105c02d4e47a8da14e4a15822a9c8b254c065853d0e51390e82395d49c83144439042f392a60bca719cdf7041538be210920299e7008c00882a086030c046794e2da672145c70b4e218cce1afa70ec1d70d8138660d181a700723ff270bc5592d91383640b87429bff5a6434f4df982da088a6fbc0b32a6d37ce37687209bd715643a14a9d902e24224b3c96711412a6e54d85b5153937a60b083d49bc710dc0654dddaf5a15a2216c42d085e032a429c01110a521966c38864936316e42e889b09bb720a43904c5f827e317a6eccdcb1b9b15f42bd846b13a5372e2ad881713a611cc2c14dc58cc637126e4c635043617c26e2c73d0cc2370e4e9857c901b0e7c9ac880d2ec1368e27a97d109f13676c0b8b929b231a6c2d34d65842e35926c3d6ad0af9359e29c947112c247fa6b2c47d232d357e02495149abb559c49595cb2912083403286f50df20bd4ad98045033d356615f87630dea4b1c6a8c6a10d4619848ad4d4f8266244269ec221019534468938bee99af040c0e94cc78486244a64bc6170851317e0978024988b1d8c15f897717c2249a620c73d0d4125de1d18976987f07041a24c3989fe249a60cc1011b792fbeac1962897cf153409194250ae52f8e15b828505e92f86148979e97bb24eca4d49338ac224ca306c1030285111621184450bf606d4ab841dd8c1a07725dbc4d30d792e2e09c9220970f1c0438180ca8bbf0bf42ef4b85a4fe0c825c0c39f043e086cbb083de96ff594c2bf4a41a58e29044bf4b7b84324ce22efc4bb0aa206d4a0685de96e31874b8d47db8c361f6a5b4c151033d1ef648c83ba8dc75e9c3be87bd0dc51f0e37f865f300a1d6c3e14b4f9f8a1dfa5a5c55712652a869038291050a2a1e40b857c885310a43be4a4b8eb624dc3a14a478272481a51ac6ff14692916bd0802494830884a6d843a94770dd41bd80ca946f59f43254a35a65a1254b624a11816a402a504c783042646924f1c0b7018e0912314c6290195215642a89e30f0127f6b1c908513ef18743c049e58eba18a4bef424f8f02093c3bf49e3a3c6) (q (ReplayFast.packedGroup 6 0x1dc482a96549deb4cec4d64d6daef21afa534c365063526b635f86c100fe1dc22feca69245626b216dc5fd25fe35b416d8f008bfb3c6c2fe8ef4a54f011c7e14f119ada3c442538f0a9e47011c23f4d779aee0b6416e8d849aef35dc1728f1a9ce739cc1e183bf1d0539ce7398f229ae349ac22f4c999992118c64c4ca9995233ac2d68cc88c7718ec6b852a59f5236ac67b84ad1d463f227e8c6b51fa14a8e0108011028531c62568ff31f911e762bb8c7085031e7414052918a824a4482a52818caa1b7443e527b892a12a293cc0c909c535d68cf901f2fb535ce466844f051611fa6b8cd751ae2127c6b94f2f85ba18ee31d84ad094e3c9a31dc63b1e5d36869868da0a4ef271c2dd8b1a9f5b26d42dd8aa499eb2a942458ab4941b3eec7d686b51ead280e50685cd0b66280a506ca0d0b76336a668cfd11eee1c747e447cd8f9a3342677c73f08bd21ae435882e97e72fcc17e8b0c99b30bf45894cd199b234643018cf48f9b33446778cf48eb348fc2a68759072a1f32939c51b092a5a1c317526f88324d6a0eec76502ca077281fc90310f24b0a462c5d10b7223126b1d03f1ac5499629c87db0c9521562ae8854a4bb32f4606503fa56211c4973941b008215fcb7c809b016e03a426e903ea4b751c429c96a70892431a71dd1ff0a7249342248e3aa4a727dc3af8e231ebe24723ffc9f70ebe494430887530fda146426b87ff00420732928c43103cd493e3af87528ed327dcbf0870b11061da4065524d8a72130ca38524b8ab22adc22785f0a46b0e7cb438878985f492c49b890897d71d243a58c2e8bab1d2c2ea4127824e2fac5d841bfa6d21ffc2f58739037d480e84d809b0a76193a900c3690efd47be9588d63240204ac09b890297d72fac20c812723dd2fae0938beb0d9a1b1c5cb920315952fae364957e816302c41dd4b2b90be5dea1f5d2b11655049e91a812717d60fac4a288b927612cae09c8b2aa46b48d484f46af8abe1d74357523588322faa6a6c5c10c852faeac48127824e48d41f58beb07d2353291ac127213d2fae09383e5291d1f2e8ff853917d651c412187cb0985480e0409500a3bf06d49dd51d387d22a0a093c007024d47168ff909b22e5435e32b90d6a0ef11c483b505192a61c9a093c12720a210648f25051a0a250fa8e0d2b12df246b66e596bea0a3049c8f29051024e49c43a683e5172e42dc5aa86dd0bab1954a464127824e0fac2ea9051235a41c41f48419240541c614988b90cfe002c00e8e2308f5049e8d690510baa049c1f58b8b027210642c1847120e2252c6ce4f0795aa3c3a6cec5831b3a172478351ada0a2175409383eb07ca5404482810523be438e73d822b28da2e4c28c895309ba08ec30994748a0730a42815051a3a64142838c413121d414636490509b3b15f40d481a50aba08ec0bb45d587d617541f491d30832353690186cd11f222e645c829319231cfc33c4b2b88e23ac48aa90710b0117563a68fd907ca1dac44588310d9a1b248288c9128a25404a39890507d62b5436589d30baa6132093c41b07ca0fac595823f0e9a54045aa89050b72438c364905100b647046ce876b111622444188871235a195c6f386771cf651cc14a8f2108c2049c9919561038213fcb2d8d4d0be1367604f94750a72184430e8d9d103d438e1f28b550e9a16e48ac805b23824c4ca8d50559cf620644394b2b8e9a438c75683e50ed6222c4188b2b23821b3420d8c91957a54045aa8c91206d2cae36490551655470620d9450a1c70f941f5813323824b9c20d9501120a438c2388d631e8a15ea8e0c6c908364142871c41d23bd2ade2ac960f26710fae1f58bb121c60fae8e283eb23821b344dc4aaf955e1b3c55b52338cae38aa915c14f14dd480e3668a6aa3e711bc44251f1a032322a53bc13b025a240a13ad34914ee09d455e51ef8d9a2b2a729ce530285479636686c715e54786a5d8eeca3bf1b343658ae2a3bb227c866851313c655428edc6cb182147664dc83f11579475624188c6a3a7106484f46298c5618a21adc35b059d472e9758410a38f1954a45430d902e0c3497651c5a3822b2c3668bb0a3831064a3351b7a14e26728d6cb5516ba0ad45b051a589163d5a758d20125623ac46b151a3891641aa4dbc413136d46569c08c46a0f3255c83c40d38cae034a5c0c42f1701325e3ae8c968fb718443ed41af835e56328c4c7512f7941ae2da955ca07716d481d43058e760c12773cee720d5460e331933e8d3b086434e51738a7213f28b8c6192e3910ae228842a891b00ac246516f8eba496a0fac1f511a536ce6d988d2a2db03cc8c451698042557a73dc65b1cf545562ad957892571d94495425784ba095a454c73d1151452e2af96c6a28742dc630513f872e588a4abd2b112ad23aeb7d88ea856b1d5415a5135807e506a899c5c50ba2277a5eccc4b184248fc6184bcf8e8e1d345ec86cf179d44b67c28d8f09463dfa716ce1709ae031c0a58e2ca2431064890437586ea0bc2182c741060a4e7a892c0470901448679e909ea23f1d0c7ea857929f144763a0855d0ab621dc1dd511796e61b5cb9f50ffab76309a6a8d2c70eb61bd4c1c8d50a1f31984a9345938176164a87ac3970ec60afc1ed816b2aca21da816d02d16de16a2872c7412af20e6c62f97a111090fd67ae83f51e7d438e1f589ea8a07) (ReplayFast.packedGroup 6 0x4d4094827d253e1dc41778b292cae05dc80381a6965b092493e896d25465f64b718b2d0f5200e40358adf016a3c8c32c8f70965b10f45964adfa196220427e47e188324ca439581810826106424791d10fc109f67f0827c8fc3060408a8713253e104c21e841908362dcc7088129026a1dc456f8fa5094e0be489686bd01ea1f82708c9f91f251cae0c08713082610f409c813f025e275c7f0827d0cc3049c38685e19cda178213ece11135a0da46b641818e26104c20c841b1bce09f4330932929de379c08a8b730cbe06043958adfa196019c470900f1e451cae56f872b275203c417c4adf96520be20c0c43d049249f4b718edb1d06060456f4661882610f420c841b02720924501927d222e3b6c741818115be385c2668fce84fb104c6f383b7022a1c4c21e8419083619845b9827d2653049c9ad531da95a0bba13ec7611bce5f5494f865f0e8615842af8cd704fa04d471b969f0572429c17790cb00ce13f427d975b1235429ea56838901ea13f213ec24913f25f647e1827d007e063e0c790a68cc30edc35a86608d731dc435c807d13594c6e08e8f02a62705dc0cf4f8facae0bba389c413087a4c6c0938e6d2626049c2a0870d046632247c74661824e0edc20c84131c5604fc0978663126e198480f80bb0e254c6e8e8931588322bfa247c48321c2116424790d8a62710646f38afea62327d436a8a14a56b467c80f95409f1b3d1c782832b1c053d2e7d894fd05e12666440864e8e271c4c4cc49d58f52275268cd54d1a31170e03f807d087a264473685c2933301f421e89911202247c4cc89971cda3d3a66cd4ef1efa3d2c2338cc919b22fd234fc661256a1a7a677c74119dd127e7c2849f1f194a6e94d92f31a494c36149976ca613558c10252ffa26e21ba97bc665201f5ecc6894d79816a02dc38a46b98e1a1dc435c80bb1af13ffe3328db69f630d7c1c44fa59f4a0da47ff4fa58e2a403c6a24f9d8a86225c03381a89ec303bc52d4cff95f25d1c8f58cfe9a1b32d4b744ce980ce090c0d34cbb99d23432659c6a3195b5abc17b44e58b5a3302255c4e509563e942528f9c98f332ec65694d519652c3646f8dbb2f6a31e257ccb0d0daa1b5c57c44ab895612847d8445f89a6117a12cc2590ed5129e6c78f8d094e3e1206eceb71db63a0c7b08e7301b94bce36786d519392f3ea77862d19463e425b9cb731cda43fc97b84670aee20dc4498bcf0ed531ce9798c8f19812c3658686d918e54bf636b92fb8daa2b8a102c12704094bde73685c521fd0d6e17c835b05e9326639b8db697e73df47a58c9925e6323c5f952f58d8629a435e4c8f88c6119c64752f388ca119c63b523992020bf448f408592ca02124e0c0672bc926f64e489bb138248e44de4b1f963e4b8e1168c4ea5371b443678c8e9f171cf46b488169e9b3d347b183291c0d36363b886ed2b81355694d8def1441127e24f8f7e94c318dc324419588ce300a0c3c127087a29847368185830e3a0c0c28d8c830f061c0ca8d549f073e2c6c684a71f054b7e0938a60a5b718dc32551bfa5a6385a0c7cd8d031e3b6a8bac9c70d9a28627e7c12713dd0e661cc88852f663f3a870c497231e120c0648e1ca14f4a6c4ce4fd1ace6197cb5286ed2cd536deaf986bc93ab39cc4ea4bf980423cea596cf0315bd2ca606280b307112c8e6db899c963f429c52844a39b1a128c7c14b11818a02cc18d96730d7e0b3c8ba82ee95bf18b44ff8f9095bb03141c482f88d8b126cb1986c494c3286436589f494531c143c149c389a6385a08bc6d30d9e270c56e8b0d163e2ca408b8a28945b29845fc49c5938a28b456f8b11165a045c5914fcf8e7e344c4424f73ad0e07a4012496992be25a44c185ab12e5261e4c383da9ee30c6c6b64f3b89a65c024ecc73b0e8208844ec4f2f9ad214c26bcc665135a407c38a4d1389961b0a681d4f10bd92cd626891be96071b6464a4aff96061b4c36886cf15fd2c0e5818b350db23232581c6d50dae2c0a674ce711a0617dc6744d0d9ce2344a685c6d30dae3492651cca31af2342c2fb8cf096732d143678b38962b2f0cab792950a9a508c58a4bf98da61b5c5094a618da61b5c5308d0d17f232fc08b8cfa9c733cfc16c8f769acb3dcc16c8f3a9ab7465c0978d5b1faa4b92226d197089a359271bce8b1c4d384694f87709a7711e42544a799a760b7453c4c89991232742928d168bbb12442ee4da19e5e384267bcfc11fa23d7252dcda119ed174644f85132199171e98e85c70ba2296a713c65f126536666a18d3b094636e46df8d9903b6389a499d3bd126600926d3c483231e47ea6ccce37094638e235ac65f1c5512be35a8d99095e12ac6d34d999b3212c47d24f6bab3a2c4c2e389c6956313d424184a8936b1b243638ab093673dac4da85cb13653dae2e885cd155936166c28f71094e3daa7adc65715353a5e04885468d6b3ea47e484ad1b5517f67df8fcf0d6a3d6a0b4c6ed02d10cb670a8f771e2a36ac74b832d2e8617f2638cfa919ee31c46d54fad9dda060474b4f2f8962129c70546c5a0361b126c1d01b24d647ea6c0d0e1168d35fe05d902a8c7718ec16c8f2f1b02360c24f8d7e936326c47d652c594064a9295dc46b253e317a501d4e914054ad639c845ea4575db445787b48d8b49ac3624f1b9912327466595031a2d3c064d6807d2676))) (q (ReplayFast.packedGroup 6 0x18cc00d8023229e14e4327920328e25c1c2f084f91f0642c4a3f89e310a217d40c28727133a2c9c35d97af09621cac4e344b19a8237b42588f488e5726dc4e4804f137d18ce0978047115e18cc3b38fd508fa388c0124633a22e10f477387e91ab6061439b8db7024e28643648a148c6351cc8b545a58302106c2d285c3a5463c8a2d2c181008e0edc03080330836104c09785790b4a3fdc03580af016602dc1c0814b0fd218c43938b271b1a169c84e8633115e1aecbd791be8b4b060402383b900c200cc20c841b1b2e0d6c17c85a50136008c8a78fe104ce5c1c437975d0d7e061e093930883030ee401981810072365c03541818772106c0c097d900c20d6a0c0c3b90066018409f91971b2e01ac1ad80230932296a030c033082610f420c841b1fa2049c7368061016206040c386c51b2e258c2e146c585260a4423c847f089e08aa2e1cfd11bce0eec23c87410e760e740b7822a830f106c1dc8047254608c20c0c413083200cc7e8812720064c220b9cc732622362c0c58e488163049c736843d049227e48ba8b1f1db50186209841900663f440938e6d087a060403081870cc2482420c84131fa2106c9108e3b02e6061496f40618302104c20c80331fa2049c736843d232e1b1403080b1003a02bc2e19497111e44b2362c4132006465c20c8fd1024e106c1dc813f24fa365c4eb806b01363fb48b98185138e28544fa84651f19198601e8ff7241601aa0c0c181030e106c209843d083200cc7e881271cda02147c84187883200cc2098fd1024e0edc1dc8047025e15e46cb85a50d8a01ac15c85c3004a2d2c235927d030d0606209841900663f440938e6d087a106c0c0808500c106061dc813f13ae0ae474f81808bc31124122864e822f28b408b89c48947199c35c4389acae0e220c0c13f1eb100ce01984130302128a1ccc0d1093506061cc8181076a0a4414982850066104c20c848f09de10f488b82bc89df45947ca8478873300cc209839909471c342f043999c220602157c28505222ce2043d5e92751014e7bd8f811e0a380c75a8f1f1db2014c04341818066104c21e82af030219821b2cc9107750d4623b91f2830347440c080330832104c23c835107764bdc79141818066060420c8351077604fc09c80dd13ae0d6c7d28fe11c410abe0198413087a198415780330832104c986835107760d948708023091d0d4620c84130e7e0e6c7b880b52cae3d2c1a882f086cb10f408a8b73057b3dfc7c284a11f250abe0198413087a19840588139025e04fc019841913ae3f844d68d7900d63e92019c033031d09f622794d716de3bbc26e416fa9ae05bc80d85b11f0505be22794d73086502c81640dd8272408c4cc4061a23a1602019c181082610f420c8e8b0cbe3f3c503806107720a1414883b50066389c80d911715fe403c263887708fe127c29d80dd02de0af40a880cb02b63b8a0b7c413087a3f3c5038061076a0a1474582911c4e1064019901b0836445c32f8aff201e11fc24f977d0d561a04168816f05da564cbb58f4d09dd05be209843d1f9e281c03083b5050a3a2c1488e27083200cc80d91170cbe2bfc807847f1966127a06ec5b121ca223c25140619f9e281c20981810cbe3a2c20c841b01ba0eec3a0873b07360e742eb8f470732131c26697cf00c201943958ff500c608ec121827c80c737ec3254061899a197c21e806100c605bc7f686bf24ae0abc7fa803d094d0abe21e8f7e82df018432f843d055e366c01e82ef1652595c803816f268a2c8a157c0610cbe3a2c3558681087a0b443958f1f21960abc18d836511c9018e030865f1d1610f4230872b00c62b747f686bf24ae46142d88f9295bb23947d882f080c3018487f931b16e503767e78a070826060432f8e8b0c7210f420c841b022a2dcc7a3900f1e462b740948135004a5a7c15c90a705de432c99e9023256e13f466b888301ba5bbcad74add8cbe2b7c56e82bd1f1f429c17c4add95be3e3c56e4f479f9e4c52157cf8d055e3d1a0cac465032943962d88f7c9f9f0a4c8e84a079d16281c7c8d11d0af938ce062947f25b500ce32f803324d21b0a503c4131d16252c20c83b7077204fc50382b913ad1f1632387c50c9d2b768538adf05dd281e32f8e8b102e1b1435f8fed0636594405a8a068d8b1a644eb4181883206041498b330d8a06041da829105260a1420c841b08262b747198f9122ca3e5623f8737201d3e4688b848f087a127cbbe88e1016a03d4741c0ef1a8938ce0c08e11850a0a441dc8b399f1615f2596c4cd23f2415cb2f8e3295bb0ed41488293050a104c21e84191c6e197c97a84cd0c5a2cb4a77911715ba3e42596d29f05220a141dc8a8695bb1f3436786d306022ce2362c18105264c52247d0e1091e199436247e19f1616020c0c181031d1786093843d0bc11c4e27e84fb2eb603bc48d418f824e49ba0c0c41b08321c4c94f818107760e643f090e508261cec3a0873f0bae1334be791d1031d1f86865803d00c623820c7d117253e10f43958043031e06a4508900705f1063e12489f9031d1cae263804b011a2b7413ec0cb2cae0be20c0c413087a06043f0872b04fa049c38694ef046639b47ca427d8e561f840c08713253e104c20c841b165a04a409a877104fa432c03388e1201e0094a398f2284fb1c4c0c08413083610643f0872b165a) (q (ReplayFast.packedGroup 6 0x1faa1cdc2850ffa0e6c2698ffe87371fbc37787211c6a21dc09487f50c4a3e721b2c72b2f9a32620f2c5c70066049c37784130f9e003c00f839b0cce26b41dd86bd1fda0c5408a81e517861dac445883106ca30746dd8cce83cb38d43fa84d10c4e254c0f280ca8f9f104c0198e350dde1f3c1dd8135025226b40128fed20865944bd982ef033239cc5d686d517451f3e39d873f0f9d32ce33492c298ff02e42c98d6902e25a625f9c12f0af9270e4e18c5e97bb0e5c1eb9207082643f458f4bcf872e04a480a83ba977f1d7c21b90ee96e7041c7544b6f850a13fc79d8876965b0dac1b186be9653140415b944904d92c9e4fb8617116d2c8e3b88add0e86008c8084b1f87b62c4699e82ee95bb1dc401292d70d7a1b0c383831a802b0054aea4a2d93be19a401287430af206f250cd5870bc1285688e857f0e86411c3de4a07918237ac90e9047123127ce15b89d693bf11ac96b97809393156426696ca938b1d7c40b857f1232057489483d9087207424e0c74b0e9233724dfc7710e865b3c15b8816873b23041ce49bb8a3e4362068c0d125e926de32f96f493335df427a496389fe2cb20f3c1e713ee1844927843723921fb2472c94b027201f403f8ddf0af9237e18286b10ede0eec401c739235e4e7a350c75b0dfe197c3508fed2db51e462ac813d2d911e1e37780510e42594401197cc8dc71bbc3ae98250dc51cae37786e28d8b18443c388030f225242319c4791102296a303c9bf11be26ea2e3c5c70da61b5c62b45c795e61b3c57645a593f215be96996cc89632c9c1fe44adaf6a31fa250d1950c86311a24fc48323c6585c92f9244873b1dc46f543658dae59d457242bd93de4b8c52840c39ac23b7425680c285731964136922a840b1b5c57a41738bea1b6c303416f8cc6434a092c483228a1af2068c01f2e0102167f98a5a80c3342c09240559e3631cc7d140539b42351a019c061006605bc0299071082600cc0308053083610640b7805521960194033817308f2445c21e808501a2062415e41738a7213f4b8f820a80ab00cc0308053010a03443b38413083610640b79117087a062489684790d8a05cc02a8e46831349ac751872082e70edcbea40d1810a104c20d8419006601840b78053222e10f4b77818908f203440338205024e05ca102c24d093e14dc10287231d3e0c1a102c37910ae1c7c48d86c081a311e489684af215a034429f83792ee506263e58e230a72193ca388181848618540adc30720a10216209841900663f440c340538832014c0c281870826106c20c803302de014c0c29117010a018421e8fd1049a01541428291076a13bc0de849f2efa14f427d84cb004a44b48048723060e056c0d18e852c2a3e4a02ac3bb0e821cec39f839b073a403c6b485d7004a131c0328b1112a60bbc7f09683059d014e0b78061082610f420c83b9025204d40c081890332014c45c91d10cf207a409394cd1bae2f3a029c419030e05bc209820500c2062481181990832106c86580330772060409a83b7010a137c21e824d09de13ec95b8cd700a61c8c35d8d551a1a1b5cb9b4053893e0bac38f80531f262efc2508054840b106420980331fa23cf40c3418987720624102947306b508160c48413083200cc0b783b90302018409a83b7087a061c12684ef22590626209841b083200cc0b783b90302018409a8129076e021421e8fd11e7a0bd409382b91ee62f3c3b097d5037a2f720c0ce6d024e474488b4085883206240c29457031200cc030818101620eec1ce808500ce01942098419030a05bc88b8479087a12c2042c0610302019c0328413083610640198189030a05bc88b8479087a3f44af28127040a0bb4b2c82eb010a0eec66c8edf11090606209841b083200cc0c4818502de445c23c8061087a3a7c0c081a9034a44b472a8a111d1e44ac12694c2830311e421e8fd1024e06020c4c41b02de01840198413087a10641dc8129026a028c89784790312019c1b2911728ae12c6126849f0a8602f4064850d0de2075c4a8436588f210f47e895e5024e59647368c7317e63e34b9b4189831210640b78033082610f423c9117225a515c126c48321c2077e0118ffe831305bc0198413087a10647e88f3d024e11e40c0ce6d02e731cc7bf416f9d3e252c03040dd838e044a058d009138101861b2803301ba06140c081730832106c058853900c2432c01e929680c300cc06e8185030202c429c8e23082610640308365222e05cc21e841b23fe51fc4f1981d09f2113c23f800f001a0a4416783bb05de1d0439d873f12a62c440b740b1882610641b280dd030a445c0c08173087a106c12489f90162392c76d8189133a374c0ef81d91c0a3adc021824d09dd0d9606e818d9d3e3e420c2c29306c906060b98061006619840c084792a2e0a4c1ad418182e600cc030818102aa19848a7835b2ca60ed448c80dd24121d9a0c0c2932d3a18c20b9d003030203740308033082610f420c841b030a445c0b985392d4e120c24f4173a22e06140b990cb087a3e4c7bf8e4d1c0e3dac2e3856f031a020c4f94173a22e10f4896848301a2125c0118fff024e05ca0c2c43d0492445c4fc8e4b1efa3b6c0c4919508ce277a0c0c58301bb106c0c0803300c20ee402386310b86169406e803300c20ee40c080470c6216941db84190836104c023843d222e) (ReplayFast.packedGroup 6 0xa144ba83b9137928062c99326937b33fc586815d12ee45f41ea87372de208649208987860e1afa4bac29105760b9c0a883b90f8b1ca467f8e5702c20692058c1d70c6616940618291050a171c058841302721f8423e9653115e3ffa2d2c397242a5e640b28af9057604a42b1811308265022058c0c3077202c222fc4ff08bd02c631981d70836030c14882850b8e0e5c20985a50de61bc43038481049a1f144ba80670162261c0b0901714c1261e4c381a312260f524baccad09511f1620d8291050a374427f8d0b12ea2dba240d08109021ade4668ffe8c0f104c06185c702a2093423c8a5a8b4b075c06182910b8e088c2d289ad0d7e1cdc4bb45a58b8e030c2098247865e1c8a111c2e70e45030e31985c703ae0e5c903841b0446030c1238765094204fc09789df02fa01f403c807f015e26b427c806b165112863b283970836104c90397d906022c442508a012fb21d942d2807f0d6e14c4953803f09f9128615d86bf0d821c8429e891b049a05b46eb42478186088c0eb8413240e18cc123813f025e31fc4f98b0c800718b400142478186088c0eb83970836104c90386330b8e5f64588824706021cdc35f8a010b862b7c98e84fc848f5f6458882bb048e1cdc25086b71402169627c84f5007e4592250d6e3167a04543608721097201fc2908e570a723fd444085b1049218b43b5888b112620c442f8c7909421b5c30387a9043a3c5c3388faa848f5f6458892f50d7e569450085c309fa432c25440c383ae481c1cb80c3048e04fc2ab92c30cca4d82123c1d701861d9411183970836104c90386330b8e5f649518b110602091c2d287c5137a28064408b28937b1cf415d97d9162226f4909816d02d6050c0058d97060d26f606b968b2e5e485a3e2c6c10f275f3439045a5ac2236dc35f86f11e39091ebec8b112d862cd41234301872e106c1ed911117b9091e94c855f0576342c90991bb02da59fc4a985a51bde4bec57640c383ae481c061813f044627cc0eb9207018604bc09f8633044631fc3b885c708263e2c0128cd91b6d030e11181d70836104c90386330b8e5f649518b11224a030c006803905ea0aec1238b290d7e1b04be6873d1a165a648dd974f0bd9091e39097590951030e0eb92070826106c11197d916224a8cb6181150c66171c0a180190202030c12397cd1b6e1b04b4c86f32d5e10844bc968b1be219245848fad1379091e59e81150e421bc43e287928187075c90383970836088c0a18101020e006420997d916225b0c31985c72d52030c12386bf0e6e5a641ed82bb1a15091e8b685f50db65abc6cb8df1060e2c243098fe923c1030e0eb92070836088c0a196a90202104c31985c701860f5411080d68187075c903841b0446050c08384132d524a8c8c685f502024494bec8b110c660aec68596990d7e1b6c2d88fe90186178432780eb0951030e1238df7297601ac061422383ae481c08a83970836104c31985c717c204e409482f315f22cf41118cff0ee22c3480782b704da0c5468685211cae5df429c816109de53bc1ea84fb0ed6108425c888b106231e444e8a0128ee0c0263cccd518f1343668693e708fe13d2686c727295a13bc27e4cff803a11fc0de4b0d8ee2403c0124af997c20e5c90a97990b260adc3b88530844718cc20985c703ae0e5c903841b17c204e409482f3167a088c00d8023056e199c57c97cd161a1af257cccff0d7a2be437883ce99ff257457c42238c662cf420985c703ae0e5c903841b17c204e409482f3162226b43788223017235a42c986372d322be499e8b29ad5e0be2111cb11135a1bc459e82f3004a254496b84b904460f3c57c8b0dad5e0bc257cc1150c8e1e4a1e7d5870c6e20b46f442238de21b6cb618cd7022a0f3c1e98af92d5e365c6f882f9060e067411185f52b322c3257cc1150f8a2be2586cfe919fd2be659e8793a9de1dac57c879316192c467f690432ca22c441ea42f39ba21dc459487392d92134c2688025056e09b418a8d0b07aa4cf40b082f29a175024b4585ec999f00942698950976f26b403e8771176e0092319c5c703ae1d7c0f2c6ef1c6a5e9c3be8721105201420ebc413024e171c01986ef0c661c84148828503ca38d40eb8ccf102e342c64c83b90eba46e42c090c31fea45fa685c3651ffe3366227857a999f171c09381e50c66075c01986ef0e420a441428e35199e106c9968539193214f4bbe824910ee11fc126888f0eba42fc2b197ff03a236648db4ccf83ae0a14019872b199e0d920ebc3b900661ff43f798250fa61bbc39082911c6a106c3fa8b6f2cce0d142f3917f20a6075a319c1e50b8e00cc09386ef08261f4c1dd841b0c6604fc09789ad1fda275a319c1270dde18cc3ae91b9217e1b8c3be97d7087653042e18ade8c674a8cbec81270c660d942e18adf06b50d9637783650e561c9c39b9651014d18ce9518e350dde1ff43fa86270c4a46344a986330e4d07962e38033024e38d43778cd903ca104c09c911d0fa6106c1dd828505221c842c08d0b19323fd4b404d0b852238d43fe965316dd33662e3803319b2049a66ec03319b31bbc85f95f51c6a254c02841e599b2565c0f24cd98b8e049c209839b80661bbc3908285073632643958365199f1cdc7ff8787014d326637785390a6a2eb405387372f4e5b5c3be4bada4d2410c06287cf8c5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37e60658629087237e275aca5118c230d45f68c43036a122c7604e739106130a730d07d059d39361498eb1261a1964b7d846d08ea3f0c1dd88858e7e221423a867c9c9702c4724cc6b1c771b4c57a4e3394063bb23fcca370ff2094a1cac9e307291d5e71a866715b9053e4f78c350b76053a1cad47f0e2228220a7cc5913de2ed46308c3517da310c3ab8653029e122c1ca91aa965b1dbc30886b10e7222dc10785ec823b29444f7811d18492b7e0a88adf00d5015623c854113f20152396c7370e722cb468546b780660e5c960855f240e0a14149847d1c865104b80447d80664a649038291050a1d941cb86b70e5a0aec0b5847d242538b63648c66998b0dac3914be39956122c662488180660ee4180437180660dc44408be2942b0e5c903828505260a4450a40c3afb2030a50cca190c8d38a636a8ca09c4f240c33c4c7f8de21c824ebc13f006604e40978c7f0ee210644eb82851c423dc405a96572b15275e019841913ae388615b82bb1ee1385e9a6867d00f6240a708c7390e6e19f4b649517115d094e37782532f4d381e3af89f72e56254c065853f0819117e22f80249c0b11e4a77854100a90e6e20c87d307360eea701c6c30d7a1c1c9344dfb852641ec33c4ddf9c5a4b5c70b42eb82a20bac6f74dd78ebe0f64ba787809ba72644473891f1202256c483897a81874a8c0614db7883202c46db94d2941b122c5064db98f5227ba6dbc41901623f3c1044da1857a3ba26cdc9ad1f8a1b0a6ccc49714b5363685f89529b1736e47148dbe859f0b3cbfc920095272a4c2db47878f761cac3c38737014d177e57a8a51176a304c61a8bed1886177c6334d698e724e7a0f9c1f3288a193a6b0c20518b128de7f782a70efd08464fc8e1a82eb599c0ba8211146d35560e8820f043628da6a0c31b2086411406280c909c61e1266ac6d5182532b600887371a8232b4baf86bf084a1e0a656c011001e1c1c382831b09aa1b0a64ec6bf0d82199426a495f83a2086449dc21b0f01109682183630876008c212479d8db21b4c64e40b1883202c2267c025127604042d1432b899e1c1435e4253a2ee1df2058c0b11e7a02c4801825301620a4c6aa8eb1195a335420d8413240e011c236895f08b21e746cb88b91c8e026c03e89650655356e39e93e31205116609481652f32022c15b84588f3b118408a8b3d2b2e1e724afc0b11aaa11b41498cd5240e011c1298eb1195a106c20983bd05a218340a181070202257c33c8d970cc23984723969901365b944fc82491a164edc001495f81620a4c66a92071aaa3ac4023841b02860404129841312be5a647e591a727f9257e058829319aa481c6aa8eb1008e0e5c20d8143020e32b423081150e8658443a285b10f3b1dac44588310f39094e058825320051206a0d803f2efa026c27a80b727e9094e66a8cad01620a4c20983970ebe0d346aa8eb1240e106c02381af0056094c33c8d9711721cf404d8e2312ca5adc195c07b12be3b2478a8f5d1c2a3bb419590a884a702c41498cd5240e32b46aa8413072e1d7c1a6802b025211b40238eb10836094c24088ff120512063af87430ad2079c94f96950049094e149920702525e6415b8025203e433494f402b88da0a4c9038047072e1d7c758841b254e050c08089d707b210e424082931d62137c33582d10b623c547ae825300560bac89b8f77261e3852015c2931e2a19ac16883ab05f236ac8d0802b1dd935560588d5520050e2671683889aab02c41498cd5240e355409c8047225d3556058829319aa481c20d952301620a4c66a9207008e32b4209841b08de04bc7168679091b243c48144818e7a3aa21c4c90f18bd0cce02385b12fb25b8c97a8f7109da13c426380b5018a51fc719806b09010a0602387431f8656dc58682b72ace2c7c136856907120ccc07a906c80571234015828086a30d44a754d479faa4c7a6a0c77712ba1af266cd1d1024d28a626a968d145133560938cad9f9e02c62e380b122421bb46b588d3006631e63b182bf1ded2f8e5f1802495bf3f2c1eb43718eca0e5c01282b707ae2b7c1ed408d88361d941cb8f5f2bea167c8128e4325b2032c4a98e5709f213d4865808d08d6009443b837097e71d941cb8f5f2bea167c81292d91b46395c5eec00b19fd2dbe1c0820a967304a422c4b299c461d7c4fb972b12a62e4a516c13f025e28b2588c41b0fee0392584c9f7116502c6058909e95f31b2436b93a316312b7e0b680d694c3122c05644598eca0e5c5f0921502ca164cb4585311276009422c85a88c674b04a20914a88fb164c27f8d0a83af185cae840c38cd24f02058c41308fa030c31985c703ae02c444783b92411223e35b82e705760a441cb82851e5e1cf4394824d256633fc72b821f1bad02c623e80b101860a44142863303ae223c7c58bf312eb31fc586488f88fa02c406185c703ae09342e38291072e13bc2558a5b0a7a223a303c539207a496a23ec41308f9120634997bf000511f606182850522120423e85c68903075c31980c30c0e1adc20984808d6f0a4414283970eca3cbc1ed83d70cca05ac2c988768903171c06182850522120430380b10d6e0bdc39480ef2b151ade17685b12549181e20980c30c0e171c148828508fb0ee43f0847d2ca61ada058c0c305220a140588139167102c6058863303ae030c2e384130522) (q (ReplayFast.packedGroup 6 0x1064058818d97de197c103406b830a0e5c00182bf290e1d8c1eb821d083646ec0c6855917164e7cb148fcb21fa0034035898a831b000c79e80b1083206344728206831b061420d80030ec60e5c15f83d7290e087479e841917de58a4349873d0cc6197c00c800d240e16045bf827d031a43f456f898a831b1d8c15f83d7290e08745df97e1231600ac07390cb131506160018033083204760588f3d1aa20182061cf3d000502362ac9221118252c462f40038826000a015c88309f100569b286c9270d000e20d8db7005600cc20c8397002a000c04680c3023a0a141488e4319fe114a08ec0330eca0e5c6db920706020adc15d8633031a394c95181ae818700cc6db82930cf23d940c2865b08b2053a046c02b0066000c3b28015011a10646db85a51c9a223c2504003823a0ee406184190162081c0158033023a030c00a8db7011a0e5c20c80b10cf2400c7b287370cba365c7238301069a026ca7782bb000604a445c8f7303a6164c51740038e7a0ef416881430c1a198412481010006342cb4c411d8186106405885f88187030c1dc80c3002a36dc046802b006610641cb80b123a20474094813505e633fc586877100460adc1368d0d0a4214e479194ef0c5a328c7d384dd0ce23c4a08ec015011a474401580c3083236dc05896e3023a0924a7782b8823b170c8e240c3802a36dc046802b00660e5c20c80b1240e0614142829109de33fc58680c3137a0aec17381510f89030e30389630b6218b4651811d1cb10056046802b055e0054199813f025e36dcc1980330eca030c20c8397145a277c00d83708667005409f812f055e60cc01580330eca0e5c058894f137d0056157802b00661d941cb80b1240e1adc9088285002a253c3de42af855e10640588db70186081a157c02b006610646db82af025e04fc09c8975050a27ca15cc62d19460af477542af805600cc157920685030b9c5c9408d883202c4046935a835f011c89a418d967200ca0a7cb730285030e1498eb0811b00ac01983970832030c2d28765011a053c44082bb1c421cf40d78291031906be0158033083236dc061808d0eca16940a788811c421cf415d8397031a011c01c8f8e831b5f643b2814302020f642208221091e485a0a7c397258604bc09f84a2811b00cc3b28397240e11f414282911e5e1cf435c8035011a0742061c4190162018401580c313ae36dc019839708320ef405882d105264c3432c8d832df611b423a83331c420a0409482b90e722c3418a814f2fca53bc3168ca31f6638ec1fd414f9c42053c06390d909da11220a7c88323d20f5496a864e818700ac019920708320a4c76d408d82ce5c8a015c4191b6e392c0a78397177e0634061859f2bea0e6c0468bf31c96053c061875f072e36dc5df859f2bea0e6c1a682930cf2400c015873d035e5ada046cdb7072e2efc2cf95f507361d7c961813f0772277c7588669003602321cdc6ef1c6a395c82840c3831a053c1cb8bbf0ebe36dc725839b076e030cb43982d077218c44a58129026a281c67f8953004a0adc58f494b8ebe394c0068047007e375c27e84fb087214f448d46318186392c0a7875f031a36dc1cd8397069a00ac6fd807f1171030e725814f0ebe06346db839b076e0e5c1a68631018604a409a83b91295281e3af8ffa92971d7c1cb8cff22ca252c01292d72efe368a4a5c023056e120413646319c96053c3af818d1b6e0e6c1db8397069a02c414986792f76196c31894ef005622e44b99533131900ae6db802b200518c61ad822a876f0e5c6db8139025e0ee4b148eb1056e28b21cdc397177e1d7c3778e352f4e10e41cd43738d260f6a0c6c14f072e2efc3af8db71c96481c0c2828505220dcc0c6859f076e390c229801d196633fa1dbc6ef1c6a0e6e72b872086e71ff4b438a070cd233fc280418d829e481c14882851c9606143af83971b6e257c1cd818d22ca5eec255977d28364b5c27d418d8ebe0e5c05897bb031a285403c897311ce26344b2837287371bbc1db418d965236da0a7ce4b0162053c66e818d040e02c44a788b8831b392c0a78cdd016218c4103414f829e02c47258db707361ff40c6894b29de081c45c807b17f5342631381c72b4517e60c2820687370e6c66b814f031a02c44a594ef0bf2081c5fdc0b1117201f4b858a2fabb6247a2fcc94b031a53bc0a7839b026a04a46db8e4b01621bbc71a87d3265a26b445c8c591a1a148436b8ae1145e2c6c59285f9165d0e6e0a78e4b016206141cd82069297053c09c80b1129e3e4226ecbfb14c633f467185f91a1d0ede64c8720831b053c6db8e4b0a7206343088646831b388c45c894b0a72063432383b70c3a186c4a987270dde1ddcaa38da2831b14e41cd818d2d4e45cc865835b00420044a4f806286b7406426e947501921bec504418d9c4622e44a58539031a008422784f921966074031418d88fe3424148901909ba52d41dd414f9b6e053cb438e4b1dc606344b680b10c623164612846701620d6c12482bd1dc10d6e23f800f052200f41ad418d9c9636dc0c683b7029e1e4424f923109da1984437414f9c9618c4058814e9dc7392c6db8b2d0a7203942f086ef07020ff2318cdb705263d943184e4b8832392a229c531004a2c34a2084532f013b766a3867c9db702c40304ed9836631aa760c7ed23ae17ba75bd3d70ae9) (ReplayFast.packedGroup 6 0x78622981d3024e3ad208ec11d084a0f4208ec0030665030e03183bb0066000c145829b0186078408e94ef1cde3a7c8dd825709fe17b418084dd05210c0688a87e30351095ea779641000603f40938c4315ea2fb463381b51d4104763778659023a34fc24741e181860eec145803307d6078491083d083c3196405397110635030e03183bb0006030c7248127178648bc18084b91fae12dc3b5888b0da6211ca53419385ce12da061c0c3077600cc0018193308239bc8dd85a508ba48a20c9d22101870eec001829b018503e63698aca81870f44917984125ce0782031c3bb0006018cbd685c7018614e40c980f9065632920c9c3fb01c9030e1dd80630b8e000c67997ad018618443f784a31d825c02061c0630b8e0fec1e84063877600cc001828b0536064c12b85391c4608ac03180c30c22250c65284c506ca17b2061c0c306b5018e29c8021089e45cc88a87e300c5095e0018d9d0942095c1e8c1270bbd0d9612193c30795030e32c80c284af000c6ce829b05161bbc32c8365028e008412b847d0fd602d4062968522ce05dc322819e83270eec01983d103264ca2250cde10c22250c809878a8327000c6ce8659245e18c491783850f361284319918124c613c40c9916718d62bd4059836f03a2155407e46339b3a48bc32c9228894348bcad283850f3612848c0926309e2064c8b380b303a203f428a83e91a86122c5d744a1896e0fa43688ba287a3000c2508003006636741dd8659245e0f44318c6c524510f461dd922f0972000c0198d9d230211843188aa5153e16b41e84631896e18ae3698a6a8c0f0b2c1b08267014d12fe25f8aad154a16ac54f45fd8dde45fc35e87370ff117e607a85428b4b46ec2f885ef0c4e59c226ece8512c1123e3778659028e47ec23e84d1091d128eb3d84d68943049c54a448f816a150cb42447da4d2514c18d445989166042229c6ef00a21c84b21910501ea591c3e744258dde1cac39b80a70d7a10943f5851712ba18bc01180c506350fee377946d0f0d0f465548a9f143a477c54043718d9e31aa179caa3154e3f7c555403380063a7c01983bb05e62cb41b880552f5a092437787fd0fea51a431381cd076e51544b68dbd236e0f9a1dbd7ad1de90dc61dd8b2d00060a2c14d80552c261bbc3fa8bb72cce46d41a2432b8b6e35a2179c3bb00063a7c019832b00aa5eb417984cd2e021cf47014333aaea4872195c3bb00063a7c01982f300aa0c06266922e85e70f9c5ff82e78da21b4c571417598ea1b643669323190102c63ce8b050da22d0a019c003077600cc0ba80b100aa06be00186ef023a5eb467981af052632640078f0085271c9c52c832f09fa01244d6411d8dde0a2c32c8147023a0cac5d640b18006015408b800301610a466de80fc83c33f8c4ae825727ce1e0a0bac00302ea078402a428585160a6c54341e180060934bd592c510de3fd43dd41af8e560d9439b87d482eb000c0ea81af02ea01520ead2e719e506be83b85c682eb2bfc001828b053648bc7f1857f04ae28a2019c00300aa00cc00183bb19e6196c97b832b245e4b848c04033806605b60018055824e0f9a019c003077600cc02a86590cce0a8401d8049010b16c463840558066000c1dd805502da0a84bd6803b009201042b48743195a021427e416d80060eec058c29b016104761b280c39932029cb429268816348bc8c095a51fea01bc43740558006003c00f825d0ad21b0c35f87430eee01542d8806f18e101567fa86468067000c1dd80330e7a1cdc32c86670b025eb43de403380060eec0198055054201ae024858280ab0eec14d88190afe205c23887430f0e05d46aa917c80670eec12e828b014e171a001c413083600cc061806b0162253c00183970ec20afca43816b2f323cf420c80b121ea04741808761057e2c7ca43816d177e279446980cb0b86401c07a90a72aa2015208ec13f1695030e001806b00660e5c15f948702da5e6420c80b10836481c142829121ea38dc05788e71202247c4c882451b6900ce05884190186000c0358033023a01820c6ce2d18b10616821877e823b4b1c4bf862b2dce10ea035c00300d6063408e8033072e1d8c15f948707ae08742c9844101920dac0c281e1188906161cb94870ec60f5c10e81712bfe159c681411d800604746ac8184823b106408e8002831b000c0c681af00660e5c3b182bf290e4fa40b0859308823114064836b03c106be0c680b100061d6c0d78419072e0afca4393e91e7a25dc0ea827d040d07560c681af17c2106c1cb841900d6000c0588139240e356414289c51d164a7c6e9418d80d6000c058818d006618b465183970ec60afca4383d72c52075410e8593004204040868691088247a432f80c906d65d9c550896d0bfa319a0c6c0b100061d6c0d78419072e0afc79e818c835f01ac0018a41030b02c40c28c670d8e31aa0c2c00308321f0a035c003030a0e5c3b182bf07ae01ac14981af08362f844bb82b90602164c14284ff185d0ae66f0924f0ed21bfc3ff429380d6000c0c28763072e0afc1eb9487043a06bc5f0897705260c042c9844110ee24dc1b5919f0d510a4e0018185057e0e5ca43876307ae01ac0d7897704fa5f845df80b1129e319c14982af8d96304a149c21d2316220c502427d8cbe1bfc1e893ef08ae15a20d7c003030a1d8c1cb82bf1e7a))) (q (ReplayFast.packedGroup 6 0x1cf433c80c10fb34a7c4a140c18bbe1cf4051867905361f0c3eb896d006615543af87d90fc6044443b809b016a02dc35b80c090ef000c1c287e784920ca23f1c01920a91f662ef80030e7a19e414580330ebe0e5c7658bee8faf00cc3e1824900060e142ef85550ebe0e5c2ac855d0b06074c9748a032f760ca4860886e8f87028c2ef873d0aaa00cc3fb89f7116e186c3e196d90e165b4c3f185df014600cc3fb89f7116e186c2aa873d0f865b6438596d30fce1d7c348895f00060e141cb855b0b0611cc97497db10de531473286451106449c3ec87d68fcf02143f1c7e30033006400e85688fc7220c01588390c9d1f0e01987f70bbe000c3f187c30f9d1f8e019875f13ee028c45b861b072e55042ef873d0d221fdc4af80030aaa160c239806f10de39947fa86450d864d147c489ef086e00ac46287d68147106405180030fc61f9c4b685c319e6575c401d7ab18e11f9e3f180a30bbe00cc00187f70f9d1f8e01985df01461cf43af9207072e000c5f7806b224d1f666f8959b24ed1d6637a87d911a5028e2ef80a30066170c14d873d0ebe0e5c8cd86768147177cbd180a30ab215740e9855b00661d64124873d0ebe000c9038819015e02e4859869114061f5e6de8e1b11551d663ac8db30aaa1d643ead6db16011d6620c85df0e7a00cc3af839700061d6457f8f5f0fa71f4c2e143299eee3d7470a8dbd065228823e9d02b17dd1d662ef873d00661d7c1cb80030b860a2c5f78759212a04346eb47cf8b8619366798ddc872b0e5432647c380661d7c39e89f70d221f0c33c47c58dfe051a3e1c28b0eb11e76b7d83508eb31cf41cb800317de038416445df883200cc2ef879d072e52c42e18003054201243ac479d8bbe00cc3af80030b86407420c8cf305421e4601d804909411e2e4b6824905b65c5c5358ecf1da60c9c76a47878dca114a3b4c0c709ad1d661cb94b100060a8401d97ad2daa1d64bb78dd68eb30e5c3af8a1714b51ae635b862f070602f44854669800619a235bc0b329cd1ace36a8c0e8cd31a64aee466194e21b3c539463384925c5c77645df80660e5c3af87432492177a318d5dd0c0f58843bf45df80661d7c1cb85c30cea177cbdd8a5a8bbf000cbd545c3a40e00ca2d2ca551445155620c841300661d7c1cb8fed0aaa13bc39e8bee8aab00cc3af8a3689e31acc2f1980489df1d7c86196930e0e4b72261c483231e1b02251d7d514b5128652d9199095d123e50e8a99010629d2019c413006511f61c282d688bb29ec1f3432b865631aa212c129026a00921fdc09309e20d44360436fab4a0dba1c6c499071a0f4686284aa871b53bc952436faeb21b021b2cc1318ce12ec621435ba03a46a21a8c7070e0a032a199c041071900ce20d803284af511c4614033806610640b6403384ae00cc3ae82532f6e0d74028432da4fe0c8a195c36f15e9095e20c825718d638ec12bc00304ae12da148cad70db22eea12bc2570da654ba12bc0030c55078632c96fb06a24602019c41903c21f5c01941e183c24d6c09381e18d4200ce20c8032835f000c27540c3974e573c5cf4033818600cc0c34193824e3b62019c0c300661f4c2e340c380660ed46484085a436358a02ac44f094500ce0018085006601546b081270ffa018e97e84ea80ab171c019c055010a018c01981150186063c0938c4f176a318461a8bed184a1d64633418f8ffa123a061c003031e064c9ad86590185064e00180b1031f049c32c819301871334bc393eb25e90156019800302720f9c0198063010a1e4402a80c3024e1ff496940c38272092493e88c1027e04bc0018903077237ac758867d1406437423784a30c0e1fd43bc89d480ab04e4001805507ce1e4409384cd15fd0156001813900aa23044e1828b23a102160428063018605b6093968f024e319a061c00308a502162e380850066030c09a812902da063cb7d92f716462064913416d816200cc0618129026a021409386592df62c8c91392291c05030e7248033010a018c4b6811517fe1b4c58a40858b8e00cc031812f0272000c86e929110de360c02a40638066018c35888030edd018e03180850a7251b411586470dde1ddcaa340858f0e0f42031c0631666000c0198063010a04e457f813509de030c88a977d1561030e0198085026a04e4001806315fe4bdc24c84ef09fa14ec0368a5a810b00cc1dc80630066000c06192a30b86437404240c38066000c061816d172651b41159643295a1bbc562416d80060e1402a8033027e030c9018033027e000c86e812f02da06bc6b78361237a1afa0d7d0dd24fa26c419640c38006030c3c38054818700ccb61813f025e000c1c2805502da01541c2927d21ba030cad2886f0a1a5f343f380230f520b2c71889ae82db000c39e87370cce35043b885891be238c447440c3a1ba0e1493e86c30d7a0d84382926b1c6221bc3f387a9135d018e01980c3026a04e4094816d0772237c03181af0a72388c323890309863b74a569482835f018c0c7416d8066030c0948139026a018c1e890130772385c708911e823b378435888df235e250c9cf40c382da018e01983b923a100ce01983bb00c6030c08e85c7030e000cbd686ef035e1fd41db8627007605dc0cf8a111d0a413c393411d800633ccbd685c7023a12640f08559243a5c04276872927864414804904f2625) (q (ReplayFast.packedGroup 6 0x42cc083412f9bde161a083c0790f8500d60198003006a041c08bc25b212a577496e41078066041c01a875f0006170cbec8630820f000c01a806900661d7c1cb92c30aae099c3348606806b00d41dc8035025e4a8c08b8033020e01a43af81e11ca600e402395f51b3107860978035006601a43af839707b605ac0a180470cfd04be20c812f00661d7c08b810700d2155c19690252bea0e5c96193f51ebe00d400181e107064424a79945683c300cc7af80690b3e1d7c1cb81e1145a006c73341e180065b0c86e8d6f1be229aa097c03300d2045c8128035027e04bc1cb92c31d62123208bc03300d2041cafa8f5f0b3e38d437780cb00a203d43904107883200d41dc8003020e01a408b81e1070a38c44d941e1870a38e4319417d870a43744fc82d70c65045e30b85d10729041e0349025006601a401a83971022041c08b8003070a04bc09f817d00fa01e40578df1216611f2083c06900661d7c0f08388806b106408385c3006a427c019806900065eb42cf8f5f0dc638d43778e57052502360198b2700d100d60348033020e167c81281d10b860234001829b006a02bc12290b304225bec03c831f13f236f218fc8e30d9a2342108d6fb003a57d43af83971622466c6cc4107806602340348107204a045e5938116820f170c0198069042200d408396fb23ba4a7a108c6af0be605ac73c41078b8600cc03480352df6243a01ac3971cf200d444d408d8832023201ac75f006a05ac0e8843907bd0236034855700660e5c96180030b86098404682a101475e84abb408d80d2155c0198397258619d42c040698826028c1dc803300d23d7c0518003011a5f6408382c902e310643ac41078832177c051808d2fb200cc3af8397063e00cc051875f072e000c86e878b220a0dca046c03300d23d7c051875f072e000c097813f020e10644ef96d51bae3fb421c976f02e20844963808d0d71084620c8033072e1d7c09f89df1ebe000cbfd82c90f0e15642bc801b0d72506c72b9193219649ea0b8c41900660e5c3af89df1c4600941338deb014e0392083c0a3006601a43af8397020e377c108885302e20b0c62f8419121d084605180330ebe01a47af800302e20b24011821120f905c601983970ebe028c0979628820f04fc097839d08321caa034c0a307721064019875f014605c408380690d4e0e5c59992a30cbe5b8c9e045df8066177c0514069883201a40838fed0fa91ece1f989b880d3106403446a78cae4a9c33e40698066041c05181712fb21d7c1cb8003070a0c7c353878b00d2521a353c9f70d26521a18fc31b20860c7a2efc75f072e27dc1b9431f863e0f7a1c4c659254e5db2083c033014605c4bec875f072e000c08382c92c42031434983d8820f028c00180330ebe0e5c1c4810702025fea1c4c0330ebe0e5cb144171883205c218fc0c50d2505c6051813f00661d7c1cb80030f9e05c435383890bbe1cf468880330ebe0e5c05186a710a61f3c1c4808d0f660c7c2ef85790e7a60ac0de8c5e8f6700cc05187cf0d4e0e242ef873d2db23fb41cb875f17dd177e01983970af652c495d438980660e5c05186a710a61d7c2ef873d0ab21ecc1c482c317dd0c7e7f7831f054e276c06292788bbf1a9c01980a3027e04bc3af83970e86292c32f85de8d4f05c401987cf0492000c1c280a3027e1d7c35385550af64ba45018e331eee36acba197168d4f000c2ad82118af24374250417180661f3c12480a3025e1d7c1cb87d70422214c92486570ab215e43e986a710322fbc05c815102e21ea445e88ad119622ac464890711691a9e051812f00660e5c3eb8211249215e435347d7ad7e06ec95890d48423028c09f812f00661d7c1cb8211073a377a108c0a3025e00cc3af8397000608443a1855b0fae20646bf8bee8faf028c01983970ebe08443a1842b0cf90846019821101451f3e0018033070a028c09f812f0ebe0e5c3fb89f7116e05c430d90dd0f9e1f5c3f192032fb628d452d886f146e10ac43186450aaa1f623f1c7d700660e5c05187cf10a6000c86e812f13ee05c43fb83850ebe5b0c3f1873d0f6628dc1dc982b18be02bc12287d88fc704fc9b047d99be21ea445647d7814600cc1cb87cf0fee49242158657077219f23e7c0030146437401989f7025e05c43fb87cf0856156c250447d88fa161a3e9d6fb10325db23e7c0330ebe0e5c00197fa8f8737c416b85868bbf2304487455580064532108c003153503066f888f88147104c20c80a30bbe1cf42aa80330182029c5888211258e25fc21c92731be9084601985df0e7a03047af875f072e000c3e940c18146177c2aa80330ebe0e5c00183850f86030410887d712da1f3cb4385670b861f643f1807b2376073421c83df1aa6200a3f1c96d0fcd1f662e1800300661d7c2ef873d04220e5c0208d108f9f000c019875f0bbe028c3e180c104221f3c3ebc3850e7a156c2c1847325d2280ca6286331eee36ac89397428423177c05187c30b861f6406087c30aaa177c39e80a32db2021400180330b860a6cbd589f904921d7c1cb87d70222043410887e31b7a026cbbe80b72fb64bfa3f1c9a50d8e269a3ebc5550bbe1cf405180c12db2021401985c305361d7c1cb85691a8e116c4cc84fb014503063e182490146177c39e85550fae25b40608eed232a045cbc386c9306903063e180a30bbe) (ReplayFast.packedGroup 6 0x4760198035072e1d7c034829b000600e47af902b12ee0a2c046866b075640845c583eb0afa02bcb2e8dd322ce1cf439192630db623c447985d511dd01a601c8033006a3d7c0018069023a1684164412f8ed6222c366883117b104760199207025204e4bcf875f072e000c1ed8199025e063c1a6811d120609b4280412f80661d7c1cb80031dba240c32e8d41023b01e4b2e896905b604ba034c033006a481c09c979f0072494c8974039883200d4034803900665e640b282c3000604740f0979d05410786019839700d200d401c97990006059406082c321f2481cbcf8425015e2594a5c411d80660e5c034803500725e640b280c12492379c0a888a912ca448a060c89f0c2e364201cc419018200cc01a875f000604740a88039224e04d402481a514b65dbc8e1877e8073030408e8fed006601a41618039072e0a6c86b87c511fd047608e824500d10476019839700d200e4a3092488073106401c406b936a2aba01cc0c10772030408e815100d200cc01a83970006098434c869b0072193408e806900660e5c01a80c102a2098434c875f0d3600e45e781e08073000c2ae855b007201acba640398006206414d83eb0071098696e976f0349047608e83b901810476019839700d200d43af8977023a03040f08245a8b22cca0f0c65701ee19da08ec033018201a43af8003023a006c00592f103ab195c7f8411d800600cc01a839701820754034875f12ee531439e866312321602083c3eb121d03060348033006a000c903979f025210641c28107023a0b0c7f680c118710476019803505721064903812902725e7c3af839700060f5ca438199023a078403c89691aee37bc47441e1872e24dc493826d09fd047615384f109dd041e0198397006a01a4bcf9207027204a4503875f020e0b0c162811d03c224dc2128d4708b6467c34f8709022e032a0f0c0bd003218bc334877c823b10640838fed00060e14060803500d200cc9038139072e5e7c09481072fc20b14503875f126e032c6a397db022f3d84255410780660e5c01a80692f3e481c09c81290832041c3af83d7290e09f459941078ebe492432b8edd0cfa13c48cd82b9069a4a7cc1590d680d300cc01a800300d260ccbcc913f1c3e4a2c00d920708320e142d08c97020e045c865909b2245045e6f89736820f0e1478a8f771eba0b7c193866080d300cc0018069022e04740348033072e00d43af9207027210640b887f703c25a1c08397d50942432c38941e18832047457f4171a40e04e43af800302e25dbc3bf95dd0f6e41f20b8c39700061414bfd87b72c4104760348033072e00d4503875f0006047484a828b20560a6c28295dd017603240ae87851032240c27185650e850476019803500d2000c903979f0252036433c410781760b0421240d984ce240c05d82c880d300d4034811d0772000c019875f072e0f6c0cc813902f20ef46b78419070a041c0b884bf1e2a3ddc79f8dab01b2444a0b8c19908524574251410780fa041a08ec0330ebe0e5c01a83db00d2066409c83d7086e05e41de8003075610641c28171023a07849349263097e0fd20f0c171006a01a409a80330ebe25dc6ad867882e300cc01a875f072e0f6c0348199026a04e44bb8171051603dc95a8a5a82e3000c019803508320e143af839707b601a40cc813502720f5c21b89771dba1cf44819693020d01a60198003240e1064034817119e607843fb824500920e32122c47f07190786001803500661064903817119e601a43af89770ad21e442aa417180d200cc01a8397000610641c292070ebe0f5c21b9269140e25dc0e6828b053602340b881e702fa074e481850082fb01e44b28969065105c601983970ebe00d44bb920705160a6c95a806901ee481c14d828b00060f1c48181bd007302f4057803881ef19d46a3408dadf62b72034c0330832481c3af8397000601a46f5980f0cea4872034c033240e01ac0348419011a2cca051d2f100361d7c2c1957508520c04739408d806a00cc903806900064bc4130801b0ebe10641cb81d5070a0f5c21b9269140e25dc0e683b706a21b0c6cd836f0ef637942c1830109da21bc2e4887b065101a60018033006a0e5c903841903aa1d7c4bb8eff05160a6c1f580af017a4ad401cc54500da21ba01ac413006a00e401fc00302e100e620c8069204a074c66b800300660e1401a817d058a01a44f2808d0492028c01c803f03c2002c07b8df883c3074c051803f00d200cc1cb803521f205f47f696db008e506c0468540814700cc034803502fa074c051875f1f86050c34a93b68147000c019838502fa3fb40e98035058601a41cb90f918be028c060c0790181074e20c8069204a09142e1817d0006078489380412f5a3fb418f81d30492000c1c289f9065109160be803500d2227c8c386170d365dbc2d341e1863e00cc0be803500d20e5c924855f0ac6074c2e1815111520cb405c80af048a01e40f0432d817202bc12291872ede4d1445d431f806a01a42e18419014505f620c803502fa0846001875882fb0234034803502fa028c4fc808d02fa000c1c297ab24c618ca0f0c9f91b7a236a051c0330ebe0e5c00192330aae155409f80a282fb106401a80030eb207842e18003011a05f20f0c419006601a401a83972586198c2ab86b521f21d7c0018b850b8604fc62f80af2cba)))) (q (q (ReplayFast.packedGroup 6 0xadc03a8b732d1656cc2d381a700ca4b923eac1652ace47f40d183672b651f063af86ff057e26da3d8c75f13ee1bbc71a8f5f0f821df2019ca330066294a031c7b1287e106403147d3982a234c60647cf8d9e2e5a3e1cb5507ca2e9a3d8c0030daa61323d4cc070aa230123d1c0c506c6261a3ccc0830976383a3cbc6712ff91e460918e748f17119c33447878dc21ad22a2c0ef0a8905be141816e8f0b15645fc46b98cc61ae2207c00d081d0f160108f6e800b0f140024759800644fa3abc0031c3d19963328d128d5b156c356459d8b3a25f2389c639190d1c26711896a8aab15548a3404d8cb2013235cc3a521a5103e05c90568407103c3cc879680e7080c03944478192111a1a9c751306100161a980048d6b1d2ca4646af8dfe54a2353c12d0ee11a7e2e594a48d371344645469981424d543944695873e536492446698b8a5472330c8c10ab248c4a598ef087934b042af83c8854f0a9c583464d85ce2bca318d3fb16bd181e4578f288be717145a945df886e0aecae545d188de11dc460887922d2240c6f545c99bc2184444345c38db657da2d2ca8f07de2d72250c4a123a21232250c05523a212840408f9688a73f642294587920a0fbc476445397d63e5c3b5808111222f44a02887108a515a62458e0a8a0b25544ac44f18ebe0e7c6bd8431286a4b745c0851f0c5e1564a0c8c9b03a611dc91844efadf65db4768836e88a71b2c92e8452897f072c9254217a506085a254c6590d863b140a344a3ab522d82250cbd10d964e82246c48d23b63192246c6d10d8e303a23ed6232c3d116e76596232b963f2c4ec91e9130d114e61886cb18090f261e485a887eb602c5b243df9612227a06cc7370e7e0f5c1b9815d01b10f1e1f78abc873b1ec435e4395abf216bcafe438d8e7a29dc2c0438994ca34621b9c73d1f0d0dbe23b846f207d0d362ab96b12d72585c237857a865b155c3b281652a7d085e90482170aae295c754814086570be4897803d0cfd0ca60b281a52d6e00f4b0143279cd619e218fcbbf169d0c060b280d285b746ecbfd42a78db21b445a242a18e722152148c2a10521099e1338ac70db22daa150c6d30da22b3213ec6ef028d09b62308fda84cf1b443698abe84c3133469f978921b2147c06387ec821f133469f9787061e009427f85f123f2043cbb24027a206009a12cc30f06da1ed438084d4848b086c06542118ec223da0f0c23b04860c1a0becccf115e13fc3d140ebae4203ac0d14175899a34fc86c8d790a26082a0b8c1231581015620c841b1bce01520a7c2c33056521c956811782c247a202ac413006a045c02a82110cf104be3668c6880ab015433f4069ac861c9a02ac171226604bc08b91d102d201a40b892b9111620c402a846d08ea053c0be405588c2000c819805502ea157cb80417582ea31d49918afd0d962c82097c11723a205a4034874700064ba40b885b103c211d40be81430202045401a8003048a09243d4812f137105f6903811680d305f403442458a7247fc2f0947f209e12c2108c65d0cb6000c903979f0252109406c8a0083c3548c9034069a3a201a20bec3f313d61b1c4f64171822e291c75891d100d20fcca084069800601a20b4c03500062a5c01a83f313e1045e209811700c6049cbb6846125ee22147588035000600dc01d83bb0e8e171408a8258823b17149914117adf6049a031ccd90006018a07bd01b02d10236376865f0e465c44a2f8df2807f40144e7403b950a0fa45d2403986562a5201ac41b082600e401f8035006600ec01c95f502ca5e64c198f5f072e281c3af8003227e4a2c96497fb04ce157c05392d90b420234051c53d1b4502360018033006a00e401d9799227e10649458267014e1684a2b406da90a2baa034ca6b0d9a2a4201dc4190072084420c8069213e00cc01a803900da01a4001808d2f5a1d7c1cb8f5f014601441dc803b209e06a2046c0330ebe0e5c01c806d305a55047af8035140e000c07b92c9011a045a07bc033006a1d7c1cb803900da481cc16954107b6066407b40a38dde1d5c3fa86bd0bc61d0a036c069007200cc01a875f072e000c03697ad19e6028c08e856908a60d6a08ec035007201a403680a300661d7c1cb80031ebe281c09c86b90b061df48c980490542006c08e908b2eaa1ca208ec58300920a8400d81a9209e236439440a3800633ccbd680331ebe0e5c503875f24a61cac1ad8569204204e400580a280db01a401980391ebe0e5c01a8a070ebe000c903817107b6066403686b92326550407bca5b011b00cc3af8397006a01a490381392fa901b609c80331ebe0e5c503875f123a5f5400e84a080d300cc01a80391ebe1d7c1cb800300d240ac1eb8977023a01b41dc8033006a0e5c3af829b0516074c4b280032cba01fc01c81e1140e07347af9269011a06f43f681a90ef609c2046c28b00661d7c1cb800302fa2462036c11d00660e5c01c806905160a6c3af803500063d7c8158977011a4ad41ed8a070d721df4aa381e101ee0ee40e6829b00060914865901709f601b20bed65d02f901b686594ef00da36f40778c751f421692122c1a9049603cc25441e185160a6c00181390afa205c057896522ce06a208ec069077200cc1cb803900d20a2c14d875f006a000c7af902b12ee4ad4503811d123a1fdc05780f722ce296a0c7c74b1b8d) (q (ReplayFast.packedGroup 6 0x69c43bc06510f112f615f90ed255a0e846e14389882a214c94f8fd90ec625dc4db88550db653ec44588470d9e12f47f4838890c71f0442948558ab25a1ca5989d31489214e36486cf18c91fe61be8f5f0ebe203c3f687f912ee242c72b8283051a0d0401280b72dfe22fa025c097026e11cc025481b902e3732265c46b265a132c6b84811902e1dd41d1815d0256507c0db4775902e00943ba846b265a132c9358cee8ccb20ec7f38fd917d631a46258c3118ba439c2ff848b084255b42c843378cca11ac265833709f5203e3778e252f4e1df41108e568ff33d7c3af82ef0fda019c48547ed887237a2359c6c90d651f567c583350afa15ec095963502aa2542002c6d500091f3e22097948adb20c440088670ce64f741d7856d10fd1e5e367874d16c11dc621893588e9b293c61990cf18451bae00f83a1056e58a2372c6cf0daa304208cc7390e7a0462120c0f1079508e611c824102b707dc27c807f098e056a312ce250dde57d471a8d8c83831cf43b881c1240911164dd86bc85f7156410140c38192131c0618e1c84071894a2740c3898e144c27a4063902e1dd2027caf9161d00ce02780fd006a0bec5a085cb088a105402780fd006a0bec5a080c30e9a1dac445884707ca00cc093806304022d343e186cf2b9e2e5c1019560888b013c07e80350fda030e0318445009e03f417d87ad082a00d45a0812704021f0c3a5876b1116211c06185590dca47e45cb85f520fd111602780fd006a5144222804f01fa00d43f6804f01fa00d4a2887ad088b013c07e8035000e1e2c3e142fb809e03f422283e505f6105401a87d4888b206c17dc04f01fa00d420f804f01fa00d403181270dd61f3a08cc7f9014d03f601b80031a6d013e03182fb0232000c07e8413088a0fa453f95df1512013c0ac86cf0bea2a2ca3884b6888b046436b84191595046617d876d101e04641f28a331022111208cc66b00c60bec4078b4102321e5c40dc4150f591e5eab085fb28ce172c093876d25723fa444e888b0db6445c423836d122a27f4061411985f6203c5a094510b824ae408c84150f2d060629c91ff28e211240c044dda3fe1374a3848118dae5282407c06328ce049c3678b970a72388ca3681e10c9d0466449885f1116211c41886d70231200e0da929c85f70bec4018413287d200e00182fb082a1eb43f6c3e50fab1b5c55e42fb85f61f5400186cf096d1f563e782fb8faa0bec20c943e85f7018c09387d5067e13340018b4105f60f945a6842302e61704b66945085f7049c03180030faa0cfc5a0879728a2049c266833f1ba21db42ac800723c648147ec8df7043606ac95c830711161b0440782fb1692473c5cf47978b824ae4445880110622d245cf8a3902461e5cae447d5883e000c3d683e90fa71b5c53547ad8dae2b2a0b9d09102e62272343cf850d0e3c92222cb65169a2d642228b5681872ea40618a388f53194cad646eba4ca1f6c29c87eb24ce38921facc51184e0fd491f8c368c0314e437693a72ce50cfe7118539099a40f427c804301260cfc19c87272fde25440e383068b87194c0dc42039c6a1bbc3728d3f0e7a1cdc10197a683b35ad42e191308233287c5698acf15a2170408c929d03b2488a1cecb83023a2dd2114c4cd0455018e36a8063000606be8e98ba2823b119c08e40638daa456201fc4a100c600fc60540a98e7a0e7201fc03f0db2018c250841915d900fe36c803f00c61284054403f835e1b44365803f00c612845248c2d18aa315c6238be50e9616d43b5888b1126211c42f95cf187608a462d87f5089b17d434f42298bfe1a7a0d7c1af0db21b44365803f00c612845248c2d18aa315c5768b5b0f62105462d83ef151a0df44c48c530b72122ca7d888b111220c441d90cf231230742b78c3a835f128403181af2afd00fe1148003007e018c250844d148e13aa226c4a100c608a40018271951a0fcc4f3422f856e559a114c4a100c600fc114844d2afd08a625080632e8100fe2508063007e1064114403f8942018c01f86cb18a900fe2508063007e1b64054c41515d900fe250806316b6292460e83f113ce048c49e957f07de2a34117803f196a311c3688c572e0a118c62980a9275500fe0b28ce9007e559c15f87d90fa900fe0ee87410e7e038c01f96b6845f128403182298db22bb2100c007083d02b6377889e80c702b403141d7aa5a2a0a056c41925f9018e03186d503ae1ea4002875f1fb224949d08c050e961dac44888710eda1b2436792fd181e30441be86ef0fa6122c05682712de500167ec89dd02f24e841688a3f124624846048c05182a1804a7d874b0bfe2244444907f113a3fa42a490390d9221c441d8357040208a411787ad10361bac2459285000a16423d4c00725f9075e36a87ed03ae4e8403184a116a230143a585b90ed6222436792fd182210545ed856f2e0a0e4c3d4923d18191e9e51f8c0316a2301428181230f4d1fb60eb87e78daa300c3c58c048f2328fc6018b51180a1e4460a41d78daa277403184a1089a1b540eb85c51805075e36a806313ba05940ee93a10fce185c9f2973122de3fac0eb47e7947e300c5a88c15180e048c0c8c19125711f8ea108b58886f122c7cd435f886e0aec96e835f05dd1f664fb875f06a21df496e861b1bc51f5e50d899c889b1134b5c47d582ca559c8fe87d506ce) (ReplayFast.packedGroup 6 0x44e475e417f823608d202ec41d00ba001415f87630cd61b94181817f17ba1fb445588ad0e0505fe37282bf10c61ab425e8efb017202ec20a815588824c9a02ec41d000a1d8c15f89770d020c941de8fd90dca01740bf929f02a905fe79f82d105ea3c54032825102920ac472d87e50fba42920aac2bf0ec609bc146811b126e4134b03919f071e48d442986ff073901763728005057e218c1c44005800e00142d295fd00ba06242dc9532800b1074002805d06fa2e4c3f3800500ba0df45c9803f051a0a0c39485370e4619ac20a856f0faa055438b961b01765b9415d8a8703320f520aac66b204224940aa89310b7211947d4405d883a2fac0bf95fd0b721dac44588310dca1694245805d0d5a607a0bfcbeb02f20c9416886e509be05fc03c807f037a13e42308521126216e470a876b004e209a0bfc6e505de565c0bf94fb111620c410a86cf274630ca10ac6cf184505fe00286e50ebe27dc10a817f0a06186c214421584de0852181c53b01260dec2064215800a27dc3af86e505de565c21484150c36140c05a87d90d920852177c2ef05e70a3402542ef800a0acc35684991e1e21e415b828303da1c3417785b90d92498462e42ef8d9230c2159c6ad0ebe27dc214861b0a062efc0bf828d10f100160038004846b559c43b82f4843313dc492421596be2fa45268c210726119c151417f85760dd2090c4412d16031c09040cfa15e11fc228921880b35ac4b5c851b065a3b1c10a95cb02a2448a002c0050cd6016436a8bdd1249016602c80050b0e0df43948521118224e4498903b12690166002929f0dc90016002805912fa57f42da8beb012f1dac445883100bb4e8cafc4059800a25f4afe85b517d61dac08f8059111220ec7f3930300ba01ae3af8f5f2f4e1f1c21c8e5680b310745f5800512fa57f42da876b111620c403580590f2d01ae335806a80b32fac002897d2bfa16d408f876b111220ec7f3805900bb5014a4a90e70bfe1b6c210836d265a4e644e997a1004a0574b4c8ecc80b300145f5897d2bfa16d408f876b1116211c3af8059012e11acac6847310f2281c10c83fb0686017401280cf12ed0176333817f00ba58bc4374219a5160c3c089c9770049025e20a97e702261b3c04b41138226024c88a838b09122ac2089c11309f9025e3af809707420c3c1b68a070686024c1a840978432025c3ba812b0afd086606784fb1c6212e41794059800a2fac4be95fd0b6a1dac445886704de016423086730ca6169202cc005082a2fac4be95fd0b6a047c3b5888b108e5f9c367805920120cf4558811389f6131c11a40598682238427e84fb016a03bc25c902b24c60bca002c41d000a3ab45f580590226086415994fb05de222c36486710cda2d7c2b68c2085670df44474219800a1f9a089c05906fa0014756866b00a2044c10c84cd082a5a1c15982f91e2a0194338847f1f510aceb438283051a4ecc08d840f09fe13d4681965f2145086675694fb111620c4444862d1f9a105418141138daa1e4202cc00517d63ab43b5888b10621e5a002c41d043200143648fd929f62244438866518620aa45308c5c800b0864002805906fa044c2ac9205099a47e420a8e89038e37dcb2f8ed682270864002805906fa044c02582f1056e206a089c2191fb253ec445884710ce00141378283051a0cdc40b811b13a621e40ae81130b0206ac23086730e62194c6318e710bb630f210cc05906fa3d7c02887290d661fe472b816108725e5415b8dcc80b3016410c83a1056e0a0c0bf86c90cc9086602c8005082a086402582b310a6098439b83348567016400282190096214c3168817082a0c941de83350e6e132c4e98025036e05740e8820f018a35b419c82b30d9e1f3219ac8110eea0aec4bb421980b200147ec8beb0ed6222c433826f0d92086491884610ce61b3c328865304c234a210cc059000a0cd420a8853051a205c19b811b13a605740db81d104320314b4c8d6c80b33f643af805907420adc141817f07b60bd48148e5b1e2a0ec445ac6c916bd016602c803f0096206a17dc2fb246a2efc50380ca809701940254507874605740958a070a0d01663af8fd917d61dac445886704de0a343728059082a22d202cc75f246a37ac32880590ce522d645a877510a522d61d1812b138922be9a7860117a11aa63a394428b471e2cafc406b80d60fbc8d840d58ec6521c1eb86a902c2035208fc6d5269d038e15f876502ca572ca928feb0b46038c30b811f125d0e76367839d11164ae4636439d8cd62004418839d0766402cc0446659fb253ec3328888915b3a2c5c389b691031b544ee4703ab2e2204a7d4701936e1c0c38085029157565ca7d888b106203145b3816107aa32e468586cf0e9a0e723f6c2bf0fda5f8438585039106032c51d809308190fd65b3816107aa56cc0d342ef8ed61b244458c31106240d4610419b8a720df41fa88a9082a035c1ea815d0a060bbc0cd91fe9153031406387168a07046c1a08d8909f10fd619f86f103c20f3e1e7947486072fac1818cbb0ca60fd428195ad17bd223e3358bdd0ebe3d7c4078beb2b2e1dac440c88b10621b2461893a318411ae60d48e8f1caa126c25544bd8d5a0afc3b189771b8a046c25e888711020e7c35c8dcb0e85220622095b302c22202443c0c906d64e72442c4412d165c6a440c2bf290e))) (q (ReplayFast.packedGroup 6 0x141aa84410ebe356420780030cd61b5c1038ac916361bbc171848b0eaa1df441e85f521e11106002956318f2110436b8b2e8883103c36b8b1b076e2d1a207c6d716750d56025835481874adc0618e9720791036020977c866f0cdc1fdc04b000a119c61243c78a9a1d5495543b78b7e1d3c24585ff20950e7641a883706eb21a41ba438f899a175a1bac673075a1cd21aac00518490cde367804b000a19ac19b8061000e0d521adc5f5257d0d566968d17199616fc6768fa9091656347da4337800a345c0258ccb0cd6018400a8007057e1d8c67687c1136e40dc69c86db1e6a20ba17fc5bf0a9a17fc83442fb8ebe1dc20cec19d0a8a193a0b7c44f0bad02ae15f92ad066e15ea025c38b009602ac1ce816f000a38b20f6c2fb06b6024cb7f416fa5060bfc08d855b0995046e095813713a6046c43c81ec8157012c055838b06ea05bc35683b682df012c055838b06ea12f2055c38b009604dc095893702de0dd415f8763071e35641aa8efb01561a920b7c763073e05bc706435b85e621e43af855905f60d6c7fe43b785e61d7c15f8977126e5312025c0051c5a0e748aa838b009611cc43c839510350e760028cd4861b0a0c15b830d022d0e5614181ec809745542c087410aba046c02581ed0fc10e3e00292f2866f04dc235857910f2274419b438b800a08121c4c55905fe0e1e8fc8d3f2f0e48146fb821b06610dee002866b00c10dd611796b90922274a1b3cc7d091632521aac55b0e821cf439c82bf1fd643b44439330822f0adc97692ad022e32e21a0c15d187d0cf68fc84cd0889013e8ce9206800b013c00286d711f10cde15f9486866b011415241b181ea032c29b8386809f013c0d88003000a0cd41f987d2866b1b5c4dc432d8ebe10c440643098a7e54aa177d6fd0ebe27dc18292510d8a493c9cf830923761bd4c1494868563521c08096288363001402786d723b105663b182bf2099013e02781b1006a4854bcc836708261104b7780050362013cbcc8035242a0d9c209968b281248dc210841b0dae28845758af715b6056457441b1800a06c436b8235878e29aa0d8c1b1000a013c15882ef046a0bc60c087ca85df001402781b10cd603dc002950905e2177c11a82ef28f10bc636b8abd15ca2bdc23392b905c6222a177d5f50b3e0e6a158c04f0cd6001407b82b12a121b5c11a8abd15ca119c171888b257241cc57b88d315dd0b8e43388310ae215dc3989306856308bc0b280e319d208fc64b97c7224657440328619054a032c15d95cb2a4a43f4178422f874208ba07bc0f7250627f41d082c32acd03de2ab906102ca1d9401f979d0aa9029620985390836000c5238b8b2f5a47fc07281e10525013e0278195083600d40d880050cd6029407b86d728f2171c5728ae715ee288411484130a9a16bc5748adb0ed6180ca514251a18e082a07bc195072e00d40028ead0ed6222c44488311fce20ec36b8ae515d62b9c57b923f0bfe153414f81150a9216341dd8225029a2da2052c04f072e00d400181b1000a19ac5238413027202942be8dd91cde1ce4007825b02c20f5c220836b076e51b459940978db66052027c0f7009e57f41ca874b012d013e07b9597000a013c5f5876b111620c436b8ae527462b9a027d597000a1d8c15f82511ab23bdca7d888b1062013a14fd0e70bfe1084ab6818e81ef094407b81b1000a029413ad0210a7237648ff94710892090c1058517127e18dc910841f032e52fa052c0a5000a1b5c13a8ae915d62bbc8d18ae684eb1b5c0528beb1fb21dac445886702f200141de923108c22bbc32982e30ce5029605281b081ef06c4002866b0266455412882b1053e57f413a86c917a203dc2d2849909163c3207bc763082e03dcb5242b18362016c7ec813302f200141de82b117d61dac445886705c61b5c5778ae705de2baa171cfd917d61dac4488871104a1b5c337867115de2b9c1718aea85df194c245867320d6118490e8ae885c73f4c24586b50a5a1a341aa84b4856304cc8aa8763057e13cc77d89770cc6353a13ac66b04e9094600282358cd6171a10ac52b20750836aba8582837b4f245af41b1800a4bf20d2c81720bd065601a86a8800b1064002402785c6009a0bfc59102ab0aa4ab64121a22a459c07784fc800b001c00240cf81160482002c0cf02aa0014b0f837d172622020aac00502fd033e002961f019e1d8c15f815502ff1b3c1ff41559dee1b2431840cf800a033c3f188f520e6222c418817f16a64e8c0aa417f8fc623d406786d513ba1ab424c8fb50916055620e80eb8492278477640cf8b961f8a02ec0eb03490016003805d000a033c0aa86c90daa22ba0aac05d0b0e033c00288d3280a57f44be85b50bfe3fa444e86db0842460c0aa95f91bb2047a0aac74b0ed6222441d87630a9a43c40c78485029a37fa067c05d2bfa161c00286e50b4602963b186ad1b8a53141618dd880bb001c00282bf00ba0df46ac87230df2029400e80b9082a055477d40a5800a01741be8763057e25dc77b82f1051a0bdc6ac80a50e461be4394853700ce032c0b08b67110a0f52052cfd929f622247f386c91862312c4a28c690362413202ec0050ec60afc4bb82d102f219ac02e816501c63b7cae59567041a0294249817f00f601f4005807900fe02bc74585470ff65ac406784f7124a06542708f2d1ea2) (q (ReplayFast.packedGroup 6 0x483c1ca42a78da614ac38c8b3d20fe13dc57782a70dc234d227bcae729a22bda153c6d30e321b6c37091fb054e133458e44f3900e08bc270d2f7004a3c8423a976c896719648fd8d3f09725354574431f873e10c418f44938dba319a244c00518b111ce35681bb1e8a5afa235c6db08cb196469f44518b7e1142207c40f209511462ff884305fe4bbc452883d104614b4291949521ce20c442e86e9247e190409187d0876f17fc1db44418e32171a207c82308c2211c42e908687f760ecac68676879b2bec58c83c79cf619648e883870ace3c821dbc63f24764f421ced1791aa50e36743838c819f096c765400d801a00840b58563019e24321cad1e515e21b4c632438b873e0dc21bdc5590cb237ac3c287a110f10dc633b8679009214c21aac2a521764eba19fc2c90f6e5dc216dc46d08ea21e2158c25b1d6506d61e784d4830349b4b248e3f1be1001600284190715047e16283cd2ced012e3b182b0800b00144a78181036a012c6b3811e84ef0c1c39041b5800a2d8c0258181071606d4981875f2f4e10e413b95f505b509de3af97a7087209dcc1682db86fe014213bc75f2f4e10e4377877d0c5e14443e341b5871610741c5841500964c0c002804b14a20e2c4be8277036a0b6c00395fa85b72fb419f8c24836b012c0c0940512fa1b549a78201000a012c52895fb17da06d4621855905b506d61c98751036a154487995cf0db621244268861102a1944b06427784ee2a5219fc393067d0b6e2668387240a5a9439f873705b50cfe2d58be6866f1d8cb398fed1ded0bbe3ca882e82ab10840aa42098c8618fc52194ba80c35f640309621277258a2030c3d907ae5e3c349404b8006012c8ab80608277204c19640fb888a478a06dc3a10729027605b84c70a66082a04bc3a1056e407493f80fa80c3001409d8005012e0604030875f13ee3d7cb958953019614fc7128e2c80c30014716804b00065714002806118c230d404e8c2501b6310c30187550b62122cc1740db800a012c04b8003013a30940c080610daa082419f89dc813b001409d809d01b50a36451883f1979036e04b804b0006001433580db0ebe27dc0c08f5f2e56254c065853f1c4a0a3444088bf0126024420f40db9c5a000c06d83710daa277429c8a190a7208e48ff40db800615641b886d501b62772146c9f70ebe15642e482ef0ffd07c604888be81b714e4266833f03e2107a04ec0050dae51f204bc0051c5a025c06d80050006012c1b88f5f0c4a167c72b8880812f036c3af8005009602740308c6112da30d46128467012d036e002804b00c2027409d800318c230946278c3512da0cda04ec0050276012c001800500c2036c04e800f003e1bac39c84170c79036e00280db02771b5c0038af481b70014001804b00c2036c3af86eb013b220461a8c610916280c04e86ad0492126415e8ee481b70014001804b00c257146278c350bfe318450186d50916277435684990d923ecc633862d0ab248844e4838723ce1a9a04ec6ad112a11cc09d8582811f0afc817859f258e1bd47af89530c521c94077898a80c300140c08c791c59012e0258005129d012e06d8005013a0e7c025875f08620bec5df83d902ba01844fb9251073e10c41a794350c36032c15b875f2f4e381c18e9761011e073a030c66b082a0182025c09d082a0a3404e839f01b6012c001800506f60d540b291fd19d210b430a85370c8d0d561db820984121b5c58d8b3b08ce15349a393a30ca60e72146c09d082a00141bd8c792ac503a636a8b6c813b036c00280e9051a02743af89f71ebe5cac2818cd4813b03a400380050096036c074809d051a3094001835528da1b6c0cd82a908ce1b246308653078e1cbc345886d10ce20c433993a3075a2df21e3c37519e233ac673833f15863ae21bac5ad078d0d562338e290daa339c63e8c9516da2fc42a685ad0ca62cc2146c0e9051a19ac00280db25e60c0c3ec8014851b03a404e8355000a000c0038467186a15349a390370d9e20bc5cc8bfd0f5234b204ec0e901b6012c00180050cd61d8c07182bf12ee06041be970506923564391898b051a11e463986f70df2019c065816104760f54a04841d013a05246c58070830300141b840e981b6012c335837b03021d7c4fb8f5f2e56381c4a980cb01d220e403395511316126c5c98d3a8303000c002818104131b5c5644181800a012c06d837b06ea0edc1fd866b2ac6060410443fb87f61b5c58d43fb8a9a4d1c36b93a316762b843d4882e876f1b5c589437599aa0d2615f946d17261bdc4a9816104760f541109474866f119c1a442e392ce525206dc0db000e0e2a0acc1650eca0afc6ae40db87f6012c19b94ef000a19ac207837d184a056406d8f5f0ebe001417180970d9233ac40786d518f9025e2458755206a412c41a85f510e2025c3be42e39ebe1d7c00286c91a561b544078c9481b700140258337081e309433594ef06fa05640018c610ca60dd45c48cdb1a360b8c2a693470916208441e886d209612d4259858f302a1a3430480db0dd21eaa1bac00500960cdc2078c250cd653bc1be815918c2000c61a83498ca615349a39035076e20d441b8375173905660bc82d10d021d8c15f8d59131625dc032806702b224dc37b86f90d4a032c857816116ce3cac7b38e8d07aa0d248b094091d75103e025833729de) (ReplayFast.packedGroup 6 0x1d7c0d24077ac3e2944b9c84272ffa01dc402409790f657ec2fb855120d220f442391011fba06ac25c809717da0e4c0dc865513022f4204bc75f073e10c417d97a72ec101665b1840f0912027c03382d100b2025c14e961f280a310c52895b92e723094657806b23d603745f684b92b9a0e7ca9287b504c6588a14ec9f9139605946f380d302df0f1433e842700b90486020949e81bb4c5c6f380cf88ea0b6c72f829c812f027c1688ca30c5a53bc57a973904e63964c008f1280b3019c24482d1012e0164b0f4097881e122404f806705a2328c316809715ea57ec36c934f08e247bc98b8121211e318424c848b01ba367c32c80cf05ba3cca06ec2d123de423c2388121010a506c09b9107295a5df431d409787da13cc36c8e8113e901ae09191ed1005019e03580dd152a103c033855f0c42023c8ea92b280cf103c04b8d5929de05bca3984f1081e3d7c04b816f28e61d7cc168d59057a107c1cf8431279a0f644a980cb02ba1ca40338d972696246429e86b883bf1d7cbd3827d0862410a0b7c75f305a3564a77800519c63474660848b0eaa081c7af875f0dde5e9c3be84390bea0e6c647904a812f1d7c00280970c42023cc1288c728660b4c95e902509060f2462c816b0719025e3af84892d3a11cc04b8ad528e62adc91880250ba2173a079c5411f5d025e2ac875f0cb21f0404b8deb0f42360c1d1839f10f205bc22f40dd80d6001406e8a75156603cc0ef87650abe1b6454c82a7073e326c924847c854f29d412586cd1571092e32c838e83bf2a7c55d800515662a9436c88430d9a2a644528ab908d65252079c06b0ab200145598a750db25afc54c40dd80d6122406e80f3081e027c15e815903be027ca39855f0eca0a9c1cf9525279a0dc48fe82bb0cb60bac74885f10396074c79080652a260cac0668381049606a2175d2cf1cae586c82842a783be027c00682a729a50af64fc82bc854f51cc7b28f7283bf51cc8e886591da2460414a92c1114e23341cf81de81e7122415380f284f70afc7cc40f38912030c079809f15ea53bc15e827b05d6534ca398f651cf613fc012815d0396340c21788a92d361c8a175c3fb013e53bc1e39181019a2c0c1a2848b2e72394213dc3fb28e6027ca77827b064230d417581610a4630d4a7785ff093e14847e68df7103d0baea7782eb0a473004b0c8d3085d753bc2ff849f0a423f34437906721960bac1ea449f8bfe309436692ef1a5509ee1e3963a81e734e467680b11996210c452949508d64d6a06ec06b0912156406e80f3081e5a7456a947310f200944539249093e05ac13d93b52d32187cb0d84ef92a61c8a079c7650ab219642778ed128ca175c2698f2081bb01ac24484730162148c06e80f306f72c6c1a2c6d918f903ce57a85ff0db2328206ec09f29a61564a39969d15aa00940ae887913a603741a294192492127c8e8837b2c261cb426885e707aa0aec0a880cb1b5e03cc0cf452395ea141e36c89dc80d701ac5b1432988c24602035c06b15290696371880f01da448a035c3290912103c0358507034a310a283cf5f13f253bc156c59f2bea05944a980cb0e521c8c03388d9034d01ae62183290912103ca398f5f034a0ab403588070b3e57d418d8953019609f4394853d29a501ae46983fb184a141c58d86d90d9a31f40358cea8a0f17dc83195331676325403586cd1a550ab6a398f5f11a60af4278859f2bea0f147ba895324b20a5479087290e4639ec91688d9055913c66308af51ebe30d41fd841709162fb418d827d1eaa0bf463342bd849216f40a282bd1c790696a3988d30ebe5a7456a8817004a21e43a186510cb2148c29984f1034a141a299cc61186a0cb40dc839317d9148e3af859f2bea05ac4a9849707b21c8c9a893b4881f030c63543678bee153c3aa90690916103c41e432986522a5202cc0591bce0d32194c0c30a4612241b385bf0b6614cc04f94730a8a53bc0b284b301a60f1433c8677084e3c842b083288a8b51cc74d41b782ba3a640db4533999633b4259834c86cf31ac637947306ce2c9464286cd1eca39ec68280251da2328c2994367a8e6027c2fd85450ab64544a69963b23a219643cf9181073e0a542989229024a18b47df8fb31c2613a41b3455b8bf651cc7b28e7b004a14cc76895cc8a8b51cc04f969d15aa205c4e991ad004a06dca69815d23a231e48c08ed11b4e12a4316869d07aa05440cf8e55112e36ba299c62d1f99148e0618c6b0a4617344f74523800a3164a39809f2b8a310c2fd8af50db21b344ee8c6708e63d9473d8c790b7a051401283c50c5a396228dc295050e2b544e98817036e3c82061ce3b01860b4436982348a07011433f44f7a3de1282279cac907da271a061c0c30da62baa265c65908e247bc9c48295102e15fc26589d28967379c15f82951255030e061862a81ef0014ba080f71839124632b8e7b1df50f363638cc8854f1d8c7a140c39c760a9c06187190da6171c1ca8ed105ce13cc8ec40c38e320e5436987c117d62bbc2e5876b112221c441287190da6171c29582e715ce030c25982fb0db60aa4bc940c38da6172c295871905ce2b9c81d8fd315d211840619784854f172c29587190da61b4436385c715ee40e42fd8ae9054e17fc32b8de7057e581c1e695d509223c82153c5cb0da62bdc95c88891fce1c64153855f05ce))))) (q (q (q (ReplayFast.packedGroup 6 0x16462380c3189a01b43f181f51fb20fec6158fb509163122047c48b1aad01b6002802f188e030c626808f00da02aea398659071604c2047c02f00da01640178c2b1fb253ec4458831000a311c03383fb230211840478fb5091640d465b408f800a00bc02c8c470186313404f85450fc500be02c80c3005e023c055961f046a128c09780eb100e3d7c3af86e3034a413c407412f846a033c075c6cd17a1033e3af86ef2f4e09f43be91fb087210c486185170bc618ba055c08f00b2001406e408f805e023c0558f5f28e6077c06795f50b3e254c06587290a7a3e5a067c02f0156023ca3981df0ebe033c1cf8431065a0f640ae815a819f023c01780ab11a60fec02c94731ebe077c18e85cb1f6a3d746ab848b041102ae047802f00b2030c1ff80ab09660e5411788070bbe0c6c32c8ed10f6a120cb5c84e1245102ae1ca8059018630cc047802f0f8202ac61183290cd102ae1ff84cb1e6d023e017805901860014ba08c57019e023c4038c530e9202aa067c0050186016462b802f0ebe172c6ac89c118a61dac4488871015610c417d92dd2f4e0aa436d97930d16195466f40ab80b2172c3b5889310be00140618c57005e427c7af875f000a1bbcbd3877d1c3a10e42fa851707361a7c605402f81d600bc0558059019e2f443668234819f001402c80dd013e587c32c812f28ca033a097ced10cb2059419b834d049a109c22d800f0046022c48695b31f964de2075c02f00b2030c25140cfa3a257c48c080cf245100be055802f28e6025c0758af703560e7c1b88659025d03ae055802f01d6025ca3980590b964ae4448888910e23f9c0d5839f06e219647cb9473073e0dc432c865b0ca21cf43a380970eca3d940ac816b07b6484c04582a9084210bc83782eb0bea17ec2d48ae9090a1b343468d00812f025c6f341ab815600bc0758131001a056e7cb8159a8e63d9473e4131a8e647447689613119a4602075c0c318da02ac01780c300b20ffc2e580eb073e47f421090910db61e341ca40eb80b2172c95c88891fce02ac01780c307fe12cc1ca822f02ca19647b88e21088e0384ae584831c5e486204bc295012d00be05580590b960014ba08c5b02ca4ae44448893213e3f9c42f85c702b203ac01792bf0bea1a7c44e8d4b1816108436d96991a7d00be002974102b2314c2e58c5b2572224c42f88891fce03dc84f815b02620e7c8fe8421005e30ea098c159045e0594006813082b7302c25685fb0d3d04c658680650262067c112823d046e3534290815a81d702ac02c80052e82316c07b85c702b2172c95c88891fce03ac0d5839f23fa10841ad906e835702ac00280590b96316c07b80eb0abe171c95c889310be427c006824d02fe4acc2268c0a82ff1334b8040eb94922d6c0918191187502ae02c85cb015603ac0338b3d0ed6224444488711fce20eca0295fd0b4a439c24585ff084205fc94240eb800a02ac02c80dd951a0fbc5ad40ab815601642e580dd00ce027c59e83fb0ed622244498fe701d63ed40d582730cb20f1c3cf9181251a38547e084e90f2109ce104848b03aa318a104cc310d9a2b9a0ead49510864d8a0d5c5cb0c5a3f3465d848b299e30da075c0ab01ba019c02c85cb167a1dac449885f112221c4a39809f2d3a2b54012887908e6128407592312cc237ac0d589d302ba5064229872d07aa0aa40a88fed033e051c11286db19a63034bc98c0483572774292820881d7037402c80ab08e61284a39969d15aa009404f80670b962cf43b5889310be3e5c8c084a901d6274c28d815d0d3a0f540a8819f044a152432187130bf603ee2fb8c3681d7172c59e876b111220ec0a988f52b8a574c07540dd8156037463c909e81bb01642e58005167a1dac44980dd18b630744218c2c81bb01642e58b3d0ed6224c42f800518b60374605869f0bfe1b6458b40dd800a016406e9741213e0e2491040dd80b2172c59e876b111220ec0028c5318b630b4ae98c3a8157016406184a300b2030c06e8763057e075415f87630b9652a43b5889310be22247f380051a4e33841d48b8f21ce210c14f869f07e2108465f854b0aa232345098b8d2b6a0f5c0558cfb10aa0e8448840dd80b2172c06194a90ed6224c61980dd1846210c63640dd8356030c02c83ff01ba11cc2508295050e123432c80fb09a621e401289d328320d0420f41ab8186016461980dd0b9652a43b5889310be222441d87cd0d3e06ac13d8c23260209ca13dc0c300b20ffc265839484e7339466188431a5d07c6ac684f48357324c63d8c9f2ba6320a06ec00518ad025e15f8edf10f23da479040678ec64c5c13d80dc80b3313c5b180c300ce025c02c82d103561884b0f8c6b258e5fd20d5c0670186025c3af805905a231acc1688d3093621ecafd953318c1025e04b8b6281bb1d8c98b8de71f32012485a40778ea201da04bc05900ce0b442078489013e587c57a80970eca157c0b286d9269e0374bfd839f083d025e033848905a22bd41f680590db24d3c04b8c610ec64c5c6f38f9905b60e7204bcaf5280a57ec36c934f129a2524b0f8451184a57342ac84710712160203bc28d1a4501665b180c300ce0164244875f05a231ac7af88d32c3e2bd46218c6104e6025c2cf95f5100e05940658bed06e657541a68077116206945e886cb269e14f40f841a59ebe57d42cf80cb100e) (q (ReplayFast.packedGroup 6 0x9e0028c47185a315c2958027007e316c3e08a3c807f1d442ff907f0911009e2d98c531f92122c7518fb4801300244ee86d108010026017841d00b200fc017840124e20a3ca0980910b620514032875f13ee10543b784290dd607441cc861b147600241918343012644dc1af80ca80131d7c3b789f709be0c9432c87d9009a1a4429d8dbd1dfa00240298f111b0a35240138da50e3a36b2032c5b124e2100403280eb0d8e18c2032d27100ca1004ae286e10cb246041308461082a02aca7d815326422d4a055d413186a2fb4b868c42812b3ee43a14091805e0a3c0dd406591ea318202cc02f083a016401f802f051e12841248541140632246d04059805e00fc9388a03282611cc15e87e317d60ffc3b58b530a56222c449883110be35344f0822d219e273201fc005307d00be002809502ce016401780dd1396379c119402f82ce01640b2802f03ba025400280e319d202441ef83c5007e08fc04f81a301ee30ec62d81150b8a064201fc22f02ca0bc401f806521090246017805902ce0594048817b012200bc0b3805902ca025401f822f210a038c0ce406586020192048c02f00b2059c07183c502de0c040ef405980b2025404882350db24e82048c02f0156001404a805901ba059c29c8117047e027c02d864b0fee1d7c4fb8f5f2e56024418480ca822f02ac0b3802f2042025402c80ab000a0374033802f0a72059c104864e8157025402c82350da6128a02cc02f00b2059c04a80ab0276019c04f947317d6070c250826f052a3c1cacb8f970ed61964b1d9181111648a435e8461206620c436d817d0e66309c7f48b0b0c06305a055c00515da02ac36c8c0a815702540028c2d0b721d2c017805902ce0d24629876b111220ec0558c1d260217d4a3840ab80b609d202cc05905ce3cda02cc02f02ce05bc02c805b015602441ca40ab82de124402c81670156045c1ca40ab812a00bc0b3816f00b2016cacb94fb111620c42488197072a30a4194857080b305bc0b38095005e016401f8295050e3c1c055875f02b63e5c3e08beb0c9a1b643d3415ba0260c1428040abab2e53ec445883104ce0b9c3a6405982de059c04a802f092211ccacb805929f6222c418819701562bdc369874d173502aeacb94fb111220ec4458831015630cc3a68395172a056cae98b82815753ec44588470da60e5432c809d02b6436457484b90a9e06442ec80ab0c0605c20cbcc23184e307c60b87870e6205520b7c00518ae00143698aec82ab1d2c2dc876b111220ec448887109164f84370858f02aa1a3a0b3c095005e059cb0f91d9027605ba0b3c167012a0014ba0809f012a47640b7c6d307fd059e04a91d90a0e0254ae280052e82587c017816f032e0ffc29c8159172608aca3693c307021b6c28c80cb2122059c210969a832f025436991d882df025400297412c3e11cc2f941318d8e2d7a04ac09515ea089404a802f0262065c0b78c9700b61224048968f17a1065e0988489013e39220b7c0952c3d04c604a802f02de04c430b9187113e587c9f2851d198e059470c9550826300bc0b7809502624084b0f4131805e05bc24480952c3e04c415c841f073e10c417d86950d5e609a098c095005e12240b7961f0262294457a934f010631ac01c83850a4e065c9aa8e00832f37f477994690cfd04c63af841f1cc610c492882fb25ba0da4098416f89120254b0f816f032e272c6f3419782de019c244416f812a1224b0f81970eca05944e5834d06e605ba119c165064d065e04a802f15ea065c72482330c9d08de88296430c6d065e04a802f15ea39240cb82338a72089636c934e832f00bc04a961f1c92090c11d8c3514a22bd410497d3269e020c39496432c8e446c1ea92ad202e065c24d80530afa143a104c2430476082c11296432c8e446c42b820907a90896121820b04761c9c9d6891313f607841ea87af0413057420f864721f628aa0f8d72110dd04c619f93271cee0f5a076c0ed2e4102ae5138a250c0628c204bd58704a102562448095012e02540178c9709123924a398095015600bc04f82171c8e04c40cec301078a01920bdc23f2246068cbe3819c80cb05ec0b284272d5601940128e930aa5077e117817b03be5aac891823f084d077e0328e7c812b12240178e490276019c04a413b8ebe27dc72740958912392409d802f07f6027c04a81c306f64f149a38c2528e62cec58285ad0916118c82594d30bea36048e8963b230250e414a817c8387438c115946d23a2078437884cd05020f3a04acc3518c216c4a994091847e1fdc20b875f0fb2196497b80910a76025483a88791a8e1d0c08882648357118482540598ebe107c1cf843124a201641ec865902ba351c8c041a5a48a569424c84570bd505d62938012822f19642669787067a111422381c3063649a408b413193ba2bd4a0981450b7a04c20b5d5a51d4607c209dc489005e05ac033969d28e60fec56a8f0f186a3184245813b20f251ccb4e8ad51e1e31842458af513de16ec0ba413b95ea51cc3af81df027628dc6338bed05fa3d5a0bac9dd013e504c34c80831c1505ae2448473016103ae2de85b1028a03aa0adc65902e904c60418dbf025f432c050946905f103ae119870d1cb9030e41d858e80db1964bb684cd1c0501663af831e805f00bc4be802f00b2030c3f18c4d00da3d7c1568005005e) (ReplayFast.packedGroup 6 0x552c29683b11d7e05ec0168e0a81870374004805302fa056c03b813b01b63d7c3af8755091605bcb0f802f059203ac2a68461022640d40b8882f029a030a06dc16f0a9a25f4a0282ff108620f4449883120e65ce42b9407780a600bc03b8de7262e195c144829902a901de029802f2b3e002406e802f00ee3d7c3af80532c3e0b24075846f08ee036a03bc00900a604ec0ad897d005e50140bf82892df201da0bfc00900a625f40be94050bfe04ec3aa848b02b6587c01791c1269e1494a5292f910ba216421088231fce1644691814d17a22de41ea417dabfa30d203bd34f094230d42ff94a500ee21745e8881d04da5db206ec0dd005e567c029417b87420a24049833901960b04a6f4171819a017206ec02f000e03720b7d5f91849059ea038c4281bb002406e934f0da2054a06ec05301ba1d8c32b80f7005e379c33b8f991cf60544070815d1d55056e4be8fd90b6630d20aac46f153903ae33b865b01d504ee2d28c6081bb00bc003802f0012014c07b80dd12fa53bc1fd81310592054c295813b0ebe05540ad908b1f9105564378a5b0226150209dc15307f604c409d8ea502aa056e1e8867e82ab5c848458d7919a1054e2518c6a827704c44378a5b07ea1504276965f082a428c2f7859d1f9904c605a80c90a8e07c4255411b8a564bba08bce6f0cf9036e43c80da822711b416d847501b503760488ad5004a274c0ae80dc821f15ec23789d281ef0024b0f40ab8e7a196c05540eb8cee19fc39b829902250386acf8025053221ca06ece6f064d036e012815d12ee58841ec40ab8eca21e4761802481230a6423b867e80cb1974144867c80b31cf49c8881680a70024002921e807f51ec2da871b2071002601780070011005607087ce801300bc0048081005e002401f8015000a5d04616805300b2408462d4059981616e4ba0837d2572222c44488311fce546c60e805b082a15bc61d90592991014e00a8005001230b4017803f0b721d2cba08349060651b462986db1612122c62d92b9112221c434782a9033500fe0178009010200540028c2d188e00fc6058053000a002462d875f002a30b43a585b50ed6224c42f86cb0d3e17d40448c5480a71d2c2da876b1656224a01fc015000a0024616874b188e16d43b588891076222c4189741005e0df401f8c5b0ebe3d7c469841d101e314c524848b20d630ec0298c1d219e4c045af85f517721752029cf5f06fa1d7c40788d305e607b201fc5b528f617fc36d939b20710056017800901021222004c053015600bc00a828f24e2002401f8065094247bc02980592b2e2fac06d8c2318da0244230866881231d7c938828f0cfa1cfc04840db851e12848f7876b111620c420e86c716be30848678a4c80b3565c5f58059015730c43638c3280b34ae4445883100b2308c81a8dbb0a9a118433e865110fe0ebc0de86b51729016695c888b1062016460f90351b761534230867d0ca221fc1d78b5c80b34ae4448887100b203aa032c06518d5024618189f7083a2efc0658883082a13d40f3861b2a8e1df2032c015005e0a3c938806500a630d433f84612b4e03746129035106a21c415a8c6680cb0024017801508e6261406d865927223c1a01fc03f186600fc017801513361b1c618403f805e005401f828f0942266c4c2403f80ca1d2c048803f29de00bc00a9271051e0b4400283bd015611848c0867d0ca260ec611876b08d2222c448883110e210743a68b9516be1ad424586e71e164cac34640ab8cd2308a032c09100ca00fca77802f002a49c41478ccb1732345c6968d390a9a1d5424580f71a661954087867d307602ac785410f89161184ac68375075a3c2a07bd2711a5a332c32c9181272611b408783671a0d024601f94ef01221d2c3b5888b106200bc00a9271051e266c07b8c1f0a9a15c46dd84610cfa1944363887f075e2d7a07bc74b0ed62244438888b106249c414780eb0a9a15c46dd84610cfa60ec24582b51e160ec45af40eb856a3082071c6592726043a048c03f005e0054938828f1336024406ec6c71a550246a7780910cfa1944c1d875509160f343638f0b0a9a2d7c055c3b1075a4aa2048c46101221b1c68a409189160f34295801280cb00fca77800902f200bc00a927100ca0244673876b112622247f3805303aa3132048cccb1732264c4ca8d1708a234b2032c02f002a49c4673803f29de01943b588930122307c4218c4881231dac4448fe72a42016460d40658eda00bc00a927100a61c3401f828f2ad23184a7780650cfa60ec82d4065a9de563482d4053805e266c00a403f805e0054004828f23de12844c28009005e005406d8659230210749c8846f102e009408d81b6802b00540028c570da2302a013c5f725dd005601f8005001200bc0138c2d0606014c03287ed18b6024400a8a49183a39d409191b0812300140178c2d0fda316c3a88763057e25dc04884150e0226dc0b086db1fd60f540bf84210ee622844518831111a1dac5c88a6319822b0c091857280cb0014616809118ae314c3aa80650fb200545248c1d0a9a4a5409181308123329c2724065800a316c62b8c53185a001462c8c1d00b315340aa4053801200bc01380530fda12f2029c02f0012009c6ec828301b60adc1798005185a315c15982f518b60c342be819907aa108400a8c530b724f8201fc41d005d))) (q (ReplayFast.packedGroup 6 0x1d5c90a979904c6104c903841915da00d40c0402f80621d8c017865700120e5c0258de7262e012414585011d5e106401a800324922464778842b021a560c04a81110836104c0a88fcb2b665a2c08f809b268a19244b68dbd0fae26a2017c04f000a00240018031009600bc01a8397082610640298763290e0f5c0b08fcb01ae592474a405380120e5c01887630096106420983370776000c00297ad006a00bc162974d1aa60544020811f0a1205847349456809f00140048003005e04e401a80528097002401a803100120e5c025805d2492013c32b83970516104c0a7404f801200c43b1805d009e012c1cb84251faa0ee433f404b80120e5c018804f0096017416186570ec64924adb90df00be106c281814280bf106c953404f801200d40278009072e01741dd829b0516104c01886570ec6017cac18d7501a9017e02780310ec6017400483970776195c209828b02a2047c04a8076809f0174027803100120e5c32b876317de0b143a183bb05360a2c40b84130836106403a9055012a56ccb458648809f002402e8397077600c432b87630e86250c316829b0516205c4b68bef02a2106c20c807520aa04346a489ff1f9901360028009000600ba018c0090836013400483b9009a0024018804f0006017c0308135225d01867ad95230cf9017e20c96c300aa000c523813f1eb601bc33e958d00c2017c4f785bb1869017e4f78c6100be30d2030cab5154a123c4d88568809f0024018804d009e04a482a404f9d62015401a8419072e000c0308f5b0e7219f497484750122013c306810100d214e4a3891ff0bc2112404b91a1240a12c2034c2491b710136004803108320e5c1dd804d01060a2c14d8f070826000c737814d00d2565c01a8da90116118c33486d915cd022e60a8c0d180a4ae4245888910764c62041c3970776000c737815d20a901a6783984129a50196751849b24d601a2026c06500120e5c01883bb05360a2c20c8a87009a137403ac009000616c403a81692572075c44586d910621ecc536951b14dd01d60048003072e0eecbd585b128d22bd46128c1313de3524528807508c6020c8cd8e0880eb0024001839715ea022c1dd97ab0b6251a4aff83d300ea35dca3f89e32255013620c839700060e141dd85b12f56013472d8dab031626ba048c5b1070a00e47bb408b8db22a6203aca9514f22942032c009006201d4032839707760a6c20980031cde057448188190cee0a6c20c8d7308da48bc7cb40778f7a19da03ac009006201944b6839704920eec1458413006a106400197ab00ea3acc3198d77220a2964b2483dd07aa30643eb8a5080eb5eac1c283fb0c6635dc098902a80cb0e5c14283ba8063002420c8075001200d40188053822a00140298c5880630014004800315da01d402e803500620e5c20983bb2f5a33cc03282b118b206546538c2d183a1dac4458831213e1b643028c0b08c214e4114809d22e65a9c1498121036901d602e8009006a00c40018413148e04e420c8065014a0832032d7ad000a2bb462c8c4718b630b42da947b0bfe1b6c81c909f0db214841498c0a80bb002420c85c680a7316c6168e75183901367bb82e51b5500c60018005005f09c462c402da72e15d2004c02f083a03dc016804d00a6059400486170182245cab3400980a60134017800501ee002490f805d02ca195c01881710ced01760b286570ec65e349c98de7051239bc03a84cf11ee022cb45890c80a7001401680f70012487c0268657005e05f402981f51bce4c5ca028289053207fc783934f206611ec0b7928d241a546ca1796a5105e5c045e8884505d2059a029c009005a03dc0be804d005e054c029816f0b5a153403289f70e160ae4bf081670196090c02e88830126192c27c84fd0bea12e423087b880cb00240be804d02a6014c0b785ad280a017400280f70012487c32b802f0cee11846f382992b3e1d443b18e7b05b60384280815d02ce0f64301932308420bba02ec6d1269d014e00280f70012487c32b802f0cc24e448e08f07269e008c12c86cb17a1013600280f70012487c02681650602085c1e2842700ba045a026c053001200b407b807702de04ec0be8755091600bc026875f13ee5cac3d88f5f06fe032c5e8824307fa195493286db269e1a24435951a809b014c016800902fa01dc0b785ad02761d542458005243e00bca028065009a4d3c231904b2126004a026c48b0eaa05bc2d694750bea4c044208871197a2f4402681ab22e5019601680090b5a04ec3aa848b00ca4d3c2318013209614842fa864680cb03dc016824304760024a0285ad02761d54002921f0a7251c42fa9301108221c465e8bd10cb25a14183893f23f5014e00480f700ee05bc09d817d0916001490f802f02a6014cacf846100ca50143af811302ea4d3a032c5ad00c901de00280f70012487c01780912b3e3c1a032c6e10a9a122c3aa90352096004c41a882f0c1214bc41288711fce20ec25a9793271e4f2c2c74053ab3e03ac33f86772c420a6406c402d805e107401780070012014c06e817d2c3e25f40ad807702de00b43b181f5262e195ca0284610bfe1d4417190db209500b602980dd00ee00240ad817d2c3e05e44be802f064a04ec24580db0ebe3d7c20a80c3001e007c011865d05120e840329517029212645038edd1cae3ebc7858e51039a) (q (ReplayFast.packedGroup 6 0xf426680d92da6010c18984c500fa395c93f80a30ec6061a051c04304d609a4820807d0f5e028c39140d98826322a051d6d31052087c31193710e85010e18e94dd26ed00f620b84070806102c2f787f10be21ce42ac8565008613e427d85390a6a14f474284612faa11fc007803d02c21b6c198821f0c4e53bc6de81a1268a0362021c415082e102c2f787f10be215948ad90cb0146026c0218a5a82c317c439e87390bde34fc3bf92eb018a4272051c40b0be2156439c8407014505760028bb48227044c041406180c25e12027c54f009d056e0028b9682af070469f415588620e7c1a74153ac86441442b41518d9e042c20c8440829f008c00882a4829b00cc27541498c221d4c1b5878082870b5cbfb8f791b620b8478c413d8a3e1decb0d413b9b9218b2094c00528a2000c01d4105827610740828007051e47440dd92710cfe5b0432881292b1a1cdc0019597000e32a420a8c61020e1d5424585ad19962ddc5fa86dd07263eec43e870d0ede2b0a094c0072b1a04a209dc28f0cfe49c4003958d03764744a778129800e000c7da8005024e04a209ac5ad260104a60948c608263213c19884e28253122c083411f800a495208bc1cb199d034632c84cd0abe1e3c0684115800a13aa089c003012904460029450821b0014093894e82170014abf41098bfe2264a4a4107800a1f0c61a40f78a2234f202bc00f2d45005e02b801681c7174c31640dd84f20374992958f159103765599325166d035e00e85dd126502de13793dc80ab0a5c02a40ab80fe02ac9f680d709b6135405b80c704ed035e055872927da030c04b807f01ae4cbc2f480dd01c64c5c32b80491212425c07b86ed2b2503de26b85191881038e05580e30e424a3c91440ed85320a2401240e381ba035c0618097265e4fb4055807f28aa038ca1c89031032009479086771916097407684c310dd03ae002943e81c7037494480d70186025c99780ab00fe1c849e18519251e1c5c33b914520124f0c197945501c6333cb5481c70212032c07883d5033e4d1478184a681c70cec145906481c30014a8040dd815619e4947872081af037406b9339245103769f6873d0cb2547c2f640d78bce03fc33d80ab27861c84947833b1b2601fc04b80c30cee113c02480dd01ae02cc06d896106660e0c20f8f2103f204b491440dd8676000c49483b910320e0c8be859b1bed036e43a841081b3268c4d089ab05c6267a06bc33b0a2e025c03f8953013e0302061c0ab00fe1ca439093c30a324a3c33b867925c2012406a80c312c2193a06ac5e70482192a061c33b0c9617b4827828709fd030620f9719082102d612f810a81570014a1391d101560a1c14595008157509c32c91810a1a4b8494685590156219499c40ab8cb201fc05580b52e2220ca05ac50d23024b8432c928d2442113c03f91d100021cec04b809f015623ac2f3965f0e460d2c20883b9040102ae286918125c2184ca9a4097812e1fac377851723021c8439192e10c4e23aa052c0350ebe540204ecaa50b662ab204bd3ed012d026600280352a01025e26b951f0a321e0a04ac00508b9024609e81330105023e03b8417083a3f42045c0050ecd01be03787ba810700141f14077800a049a03ac005228501be35d879280db105c12e831b065e5c3cb20406984ba0a94001933a80cf16d452f4061882e133404c806c80bb01741f3405f88ca2f52004d18108da49c432c97871a7e1334071826106160024965405d80060f8a029c0b5016610ea027c88b1112211c7f381d88097580454b4031895e5d4452d402f8d6e578200cc0b522f5003635b900c8013144c38a4005801200bc0068005242a00d42c940058012003401a8593000a24f44a78931072e01fc03d80310096565c2849249029a152c00c92af031d012e0258031801a0024002802f127a1064b7d841b08262304083400d801a013c0048005127a5bec018808121ed013e0048005127a5bec0038394802b02f400e849d00fa26344b9804f23490036004800d00620054002893d0102388c47d404d817a007424e807f00fa26444c68a0d12e500560048031000a24f400e8f53002a012e004894f00fe01e4acb8beb126224b43b5888b112220c4412951b124a4a4c27d852108c23f4c4a0400d801200340188009000a24f404080670012001449e96fb0102012c0268d7b12d202f400e849d00fa3ed47ae808f1261013e91c8990809b00240258005127a5bec05e80bb0e2e25a4b7d807f00f201f403d809f19ee3b2470a896511c6076c776404b8012001449e8081256223ea018c587129d003600a8009001a5bec05e80af00fe01e42a38031126224b4334846108c6086200ac009001a5bec9588015001100c64c886c7132d00be004802f000622ec4a783f311d900be8ab8008802b255428286cb131d0036004800512790026006802f0012251c0178009072e0034ab2804d242a5e641618425082600d41dd8151023d003601787650b0a002400183ab077a00c420c804b001a05e420d87590eae4854bcc816504c6104c02a907d006a2bd400a964903f642646e081570f7e202c1fb400d801200bc018800d0096000c022804e801b002401780310096104c01a87650cfe0034439836f2b7d013e14580ab1135012e1cb800307760a2c14d80ab0a6100c6017800900060014026841b0eb2) (ReplayFast.packedGroup 6 0x4d4c9b480350c2207ac20f943901460284a6b867681470484c0e867c814300d46f0861109fa11d430394df050e038204ac6df0211021e00591f0809b122c6754015812a005407b80a10bd6184400a80f7014202542f885eb0c1e184c9f191b3009a001404380230042004432d8ad52e0244bc33b8413082a1024847891912a61ca439188330df21d9a043c01501ee028404a85eb0c1e184c2f893e3009a021c001808112a61ca4391883306d2173ca3980a31abe0092043c0dd002a02548d980f7014217ac00280bd0a7e030404381128183459c85540bd81ba193a04ad3ed0129028e33f86770cb63c82026c04d013d02862ac920c809b005402680f722d2105c06e8ca50c22378429b87f3037d025607b80dd009a547ca1b864a80ff3c840704049824e0d92021c39106e9005603f8049009a03dc26c809500860054040861d2dce04bc0508729018220ca050c04901ee013426c809500860054040812f0c3618740608952802b1874b738db301ba013420b841d0c9e20cc03b80148087027c04a80490142033402140a1814602f431b4043a8e6013407b80810086000c06e821b0442087c20f84110e7e028433b40cd809251cc02680810086025400180dd2d3a2b5432791190172086c11080db083d028606681a30225025602494730006013430c86150c2e027c0408043012a1ca4391853f0142032c37c80d7078a073c0b3820081af012407b804d0102534c0268126814303dc30b809f009a012404080950e524d5426c80c0812b012402680f70c2e027c04086150c3213644a980a1018101260348049021a037404a80e1006a08dc0518729043e3862051d5872232207a024c04d021a001c02486170c2a443c29f80f7021a001c02680490c2a028c32d849701ae459cb90867e81af035c33a8a5a81af1284a6940a38a7e04340038617013e186402680490c2a037433c916701461c8c09e8697029d028e33c961b01460ee40d4809480931d8498b86571bce03dc024920915aa0002024c0490cae11ec9069517211e584406b410d809a04320a7c0f70c2e013426c80e1029e420c2cb859901a619e41da8742829f1a8c63083651ba904f60268076822f517c39040f781ba47fa078c10500d10376026807f0c8a04344b040c180ee2404473899112b61e644bd407f800a01fa051c0a3018245e40e7407f8c8e0134093807e81b3041407040d58e9e1d5467840c38cb619f203fc53900fd022e002984c80ff0abc633404d809a2e4c02685390cb201fcb84808a80ff01fc078804d0cb214e4b4296fb209e000c33b8f650e4208e42368277027a107c109820f0d76036a045c1ff009901fe8ff804daf520132034c41901c10136034865923a22624026807f0d8648bc9f5840701861d0c028808a81873e2c906407f80d21c8cb7d87290a7e0c1c32c97110cee030c946963501ee2dea034c0690cb2474433b80c3251a40c40538147095260dc99c8005227501a6b5291fb23a2402438f86f1009a196433b914910dd013632c96fb009a01a403f80d523f65e24378871f2be2254c8b8811281ab196403f965700d25bec06c967f03922cd420a80d512a606c206cd62d0a6e31fa03fc0690cb2235c03f89e92c5a1964b7d967f0392102c4c3407f93120014034804d0cb25bec36191fb2f120c5c4f483071dce1ca433b920d2be2351430c8ff702c64002034c0ad013e0804026c41323a20a5cb0986592df6226c056843d018501061218112807b091c0a3400b8826105c070803d0826105400584cd01b21e3c034814f28aa0592005c11700fe5b4c01e8415082601340a78d95098a002c05180dd0aaa010402484fd0a7a061c0b3c42d1455028e12e804280ff045c20a804d001600f4209814f045604f429a807f0ab25154bc080a32cc204ec45381270319059603f93b309e9045e01e8415082601340a78c8b05a604f403fd3b3081a13ea026c04d09ce50e40ac404d882a00f414380431cf60a5403f87410ace157c2f296d309fe407c24a8411045607a46fa8d7b0ef6049c026407f9cf600f414a93e310ea05640e585f1082213141108953198a391201ec03d0f1e00f403f807b039621ca03fc03d000a104c6e786790cfe1cf403f85f129ae1c8203fd13b227900f601e80d900fe104c07040d9899a3744bf797af0d82045c0e486f3060e395c3d2407f882a01fc20b80d92dce524c09e8e570017002c4608cfe827b2dbc39440d980fe105401e8417045607a406c838106f2082c72b8535039204f42f787f12f15036620a803d082e01fc11581e90e461ca406c813d119e395a09ec1c928de3a7206cc53d105a0dac2f781c91cad01fe01e841300fe13142648c8b0bce037406c800f074a526406d813d044213ba06ecc8b00fe1cec208822112a6037409e872281b3104c64584c500fe105406c80dd1702061a0b0c19f022503767228953141d0366a20841319165b4c20a8743073e061a051c62700fb5b9c722403d8816105401e84cd00860c4c1358269003e4104262807d01b25b4c0b080a3082651b429c967f0c262e4c3d783312dda254c07384fd22c6581c2218177024e03746b7827f14f905863138e572eca1c82051c415007a133426480d9008613140518729221e09ac134800f082a41040b088570c6a039c715823109f9058620a8221043e5b840c340a3882a)))) (q (q (ReplayFast.packedGroup 6 0x19dc874803d006a230403f806d897e037a022c045006a518a023caa915722a9454c8cf519f22ab201ec03d13024fb4377827d002a46042388971019e01bc13e8981012e490c1b1933902ae45da01ec6590cee5bec377803513024fb413e8659021e011c8e8806d221a3c84225814526e600f402880d1020248140b4895305da069c10980aa821f26049f680990dde260432c96fb23a219dc39080d1007a014479084ed0a1a0d1c4a9821d0155034633b8ff50e4102f601a811080d3000c0884065833e017202cc3ab020d00ee02c810f0af900e609181830765005e168800500ca0d8406880692092104c00b803b07d2106401c87410e76162405e882a8073034420c82d100ca001401c82cb00760fa400b836100d2412420982c7017b0da4b6e8c6b18de39b45f68af51e9e319a01cc0d1000a0194034841300760fa412d83bb1cda019412d80bd01a21064034800505a241240a7801700760fa401c8d7c817b034420c841b00d2001403282d12092053c1b0803b07d2432cb228af51b820f046f6814f05a2001403283611e820b7c77c408dadba3182034c2d10131019600b803b011a0b6416a83bf00d2053403280bd20123d8a032c017011a0b5401d83bf00d20534168800502ba01948bc415d811a00ec0a7801705aa0efc034814d24c60b448b3814f011a498c0778d65015e0b6401d83c31cfe087400b82d5077e01a40a682ab07d200148af8f7718c212943b08edf1eda4b44ad0414f802e01a41688384829b0b447188d6f1e120d74844406985a201a2046c2d101c200d401d83e9000a104c21e8e6d1e49005e00b803b07d23164068803b07d210641024065806a412200bc03b07d206445b1841900760fa457a801723a2520200bc03b07d22bd44a78035029a0b440028065011a1e6c0a7881902be104c21e8016829f39ec9e2408d85160a6c32b83b51265019601d83e915ea0b44032808d29010196168814f00760fa4002879b18c20b440328458829b00ec1f4805c807700ec068c2d101c100ee01d82d102ba106c002814d002a015407c816480770b440ae81950eda0014020811303262ecc08a80e1024e2eac04f80550cb2172c56592b911261b640b883eb0076013c421818f01a2053a0cac2d102ba038401a80da8327064c168800501c2057402a80f883270b4408a804102b9064616880d6831f00145d483e918850636377803c831700d406641878eee1af20bfc511048905e612b80151309055e13e89810806025a047c28f01d5016e02d811280e717dc7ef85510eaa122c2d98d1e80cf59e40894041808200d4050817f000a00d4019811300ce04448308107024e023c20e81670daa122c09e906b02c60332033c66b0b9600d400281270ad61b54233878b027a041cbf980cd17ba4c8c41b889320e601d4469817e8083010403381110f16041c0028067024e036c020811101421704367815b0dae1b5495c813d111620c408e80cd02e6001c005973e80cf001420d803280830014019841b000a00cc089906101b6049c35581790142041c2da85ff28f64ae436d889310be010434f813d23ce019c06681e902ad019e2da92b91126217c2ff869f111220eca3d889d06ae1d1c8c480672ba641fc24384c0808316d495c889310be222441d888b108e51ec2ff889d06ae1d1c2a585590082063c2c580cd0a16440481d8073244506060058a8882ff1b3c0ad417d8daa04f20bdc03501410436085810d172105de33e828f01c105d6019810a812b3f946c394150af9017e4258254807f1b44367803f00be14ac2d9809506a6108c0028bca807f05ec0ba805f007e1db42c2863918c2197c0bb84cd03c60e1c36d87390e8215646d194ef0a4204220bbc5ff02fa216c0bb417d807e211c36795cf19f9017e0bd803f0bfe05f421180050a5616cc04a81090c7e1b6c42d88472b9e017c5e3417d8b6614ac1a9417b807e1c6431c8c890b660d4c2118005177900fe2ff803e82ef14ac2d9863e82eb16cc0ba40dfa2d2107a039c0df00e50216005981b010a11c40438481259a5e020bac52b076d021e0438e90829b00140a640678e96019a0b8c005035d05be00287c2817702ec3d141698a2e1a6a01dc0050075059e00290b682cb001425b4037800a00da0b1c00b0ff9053e00285148293001469b413d800a4562097c0052ac1048600294c6821b00149be40fd800a4dea06ac74901a903de958847281bb4ac473140db800a03f202ec00500b9035e0029504819b00149ab40c1800a47da05ecd8f05ba3c92051c28f020a128201ec03d23a102860028b408083063c1e0889c80434344358800500420104051804101420082051c213006a1fbc30887530e7217ac9cf8c8b087603240898c8b0e1208fc54940a19bc21bec66381128083008430887810f061ce437d86fd273e01041e540218042028402086110f061e0439c939f041e37841a881928143378430880a112f2191a050c7530e724e7c92187530e6e00d401086bf024e06cc5cb40218c2200842f785eb041e1ce43c084052281008630880a10ea61e0c39c939f2486051c0898021080a2822010c23f006a032421985b70042135c06c841e8143005428c80a10e22044c121823b0f39028628c81490e0e00d439c939f0142107420a85b70042036426b40a18a32052439c939f0e0e1cdc39d8369002a) (q (ReplayFast.packedGroup 6 0x192c021c5f5026a20f442391911885009e009800d009a1bbca36800d00421d743ad8013009a1cdc37786bd2b4a1d7c0538fe1004e2b0c63080bd18e611e42458f27206e3e7c341882f2916010c36a8bbc809b4a6c3ae80bd0eb63184013816b0b5a54ca021cbcd0086338a009c75f024e1d6c630801301560034010875d158602f4026806500e2048c62c8021024e119c75b86c9105e522c5d840658ebe049c0098206809b049c01a88b51721004e009800d002a00a601a815a802700d40098029009a2d8c006875d00422b0c3ad8c610ebe00d403280d915b1019632a8745072221fc43680d9056a2c6a026c75f006a2ec45af8b3f020a0f8455c402982f20032009c0950ebe2ed43ae908d0eb63184249800d0eb61d741c88021158631843a2848b016a21f2006c00d0052004c3688035027900a600680410ebe049c01a8029007b00d40854013801a010401a810b001a1d7c0098127006a00a6042815a802705ec3af800d024e027401a875d02de08540c5400d80fe1d7c3ad875d0e6e1ce4052800d0052080c04e803d00e601f4363871927c6318468a8ceb1a420694026852b0236004c7d785f508c2151c9ec85eb0bda19f407784c9248e3c84b54806480fb1b3c01e4073807a0034014809d079900f601a8111014a0034014803d0e724f8c04e82030eb6318432a80ab1a660564684807c807b025401e8391001a00a404e807f0eba1d1439b807319d6182c230867708ce3482039c095007a0034014809d014a01fc3ae87450e6e1b24366839100e61534305955b08c220dc33b8573040e048c038407399c65b0458d4029805200f63af8bb48053313c05e8029004e02943ad8c610e6e01cc33b803d08c202bc05ac65518cd02be2a68095072201fc3a292aa80e7009c014875b18c201fc3ae873704ae1bbc35e95a508f231cc21b40298eba38140148ccb079a00a463b8ccb0a5201fc3ad875d17c6360c0794029804e01cc01480af00fe153404a83910eb631843af875d0e8a4aacac685411912545c7d798490d0a3ce2057c02900fe009c039854d012a0e443ad875d0e8a31842a08c892b1a3ebc0fe804c8053029439b802880e7029439b8461005300a405840278eba00d4083400d8eba02543ad8c6100fe1d7c3a2800d004e02bc0398d0f0d923452057cac3018632aa039c75b18c2003401380ab00e61d7c5e686c917a902ae32986551a4101ce04a8391004e1d74561875b18c2556c41b81b919624e8c67e4027801a009a034c4610ced009e3ae8ac3012a02943ad8c6100fe1d7c3a28737004e01cc33b818900d211842b8882f2a662f148e38cea804f2b0c0138cdb1792345424583912501009e01386c719d5009e29586c71992009c68240739a66345c5eb8ced1a0e19541c881b8801b02943ad8c6100fe1d7439b800d0156360c01e8ced1a0e345c24587370bee01cc25c81871f6500f6b60803c815700343ae80950eb631843af80af1a2e2f5c6768d250156341a057c0af0eba2b0c04a875b18c201fc3af87450e6e1bbc05386bd1fc212e4ad280c3091603047988fb7179202d468740c3978a338c1c881ac8183122c039905d1e6233f45e380b58d06119c1c892aa815f02543ad8c610ebe1d7460d8cab178232c466080ab8722170a006c75d012a1d6c630807f0ebe02ac60d8cab178232c41c8800d0b863302006cc1b195632c42fb871917c6360c2958fb3001a3eba055c75d006a041c03f875b18c205ec62185f70235027639b87391a7e1ddc8fc4095806a2d8a042c6ef007a089c0c6407f8eba53ba03dc035016a442a025d7970af500de3c0851f0efd00be01a807b006e01ec03c86592e2200bc36d8005002a00d400b8a6b15161b642e58a8321223fa402585fb030101ee00b8a9480f300140b6406f81020382036c7230efe376c3be40478222000c00b8a84808b025c06588b30e460d743bf403184361042017c1170e45000601e8085000257d49b488c7007a00540008005024e0214afa9369005e02bc4bd89911306256c2a184bb0a4a3ef2017c001000a01bc4698031008a0264a3996e7005e0e0439480ef12dd011623780c2806300042ab806f006a40740189179008a2374908403191a60014b738ad5005e0e047418728805f57d485e862901960874b6f877c800301e4042806f007a005456a95e5287a02bc01785590be2156401a92311b0e15f403681ef00020502017c0790e52021400a95e501de1c8c37a86db00de00f4017867909421cf417c8143013a31840a180470eaa2a92017c01500f21ca4042802f2bca03bc05980af00de2b5404c969d28e6205c03d87430cea00c203dc87910ea450203cc085007a2b54037809709ae00d403f807900f623042ac85f123c60254000cad513a6197433b80010cf101fe04880ab010a030403f81f881830ccc07392870cfd01fe01e806f010a025c56a84d700f2105c150857c80f300d401e808515aa01bc04b84d7015601e403d85590be24874036841f081211dc64d81d280f7021400a806f012e17e439086f5007a01dc6308035000a01fa03cc07b00f223040fc80c111a902ae00a806f012e017c05c88c112ca093c20b811e812f1bec7209192810b00f401a895701ba021420f406f807a1cdc874806f0eb61d7c0938c610eba005401a807f8142041c0248073019901be39b8ad50cf2) (ReplayFast.packedGroup 6 0x22cc48d95e122a61df4a1a80dd001a37541698048810335ec01a8ea680c70bdc04c4013810202b4072801300c61cdc0f2406382c6008405380632ca20c6c00c8e2480c71bbc35e8163031a008403197a725a60032031c0a7062a1bbc35e81630fea1de407f96928027039404080ad0dde004c371872b0e6e029c35e806300465f344ae84d50e4e1fac063925480c7008418d9043204e1faa009c0e5010202b404c86ef004200d408c80130e4e0de4129800d083e02442be401381ca020405685fd0972046402e818d005e38d401080350a4214f47fa841f00261d74bdb8253011202ec2fa873f0cce039c2c091e7025a018a073c6d7013a0294b9b91f48027039404080ad023200842bd801304a6409c04440e5810202b404c837d00a102a636a808a8103020436680948103026404080de80ef0e4c1c88076809700cc7f080a70e6e199c16740338132234c71a803306fa43da019c6f50e450086010804b006602a2025c6ef009602a4875841524ca1f6c1bb8a08815302a4058404b8dde008407287c900965cacbd3872b08063272025c0210095039600981e481bf1b2401740a9802a1b54017404b81521cdc02586bc806751c48ff924d0fb607dc0724009801200ca030c00900c103760048c6081b700246444071801201c2068c0091cd9033e0048788819b0024a5540cb8012253a061c00917ed03060048bec817b002463540b7801231da05ac00918f902c60048c12815f00245b140ad8012319a055c009176902960048b12814700245a1409d80122cba04ac00915e9023e0048b46811b0024637408580123282041c0091a3501fe0048bf080fb0024570407b80122ff203bc009174101d60048bf480e7002456c406980122942033c00914cd016e0048a9880ab002458d404f80122a52026c0091c76056a021c55900b90106bf8805c80130014004403d8bd60172019c41d1ac100be08a800302190076011801d1e0d009e52b92e6801300bc0198009002a019c02a80330012044c040802701ba049c01e83e5008100f60198009002a00bc02a8081004e00045ac811301ba13dc56a96fb0cb24604790846100b604945e988911126209442f816700e63f6c34f8a5d0bea057c2d34027807a036c0238033005e002402a8081007a010c0138b5f2302118400a91d100b62f4c4448fe7111620c432c8b59009e15c402e854b241e01cc36c8abc808700f406d8033001200f404f83e5005e4ae444588011062049c0238043016e4742013c6ab024d0026093802f0012056c36880728013015401980f70066009c06d803300aa00bc00485c5025100263a3876b111620c4004815b009a056c3a3876b111620c400483e501f10026b7d800900ba460423093230251019e2e580a080b71964b5286ed0446564a02ac0eb005f00cc017800302ca005c01980550c5501065d186d9159500ce034803300b6019c034804100b600840198127008e171406d86d500e6105c0b986d7083a5cfa039c08b000605c202dc06900ba016c01e80470b8a047441b88932572036a02dc0690082016c01940698216000c08a40658b426122030c6db0dc2023202ec0cd0006005c5444059878254e2017c055000600ba029c41900dd010e51c8123169100f603b804300a6009e0138035007a028408880750b8241cc194888b10621704042803502b64c8c3689035025e022cbf9816e807b004c01e80770dfe47ec3e28d6b0cae00d4070930b24e2379c14a845520361a8412e821080a700d400281748087105c01a80270082042c0218027000a049c009841d00a61f7cbf9806104962f0c230854b29de1dac44588310ae2011a029c013000a010c20e81272df619642508e0309a613440298f21050e3424adb807b00b229a40c24059806a049cb7d81470e0e1e7404188b129c9014e01a80ea808710740138041006a042c0138005024e00d405081110b8200d409791810d4211845058074807b009c020803c804f009c20e804300a600a2021c00500a61b4c01a80431579014e0138013000a5cac0108127015a1bbcbd387c90efa327430e8131082e014a013c027006a00140888127006623f40858c970cb2041c0348668804f00d4002813d0066017408540138ebe0164009841d006600d408580a301c1004e0068027006a004c032801504cd0196013803500262d6c36a8b5080b3003401a802700262db402c8b9100bb0054368815a80b3009c01a80e90027009c04a800d002623f4013875f0e6e00d402c805d0dde14e435e90eb098e01940198113047e0384a71895280cb00d45ad405d82a2056a02cc00d004e00d400a815b01c2028c026c6d31579010e1f28058804f00d43af800d004e013402183e5002a016607c815a808701340218027006a0414075404d804e1d7c02680270ebe03f41f287ac809b107401980fc8087010c013803502fa042a021c027001a005401a875f0942023c1f28290804f004c01391d1001a009c00a804301320a3c058404380ba003400980272df6010c3bb87050e0e0134032864a809b003400980430e0e009cb7d8b711105010e0068027002600848fd80431fea4602021c75d00b2009c00991fb09721cdc35f800d0eb6318405e8021009a0d8c0218782809b004c01391fb098e5bec006804d00cb08ec850404d8026009c8fd84b9001a00843ad8c61017a))) (q (ReplayFast.packedGroup 6 0x3c23780ed002e4744006401781b61504004876d000e000c009c0cd01c621ec7e3400f800e04dc000812b120605dc002400b800a000401180068013000400280070012002c9588022801700d4042400989be00d40464005810e02640588001000e03dc0704001801200bc00080c1082a002a000c007000600040438107029200141fc80d1001e1654034400f87f2001c02181130afa04ac0448087005e02a402d801a8003000401786cf017900360218044800f00640038017001a02f4029802f0daa004a006c017012a1b640094007804a02bc00f8021000e0fe4007800501a20074006802f0d9202b405081112b86107423380692b9201ac9a0882f0156041c7f392a10081009620c8020803f003c046401d803a003401786c9015a2f7429c91ff022607843904007803a003c006802f0d9202b400f80210c02105400380dd28da01d4061865301aa122c36d84670b5a40d443586888043003404b401f801e003401786d700ba0294047973700fa0274233803900aa153481a85ff105e00147f3883b00e60164873401d801a007c2e3400f803200a2006c027000a003c01c8021001a007403c400d801e00e40128001087a034401580770042005403c8fd10cb24bdc6d380dd0cf219dc023826f2c2601943438461001a12e493a88a1108e4f1c090402b810e02ba00ec6590039009e003800e8043008420d80ae804310741d580210099003e00780ad0d9a009c015806f012900ae20c8094804f003c05686cd0032007c0514025803202f2007c019017a5bec000801529de003c0ac8025002a000402d8063004e0202012c06701c63f3200fc0190832056a00cc6d1003e02dc04f8019004a1b4405a8035010a18e436380ad0e3200ac03080db006100ae3688035010a1b1c0568719062201ec01f8070804b001c04f401f8d9e00bc078809e80331c6400c841d0836013200cc6d30032025200ec01d003d006600c8419015d006602b802500320482012c3ab00fd0066367802f082a0eac36380ad019e1c6400c80250a9e00140a480d700d20344938918102460374230802c804b19649c9805b006647ec361830f009e00ac7448037004900ae013804b007a00ac0498330809f013c02f80270049015e1d586cf005e036401a404580ae0112044ce8900bd00a6000802880bb10540604035800200d4044404580be547c02e4039882e024401c8015012d00e600280ab01360eac04a80390db2022a01cc09b075601a404a80e1000604441c880450d9a02b436b802f23a2570c1378038808b007402286cd01590116065805b00be01140ac80968123027c048809a813f1b4c04a409b882602ba04cc6d90129000e0038003012f002c0174003a412044c8cb846f025604e40018005012e3a9c790409782720382001c00301a619e202bc1031d121da40a540038006105c8e880ad000a000c02b81392f1a1b2c0454057820258f440487e90826031402b814108ee5db491291ca8007001c04b80030226418420f4097812e04fc09b961e812f001474f81011c4d02461d5815a8113056c03fc6d1011501ee03f86d100f5004e009808a810f000c00740838a3202fa027c037009e017a040c13b007901b6021857c80cf033407d8082803f016c97a805f007a007cb3440638de201448fd405d8bda017202fc5f100b9016e266805c80a3134402e404f89a60172025c1c700b90126309805c808b072c02e40378aca0172013c56700b900762af805c8023009c008801c8067032421f40318b560422011d6f91bb2044a010c001013d00661d581108027000c02d400f802e013a006c067199a0a8a005c6d70129000600080050025000620a802100161f1c007800d0002427a007c00b0f8e003c39f80990e5200641768679005e006e36480ac803300840058417012e1ca400c896500bd006604c800b0e520e040198019001e1d0473083a7074a105c01a82f5003605848648ea70089006e01a833500024d2a007c09900161f1c0078359003200d404b87291d4e0e044a9801b086a00c2007c09928e6002c3948099006a0e0400780a9005d003e007800b0f8e105c04d80350046021c27c401b8efa1e0421a88b28033002c3e380330ebe3d7c6bd8431073e50d401b8b810e52254c00c801f05f64104bb097710bca055200cc75f086200dc00587c7286a2e046bd872912a63d7c01982c905f5002e002800b0066012c00c9585059e0e9400d843512765d8200dc033059e006c166870f1b2e011200cc00b009602b420a8021001a000406f400b882a012400c800b086a02cc06280b90e3e01b43c1873b02fe10440a98051239a0bd2028c00b086a1c7c3c180b900da1cec05980c502fe10440a98021001a000439c8019006a0c641aa82f48033002c21a90b90166031405c8033004200d4024871f00da1e0c39d800d0bea05fc3138411000201740a982ed00a21eec7fa801880a300bc06e92eb00463fe405081070aa202bc2d9848b260a0eb4786404980a2002c056804901be031405c809928e6056418e81c48093002c010953480331ce42bd800c8017008402480c90dfa5614219875d0f0618bc00580188093012402887bb01ea246a024c049010203d40314081815a020472b80210066037401a88b3123657848a98dd50efa0034169805d0976022a024c0210102395c019803501de) (q (ReplayFast.packedGroup 2 0x2c0038001000a002432c800301960054008811300760a241b6830f0d86020c028806d270607cc024834311d6595c428864e8017001c7408000801300040018015017a1b1c05640038196001420c8113000a000402980090eda002c00380030a82036c006801300d900360058005082a000400381330256) (ReplayFast.packedGroup 0 0x1420c8005083a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41030 : (runProg 6 (evenMask 217) (s41030,get4 s41030 0) p41030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h64 h94 h96 h100 h108 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u124 := (R (R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122) u128 128)
  have good : Claims4 f s41030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z713 7),Z4869,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5586 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2409,(R (R Z6990 u52 52) u116 116),Z2409,Z2409⟩⟩,⟨⟨Z247,Z3837,Z247,Z247⟩,⟨Z888,(R Z5113 u124 124),Z888,Z888⟩,⟨Z1763,Z5728,Z1763,Z1763⟩,⟨Z2613,Z7258,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z415 65),(R Z4248 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1044,Z5264,Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z5828,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2863,(R Z7518 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u28 Z552 28),(R Z4666 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1227,Z5390,Z1227,Z1227⟩,⟨(R (R Z2187 u110 110) u122 122),Z6832,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7775,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z751 71),(R (R Z4924 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,(R (R Z5613 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2439,Z7055,Z2439,Z2439⟩⟩,⟨⟨Z297,Z3882,Z297,Z297⟩,⟨Z913,Z5158,Z913,Z913⟩,⟨(R u36 Z1820 36),(R Z5752 u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2661 u116 116),Z7298,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z457,(R (R Z4425 u32 32) u96 96),Z457,Z457⟩,⟨Z1074,Z5288,Z1074,Z1074⟩,⟨Z2030,(R Z5858 u124 124),Z2030,Z2030⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7598,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z594 u108 108),Z4742,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u121 Z1276 121),(R Z5429 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2237 u108 108),(R (R Z6867 u52 52) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3373,(R Z7804 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z799,(R (R Z4981 u32 32) u96 96),Z799,Z799⟩,⟨(R Z1603 u96 96),(R (R Z5629 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7091 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4012,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z954,Z5199,Z954,Z954⟩,⟨Z1894,(R Z5777 u124 124),Z1894,Z1894⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7381 u52 52) u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z487,(R (R Z4452 u32 32) u96 96),Z487,Z487⟩,⟨(R u94 Z1119 94),Z5309,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2077 u100 100),Z6717,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2963 121),Z7634,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z632,Z4777,Z632,Z632⟩,⟨(R u28 Z1347 28),(R Z5471 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2254,Z6903,Z2254,Z2254⟩,⟨Z3430,(R (R (R Z7838 u52 52) u108 108) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z162,Z3763,Z162,Z162⟩,⟨(R u65 Z847 65),Z5044,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R (R (R Z5645 u32 32) u96 96) u124 124),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z7179,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4102,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z982,(R Z5233 u124 124),Z982,Z982⟩,⟨Z1925,Z5804,Z1925,Z1925⟩,⟨Z2830,(R Z7464 u108 108),Z2830,Z2830⟩⟩,⟨⟨Z525,Z4560,Z525,Z525⟩,⟨(R u71 Z1167 71),(R (R Z5349 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z6785,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),(R Z7701 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4829 u32 32) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u28 Z1396 28),(R (R Z5513 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2321 u61 61),Z6934,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z722 7),Z4879,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u94 Z1479 94),(R (R Z5601 u32 32) u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2420,(R Z7012 u108 108),Z2420,Z2420⟩⟩,⟨⟨Z270,Z3858,Z270,Z270⟩,⟨Z897,(R (R Z5119 u32 32) u96 96),Z897,Z897⟩,⟨(R u36 Z1771 36),(R Z5736 u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2634 u52 52),Z7266,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u65 Z424 65),Z4274,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1050,Z5268,Z1050,Z1050⟩,⟨(R u7 Z1993 7),Z5836,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2868,(R (R Z7537 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u28 Z558 28),Z4680,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1232 u96 96),(R Z5401 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2204,Z6838,Z2204,Z2204⟩,⟨Z3319,(R (R Z7785 u52 52) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z762,Z4931,Z762,Z762⟩,⟨(R Z1574 u32 32),(R (R Z5617 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2444,Z7061,Z2444,Z2444⟩⟩,⟨⟨(R u7 Z314 7),Z3974,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z917,(R Z5170 u124 124),Z917,Z917⟩,⟨(R u36 Z1827 36),Z5757,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2665,(R Z7303 u108 108),Z2665,Z2665⟩⟩,⟨⟨Z469,(R (R Z4430 u32 32) u96 96),Z469,Z469⟩,⟨Z1079,Z5292,Z1079,Z1079⟩,⟨Z2044,Z5863,Z2044,Z2044⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7607,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4749 u124 124),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1282,(R (R Z5435 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2241,(R Z6878 u108 108),Z2241,Z2241⟩,⟨Z3382,(R (R (R Z7813 u52 52) u108 108) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z807 u96 96),(R (R Z4985 u32 32) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u1 Z1666 1),(R (R Z5633 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7137,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4020,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z966,(R Z5206 u124 124),Z966,Z966⟩,⟨Z1902,(R Z5784 u124 124),Z1902,Z1902⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R (R Z7393 u52 52) u108 108) u116 116),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z491,(R (R (R Z4461 u32 32) u96 96) u124 124),Z491,Z491⟩,⟨(R u7 Z1135 7),(R (R Z5314 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u100 100),Z6731,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3020 57),Z7655,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z641,Z4783,Z641,Z641⟩,⟨Z1379,(R Z5492 u124 124),Z1379,Z1379⟩,⟨Z2258,Z6911,Z2258,Z2258⟩,⟨Z3452,(R (R (R Z7844 u52 52) u108 108) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z188,Z3780,Z188,Z188⟩,⟨(R u65 Z854 65),Z5058,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1727 36),(R (R Z5649 u32 32) u96 96),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2556,Z7202,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z364 71),Z4124,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z999,(R (R Z5239 u32 32) u96 96),Z999,Z999⟩,⟨(R u54 Z1934 54),Z5810,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2843,(R Z7479 u108 108),Z2843,Z2843⟩⟩,⟨⟨Z532,(R Z4584 u124 124),Z532,Z532⟩,⟨(R u71 Z1174 71),Z5369,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2131,Z6794,Z2131,Z2131⟩,⟨(R u28 Z3081 28),Z7713,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z680,(R (R Z4833 u32 32) u96 96),Z680,Z680⟩,⟨(R u28 Z1403 28),(R (R Z5517 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2339,Z6940,Z2339,Z2339⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z736 71),Z4890,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1499 u125 125),(R (R Z5605 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2430,(R Z7027 u108 108),Z2430,Z2430⟩⟩,⟨⟨Z288,Z3862,Z288,Z288⟩,⟨Z904,(R (R Z5123 u32 32) u96 96),Z904,Z904⟩,⟨Z1805,Z5742,Z1805,Z1805⟩,⟨Z2651,Z7278,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4317 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1058,Z5274,Z1058,Z1058⟩,⟨(R u71 Z2012 71),Z5842,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2874,(R Z7557 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z564,(R Z4716 u124 124),Z564,Z564⟩,⟨(R u57 Z1239 57),(R Z5406 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,Z6855,Z2214,Z2214⟩,⟨Z3326,(R Z7791 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z779 u32 32),Z4936,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1592,(R (R Z5621 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2450,Z7069,Z2450,Z2450⟩⟩,⟨⟨(R u71 Z319 71),Z3988,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z941,Z5180,Z941,Z941⟩,⟨(R u36 Z1836 36),(R Z5766 u124 124),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u54 Z2726 54),(R Z7349 u108 108),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z477,(R (R Z4436 u32 32) u96 96),Z477,Z477⟩,⟨(R u94 Z1104 94),Z5297,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2054,(R Z5868 u124 124),Z2054,Z2054⟩,⟨(R u57 Z2945 57),(R Z7614 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z605,Z4759,Z605,Z605⟩,⟨(R u28 Z1302 28),(R (R Z5439 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2246,(R (R Z6883 u52 52) u116 116),Z2246,Z2246⟩,⟨Z3388,(R (R Z7825 u52 52) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3753,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z814 1),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R (R Z5637 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z7154 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z336 7),Z4056,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z970,Z5214,Z970,Z970⟩,⟨Z1911,Z5793,Z1911,Z1911⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z7419 u108 108),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z514,(R (R Z4466 u32 32) u96 96),Z514,Z514⟩,⟨(R u7 Z1143 7),(R (R Z5341 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z6748,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3030 57),(R (R Z7665 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z649,Z4795,Z649,Z649⟩,⟨Z1386,Z5500,Z1386,Z1386⟩,⟨(R u36 Z2262 36),Z6920,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3469,(R (R (R Z7851 u52 52) u108 108) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z873,Z5067,Z873,Z873⟩,⟨Z1755,Z5709,Z1755,Z1755⟩,⟨(R u54 Z2579 54),(R Z7211 u108 108),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 Z368 71),Z4172,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5243 u32 32) u96 96),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1957,(R Z5816 u124 124),Z1957,Z1957⟩,⟨Z2854,(R (R Z7486 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨Z541,(R Z4614 u124 124),Z541,Z541⟩,⟨(R Z1203 u32 32),Z5375,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6810,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7723 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u94 Z686 94),(R (R Z4837 u32 32) u96 96),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u28 Z1410 28),(R Z5540 u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6957 u52 52) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3609,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z745 71),(R Z4899 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5609 u32 32) u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2434,(R (R Z7034 u52 52) u116 116),Z2434,Z2434⟩⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,⟨Z909,(R Z5146 u124 124),Z909,Z909⟩,⟨(R Z1815 u100 100),(R Z5748 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2657,(R Z7289 u108 108),Z2657,Z2657⟩⟩,⟨⟨Z446,(R (R Z4370 u32 32) u96 96),Z446,Z446⟩,⟨Z1067,Z5281,Z1067,Z1067⟩,⟨(R u71 Z2019 71),Z5851,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2878,(R (R Z7566 u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨Z574,(R Z4732 u124 124),Z574,Z574⟩,⟨(R u121 Z1268 121),(R Z5415 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,(R (R Z6861 u52 52) u116 116),Z2233,Z2233⟩,⟨Z3353,Z7798,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z788,(R (R Z4953 u32 32) u96 96),Z788,Z788⟩,⟨Z1598,(R (R Z5625 u32 32) u96 96),Z1598,Z1598⟩,⟨Z2454,Z7075,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3998 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z947,(R Z5188 u124 124),Z947,Z947⟩,⟨Z1871,(R Z5772 u124 124),Z1871,Z1871⟩,⟨Z2758,Z7367,Z2758,Z2758⟩⟩,⟨⟨Z482,(R (R Z4444 u32 32) u96 96),Z482,Z482⟩,⟨(R u94 Z1110 94),Z5302,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2070,(R Z5872 u124 124),Z2070,Z2070⟩,⟨(R u121 Z2956 121),(R Z7623 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z621,(R (R Z4771 u32 32) u96 96),Z621,Z621⟩,⟨(R u94 Z1331 94),Z5460,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u36 Z2250 36),Z6894,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3424,(R (R Z7830 u52 52) u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z827 1),Z5017,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),(R Z7167 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4070 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z975 28),(R Z5220 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1921,Z5799,Z1921,Z1921⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7453,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z519,Z4544,Z519,Z519⟩,⟨(R u71 Z1158 71),(R (R Z5345 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R Z6760 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),(R Z7674 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z653,Z4816,Z653,Z653⟩,⟨(R Z1390 u92 92),Z5507,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6926,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3473⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z882,(R Z5086 u124 124),Z882,Z882⟩,⟨(R Z1759 u100 100),Z5717,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7227,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z387,(R (R Z4204 u32 32) u96 96),Z387,Z387⟩,⟨(R (R Z1022 u92 92) u116 116),Z5258,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5822,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2858,Z7503,Z2858,Z2858⟩⟩,⟨⟨Z546,Z4624,Z546,Z546⟩,⟨Z1215,Z5382,Z1215,Z1215⟩,⟨Z2171,(R (R Z6816 u52 52) u116 116),Z2171,Z2171⟩,⟨Z3256,(R (R Z7732 u52 52) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R Z700 u110 110),Z4861,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1447,Z5574,Z1447,Z1447⟩,⟨Z2403,(R (R Z6980 u52 52) u116 116),Z2403,Z2403⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z716 7),(R Z4874 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1475 94),(R (R Z5598 u32 32) u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2413,Z7001,Z2413,Z2413⟩⟩,⟨⟨Z267,Z3839,Z267,Z267⟩,⟨Z891,(R (R Z5116 u32 32) u96 96),Z891,Z891⟩,⟨(R Z1764 u100 100),Z5729,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2626,(R Z7261 u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4262 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1046,Z5265,Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z5831,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2864,(R (R Z7520 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z553,(R Z4668 u124 124),Z553,Z553⟩,⟨(R Z1229 u96 96),Z5394,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6834,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7778 u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3654,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z754,Z4926,Z754,Z754⟩,⟨Z1566,(R (R Z5614 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2440,Z7056,Z2440,Z2440⟩⟩,⟨⟨Z298,Z3883,Z298,Z298⟩,⟨Z914,Z5162,Z914,Z914⟩,⟨(R u36 Z1822 36),Z5753,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2662 u116 116),Z7299,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z459,(R (R Z4427 u32 32) u96 96),Z459,Z459⟩,⟨Z1075,Z5289,Z1075,Z1075⟩,⟨(R u36 Z2035 36),Z5859,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7601 u108 108),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4744,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u121 Z1277 121),(R (R Z5432 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2238 u108 108),(R Z6870 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3375,(R Z7808 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z802,(R (R Z4982 u32 32) u96 96),Z802,Z802⟩,⟨(R Z1604 u96 96),(R (R (R Z5630 u32 32) u96 96) u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7103 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4014,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z958,Z5202,Z958,Z958⟩,⟨Z1898,Z5780,Z1898,Z1898⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7384 u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z488,(R (R Z4454 u32 32) u96 96),Z488,Z488⟩,⟨(R Z1125 u118 118),(R Z5310 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2078 u100 100),Z6719,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7639 u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z635,Z4778,Z635,Z635⟩,⟨(R u28 Z1349 28),Z5476,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2255,Z6905,Z2255,Z2255⟩,⟨Z3443,(R Z7839 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z179,Z3764,Z179,Z179⟩,⟨(R u65 Z849 65),(R Z5045 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1723 36),(R (R Z5646 u32 32) u96 96),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2548 121),(R Z7184 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4108,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z984 28),(R (R Z5236 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u54 Z1927 54),(R Z5805 u124 124),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2834,Z7469,Z2834,Z2834⟩⟩,⟨⟨Z526,Z4562,Z526,Z526⟩,⟨(R u71 Z1169 71),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z6786,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),(R (R Z7703 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4830 u32 32) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u28 Z1397 28),(R (R Z5514 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2332,Z6937,Z2332,Z2332⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3586,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z723 7),Z4882,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u94 Z1481 94),(R (R Z5602 u32 32) u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2423,(R Z7018 u108 108),Z2423,Z2423⟩⟩,⟨⟨Z271,Z3859,Z271,Z271⟩,⟨Z899,(R (R Z5120 u32 32) u96 96),Z899,Z899⟩,⟨(R u36 Z1773 36),Z5739,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2635 u52 52),Z7267,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u65 Z427 65),Z4276,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1053,Z5269,Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R Z5837 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2869,(R Z7548 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u28 Z560 28),(R Z4688 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1233 u96 96),Z5402,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2210,Z6848,Z2210,Z2210⟩,⟨Z3321,(R Z7787 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z769,Z4933,Z769,Z769⟩,⟨(R Z1578 u32 32),(R (R Z5618 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2446,Z7062,Z2446,Z2446⟩⟩,⟨⟨(R u7 Z316 7),Z3976,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z926,Z5175,Z926,Z926⟩,⟨(R u36 Z1829 36),(R Z5759 u124 124),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2719,(R Z7316 u108 108),Z2719,Z2719⟩⟩,⟨⟨Z470,(R (R Z4431 u32 32) u96 96),Z470,Z470⟩,⟨Z1082,Z5294,Z1082,Z1082⟩,⟨(R u36 Z2047 36),(R Z5864 u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z2939 57),(R Z7608 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,Z4750,Z599,Z599⟩,⟨Z1288,(R (R Z5436 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2243,(R (R (R Z6879 u52 52) u108 108) u116 116),Z2243,Z2243⟩,⟨Z3384,(R Z7814 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z87,Z3739,Z87,Z87⟩,⟨(R Z808 u96 96),(R (R Z4986 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u1 Z1672 1),(R (R Z5634 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7141 u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4036,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z967,(R (R Z5209 u32 32) u96 96),Z967,Z967⟩,⟨Z1903,(R Z5786 u124 124),Z1903,Z1903⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7394 u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z492,(R (R (R Z4462 u32 32) u96 96) u124 124),Z492,Z492⟩,⟨(R u7 Z1137 7),Z5320,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z6732,Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R Z7656 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z644,Z4785,Z644,Z644⟩,⟨Z1381,Z5495,Z1381,Z1381⟩,⟨(R u36 Z2259 36),Z6912,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3454,(R (R Z7846 u52 52) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3784,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u65 Z856 65),(R (R Z5060 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1743,Z1743⟩,⟨Z2560,Z7203,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4138 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1002,(R (R Z5240 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1937,(R Z5812 u124 124),Z1937,Z1937⟩,⟨Z2848,(R Z7483 u108 108),Z2848,Z2848⟩⟩,⟨⟨Z535,Z4590,Z535,Z535⟩,⟨(R u71 Z1175 71),Z5370,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6795,Z2136,Z2136⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7714 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4834 u32 32) u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u28 Z1404 28),(R (R Z5518 u32 32) u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6942 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z739 71),Z4891,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2431,(R Z7031 u108 108),Z2431,Z2431⟩⟩,⟨⟨Z289,Z3863,Z289,Z289⟩,⟨Z905,(R (R Z5124 u32 32) u96 96),Z905,Z905⟩,⟨Z1808,Z5744,Z1808,Z1808⟩,⟨Z2652,(R Z7279 u108 108),Z2652,Z2652⟩⟩,⟨⟨Z436,(R (R Z4318 u32 32) u96 96),Z436,Z436⟩,⟨Z1060,(R Z5275 u124 124),Z1060,Z1060⟩,⟨(R u71 Z2013 71),Z5846,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2875,(R Z7561 u108 108),Z2875,Z2875⟩⟩,⟨⟨(R u28 Z565 28),(R Z4721 u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u57 Z1242 57),Z5408,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,Z6856,Z2226,Z2226⟩,⟨Z3337,(R (R (R Z7792 u52 52) u108 108) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z780,(R (R Z4939 u32 32) u96 96),Z780,Z780⟩,⟨Z1594,(R (R Z5622 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2451,Z7070,Z2451,Z2451⟩⟩,⟨⟨(R u71 Z320 71),Z3990,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z942,(R Z5181 u124 124),Z942,Z942⟩,⟨(R (R u36 Z1839 36) u52 52),Z5767,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u54 Z2729 54),(R (R Z7351 u52 52) u116 116),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z479,(R (R Z4438 u32 32) u96 96),Z479,Z479⟩,⟨Z1105,Z5299,Z1105,Z1105⟩,⟨Z2058,(R Z5869 u124 124),Z2058,Z2058⟩,⟨(R u57 Z2947 57),Z7615,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z606,Z4761,Z606,Z606⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5440 u32 32) u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u36 Z2247 36),Z6888,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3390,(R Z7827 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z817 1),(R (R Z4990 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z7155,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4058,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z971,Z5215,Z971,Z971⟩,⟨Z1914,(R Z5794 u124 124),Z1914,Z1914⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z7430 u108 108),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z515,(R (R Z4468 u32 32) u96 96),Z515,Z515⟩,⟨(R u7 Z1146 7),(R (R Z5342 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),Z6749,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3031 57),Z7667,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z650,(R Z4797 u124 124),Z650,Z650⟩,⟨Z1387,Z5502,Z1387,Z1387⟩,⟨Z2295,Z6923,Z2295,Z2295⟩,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3820,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z875,Z5070,Z875,Z875⟩,⟨Z1756,Z5711,Z1756,Z1756⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7223 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),Z4176,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1019 u116 116),(R (R Z5244 u32 32) u96 96),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1963,Z5817,Z1963,Z1963⟩,⟨Z2855,Z7492,Z2855,Z2855⟩⟩,⟨⟨Z543,(R Z4616 u124 124),Z543,Z543⟩,⟨Z1205,Z5376,Z1205,Z1205⟩,⟨(R (R Z2159 u46 46) u58 58),Z6811,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7725 u52 52) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z689,Z4849,Z689,Z689⟩,⟨(R u28 Z1414 28),Z5545,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2347 u125 125),(R Z6967 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z746 71),(R (R Z4908 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5610 u32 32) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2435,Z7038,Z2435,Z2435⟩⟩,⟨⟨Z294,Z3875,Z294,Z294⟩,⟨Z910,Z5148,Z910,Z910⟩,⟨(R Z1816 u100 100),Z5749,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2658,(R (R Z7290 u52 52) u116 116),Z2658,Z2658⟩⟩,⟨⟨Z452,(R (R Z4372 u32 32) u96 96),Z452,Z452⟩,⟨Z1070,(R Z5283 u124 124),Z1070,Z1070⟩,⟨(R u71 Z2021 71),(R Z5852 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u54 Z2881 54),(R Z7584 u108 108),(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z577,Z4737,Z577,Z577⟩,⟨(R u121 Z1270 121),Z5416,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,Z6864,Z2234,Z2234⟩,⟨Z3355,(R Z7799 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z791,(R (R Z4966 u32 32) u96 96),Z791,Z791⟩,⟨(R Z1600 u96 96),(R (R Z5626 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2461,Z7076,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4000 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z948,(R Z5192 u124 124),Z948,Z948⟩,⟨Z1879,Z5773,Z1879,Z1879⟩,⟨Z2761,(R Z7373 u108 108),Z2761,Z2761⟩⟩,⟨⟨Z484,(R (R Z4446 u32 32) u96 96),Z484,Z484⟩,⟨(R u94 Z1113 94),(R Z5305 u124 124),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2071,Z6713,Z2071,Z2071⟩,⟨(R u121 Z2957 121),(R (R Z7625 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z625,Z4774,Z625,Z625⟩,⟨(R (R Z1338 u92 92) u122 122),Z5461,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u36 Z2251 36),Z6895,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3425,(R (R Z7832 u52 52) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z840 65),(R Z5019 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),(R (R (R Z7168 u52 52) u108 108) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4072 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z976,(R (R Z5222 u32 32) u96 96),Z976,Z976⟩,⟨Z1922,(R Z5800 u124 124),Z1922,Z1922⟩,⟨Z2825,(R Z7457 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z520,(R Z4548 u124 124),Z520,Z520⟩,⟨(R u71 Z1161 71),(R (R Z5346 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6761,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3055 121),(R Z7682 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z654,Z4822,Z654,Z654⟩,⟨(R Z1391 u92 92),(R (R Z5510 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6927,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z884,(R (R Z5089 u32 32) u96 96),Z884,Z884⟩,⟨(R Z1760 u100 100),Z5722,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7234 u108 108),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z4232,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1023,Z5259,Z1023,Z1023⟩,⟨(R (R Z1975 u110 110) u118 118),Z5825,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2859,(R Z7508 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z547,(R Z4644 u124 124),Z547,Z547⟩,⟨Z1220,Z5383,Z1220,Z1220⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6818,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3257,Z7769,Z3257,Z3257⟩⟩,⟨⟨Z705,Z4864,Z705,Z705⟩,⟨Z1461,(R Z5575 u124 124),Z1461,Z1461⟩,⟨Z2404,Z6983,Z2404,Z2404⟩,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z719 7),Z4875,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1476 94),(R (R Z5599 u32 32) u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2415,(R Z7005 u108 108),Z2415,Z2415⟩⟩,⟨⟨Z268,Z3840,Z268,Z268⟩,⟨Z892,(R (R Z5117 u32 32) u96 96),Z892,Z892⟩,⟨Z1765,(R Z5730 u124 124),Z1765,Z1765⟩,⟨Z2629,Z7262,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4264 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1047,(R Z5266 u124 124),Z1047,Z1047⟩,⟨(R u7 Z1990 7),(R Z5833 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2865,Z7531,Z2865,Z2865⟩⟩,⟨⟨(R u28 Z554 28),Z4670,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1230 u96 96),Z5396,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2189,(R Z6835 u108 108),Z2189,Z2189⟩,⟨(R Z3263 u125 125),(R (R Z7780 u52 52) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z758,Z4928,Z758,Z758⟩,⟨Z1568,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1568,Z1568⟩,⟨Z2441,Z7059,Z2441,Z2441⟩⟩,⟨⟨(R u7 Z304 7),Z3885,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z915,(R Z5163 u124 124),Z915,Z915⟩,⟨(R u36 Z1823 36),Z5754,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2663 u116 116),Z7300,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z461,(R (R Z4428 u32 32) u96 96),Z461,Z461⟩,⟨Z1076,(R Z5290 u124 124),Z1076,Z1076⟩,⟨(R u36 Z2041 36),(R Z5860 u124 124),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2927 u116 116) u118 118),(R (R Z7603 u52 52) u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4747,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u121 Z1279 121),(R (R Z5433 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2239 u108 108),(R Z6874 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3378,(R (R Z7810 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z805 u96 96),(R (R Z4983 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1605,(R (R Z5631 u32 32) u96 96),Z1605,Z1605⟩,⟨Z2489,(R Z7114 u108 108),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z330 71),Z4016,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z961,Z5204,Z961,Z961⟩,⟨Z1899,(R Z5781 u124 124),Z1899,Z1899⟩,⟨(R Z2771 u125 125),(R Z7388 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z489,(R (R Z4456 u32 32) u96 96),Z489,Z489⟩,⟨Z1129,Z5311,Z1129,Z1129⟩,⟨(R Z2079 u100 100),Z6720,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3018,(R (R Z7641 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z637,Z4781,Z637,Z637⟩,⟨Z1358,(R Z5479 u124 124),Z1358,Z1358⟩,⟨(R u36 Z2256 36),Z6906,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3446,(R (R Z7842 u52 52) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z181,Z3775,Z181,Z181⟩,⟨(R u65 Z851 65),Z5055,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1724 36),(R (R Z5647 u32 32) u96 96),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2550 121),Z7185,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4114 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z987 28),(R (R Z5237 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1928,Z5808,Z1928,Z1928⟩,⟨Z2836,(R Z7470 u108 108),Z2836,Z2836⟩⟩,⟨⟨Z529,Z4564,Z529,Z529⟩,⟨(R u71 Z1171 71),(R (R Z5351 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6788,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3060 121),Z7707,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4831 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u28 Z1398 28),(R (R Z5515 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2334,Z6938,Z2334,Z2334⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z725 7),(R Z4887 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1485,(R (R Z5603 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2428,(R Z7023 u108 108),Z2428,Z2428⟩⟩,⟨⟨Z286,Z3860,Z286,Z286⟩,⟨Z902,(R (R Z5121 u32 32) u96 96),Z902,Z902⟩,⟨Z1791,Z5740,Z1791,Z1791⟩,⟨(R Z2637 u52 52),(R Z7268 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u65 Z428 65),Z4284,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1054,Z5271,Z1054,Z1054⟩,⟨(R u71 Z2007 71),Z5840,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2872,(R (R Z7550 u52 52) u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u28 Z562 28),(R Z4704 u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1234 u96 96),Z5404,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2212,(R Z6852 u108 108),Z2212,Z2212⟩,⟨Z3323,(R (R Z7789 u52 52) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z771,Z4934,Z771,Z771⟩,⟨Z1590,(R (R Z5619 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2448,(R Z7064 u108 108),Z2448,Z2448⟩⟩,⟨⟨(R u7 Z317 7),Z3984,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z938,(R Z5176 u124 124),Z938,Z938⟩,⟨(R u36 Z1831 36),Z5760,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u54 Z2722 54),(R Z7328 u108 108),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z473,(R (R Z4432 u32 32) u96 96),Z473,Z473⟩,⟨Z1088,Z5295,Z1088,Z1088⟩,⟨(R u36 Z2048 36),(R Z5866 u124 124),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z2940 57),(R (R Z7610 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z602,Z4751,Z602,Z602⟩,⟨(R u28 Z1290 28),(R (R Z5437 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u36 Z2244 36),(R Z6880 u108 108),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3385,(R (R Z7821 u52 52) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3741,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z809 u96 96),(R (R Z4987 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1689 65),(R (R Z5635 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z7143 u52 52) u116 116),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨Z334,(R Z4042 u124 124),Z334,Z334⟩,⟨Z968,Z5211,Z968,Z968⟩,⟨Z1905,(R Z5788 u124 124),Z1905,Z1905⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z7397 u52 52) u116 116),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z493,(R (R (R Z4463 u32 32) u96 96) u124 124),Z493,Z493⟩,⟨(R u7 Z1139 7),(R (R Z5327 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z6733,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),(R (R Z7658 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z646,(R (R Z4786 u32 32) u96 96),Z646,Z646⟩,⟨Z1384,(R Z5497 u124 124),Z1384,Z1384⟩,⟨(R u36 Z2260 36),(R Z6913 u108 108),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3456,(R (R (R Z7849 u52 52) u108 108) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3786,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z859,Z5063,Z859,Z859⟩,⟨Z1744,(R (R Z5651 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u54 Z2566 54),Z7204,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4140 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1008,(R (R Z5241 u32 32) u96 96),Z1008,Z1008⟩,⟨Z1951,(R Z5814 u124 124),Z1951,Z1951⟩,⟨Z2852,(R (R (R Z7484 u52 52) u108 108) u116 116),Z2852,Z2852⟩⟩,⟨⟨Z538,Z4594,Z538,Z538⟩,⟨Z1182,(R Z5371 u124 124),Z1182,Z1182⟩,⟨Z2145,(R Z6802 u108 108),Z2145,Z2145⟩,⟨Z3211,(R (R Z7716 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z683,(R (R Z4835 u32 32) u96 96),Z683,Z683⟩,⟨(R u28 Z1408 28),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6950,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z740 71),(R Z4892 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5607 u32 32) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2432,(R (R (R Z7032 u52 52) u108 108) u116 116),Z2432,Z2432⟩⟩,⟨⟨Z291,Z3864,Z291,Z291⟩,⟨Z906,(R (R (R Z5125 u32 32) u96 96) u124 124),Z906,Z906⟩,⟨(R Z1813 u100 100),(R Z5745 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2655,(R Z7287 u108 108),Z2655,Z2655⟩⟩,⟨⟨Z440,(R (R Z4320 u32 32) u96 96),Z440,Z440⟩,⟨Z1062,Z5277,Z1062,Z1062⟩,⟨(R u71 Z2016 71),(R Z5848 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2876,(R (R (R Z7562 u52 52) u108 108) u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u28 Z566 28),(R Z4723 u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u57 Z1248 57),Z5409,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,Z6858,Z2230,Z2230⟩,⟨Z3341,(R Z7793 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z783 u32 32),Z4944,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1595,(R (R (R Z5623 u32 32) u96 96) u124 124),Z1595,Z1595⟩,⟨Z2452,Z7073,Z2452,Z2452⟩⟩,⟨⟨(R u71 Z321 71),Z3996,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z943,(R Z5185 u124 124),Z943,Z943⟩,⟨(R (R u36 Z1842 36) u52 52),Z5768,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2735,Z7362,Z2735,Z2735⟩⟩,⟨⟨Z480,(R (R Z4440 u32 32) u96 96),Z480,Z480⟩,⟨(R u94 Z1107 94),Z5300,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2059,Z5870,Z2059,Z2059⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7616 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z609,(R Z4766 u124 124),Z609,Z609⟩,⟨(R u94 Z1319 94),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2248,Z6889,Z2248,Z2248⟩,⟨Z3415,(R (R (R Z7828 u52 52) u108 108) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z823 1),Z5008,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R (R Z5639 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),(R Z7159 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4060,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z972 28),Z5218,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1919,Z5795,Z1919,Z1919⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7440 u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z517,Z4532,Z517,Z517⟩,⟨(R u7 Z1148 7),(R (R Z5343 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2102 57),Z6755,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3032 57),(R Z7669 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z651,(R (R Z4800 u32 32) u96 96),Z651,Z651⟩,⟨(R Z1388 u92 92),(R Z5504 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2306,Z6924,Z2306,Z2306⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z877,(R Z5071 u124 124),Z877,Z877⟩,⟨Z1757,Z5713,Z1757,Z1757⟩,⟨Z2596,Z7224,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z370 71),Z4192,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R (R Z5245 u32 32) u96 96) u124 124),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5820,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2856,(R Z7497 u108 108),Z2856,Z2856⟩⟩,⟨⟨Z544,Z4618,Z544,Z544⟩,⟨Z1209,Z5379,Z1209,Z1209⟩,⟨(R (R Z2161 u46 46) u58 58),Z6813,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7727 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u94 Z690 94),(R Z4857 u124 124),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5549 u124 124),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2401,Z6976,Z2401,Z2401⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z748 71),(R Z4919 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5611 u32 32) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2437,(R Z7049 u108 108),Z2437,Z2437⟩⟩,⟨⟨Z295,Z3880,Z295,Z295⟩,⟨Z911,Z5150,Z911,Z911⟩,⟨Z1817,(R Z5750 u124 124),Z1817,Z1817⟩,⟨Z2659,Z7294,Z2659,Z2659⟩⟩,⟨⟨Z453,Z4408,Z453,Z453⟩,⟨Z1072,Z5284,Z1072,Z1072⟩,⟨(R u71 Z2022 71),(R Z5855 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2888,(R (R Z7586 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z583,(R (R Z4738 u32 32) u96 96),Z583,Z583⟩,⟨(R u121 Z1271 121),(R Z5417 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,(R Z6865 u108 108),Z2235,Z2235⟩,⟨Z3357,(R (R Z7801 u52 52) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z795,Z4969,Z795,Z795⟩,⟨(R Z1601 u96 96),(R (R Z5627 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2463,(R Z7078 u108 108),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z326 71),Z4008,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z950,(R (R Z5195 u32 32) u96 96),Z950,Z950⟩,⟨Z1885,Z5775,Z1885,Z1885⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7375 u52 52) u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z485,(R (R Z4448 u32 32) u96 96),Z485,Z485⟩,⟨Z1114,Z5307,Z1114,Z1114⟩,⟨Z2072,Z6715,Z2072,Z2072⟩,⟨(R u121 Z2961 121),(R Z7627 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z626,Z4775,Z626,Z626⟩,⟨Z1341,(R Z5462 u124 124),Z1341,Z1341⟩,⟨Z2252,(R Z6897 u108 108),Z2252,Z2252⟩,⟨Z3427,(R (R Z7835 u52 52) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨(R u65 Z843 65),Z5021,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),(R Z7169 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4082,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z978 28),Z5229,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1923,Z5802,Z1923,Z1923⟩,⟨Z2826,Z7461,Z2826,Z2826⟩⟩,⟨⟨Z522,Z4554,Z522,Z522⟩,⟨(R u71 Z1163 71),(R (R Z5347 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z6764,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3056 121),(R (R (R Z7683 u52 52) u108 108) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z657,(R (R Z4827 u32 32) u96 96),Z657,Z657⟩,⟨(R Z1392 u92 92),(R (R Z5511 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6928 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z885,(R Z5100 u124 124),Z885,Z885⟩,⟨(R Z1761 u100 100),(R Z5723 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7244 u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z4240,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1032,Z5260,Z1032,Z1032⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5826 u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2860,(R (R Z7510 u52 52) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u28 Z549 28),Z4646,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1221,(R Z5388 u124 124),Z1221,Z1221⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6830,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7772 u108 108),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4866 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5584 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2405,Z6987,Z2405,Z2405⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z720 7),Z4876,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u94 Z1478 94),(R (R Z5600 u32 32) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2417,(R (R Z7007 u52 52) u116 116),Z2417,Z2417⟩⟩,⟨⟨Z269,Z3854,Z269,Z269⟩,⟨Z894,(R (R Z5118 u32 32) u96 96),Z894,Z894⟩,⟨(R u36 Z1767 36),Z5731,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2632,(R (R Z7263 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z422 65),Z4272,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1049,Z5267,Z1049,Z1049⟩,⟨(R u7 Z1992 7),(R Z5835 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2866,(R Z7535 u108 108),Z2866,Z2866⟩⟩,⟨⟨(R u28 Z556 28),Z4672,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1231,Z5397,Z1231,Z1231⟩,⟨Z2198,(R (R Z6837 u52 52) u116 116),Z2198,Z2198⟩,⟨Z3317,(R Z7783 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3658,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z759,Z4929,Z759,Z759⟩,⟨Z1569,(R (R Z5616 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2443,Z7060,Z2443,Z2443⟩⟩,⟨⟨(R u7 Z305 7),Z3886,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z916,Z5169,Z916,Z916⟩,⟨(R u36 Z1825 36),Z5755,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2664 u116 116),Z7301,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z467,(R (R Z4429 u32 32) u96 96),Z467,Z467⟩,⟨Z1077,Z5291,Z1077,Z1077⟩,⟨(R u36 Z2042 36),Z5861,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7605,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4748,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u121 Z1280 121),(R (R Z5434 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2240 u108 108),(R (R Z6876 u52 52) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3380,(R Z7812 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z806,(R (R Z4984 u32 32) u96 96),Z806,Z806⟩,⟨(R u1 Z1663 1),(R (R Z5632 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7124 u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4018,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z964,Z5205,Z964,Z964⟩,⟨Z1900,Z5783,Z1900,Z1900⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z7392 u108 108),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z490,(R (R Z4458 u32 32) u96 96),Z490,Z490⟩,⟨(R u7 Z1132 7),(R Z5312 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u100 100),(R Z6727 u108 108),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3019 57),Z7652,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z638,(R Z4782 u124 124),Z638,Z638⟩,⟨Z1378,(R Z5486 u124 124),Z1378,Z1378⟩,⟨(R u36 Z2257 36),Z6909,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3451,(R Z7843 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z184,Z3776,Z184,Z184⟩,⟨(R u65 Z853 65),(R Z5056 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1726 36),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2551 121),(R Z7198 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4116 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z997,(R (R Z5238 u32 32) u96 96),Z997,Z997⟩,⟨Z1931,(R Z5809 u124 124),Z1931,Z1931⟩,⟨Z2838,(R Z7475 u108 108),Z2838,Z2838⟩⟩,⟨⟨Z531,(R Z4582 u124 124),Z531,Z531⟩,⟨(R u71 Z1172 71),Z5364,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z6789 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3069 u124 124),(R Z7708 u108 108),(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z679,(R (R Z4832 u32 32) u96 96),Z679,Z679⟩,⟨(R u28 Z1402 28),(R (R Z5516 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2336,Z6939,Z2336,Z2336⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z733 71),Z4888,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1487,(R (R Z5604 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2429,(R (R Z7025 u52 52) u116 116),Z2429,Z2429⟩⟩,⟨⟨Z287,Z3861,Z287,Z287⟩,⟨Z903,(R (R Z5122 u32 32) u96 96),Z903,Z903⟩,⟨Z1802,(R Z5741 u124 124),Z1802,Z1802⟩,⟨(R Z2638 u52 52),(R (R Z7276 u52 52) u116 116),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u65 Z430 65),Z4300,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1056,Z5273,Z1056,Z1056⟩,⟨(R u71 Z2010 71),(R Z5841 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2873,(R Z7553 u108 108),Z2873,Z2873⟩⟩,⟨⟨(R u28 Z563 28),Z4712,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1235,Z5405,Z1235,Z1235⟩,⟨Z2213,(R (R Z6854 u52 52) u116 116),Z2213,Z2213⟩,⟨Z3325,Z7790,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z773,(R Z4935 u124 124),Z773,Z773⟩,⟨Z1591,(R (R Z5620 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2449,(R (R Z7066 u52 52) u116 116),Z2449,Z2449⟩⟩,⟨⟨(R u71 Z318 71),Z3986,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z940,Z5179,Z940,Z940⟩,⟨(R u36 Z1833 36),Z5761,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u54 Z2723 54),(R Z7339 u108 108),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z476,(R (R Z4434 u32 32) u96 96),Z476,Z476⟩,⟨Z1103,(R Z5296 u124 124),Z1103,Z1103⟩,⟨(R u36 Z2049 36),Z5867,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z2941 57),Z7613,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z603,(R (R Z4755 u32 32) u96 96),Z603,Z603⟩,⟨(R u28 Z1291 28),(R (R Z5438 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2245,(R (R Z6881 u52 52) u116 116),Z2245,Z2245⟩,⟨Z3386,(R Z7823 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z810 u96 96),(R (R Z4988 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u65 Z1692 65),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7148 u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4046,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z969,Z5212,Z969,Z969⟩,⟨Z1909,Z5790,Z1909,Z1909⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z7407 u108 108),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z503,(R (R (R Z4464 u32 32) u96 96) u124 124),Z503,Z503⟩,⟨(R u7 Z1141 7),Z5330,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z6744 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),Z7659,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z647,Z4791,Z647,Z647⟩,⟨Z1385,Z5498,Z1385,Z1385⟩,⟨Z2261,Z6919,Z2261,Z2261⟩,⟨Z3458,(R Z7850 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3787,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z864,Z5064,Z864,Z864⟩,⟨Z1746,(R (R (R Z5652 u32 32) u96 96) u124 124),Z1746,Z1746⟩,⟨(R u54 Z2567 54),Z7206,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z367 71),Z4156,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1017 u92 92),(R (R Z5242 u32 32) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1954,Z5815,Z1954,Z1954⟩,⟨Z2853,(R Z7485 u108 108),Z2853,Z2853⟩⟩,⟨⟨Z540,Z4596,Z540,Z540⟩,⟨Z1195,Z5374,Z1195,Z1195⟩,⟨Z2151,(R (R Z6804 u52 52) u116 116),Z2151,Z2151⟩,⟨Z3231,(R Z7719 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u94 Z684 94),(R (R (R Z4836 u32 32) u96 96) u124 124),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u28 Z1409 28),(R (R Z5520 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6955 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3606,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z742 71),Z4898,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5608 u32 32) u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2433,(R Z7033 u108 108),Z2433,Z2433⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨Z908,(R (R Z5126 u32 32) u96 96),Z908,Z908⟩,⟨(R Z1814 u100 100),Z5747,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2656,(R (R (R Z7288 u52 52) u108 108) u116 116),Z2656,Z2656⟩⟩,⟨⟨Z441,Z4350,Z441,Z441⟩,⟨Z1064,Z5279,Z1064,Z1064⟩,⟨(R u71 Z2018 71),(R Z5850 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2877,(R Z7563 u108 108),Z2877,Z2877⟩⟩,⟨⟨Z573,(R Z4724 u124 124),Z573,Z573⟩,⟨(R u121 Z1265 121),Z5412,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2232,(R Z6859 u108 108),Z2232,Z2232⟩,⟨Z3351,(R (R Z7796 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z785,(R Z4950 u124 124),Z785,Z785⟩,⟨Z1597,(R (R Z5624 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2453,Z7074,Z2453,Z2453⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3997 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z945,Z5187,Z945,Z945⟩,⟨(R (R u36 Z1844 36) u52 52),Z5769,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2757,(R Z7366 u108 108),Z2757,Z2757⟩⟩,⟨⟨Z481,(R (R Z4442 u32 32) u96 96),Z481,Z481⟩,⟨Z1108,(R Z5301 u124 124),Z1108,Z1108⟩,⟨Z2064,(R Z5871 u124 124),Z2064,Z2064⟩,⟨(R u121 Z2955 121),(R (R Z7621 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z620,Z4770,Z620,Z620⟩,⟨(R u94 Z1320 94),(R (R Z5442 u32 32) u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2249,Z6892,Z2249,Z2249⟩,⟨Z3422,(R Z7829 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z825 1),Z5013,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),(R (R Z5640 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),(R Z7163 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4062,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z973,Z5219,Z973,Z973⟩,⟨Z1920,Z5796,Z1920,Z1920⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7442 u52 52) u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z518,Z4540,Z518,Z518⟩,⟨(R u7 Z1149 7),(R (R Z5344 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z6757,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),(R (R Z7671 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z652,(R (R Z4813 u32 32) u96 96),Z652,Z652⟩,⟨(R Z1389 u92 92),(R Z5506 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2310,Z6925,Z2310,Z2310⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z879,(R (R Z5075 u32 32) u96 96),Z879,Z879⟩,⟨Z1758,(R Z5715 u124 124),Z1758,Z1758⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z7225 u52 52) u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z386,(R (R Z4202 u32 32) u96 96),Z386,Z386⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5246 u32 32) u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1973 u118 118),(R Z5821 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2857,(R (R Z7499 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z545,Z4620,Z545,Z545⟩,⟨Z1212,(R Z5380 u124 124),Z1212,Z1212⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6814 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3254,(R (R (R Z7728 u52 52) u108 108) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u94 Z692 94),Z4860,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R u28 Z1417 28) u32 32),(R Z5557 u124 124),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨Z2402,(R Z6978 u108 108),Z2402,Z2402⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z749 71),Z4922,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5612 u32 32) u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2438,Z7050,Z2438,Z2438⟩⟩,⟨⟨Z296,Z3881,Z296,Z296⟩,⟨Z912,(R Z5155 u124 124),Z912,Z912⟩,⟨(R u36 Z1819 36),Z5751,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2660 u116 116),Z7295,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z456,(R Z4416 u124 124),Z456,Z456⟩,⟨Z1073,Z5286,Z1073,Z1073⟩,⟨(R u71 Z2023 71),Z5857,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2914,Z7597,Z2914,Z2914⟩⟩,⟨⟨(R Z593 u92 92),Z4741,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u121 Z1274 121),(R (R Z5418 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2236 u108 108),Z6866,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3372,Z7802,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z797,(R (R Z4980 u32 32) u96 96),Z797,Z797⟩,⟨(R Z1602 u96 96),(R (R Z5628 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7087,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4010,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z952,Z5197,Z952,Z952⟩,⟨Z1893,Z5776,Z1893,Z1893⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7379 u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z486,(R (R Z4450 u32 32) u96 96),Z486,Z486⟩,⟨(R u94 Z1116 94),(R Z5308 u124 124),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2076,Z6716,Z2076,Z2076⟩,⟨(R u121 Z2962 121),(R (R (R Z7628 u52 52) u108 108) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z629,Z4776,Z629,Z629⟩,⟨(R u28 Z1346 28),Z5466,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2253 36),(R (R Z6899 u52 52) u116 116),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3428,(R Z7837 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3762,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u65 Z845 65),Z5043,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R (R Z5644 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u121 Z2544 121),(R (R Z7170 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4084,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z981 28),Z5232,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1924,Z5803,Z1924,Z1924⟩,⟨Z2827,Z7463,Z2827,Z2827⟩⟩,⟨⟨Z523,Z4556,Z523,Z523⟩,⟨(R u71 Z1165 71),(R (R Z5348 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),(R Z6775 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3057 121),(R Z7684 u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z663,(R (R Z4828 u32 32) u96 96),Z663,Z663⟩,⟨Z1393,(R (R Z5512 u32 32) u96 96),Z1393,Z1393⟩,⟨(R (R Z2320 u46 46) u61 61),Z6933,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z887,(R (R Z5102 u32 32) u96 96),Z887,Z887⟩,⟨(R Z1762 u100 100),Z5726,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z7246 u52 52) u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z4244,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1041,Z5262,Z1041,Z1041⟩,⟨(R u7 Z1981 7),Z5827,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2862,Z7513,Z2862,Z2862⟩⟩,⟨⟨Z551,Z4648,Z551,Z551⟩,⟨Z1224,Z5389,Z1224,Z1224⟩,⟨(R (R Z2186 u108 108) u122 122),Z6831,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7774 u52 52) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4868,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5585,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2407,(R Z6988 u108 108),Z2407,Z2407⟩,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41030 ok41030)
