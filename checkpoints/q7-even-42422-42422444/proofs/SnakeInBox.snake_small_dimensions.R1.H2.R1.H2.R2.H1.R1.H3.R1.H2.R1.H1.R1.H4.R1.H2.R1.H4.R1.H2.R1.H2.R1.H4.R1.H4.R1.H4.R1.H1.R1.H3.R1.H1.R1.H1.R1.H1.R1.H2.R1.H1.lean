import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s38406 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 6125039683181291503624) (lf 57349)) (node (lf 57727649128487) (lf 7527109337371195686940) (lf 7969786163542802956324) (lf 57727649128487)) (node (lf 98531217821732469624815622) (lf 9150639002936354357302) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1099004218327990436) (lf 1103464382010146836) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 42334217805837) (lf 3244399) (lf 6272559594774731063308) (lf 42334217805837)) (node (lf 7449468971) (lf 100062001020968) (lf 855780693203468336) (lf 7449468971)) (node (lf 121509793849541) (lf 1026938369496236096) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929871) (lf 1130496975696117792) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1237015) (lf 13422362664) (lf 7010483405318030360596) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 8633886968994110799916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530437) (lf 9150611993433217990732) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712106200) (lf 1103512761730449446) (lf 16712106200) (lf 16712106200))) (node (node (lf 1318945) (lf 117661971955796) (lf 6789149501329412243482) (lf 1318945)) (node (lf 69823216705591) (lf 9150485879449511854132) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675210) (lf 9372063010803357253738) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 1130514570298343492) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3293515) (lf 7674584199774221926408) (lf 1335443)) (node (lf 89464347826477860678565896) (lf 9150485866255372320796) (lf 8191264186018032074788) (lf 89464347826477860678565896)) (node (lf 44535120437257) (lf 8412616119798322495546) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243941) (lf 137998641971220) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647185) (lf 327691) (lf 6125012663782550487052) (lf 647185)) (node (lf 1450156) (lf 125351036977192) (lf 972878680487936056) (lf 1450156)) (node (lf 6376005711) (lf 139646433230912) (lf 6376005711) (lf 6376005711)) (node (lf 131957436268774) (lf 1130525562998865952) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10404368996933625331722) (lf 116559775957036) (lf 7010555462912068419604) (lf 10404368996933625331722)) (node (lf 31339772813353) (lf 94564442964012) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426780905495) (lf 9372062998708729348180) (lf 65426780905495) (lf 65426780905495)) (node (lf 1126034063100707004) (lf 138000118644778) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 15235063971) (lf 15301640288) (lf 738678306798600224) (lf 15235063971)) (node (lf 4362592289) (lf 9150611980239078457396) (lf 4362592289) (lf 4362592289)) (node (lf 69825498701903) (lf 1130504670667014152) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293467) (lf 16845176902) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 6789194527430081380360) (lf 10000343173)) (node (lf 128655344099490) (lf 1053928081825988636) (lf 7969822193439333613606) (lf 128655344099490)) (node (lf 118761216090248) (lf 1144016568389992506) (lf 118761216090248) (lf 118761216090248)) (node (lf 108807751456828358694338600) (lf 1130507970141470742) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1543675923) (lf 102261024309255) (lf 738667311682322444) (lf 1543675923)) (node (lf 12282388643) (lf 1080976068271767592) (lf 1071961172301365310) (lf 12282388643)) (node (lf 101553901283135817486237712) (lf 918844281589432392) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919390896) (lf 137999715713060) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15944730714125) (lf 112162400469046) (lf 738672806958759958) (lf 15944730714125)) (node (lf 34638576050203) (lf 1053936877919010860) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882121) (lf 9372062999808240975958) (lf 66526426882121) (lf 66526426882121)) (node (lf 991329) (lf 1103486374658949176) (lf 991329) (lf 991329))) (node (node (lf 125905692565667) (lf 1026906483658653724) (lf 828750297064472608) (lf 125905692565667)) (node (lf 1613893) (lf 954863182198341686) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 1103463281961631756) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326247) (lf 134705073422430) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205138888510980100) (lf 3457381) (lf 909801896486158344) (lf 9740205138888510980100)) (node (lf 103915728511117) (lf 94564442800168) (lf 8781650069469870669862) (lf 103915728511117)) (node (lf 128656552321218) (lf 963882476215304256) (lf 128656552321218) (lf 128656552321218)) (node (lf 9224444023324234301610) (lf 1130500273828397082) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182836931262867980292) (lf 109961632350236) (lf 936825695286984716) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 139646433230888) (lf 111057654333510) (lf 99517816152213)) (node (lf 14295916739) (lf 9150620998433449492552) (lf 14295916739) (lf 14295916739)) (node (lf 1126034062429536434) (lf 1103483074916057126) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 8117288054694580748428) (lf 15435874368) (lf 936831191234428950) (lf 8117288054694580748428)) (node (lf 9224218816401005428890) (lf 819754094670823476) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136354006204616) (lf 1144039658134208608) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178761) (lf 1103489673596534846) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 7822230220953321111580) (lf 6789149506826970382372) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 954863183003811894) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 1130507969470382092) (lf 15369789603) (lf 15369789603)) (node (lf 3326257) (lf 6493920521460625080328) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548869) (lf 3227973) (lf 7231844327605877866504) (lf 548869)) (node (lf 31339370061861) (lf 9371783744745506291740) (lf 7453313358275015016484) (lf 31339370061861)) (node (lf 44535120453701) (lf 918836583665762362) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616135) (lf 1130491477332590612) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81000834017453136196747268) (lf 3482023) (lf 7231790286609372577804) (lf 81000834017453136196747268)) (node (lf 1450033) (lf 981886979388424232) (lf 972874282441424944) (lf 1450033)) (node (lf 121510062301381) (lf 1117010363385823296) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438324327) (lf 1130504672277626912) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1252047979033059334) (lf 14630469672) (lf 7969714097152671875092) (lf 1252047979033059334)) (node (lf 105015777091751) (lf 819749696624312364) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510599237781) (lf 9372062994310682837068) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056427) (lf 1103483075184492586) (lf 2056427) (lf 2056427))) (node (node (lf 10625756967207516209168) (lf 128657088397396) (lf 909811792090808346) (lf 10625756967207516209168)) (node (lf 11732696719620923932718) (lf 954862083492184116) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 9224371956382669815962) (lf 1130484879457419272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227925) (lf 1103503967650562116) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3490125) (lf 6494001586253917896712) (lf 1089541)) (node (lf 58827831861283) (lf 9371864809538799108124) (lf 999889284209819684) (lf 58827831861283)) (node (lf 57730333810761) (lf 954865382027067450) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454243913) (lf 1103503964429336596) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9961593105863934033926) (lf 810733698323546123) (lf 693631313126834188) (lf 9961593105863934033926)) (node (lf 1966257) (lf 136347495432232) (lf 7969903268128231079992) (lf 1966257)) (node (lf 7449731147) (lf 1117018059967332416) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 1103473179177041956) (lf 1974385) (lf 1974385))) (node (node (lf 12550643867) (lf 131952938975276) (lf 828743702276407316) (lf 12550643867)) (node (lf 35737953542185) (lf 1144008871808335916) (lf 35737953542185) (lf 35737953542185)) (node (lf 122610110881943) (lf 9150566962934502342742) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523604031) (lf 1103486374122078256) (lf 8523604031) (lf 8523604031))) (node (node (lf 12013887651) (lf 16643981408) (lf 6789149504627947126816) (lf 12013887651)) (node (lf 1597507) (lf 9372062981116543303732) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424664186958) (lf 1130511267736879112) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3522845) (lf 1130522267282505802) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 7674674271766769500168) (lf 11074117765)) (node (lf 24741897609229) (lf 8634103132980131954716) (lf 7969849215037097885734) (lf 24741897609229)) (node (lf 58829040083011) (lf 9150639005135377612858) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076604459) (lf 1103496267982045206) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403094675) (lf 139646432968715) (lf 7453250294686092181516) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 1035944469373550632) (lf 1071961172301643838) (lf 6863008549520194945170)) (node (lf 131955422757064) (lf 9150539933640156676168) (lf 131955422757064) (lf 131955422757064)) (node (lf 679987) (lf 1130517866685792292) (lf 679987) (lf 679987))) (node (node (lf 1279038238836817932) (lf 139650191573046) (lf 7969741119849947774998) (lf 1279038238836817932)) (node (lf 1414162721943142426) (lf 8855464070661142249516) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769417) (lf 1117012562409160794) (lf 66526963769417) (lf 66526963769417)) (node (lf 794689) (lf 138001057890360) (lf 794689) (lf 794689))) (node (node (lf 125906229436549) (lf 7379472334386467536924) (lf 882793492593016864) (lf 125906229436549)) (node (lf 55531042086981) (lf 1026920777310011446) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510288977) (lf 1130488178260787212) (lf 6510288977) (lf 6510288977)) (node (lf 3162411) (lf 138004682096744) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122436) (lf 3408231) (lf 1071931485487415304) (lf 1122436)) (node (lf 6936768500368374268044) (lf 1116987273641295912) (lf 855777392386883626) (lf 6936768500368374268044)) (node (lf 1679437) (lf 1053954470104891456) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 1130511268944838682) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108525670547) (lf 10469769244) (lf 6125012668180596998164) (lf 117108525670547)) (node (lf 103915996881045) (lf 1117018059967332392) (lf 1071971067906097222) (lf 103915996881045)) (node (lf 14430134419) (lf 9371999941716876279880) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 1103489671985922086) (lf 2007221) (lf 2007221))) (node (node (lf 8117414157133615890572) (lf 17046683712) (lf 8191264178321450680342) (lf 8117414157133615890572)) (node (lf 12685107357) (lf 918833285130879028) (lf 12685107357) (lf 12685107357)) (node (lf 1558297154224275482) (lf 1117021358502264928) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293449) (lf 1130514569895690302) (lf 3293449) (lf 3293449))) (node (node (lf 127005875298467) (lf 9371756723147742019612) (lf 7674593222366639472676) (lf 127005875298467)) (node (lf 117111747289221) (lf 9150548930943806783542) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 137998105100300) (lf 15772442819) (lf 15772442819)) (node (lf 3506485) (lf 5903633718300100444168) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 8781370829800298774536) (lf 548875)) (node (lf 57728185999397) (lf 85768349941788) (lf 855774096133701668) (lf 57728185999397)) (node (lf 48933703852103) (lf 102261024358458) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118798918) (lf 1130494775867523092) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 94568470126724) (lf 3506547) (lf 7969660049559096819724) (lf 94568470126724)) (node (lf 62125695672361) (lf 1116994970222805032) (lf 1071953475720249392) (lf 62125695672361)) (node (lf 121509793800333) (lf 1080983764853276736) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291535) (lf 1130511269347491872) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14429905047) (lf 15704342568) (lf 7674584206371291693076) (lf 14429905047)) (node (lf 105015642742935) (lf 7379535393577343860780) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 9150566961834990714964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056413) (lf 134701583482922) (lf 2056413) (lf 2056413))) (node (node (lf 2617548835) (lf 119861129461846) (lf 936833391868379162) (lf 2617548835)) (node (lf 140200551866551) (lf 9150548929844295155764) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832804045) (lf 1103469878763061256) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 1130534361507938372) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3260753) (lf 7453232278088559411208) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 8634031075386093895708) (lf 792724798580326438) (lf 90068884532267569981440010)) (node (lf 99135754527527676485877828) (lf 981886979791339578) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454227529) (lf 1103469879702585366) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435957261) (lf 94562295316487) (lf 6789122472035066576908) (lf 5435957261)) (node (lf 3959857203) (lf 109957605818408) (lf 999900279326097464) (lf 3959857203)) (node (lf 1712209) (lf 1117019159478976576) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 1103478676735262756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120409073885339) (lf 125356405981236) (lf 936830091722801172) (lf 120409073885339)) (node (lf 136901614297269) (lf 9371864818334892130348) (lf 136901614297269) (lf 136901614297269)) (node (lf 122060287959190) (lf 1053959967663194198) (lf 122060287959190) (lf 122060287959190)) (node (lf 140204511707326) (lf 138000521019440) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 55528894275619) (lf 136354877866086) (lf 765699902281170976) (lf 55528894275619)) (node (lf 5570650179) (lf 8043618185729653817398) (lf 5570650179) (lf 5570650179)) (node (lf 12913288357382577635406) (lf 1103496267042521096) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3277089) (lf 1103512764146368586) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221798021) (lf 3277151) (lf 7674701293364533772296) (lf 13221798021)) (node (lf 97318390292645) (lf 9371999917527620468764) (lf 936839987327451174) (lf 97318390292645)) (node (lf 99739700883462732043010058) (lf 918844280247222336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 134700241584150) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013723795) (lf 1053962166686400519) (lf 828739301948194828) (lf 12013723795)) (node (lf 1387139475112869924) (lf 1035945568885194792) (lf 107759119417412) (lf 1387139475112869924)) (node (lf 1728595) (lf 1035937872303882312) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 134701181108260) (lf 2007251) (lf 2007251))) (node (node (lf 86322065875085) (lf 139650460008506) (lf 792716002487304214) (lf 86322065875085)) (node (lf 103916399648923) (lf 8855473077860397006892) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441764553) (lf 9150621008329054142554) (lf 119311441764553) (lf 119311441764553)) (node (lf 3219847) (lf 1130517868027969592) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682161262724) (lf 8412490002516081475612) (lf 936836688792567840) (lf 1026919682161262724)) (node (lf 97926681115943860034904068) (lf 1144014369366474806) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859683) (lf 1130493675819008012) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 5903588682303826657288) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1638537) (lf 3342697) (lf 936823496263729160) (lf 1638537)) (node (lf 8707709974640019669132) (lf 98962489376808) (lf 972870983906541610) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 1026937269984591936) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 1130522264061280282) (lf 16175177901) (lf 16175177901))) (node (node (lf 117110136348821) (lf 131951865233436) (lf 693635711173345300) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 1144040757645852712) (lf 130849266532422) (lf 9002857885867424645268)) (node (lf 1744981) (lf 963882476886474828) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 1103492970520854566) (lf 8523800663) (lf 8523800663))) (node (node (lf 1826977) (lf 13422559304) (lf 7010483408616565243930) (lf 1826977)) (node (lf 851282596235411612) (lf 1026919677798383668) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 122610379350219) (lf 1144050653250650208) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244301) (lf 1130522266477199422) (lf 3244301) (lf 3244301))) (node (node (lf 15436529831) (lf 7822239228152575868956) (lf 6789167521225479897124) (lf 15436529831)) (node (lf 7822338331541218279556) (lf 9371927874227233570870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139018789) (lf 1130517865075179532) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 675614717875765256) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 6789140484234552836104) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 1144000075715313692) (lf 936838887815823396) (lf 57727649128457)) (node (lf 48933166964745) (lf 1116994970222854202) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857387704486) (lf 1103483073708097556) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 918828892453707908) (lf 3187075) (lf 5682272791614206427148) (lf 918828892453707908)) (node (lf 91880723694654925561987088) (lf 116553870213160) (lf 855785091249979448) (lf 91880723694654925561987088)) (node (lf 8707854107422429315212) (lf 126450683084864) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090855) (lf 1103496268653133856) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 50029725442067) (lf 98967589650476) (lf 6789149498030877360148) (lf 50029725442067)) (node (lf 855785096552431766) (lf 918828887084367916) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 52232775720983) (lf 1117009263874277460) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007229) (lf 1130517867088445482) (lf 2007229) (lf 2007229))) (node (node (lf 6644097059) (lf 14630518874) (lf 6789140497428692369440) (lf 6644097059)) (node (lf 35738356228145) (lf 1116991671688233012) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826911) (lf 1130496974085505032) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 138002668585030) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 8781397851398063046664) (lf 2483200005)) (node (lf 102266125508770) (lf 8486484144393913319452) (lf 7231952430489609371686) (lf 102266125508770)) (node (lf 119311039013001) (lf 9371927876426256826426) (lf 119311039013001) (lf 119311039013001)) (node (lf 57731139051561) (lf 1130496975025029142) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3288604689) (lf 1053941275965161483) (lf 7674566187574735667212) (lf 3288604689)) (node (lf 12550840499) (lf 1080973869248479272) (lf 909831583300108350) (lf 12550840499)) (node (lf 62127843418185) (lf 1144042956669141056) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507191877809) (lf 1130507971080994852) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 981886983818403986) (lf 136351522422836) (lf 6789122477532624715798) (lf 981886983818403986)) (node (lf 136351858475188) (lf 963864884700430380) (lf 136351858475188) (lf 136351858475188)) (node (lf 48934106603593) (lf 9150611998930776129622) (lf 48934106603593) (lf 48934106603593)) (node (lf 1040497) (lf 1130525564072607792) (lf 1040497) (lf 1040497))) (node (node (lf 55528894341157) (lf 774704900767809564) (lf 6789194540624220913696) (lf 55528894341157)) (node (lf 15235326147) (lf 9150422830154240180278) (lf 15235326147) (lf 15235326147)) (node (lf 17114587351) (lf 1130525561388253192) (lf 17114587351) (lf 17114587351)) (node (lf 3211559) (lf 138002668781648) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3514795) (lf 882780298453483528) (lf 581639)) (node (lf 95119232770189) (lf 900814488306286632) (lf 909818391173873702) (lf 95119232770189)) (node (lf 120410282221763) (lf 1080973869248479296) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 1103472078994309146) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 936825693676290060) (lf 7748434236364146507923)) (node (lf 1387139475112755220) (lf 125351037239336) (lf 972885278631592004) (lf 1387139475112755220)) (node (lf 6107586627) (lf 1144024264971386952) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 1103475378334548006) (lf 2056371) (lf 2056371))) (node (node (lf 121506840682637) (lf 14362001472) (lf 828744801788035094) (lf 121506840682637)) (node (lf 102816351084699) (lf 9150666019036560490540) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117012018962530504) (lf 1035953265466703968) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3285391) (lf 134702523285560) (lf 3285391) (lf 3285391))) (node (node (lf 30239321546787) (lf 9371720694350722990108) (lf 909815092638990368) (lf 30239321546787)) (node (lf 125907840311491) (lf 7822338321638029361206) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024035) (lf 1130496974353940492) (lf 6913024035) (lf 6913024035)) (node (lf 3211569) (lf 630578721601978376) (lf 3211569) (lf 3211569)))) (node (node (node (lf 614411) (lf 3457387) (lf 5682263784414951669772) (lf 614411)) (node (lf 4228259887) (lf 837769590141796392) (lf 828759093157494832) (lf 4228259887)) (node (lf 114912724082885) (lf 1117009263874179136) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855504637150434525356) (lf 1103472079396962336) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087519248530) (lf 12080021544) (lf 6051252713483388846100) (lf 954862087519248530)) (node (lf 31339772698647) (lf 1117024657037197352) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531272257522515988) (lf 1080976068271931468) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986667575) (lf 1103500667102363686) (lf 7986667575) (lf 7986667575))) (node (node (lf 1564823) (lf 13690994764) (lf 7969714100451206758426) (lf 1564823)) (node (lf 69823350956091) (lf 1144013269854847028) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066955) (lf 9371999957110039068772) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 138001460822078) (lf 3162383) (lf 3162383))) (node (node (lf 22542605918217) (lf 9150404801462079504412) (lf 7010555471708161441828) (lf 22542605918217)) (node (lf 8412670172896167501956) (lf 1116992771199860790) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603338648727093284) (lf 134699570495500) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244351) (lf 693629114103578632) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 6272613635771236352008) (lf 90117)) (node (lf 31338833174537) (lf 8043618171436002656284) (lf 792723701350400036) (lf 31338833174537)) (node (lf 98531217821735768226848774) (lf 9371999931821271629878) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074083391570215076) (lf 1130485979774369812) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 6493920523659648335884) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 1116992771199516712) (lf 8781505959779352690736) (lf 4228243495)) (node (lf 112713566560397) (lf 1035945568885194816) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929839) (lf 1103478676466827296) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 47832446984211) (lf 13690830888) (lf 7231844334202947633172) (lf 47832446984211)) (node (lf 105015777091763) (lf 8855247897879028072492) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307530389) (lf 9371972922318135263308) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712106168) (lf 1130534359494672422) (lf 16712106168) (lf 16712106168))) (node (node (lf 53330676293661) (lf 14227865684) (lf 747682207518474266) (lf 53330676293661)) (node (lf 69823216705583) (lf 918833286473154612) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956933029675162) (lf 9372063014101892137072) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 1103496271069052996) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3375437) (lf 8191093033839028895752) (lf 1597587)) (node (lf 1400875) (lf 918820092333621276) (lf 909817291662245924) (lf 1400875)) (node (lf 57730333745221) (lf 9371846811632964010042) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755045) (lf 1103496267847827476) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385035) (lf 524299) (lf 6789095450437302304780) (lf 385035)) (node (lf 16107577516) (lf 126450682822696) (lf 999900278654812216) (lf 16107577516)) (node (lf 7449747535) (lf 1035953265466703936) (lf 7449747535) (lf 7449747535)) (node (lf 139654084813034) (lf 134700912672800) (lf 139654084813034) (lf 139654084813034))) (node (node (lf 10404369013426366930954) (lf 119858310889516) (lf 7969786154746709934100) (lf 10404369013426366930954)) (node (lf 66524279136309) (lf 1026915279751872556) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151174) (lf 981902372954128470) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 1130534359763107882) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 15435874400) (lf 8781388857392947822624) (lf 11476983971)) (node (lf 35737953509409) (lf 8634112153373526245428) (lf 35737953509409) (lf 35737953509409)) (node (lf 69825364451415) (lf 1103486371437723656) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375389) (lf 134706147213382) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3178841) (lf 792708305905909768) (lf 11074084997)) (node (lf 1417261) (lf 1080949679992864796) (lf 8191183122324250886182) (lf 1417261)) (node (lf 972891882211803272) (lf 8486529196882861523002) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 108807751488355205487591464) (lf 1130511268676403222) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1812111379) (lf 102261024309259) (lf 6494001588452941152268) (lf 1812111379)) (node (lf 12282388627) (lf 1117004865827602472) (lf 8191291221909447508030) (lf 12282388627)) (node (lf 101553901350691461298487312) (lf 9150503904843137646664) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132506990543024) (lf 1103492970386636836) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 18143888187405) (lf 116560447045686) (lf 738672809240461334) (lf 18143888187405)) (node (lf 1414164371814629418) (lf 1116987273641721900) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287332425) (lf 1026940568519573594) (lf 53332287332425) (lf 53332287332425)) (node (lf 991297) (lf 1130507972423172152) (lf 991297) (lf 991297))) (node (node (lf 125906229436579) (lf 1116978477548240924) (lf 855771894828744736) (lf 125906229436579)) (node (lf 46734412161093) (lf 963870381587300406) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338129) (lf 1130484879725854732) (lf 6510338129) (lf 6510338129)) (node (lf 3375401) (lf 138003608305758) (lf 3375401) (lf 3375401)))) (node (node (node (lf 79791760605864921497911300) (lf 3506533) (lf 936823494653034504) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 1035922479140667432) (lf 792726997603581994) (lf 130304007577741)) (node (lf 128657491853515) (lf 981896874993221696) (lf 128657491853515) (lf 128657491853515)) (node (lf 9224435015574619766954) (lf 1103483074110750746) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10182981046450943836164) (lf 112160655638556) (lf 8781587004781436207116) (lf 10182981046450943836164)) (node (lf 103916265447589) (lf 1035953265466703912) (lf 1071967769371164742) (lf 103916265447589)) (node (lf 14295916691) (lf 9371981927318366765128) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 1130504672680280102) (lf 2040053) (lf 2040053))) (node (node (lf 8117414157133615939732) (lf 15704342592) (lf 999881586957139990) (lf 8117414157133615939732)) (node (lf 9224227823600260169882) (lf 9150404814656219037748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 1053968763756265568) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 1130511271360757822) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120682653817520134) (lf 810733701276532764) (lf 7010510435711887654948) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 8634031089679745056822) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772475619) (lf 1103489670241091596) (lf 15772475619) (lf 15772475619)) (node (lf 3375413) (lf 666607516339306504) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 720650711867850760) (lf 548871)) (node (lf 26940786647049) (lf 918820090991345692) (lf 828752498369429540) (lf 26940786647049)) (node (lf 48933166964805) (lf 954865381221597242) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616103) (lf 1103472078591655956) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479093893) (lf 3359091) (lf 666609715362562060) (lf 112710479093893)) (node (lf 35737416622121) (lf 102261024309288) (lf 96764003139632) (lf 35737416622121)) (node (lf 114912724033677) (lf 1144031961552699456) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076833871) (lf 1103486373048336416) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10256777044238822162438) (lf 786472) (lf 720657311219318804) (lf 10256777044238822162438)) (node (lf 105015777091735) (lf 8412535047308448284716) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307415701) (lf 963886874932985940) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056411) (lf 1130504672948715562) (lf 2056411) (lf 2056411))) (node (node (lf 1297089473536073744) (lf 131955623329876) (lf 936833390257684506) (lf 1297089473536073744)) (node (lf 11732696719620923899950) (lf 9150539922645040398388) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 14832853205) (lf 1103464381204840456) (lf 14832853205) (lf 14832853205)) (node (lf 3326229) (lf 1130525565414785092) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3539277) (lf 6789149491433807593480) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 954848889352650780) (lf 6789167522324991524902) (lf 90067113590792198824411146)) (node (lf 48933703852041) (lf 8043744288718243676218) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454243881) (lf 1130525562193559572) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1140957193) (lf 1053928081825431563) (lf 7674539165976971395084) (lf 1140957193)) (node (lf 16107577516) (lf 139646432968744) (lf 909828286778523704) (lf 16107577516)) (node (lf 6375989319) (lf 1144039658134208576) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913489) (lf 1130494776941264932) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14698127515) (lf 100067638165556) (lf 7231979442191768993812) (lf 14698127515)) (node (lf 66524816023605) (lf 900814489917128748) (lf 66524816023605) (lf 66524816023605)) (node (lf 122060287959250) (lf 9371927891819419615318) (lf 122060287959250) (lf 122060287959250)) (node (lf 69826438225983) (lf 1130507971886301232) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15235113123) (lf 17046683744) (lf 747685503771656224) (lf 15235113123)) (node (lf 4765294659) (lf 837769590544482358) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393756520526) (lf 134699301781512) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178785) (lf 1130525565817438282) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 828737105206640648) (lf 13221601413)) (node (lf 26941055082509) (lf 9371972895929856196636) (lf 8191210143922015158310) (lf 26941055082509)) (node (lf 58829979623499) (lf 9371999934020294885434) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098570) (lf 1130517865746268182) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013707411) (lf 1026937269984591883) (lf 765688909446594572) (lf 12013707411)) (node (lf 1482805) (lf 1117009263874179112) (lf 909834881834991684) (lf 1482805)) (node (lf 14027423944) (lf 963880277863219272) (lf 14027423944) (lf 14027423944)) (node (lf 1666396739890462770) (lf 1103500666968145956) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1279039888305586188) (lf 12482773050) (lf 8191102048734865047574) (lf 1279039888305586188)) (node (lf 105016045559979) (lf 9150611975841031946284) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691792317210438565960) (lf 1144034160576036954) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162371) (lf 1103492971728814136) (lf 3162371) (lf 3162371))) (node (node (lf 810742502000967812) (lf 7527046286976412385308) (lf 882793494874718240) (lf 810742502000967812)) (node (lf 97926090784102505085681668) (lf 1035927976698970166) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 1103469879031496716) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 5460866824533992112136) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13422895236) (lf 3539303) (lf 7674755336560062316552) (lf 13422895236)) (node (lf 8707709976289488486564) (lf 1144008871808172072) (lf 8781505956480817807402) (lf 8707709976289488486564)) (node (lf 44535388921925) (lf 1117004865827602496) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726061) (lf 137999044624410) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136283283) (lf 125354795368476) (lf 6789095454835348815892) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 1053968763756265512) (lf 118754235842630) (lf 9002857885867424759972)) (node (lf 14698569923) (lf 9372026963314640552008) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 1130511269750145062) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319067) (lf 112163608428616) (lf 936831192845123606) (lf 1319067)) (node (lf 12685058221) (lf 954862082686713908) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224209946) (lf 1144042956669141088) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326217) (lf 1103496270666399806) (lf 3326217) (lf 3326217))) (node (node (lf 12215181474) (lf 6863008536317934354460) (lf 8191102056431446442020) (lf 12215181474)) (node (lf 125907840311429) (lf 9371909859828724056118) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 1103492968776024076) (lf 15772442787) (lf 15772442787)) (node (lf 3522869) (lf 6124994647185017716744) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 6125057697579801018376) (lf 286739)) (node (lf 57727112224777) (lf 1026906483658850332) (lf 8781505953182282924068) (lf 57727112224777)) (node (lf 57729796874311) (lf 1035930175722225722) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798886) (lf 1130496974890811412) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112160656171140) (lf 3539315) (lf 8191020978444014092300) (lf 112160656171140)) (node (lf 62126769446957) (lf 1144016568389681192) (lf 855785088968278072) (lf 62126769446957)) (node (lf 130305886822541) (lf 1117012562409111616) (lf 130305886822541) (lf 130305886822541)) (node (lf 110620845065368920025317422) (lf 134700912394272) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117659959222418) (lf 16107044904) (lf 8191093040436098662420) (lf 117659959222418)) (node (lf 855785096552530086) (lf 8043618180232095678508) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9003002018649834291348) (lf 1026937269984690260) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056381) (lf 138000118366250) (lf 2056381) (lf 2056381))) (node (node (lf 2885984291) (lf 14362083414) (lf 972862188887408666) (lf 2885984291)) (node (lf 17114325179) (lf 1026919677798645812) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 1130491476527284232) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 134703730999366) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 7674593206973476683784) (lf 1409392645)) (node (lf 102815948431523) (lf 9150539909450900865052) (lf 7969786164642314584102) (lf 102815948431523)) (node (lf 119311039013061) (lf 8486484160886587736122) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129454227497) (lf 1130491477466808342) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731785) (lf 837768490630152203) (lf 7010483400919983849484) (lf 2214731785)) (node (lf 3557187619) (lf 1026930672914726952) (lf 1071957873766760504) (lf 3557187619)) (node (lf 53331750412361) (lf 1144040757645852736) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584161841) (lf 1130500274499485732) (lf 7584161841) (lf 7584161841))) (node (node (lf 14698111123) (lf 126455917625396) (lf 7674755343157132083220) (lf 14698111123)) (node (lf 12416630964) (lf 954857685445673004) (lf 12416630964) (lf 12416630964)) (node (lf 122060220809366) (lf 1117010363385905238) (lf 122060220809366) (lf 122060220809366)) (node (lf 140204511576254) (lf 1130514568956166192) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 29140078370853) (lf 139653412798566) (lf 7453250305681208459296) (lf 29140078370853)) (node (lf 6644392003) (lf 837769592691966006) (lf 6644392003) (lf 6644392003)) (node (lf 140202699612375) (lf 1130517864806744072) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326241) (lf 1130534361910591562) (lf 3326241) (lf 3326241)))) (node (node (node (lf 73735) (lf 3318163) (lf 8191210127429340741640) (lf 73735)) (node (lf 103915728511147) (lf 9372062967922403770396) (lf 999890383050162214) (lf 103915728511147)) (node (lf 99740291179273090748661770) (lf 954873077803057216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407546245323) (lf 137998776467478) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14161207443) (lf 125351037239307) (lf 828739304229896204) (lf 14161207443)) (node (lf 1387139475112869908) (lf 1117010363385823272) (lf 1071964470836248644) (lf 1387139475112869908)) (node (lf 5839167571) (lf 1053952271081799752) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 137999715991588) (lf 2007219) (lf 2007219))) (node (node (lf 121506572230805) (lf 13422362688) (lf 792716004769005590) (lf 121506572230805)) (node (lf 103916399583387) (lf 9371981911925203976236) (lf 103916399583387) (lf 103916399583387)) (node (lf 136903762043093) (lf 9371981937213971415130) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227907) (lf 1103500668310323256) (lf 3227907) (lf 3227907))) (node (node (lf 8412526040113556504708) (lf 8633850931400998748188) (lf 87967910117408) (lf 8412526040113556504708)) (node (lf 117111478853827) (lf 900819987475267638) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 1103473177566429196) (lf 6913040483) (lf 6913040483)) (node (lf 3326251) (lf 6124949611188743929864) (lf 3326251) (lf 3326251)))) (node (node (node (lf 106507) (lf 3359083) (lf 972852293282758664) (lf 106507)) (node (lf 8707709976289488437388) (lf 1053941275965161512) (lf 93465468256298) (lf 8707709976289488437388)) (node (lf 1495239061920104516) (lf 1035944469373550656) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906676941) (lf 1130525562596212762) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136283269) (lf 136349911810076) (lf 7674539170375017906196) (lf 117110136283269)) (node (lf 1499191) (lf 1080992560946429992) (lf 8191291228506517274698) (lf 1499191)) (node (lf 46734814781461) (lf 981896875395989580) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800631) (lf 1130514568285077542) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269911) (lf 126457259802696) (lf 7231844337501482516506) (lf 1269911)) (node (lf 1564735) (lf 1053941275965259828) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 8634112179761805312100) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260685) (lf 1103503967247908926) (lf 3260685) (lf 3260685))) (node (node (lf 126456052375714) (lf 819740900531290140) (lf 7010528450110397169700) (lf 126456052375714)) (node (lf 8412634141899923931268) (lf 1026920777310273590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603338648727339076) (lf 1103500665357533196) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473723) (lf 5903651732698609958920) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 7010501413119470108680) (lf 1204357)) (node (lf 57728185999369) (lf 900805693824106524) (lf 972867685371658276) (lf 57728185999369)) (node (lf 57729259986953) (lf 1144016568389730362) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503999142) (lf 1103486372243030036) (lf 15503999142) (lf 15503999142))) (node (node (lf 139275) (lf 3219847) (lf 6124994649384040972300) (lf 139275)) (node (lf 91882494582086001678942224) (lf 117653516058664) (lf 8781505964177399201848) (lf 91882494582086001678942224)) (node (lf 8707854109071898083468) (lf 128649974775872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735787) (lf 1130517866417356832) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 50031738724379) (lf 100067101294636) (lf 747678908983590932) (lf 50031738724379)) (node (lf 855784546461073558) (lf 954857684640202796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48934106488855) (lf 1144030862041153620) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941725) (lf 1130522265135022122) (lf 1941725) (lf 1941725))) (node (node (lf 11208532131) (lf 128657491050586) (lf 7231862355198526914592) (lf 11208532131)) (node (lf 35738356228129) (lf 1144013269855109172) (lf 35738356228129) (lf 35738356228129)) (node (lf 53332690034775) (lf 1103478674856214536) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 134704670638150) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 765686708141637640) (lf 4630683653)) (node (lf 128654404575394) (lf 9371927859933582409756) (lf 828753595599355942) (lf 128654404575394)) (node (lf 118761216090308) (lf 1053944574500405306) (lf 118761216090308) (lf 118761216090308)) (node (lf 62129453998121) (lf 1130500273559961622) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5436088337) (lf 100059853537291) (lf 7969714092754625363980) (lf 5436088337)) (node (lf 12148170915) (lf 981896874993221672) (lf 936853181466984510) (lf 12148170915)) (node (lf 62128917192781) (lf 1117024657037197376) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 1103489671851704356) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1286173) (lf 139650057355316) (lf 720658410730946582) (lf 1286173)) (node (lf 16644513974) (lf 9371909854331165917228) (lf 16644513974) (lf 16644513974)) (node (lf 66526426882133) (lf 9371972927815693402198) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040481) (lf 134701986414640) (lf 1040481) (lf 1040481))) (node (node (lf 88253503491431971867082756) (lf 810733698323644444) (lf 792721500045443104) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 9371783759039157452854) (lf 14161633475) (lf 14161633475)) (node (lf 139652943790294) (lf 134699302060040) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227943) (lf 1130534362313244752) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3375461) (lf 7674728314962298044424) (lf 1122313)) (node (lf 103915460059277) (lf 954857684640038952) (lf 936839988938145830) (lf 103915460059277)) (node (lf 129207314784459) (lf 1117002666804314176) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207851638955) (lf 1130493676758532122) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1220629) (lf 98966515908636) (lf 972854491232124940) (lf 1220629)) (node (lf 103916265447603) (lf 128649974775848) (lf 936859778536783942) (lf 103916265447603)) (node (lf 6107586579) (lf 8486529204579442917448) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 1130496976098770982) (lf 1859795) (lf 1859795))) (node (node (lf 103914386137229) (lf 14630469696) (lf 7969849206241004863510) (lf 103914386137229)) (node (lf 9224227824150620029098) (lf 9372026947921477763116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311374647496) (lf 1053967664244621408) (lf 119311374647496) (lf 119311374647496)) (node (lf 3293443) (lf 138001058168888) (lf 3293443) (lf 3293443))) (node (node (lf 56628540153895) (lf 6715425576528734748700) (lf 936836690403262496) (lf 56628540153895)) (node (lf 125908377182403) (lf 918834385984782390) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 1130500272888872972) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 5682263782215928414216) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155085) (lf 3506539) (lf 5903624713299868942348) (lf 1155085)) (node (lf 7449485359) (lf 100059853537320) (lf 7969822198936891752496) (lf 7449485359)) (node (lf 121510062301387) (lf 1144030862041055296) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 1130493677161185312) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 12214255656) (lf 6125039689778361270292) (lf 954862087049461892)) (node (lf 30239992635415) (lf 1144046255204073512) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531270608053633044) (lf 1117004865827766348) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039929) (lf 1130525563401519142) (lf 2039929) (lf 2039929))) (node (node (lf 1826967) (lf 125358016593996) (lf 720660609754202138) (lf 1826967)) (node (lf 35738356211759) (lf 900818887963639860) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066907) (lf 9372026978707803340900) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 1130534361105285182) (lf 3211535) (lf 3211535))) (node (node (lf 57727112241189) (lf 9371765730346996776988) (lf 792723699068698660) (lf 57727112241189)) (node (lf 56630687899719) (lf 1144014369366736950) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909316706469) (lf 137998105378828) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277119) (lf 7674539163777948139528) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 6493974564656153624584) (lf 155653)) (node (lf 57728185999399) (lf 837755299040804892) (lf 7010591500505180471332) (lf 57728185999399)) (node (lf 98531217821735768159698950) (lf 9372062982216054931510) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008066820014244) (lf 1130488178797658132) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 81000833945388945089052676) (lf 3309935) (lf 6789068428839538032652) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 1144014369366392872) (lf 909823886718713904) (lf 7449468967)) (node (lf 121509793849485) (lf 1053959967663112256) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574823) (lf 1130500274231050272) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1252030384766599174) (lf 14227767336) (lf 720657308937617428) (lf 1252030384766599174)) (node (lf 101717107957927) (lf 9150395803058917769260) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 9371999943915899535436) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905573990584) (lf 1103478677137915946) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1297071879269613584) (lf 125358553464916) (lf 792718201510559770) (lf 1297071879269613584)) (node (lf 69823216672815) (lf 8633995059783214399540) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956933029609626) (lf 1130480481410842632) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 1130517868833275972) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3440973) (lf 738665112659066888) (lf 1597603)) (node (lf 58827831877675) (lf 8412634117704157593628) (lf 936838889426518052) (lf 58827831877675)) (node (lf 48933166948361) (lf 8043699252721969889338) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498697) (lf 1130517865612050452) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647179) (lf 786439) (lf 7010456379322219577356) (lf 647179)) (node (lf 16107577516) (lf 128649974513704) (lf 101162049650744) (lf 16107577516)) (node (lf 5302214727) (lf 1053967664244621376) (lf 5302214727) (lf 5302214727)) (node (lf 139654084813030) (lf 137999447556128) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 10404369013426299748362) (lf 11543511084) (lf 792714905257377812) (lf 10404369013426299748362)) (node (lf 35737953558569) (lf 1053936877918748716) (lf 35737953558569) (lf 35737953558569)) (node (lf 122610110882003) (lf 8412697199984778100822) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523735135) (lf 1103483075587145776) (lf 8523735135) (lf 8523735135))) (node (node (lf 12013854883) (lf 15704342624) (lf 6272640670563140157472) (lf 12013854883)) (node (lf 4362477601) (lf 9150639001836842729524) (lf 4362477601) (lf 4362477601)) (node (lf 69825364451407) (lf 1130507969201946632) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440925) (lf 138004682096710) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3342681) (lf 792708308187611144) (lf 13221568645)) (node (lf 26941055131685) (lf 1116978477548699676) (lf 828753597881057318) (lf 26941055131685)) (node (lf 1663051) (lf 8634112156672061128762) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 137998776188950) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1812127763) (lf 1053944574500093959) (lf 6789149493632830849036) (lf 1812127763)) (node (lf 12550824099) (lf 963886874261880872) (lf 936853183077679166) (lf 12550824099)) (node (lf 101553901350691461298454544) (lf 954873078608461896) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 1130514568150859812) (lf 811091) (lf 811091))) (node (node (lf 1279039888305635348) (lf 12214599734) (lf 6494001593950499291158) (lf 1279039888305635348)) (node (lf 1414164371814629402) (lf 1144008871808598060) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769429) (lf 1053962166686449754) (lf 66526963769429) (lf 66526963769429)) (node (lf 925793) (lf 1103489673193881656) (lf 925793) (lf 925793))) (node (node (lf 125906229502117) (lf 6641602571436743295004) (lf 7674701306558673305632) (lf 125906229502117)) (node (lf 55530505183301) (lf 981884780365217846) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 1130485979237498892) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408169) (lf 1130534363252768862) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9740205152082650513412) (lf 3539301) (lf 972852292208869384) (lf 9740205152082650513412)) (node (lf 103915460010125) (lf 1053936877918584872) (lf 792726999885283370) (lf 103915460010125)) (node (lf 1053962173263995074) (lf 112156629106752) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16175177963) (lf 1130504671874973722) (lf 16175177963) (lf 16175177963))) (node (node (lf 10182981059645083369476) (lf 116558702215196) (lf 972854492306014220) (lf 10182981059645083369476)) (node (lf 103916265447573) (lf 1053967664244621352) (lf 972891874627551302) (lf 103916265447573)) (node (lf 14698602707) (lf 8855491107652069310536) (lf 14698602707) (lf 14698602707)) (node (lf 2007269) (lf 1103486373450989606) (lf 2007269) (lf 2007269))) (node (node (lf 8117414157133615939724) (lf 16107044928) (lf 82470351978518) (lf 8117414157133615939724)) (node (lf 12685107381) (lf 837768491032854580) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 1117019159478976608) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 134702925660222) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120685952419553286) (lf 8412526031313100505116) (lf 7231871364596804927524) (lf 88859811120685952419553286)) (node (lf 125907571875973) (lf 9150539923744552026166) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 1130511268005314572) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 7674512142180183867400) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 7674566185375712411656) (lf 155659)) (node (lf 57727649128485) (lf 954848888547180572) (lf 7231979450987862016036) (lf 57727649128485)) (node (lf 57729259987013) (lf 963872580610555962) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273252903) (lf 1130493676355878932) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835717) (lf 3391859) (lf 7453151215494289850380) (lf 112711552835717)) (node (lf 62126769446959) (lf 1035930175722176552) (lf 1071953475719970864) (lf 62126769446959)) (node (lf 121510062301325) (lf 119853210615872) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438324303) (lf 1130507970812559392) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12282159251) (lf 15301640232) (lf 6493992585651732906004) (lf 12282159251)) (node (lf 101717107859607) (lf 9371765739143089799212) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 8412679184486756958292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056379) (lf 1130507971483648042) (lf 2056379) (lf 2056379))) (node (node (lf 1319068) (lf 136353669906516) (lf 84669375234074) (lf 1319068)) (node (lf 11732696719070832541742) (lf 963869282746941492) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 14832853197) (lf 1130485978969063432) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 134703328591940) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 7010510420318724866056) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 8412670146501176623132) (lf 765703203097755686) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 963872581281824826) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500754985) (lf 1130534358286712852) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731789) (lf 126450682626059) (lf 7969687071156861091852) (lf 2214731789)) (node (lf 1466419) (lf 918844280247222312) (lf 936849884542795832) (lf 1466419)) (node (lf 7449731143) (lf 1053968763756265536) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913457) (lf 1103475378200330276) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 102814874558611) (lf 12080119860) (lf 8191237155624174780436) (lf 102814874558611)) (node (lf 66524279119913) (lf 7822338316140471222316) (lf 66524279119913) (lf 66524279119913)) (node (lf 999917878962176150) (lf 1026938369496318038) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140203773386943) (lf 1103489672657010736) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1351717) (lf 126459138850916) (lf 747685506053357600) (lf 1351717)) (node (lf 5033730115) (lf 7379535399074901999670) (lf 5033730115) (lf 5033730115)) (node (lf 12913288357932669026382) (lf 137997836664840) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3211553) (lf 134703731245130) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074183301) (lf 3162463) (lf 7231979435594699227144) (lf 11074183301)) (node (lf 1351106279510458404) (lf 8634112140179386712092) (lf 855775195645329446) (lf 1351106279510458404)) (node (lf 58829979639883) (lf 9372026955618059157562) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098538) (lf 1103500666028621846) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161191059) (lf 1053958868151468043) (lf 792710507210866700) (lf 14161191059)) (node (lf 29140480991253) (lf 117654187327528) (lf 936856480001867844) (lf 29140480991253)) (node (lf 16107839692) (lf 9150548940839411433544) (lf 16107839692) (lf 16107839692)) (node (lf 2056437) (lf 1103503965503078436) (lf 2056437) (lf 2056437))) (node (node (lf 88521223397525) (lf 12483035194) (lf 747680008495218710) (lf 88521223397525)) (node (lf 105016045559963) (lf 9371972904725949218860) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691900403601495457864) (lf 9371972930014716657754) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3187075) (lf 1130514569493037112) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682631049378) (lf 7822194192156302082076) (lf 8781532972581023940640) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 1053942375476887606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510223393) (lf 1130491476795719692) (lf 6510223393) (lf 6510223393)) (node (lf 3244331) (lf 5534653800828964536328) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13422895236) (lf 3228009) (lf 909801898499457032) (lf 13422895236)) (node (lf 8707655931444491223180) (lf 98960341893160) (lf 909820588183830570) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 1144026463994478656) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177957) (lf 1130514567479771162) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516339626117) (lf 126454307012636) (lf 7010456383720266088468) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 1080990361923141672) (lf 122052770775110) (lf 9002857885867424759956)) (node (lf 14698569875) (lf 9372062992111659581512) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 134701315047462) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319063) (lf 116561655005256) (lf 6125039693076896153626) (lf 1319063)) (node (lf 12685058205) (lf 963869282075672628) (lf 12685058205) (lf 12685058205)) (node (lf 1558295504352788506) (lf 1117024657037197408) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 1130517868430622782) (lf 3178765) (lf 3178765))) (node (node (lf 15436406946) (lf 819740898383806492) (lf 747687705076613156) (lf 15436406946)) (node (lf 125908377182341) (lf 8486484158687564480566) (lf 125908377182341) (lf 125908377182341)) (node (lf 8634112179769926238370) (lf 1130514566540247052) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359031) (lf 675614715594063880) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3293511) (lf 6272631650169745866760) (lf 548883)) (node (lf 31339370061833) (lf 1053928081825726492) (lf 7453367401470543560740) (lf 31339370061833)) (node (lf 44535120453641) (lf 1053944574500143162) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526567) (lf 1103478675661520916) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112161729912964) (lf 3252619) (lf 666609717644263436) (lf 112161729912964)) (node (lf 35737416572945) (lf 109955995140136) (lf 7969849224932702535736) (lf 35737416572945)) (node (lf 8707854109071898132676) (lf 1144034160575987776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110621361578709332567638062) (lf 137999447277600) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1269787) (lf 16643981352) (lf 738671709728833556) (lf 1269787)) (node (lf 855785096552530070) (lf 9371783753541599313964) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1761367) (lf 1053958868151566420) (lf 1761367) (lf 1761367)) (node (lf 2007277) (lf 1130514568553513002) (lf 2007277) (lf 2007277))) (node (node (lf 2886000675) (lf 136353804124246) (lf 6125057710773940551712) (lf 2886000675)) (node (lf 17114325175) (lf 1053941275965521972) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 1130493675550572552) (lf 14832738461) (lf 14832738461)) (node (lf 3293463) (lf 138002265882694) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 8191102041038283653128) (lf 2483134469)) (node (lf 129205167038635) (lf 9371900838335818137628) (lf 792724800862027814) (lf 129205167038635)) (node (lf 114912455598217) (lf 8634058113476532584506) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738633) (lf 1130493676490096662) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473609) (lf 98960341893131) (lf 7231844329804901122060) (lf 3288473609)) (node (lf 3959873587) (lf 1035937872303685672) (lf 882809985267433534) (lf 3959873587)) (node (lf 62128917192783) (lf 1080992560946430016) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 1103483074781839396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14698373275) (lf 128654940913716) (lf 972858890352525332) (lf 14698373275)) (node (lf 136351858475188) (lf 8634031084182186917932) (lf 136351858475188) (lf 136351858475188)) (node (lf 1777753) (lf 1144031961552781398) (lf 1777753) (lf 1777753)) (node (lf 1148555359906676926) (lf 1103500667773452336) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 55528357437477) (lf 136355146301546) (lf 8191120068630932701216) (lf 55528357437477)) (node (lf 13624713411) (lf 8486340043499488362550) (lf 13624713411) (lf 13624713411)) (node (lf 14967070935) (lf 1103500665089097736) (lf 14967070935) (lf 14967070935)) (node (lf 3178789) (lf 1130525566220091472) (lf 3178789) (lf 3178789)))) (node (node (node (lf 188423) (lf 3342687) (lf 855758702970912776) (lf 188423)) (node (lf 97318390292621) (lf 837764092583575592) (lf 91266445000742) (lf 97318390292621)) (node (lf 99740291233317385855918090) (lf 109957605818432) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962059) (lf 1130534358420930582) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013756563) (lf 128649974775819) (lf 855760899712466956) (lf 12013756563)) (node (lf 11363446580124630417428) (lf 119853210615848) (lf 7969930296323065118788) (lf 11363446580124630417428)) (node (lf 6107603027) (lf 1080973869248675912) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 1103512761596231716) (lf 2056419) (lf 2056419))) (node (node (lf 88521223348365) (lf 13690830912) (lf 7969822184643240591382) (lf 88521223348365)) (node (lf 105015911276715) (lf 8855491092258906521644) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762043081) (lf 9371999951612480929882) (lf 136903762043081) (lf 136903762043081)) (node (lf 3252619) (lf 1103503966845255736) (lf 3252619) (lf 3252619))) (node (node (lf 1026919682631049348) (lf 8855211860285916020764) (lf 1071944679626948640) (lf 1026919682631049348)) (node (lf 125907571876035) (lf 8486403093894271664182) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 1130494775330652172) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 6493884492663606050824) (lf 3457325) (lf 3457325)))) (node (node (node (lf 221195) (lf 3391851) (lf 999873891047030792) (lf 221195)) (node (lf 3288719403) (lf 1080962874132037672) (lf 1071950177185087530) (lf 3288719403)) (node (lf 1495239061920104460) (lf 1053958868151468096) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676909) (lf 137999044902938) (lf 15906676909) (lf 15906676909))) (node (node (lf 810733704834072708) (lf 139648446742556) (lf 7969687075554907602964) (lf 810733704834072708)) (node (lf 34638441930791) (lf 1117021358502264872) (lf 972891875701358672) (lf 34638441930791)) (node (lf 48933972254741) (lf 1026932871938179148) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 1103496269055787046) (lf 7986798679) (lf 7986798679))) (node (node (lf 1564827) (lf 131954818023496) (lf 720660607472500762) (lf 1564827)) (node (lf 35738356244535) (lf 1080962874132135988) (lf 35738356244535) (lf 35738356244535)) (node (lf 121510733439179) (lf 8855473108646722584676) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293453) (lf 1130525565012131902) (lf 3293453) (lf 3293453))) (node (node (lf 26940786663461) (lf 8486322014807327686684) (lf 765702103586127908) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 1035927976699232310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603338648727339044) (lf 1103503963892465676) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3506491) (lf 6051225685288554807304) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 7231862342004387381256) (lf 1335429)) (node (lf 89464347826477860678582308) (lf 8412616103305648078876) (lf 90166933372964) (lf 89464347826477860678582308)) (node (lf 48933703852101) (lf 7896107285733515526202) (lf 48933703852101) (lf 48933703852101)) (node (lf 15973802150) (lf 1130507970007253012) (lf 15973802150) (lf 15973802150))) (node (node (lf 139271) (lf 3416479) (lf 675616914617319436) (lf 139271)) (node (lf 91882494649641645491191824) (lf 119852807749672) (lf 909828284765225016) (lf 91882494649641645491191824)) (node (lf 5436465227) (lf 131948912312384) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735783) (lf 1103500666699710496) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 50031738707987) (lf 102266124582956) (lf 7969759133148945661972) (lf 50031738707987)) (node (lf 1515577) (lf 963864884029161516) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 8634103163766457532500) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941693) (lf 1130525563669954602) (lf 1941693) (lf 1941693))) (node (node (lf 11476967587) (lf 131956025983066) (lf 738678304516898848) (lf 11476967587)) (node (lf 35738356162593) (lf 8634103146174271488052) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701915) (lf 1130500272620437512) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 138003608223814) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 7674611221371986198536) (lf 4630814725)) (node (lf 128655344107691) (lf 1026906483659112476) (lf 7453313359374526644262) (lf 128655344107691)) (node (lf 114362699776136) (lf 1080966172667281466) (lf 114362699776136) (lf 114362699776136)) (node (lf 108807751488355205487820872) (lf 1103483073842315286) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5436219409) (lf 102258876825611) (lf 720652913172807692) (lf 5436219409)) (node (lf 12148170899) (lf 112156629106728) (lf 999903577189695550) (lf 12148170899)) (node (lf 62128917192777) (lf 1144046255204073536) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124990160) (lf 1130511269615927332) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 18143888236565) (lf 102266795671606) (lf 6125057705276382412822) (lf 18143888236565)) (node (lf 16644513972) (lf 8634058105779951190060) (lf 16644513972) (lf 16644513972)) (node (lf 53332287348809) (lf 9150621006130030886998) (lf 53332287348809) (lf 53332287348809)) (node (lf 1040449) (lf 138000521297968) (lf 1040449) (lf 1040449))) (node (node (lf 88255274378863047984037892) (lf 900805692213231644) (lf 792721502327144480) (lf 88255274378863047984037892)) (node (lf 15235375299) (lf 900819985864589366) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018385) (lf 137997836943368) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 1103503968992739416) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40134925950981) (lf 3391845) (lf 7969876220142187741192) (lf 40134925950981)) (node (lf 103915728511141) (lf 963864884028997672) (lf 972868785957175334) (lf 103915728511141)) (node (lf 129207314768067) (lf 1144024264971190336) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224444023324234498250) (lf 1130494776270176282) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 46732801122323) (lf 100066027552796) (lf 76972793839628) (lf 46732801122323)) (node (lf 101716973740197) (lf 131948912312360) (lf 972888576092618822) (lf 101716973740197)) (node (lf 14430150867) (lf 8634112164368642523208) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 1103478676869480486) (lf 1859763) (lf 1859763))) (node (node (lf 121506572181645) (lf 786496) (lf 8191210135125922136086) (lf 121506572181645)) (node (lf 9224227824150620029082) (lf 9372062976718496792620) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136354006221012) (lf 1080989262411497568) (lf 136354006221012) (lf 136354006221012)) (node (lf 3318163) (lf 1103512762938409016) (lf 3318163) (lf 3318163))) (node (node (lf 30239724199971) (lf 6862999529118679597084) (lf 1071944679627227168) (lf 30239724199971)) (node (lf 117111747322053) (lf 8412634131997808754742) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772459235) (lf 1103483073171226636) (lf 15772459235) (lf 15772459235)) (node (lf 3260721) (lf 5903624711100845686792) (lf 3260721) (lf 3260721)))) (node (node (node (lf 42333143965709) (lf 3539307) (lf 6051198665889813790732) (lf 42333143965709)) (node (lf 3154468903) (lf 918834384642424872) (lf 828759095439196208) (lf 3154468903)) (node (lf 130306155323595) (lf 981902372551442496) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856929895) (lf 1103473178908606496) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822230220957683957892) (lf 12482723880) (lf 6493974571253223391252) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 810742495222071340) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522401300) (lf 1144026463994642508) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121032793) (lf 134701315325990) (lf 8121032793) (lf 8121032793))) (node (node (lf 1827007) (lf 128656551526476) (lf 6789140494130157486106) (lf 1827007)) (node (lf 69823350956087) (lf 8412616116499787612212) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 8855491124144743727206) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 134703328313412) (lf 3244303) (lf 3244303))) (node (node (lf 31339370061863) (lf 837755296893321244) (lf 7453277329477995986980) (lf 31339370061863)) (node (lf 98530627489893313900199942) (lf 8486529194683838267446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260036) (lf 1103512759985618956) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309887) (lf 693629116385280008) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 7010483398720960593928) (lf 286725)) (node (lf 57727112241161) (lf 8633913981795782049820) (lf 828752496087728164) (lf 57727112241161)) (node (lf 1646665) (lf 900822184887844922) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1103469879568367636) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 7010429357724455305228) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 102258876825640) (lf 936845484885590064) (lf 7449600047)) (node (lf 130305886871693) (lf 1080981565829988416) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574799) (lf 1103483074513403936) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1252047976952643590) (lf 14362001448) (lf 7674566191972782178324) (lf 1252047976952643590)) (node (lf 101717107957911) (lf 7896026213243641315372) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510599237829) (lf 9150666036628746534988) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089211) (lf 1130500274902138922) (lf 2089211) (lf 2089211))) (node (node (lf 1297089471455658000) (lf 126458065109076) (lf 828747000811290650) (lf 1297089471455658000)) (node (lf 11732417495893935570990) (lf 7896161325630509187124) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 9224362949183415074970) (lf 1103463281693196296) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 1103500669115629636) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106663500726404) (lf 3457357) (lf 6272640657369000624136) (lf 106663500726404)) (node (lf 58827831894059) (lf 8633995046589074866204) (lf 972867686445547556) (lf 58827831894059)) (node (lf 57729259970569) (lf 8633995063081749282874) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273498665) (lf 1103500665894404116) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647215) (lf 786443) (lf 7231817308207136849932) (lf 647215)) (node (lf 16107577516) (lf 131948912050216) (lf 1071957873766481976) (lf 16107577516)) (node (lf 6375989323) (lf 1080989262411497536) (lf 6375989323) (lf 6375989323)) (node (lf 139654017663206) (lf 1130534359092019232) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10537361555) (lf 125355869110316) (lf 8191183112428646236180) (lf 10537361555)) (node (lf 66524816023607) (lf 1116987273641459756) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441748119) (lf 8634058128869695373398) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523735103) (lf 1130504673351368752) (lf 8523735103) (lf 8523735103))) (node (node (lf 15235080355) (lf 16107044960) (lf 6494001599448057430048) (lf 15235080355)) (node (lf 11806208975238511067168) (lf 9371999930721760002100) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 69825364418639) (lf 1103489669972656136) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490077) (lf 1130517869235929162) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 828737102924939272) (lf 10000375941)) (node (lf 26941055131661) (lf 1144000075715575836) (lf 8781478932684030279718) (lf 26941055131661)) (node (lf 50032947060803) (lf 9371981919621785370682) (lf 50032947060803) (lf 50032947060803)) (node (lf 1925227) (lf 1130514567211335702) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 1053944574500093963) (lf 747674510937079820) (lf 10134659219)) (node (lf 12550824083) (lf 116554675683368) (lf 972881980096708670) (lf 12550824083)) (node (lf 132505178579145) (lf 8412670170690432434248) (lf 132505178579145) (lf 132505178579145)) (node (lf 811059) (lf 1103496268921569316) (lf 811059) (lf 811059))) (node (node (lf 1279039888305635340) (lf 136351656640566) (lf 6789149499130388987926) (lf 1279039888305635340)) (node (lf 1414164371814563866) (lf 8486529189186280128556) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526426865737) (lf 1080983764853325914) (lf 66526426865737) (lf 66526426865737)) (node (lf 925761) (lf 134702523007032) (lf 925761) (lf 925761))) (node (node (lf 125905692565637) (lf 774704902110019612) (lf 855771897110446112) (lf 125905692565637)) (node (lf 55531042054213) (lf 100062001102902) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338081) (lf 1103466580496564236) (lf 6510338081) (lf 6510338081)) (node (lf 3522857) (lf 134706147213416) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9740205152083120300038) (lf 3359079) (lf 74773770584072) (lf 9740205152083120300038)) (node (lf 130303739076749) (lf 1080958476085461032) (lf 828755794622611498) (lf 130303739076749)) (node (lf 128657491845314) (lf 1026932871938015296) (lf 128657491845314) (lf 128657491845314)) (node (lf 15906726117) (lf 1130507970409906202) (lf 15906726117) (lf 15906726117))) (node (node (lf 99516339626131) (lf 117658213859356) (lf 1071933684510949388) (lf 99516339626131)) (node (lf 101716973625493) (lf 1080989262411497512) (lf 114356189265990) (lf 101716973625493)) (node (lf 14430134467) (lf 9150639012831959007304) (lf 14430134467) (lf 14430134467)) (node (lf 2007253) (lf 1130507971215212582) (lf 2007253) (lf 2007253))) (node (node (lf 8117414155484147122316) (lf 16643981376) (lf 1071939182068809750) (lf 8117414155484147122316)) (node (lf 12685107373) (lf 837768493180338228) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224275530) (lf 1080992560946430048) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260681) (lf 138001460543550) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120685952352403462) (lf 9150395794262824747036) (lf 747687702794911780) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 963870382258569270) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 134699570216972) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 666607518621007880) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 720650714149552136) (lf 286731)) (node (lf 31338833158153) (lf 981870486714056732) (lf 855774093852000292) (lf 31338833158153)) (node (lf 40136939708425) (lf 981886979388473402) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 1103473178103300116) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552966797) (lf 3424627) (lf 7674512144379207122956) (lf 112711552966797)) (node (lf 35737416605737) (lf 1080966172666970152) (lf 972874283515314224) (lf 35737416605737)) (node (lf 130306155323533) (lf 1053962166686400576) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324271) (lf 1103489671583268896) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118209782145171) (lf 15435874344) (lf 7010501419716539875348) (lf 118209782145171)) (node (lf 100617327796375) (lf 837764092986343468) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 9150548947436481200212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056429) (lf 1130511270018580522) (lf 2056429) (lf 2056429))) (node (node (lf 1335331) (lf 139652204838996) (lf 1071941381092065306) (lf 1335331)) (node (lf 12819325111) (lf 8634040095779488186420) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 1130488177992351752) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 1103512763743715396) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 747672309632122888) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 8486457122796149047324) (lf 6789194543922755797030) (lf 90068884532267570048622602)) (node (lf 57730333745161) (lf 9371909862027747311674) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273269289) (lf 1130488178931875862) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 3288473613) (lf 139646432772107) (lf 6125039685380314759180) (lf 3288473613)) (node (lf 3691421747) (lf 954873077803057192) (lf 972878681561825336) (lf 3691421747)) (node (lf 7449862223) (lf 1080990361923141696) (lf 7449862223) (lf 7449862223)) (node (lf 7584210993) (lf 1130496975964553252) (lf 7584210993) (lf 7584210993))) (node (node (lf 120407060603027) (lf 12080382004) (lf 909808493555925012) (lf 120407060603027)) (node (lf 66524816023593) (lf 918828888426643500) (lf 66524816023593) (lf 66524816023593)) (node (lf 118761685926038) (lf 1035945568885276758) (lf 118761685926038) (lf 118761685926038)) (node (lf 140204511707358) (lf 134701986136112) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 55528088969251) (lf 128658162139236) (lf 6789167519026456641568) (lf 55528088969251)) (node (lf 5033746499) (lf 7896044233139708969014) (lf 5033746499) (lf 5033746499)) (node (lf 12913288357932668993614) (lf 1130514566271811592) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3244321) (lf 138002266128458) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221666949) (lf 3211615) (lf 855758700689211400) (lf 13221666949)) (node (lf 1351106279510409228) (lf 9371981903129110954012) (lf 909818389160575014) (lf 1351106279510409228)) (node (lf 58829979607107) (lf 9372062984415078187066) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545428901930) (lf 1130525562327777302) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10403111059) (lf 117654187327499) (lf 8781442889593360089100) (lf 10403111059)) (node (lf 31339638464533) (lf 1026938369496236072) (lf 972885277557702724) (lf 31339638464533)) (node (lf 16107839688) (lf 9150566955237920948296) (lf 16107839688) (lf 16107839688)) (node (lf 2007267) (lf 1130525563267301412) (lf 2007267) (lf 2007267))) (node (node (lf 88521223397517) (lf 126456320278586) (lf 765694404723032086) (lf 88521223397517)) (node (lf 103916399648939) (lf 8634112148975479734316) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691900407449987498056) (lf 8634112174264247173210) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195139) (lf 1103496270263746616) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284114751620) (lf 774704904257503260) (lf 909815090625691680) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 1116992771199598646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738332016672) (lf 1103472078054785036) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260715) (lf 5682227753418909384712) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13422895236) (lf 3309929) (lf 7969930263337716285448) (lf 13422895236)) (node (lf 8707709976289488486540) (lf 900818886352863272) (lf 936842186350706730) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 116554675683392) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 1130517866014703642) (lf 16175177933) (lf 16175177933))) (node (node (lf 117108525670533) (lf 128653330300956) (lf 7231817312605183361044) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 1117019159478976552) (lf 1071978764487606342) (lf 9002857884217955877012)) (node (lf 8043744303020015894674) (lf 8634031101774372962380) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800679) (lf 137999849930790) (lf 8523800679) (lf 8523800679))) (node (node (lf 1564833) (lf 117661166649416) (lf 6789122479731647971354) (lf 1564833)) (node (lf 12684992669) (lf 98962489475124) (lf 12684992669) (lf 12684992669)) (node (lf 122610379350227) (lf 1144046255204073568) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195149) (lf 1103500668712976446) (lf 3195149) (lf 3195149))) (node (node (lf 126456052375714) (lf 7527091322972686172188) (lf 6494019616045590200356) (lf 126456052375714)) (node (lf 8412670172896167502018) (lf 9150566945342316298294) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 1103496267310956556) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7674521149379438624776) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 6493992579054663139336) (lf 548899)) (node (lf 57728186064937) (lf 1116978477548437532) (lf 909817289648947236) (lf 57728186064937)) (node (lf 57730333745223) (lf 1080966172667019322) (lf 57730333745223) (lf 57730333745223)) (node (lf 15973802210) (lf 1130500273425743892) (lf 15973802210) (lf 15973802210))) (node (node (lf 112161730035853) (lf 3449251) (lf 8781316788803793485836) (lf 112161730035853)) (node (lf 62126769446953) (lf 112155286831144) (lf 8191210153817619808312) (lf 62126769446953)) (node (lf 8707854109071898132620) (lf 125351037239360) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110621361578709332299202606) (lf 1130514567882424352) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 32437539397651) (lf 17046683688) (lf 6494001592850987663380) (lf 32437539397651)) (node (lf 828762948696850582) (lf 900814488306450476) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 52232775721031) (lf 1080980466318442580) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007261) (lf 1103496269324222506) (lf 2007261) (lf 2007261))) (node (node (lf 3422871587) (lf 139652339056726) (lf 6493992592248802672672) (lf 3422871587)) (node (lf 139650796044470) (lf 1080962874132398132) (lf 139650796044470) (lf 139650796044470)) (node (lf 995415378645057692) (lf 1130494775062216712) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3326231) (lf 134704133701702) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 747672311913824264) (lf 4630618117)) (node (lf 129205167022243) (lf 963856088607408156) (lf 7010591501604692099110) (lf 129205167022243)) (node (lf 119310502109321) (lf 9150566947541339553850) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500738601) (lf 1130494776001740822) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957257) (lf 1026919677798285323) (lf 720652910891106316) (lf 5435957257)) (node (lf 12282405043) (lf 1053952271081603112) (lf 882809987549134910) (lf 12282405043)) (node (lf 53331750395977) (lf 1117021358502264896) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107185) (lf 1103486373316771876) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120409073868947) (lf 131953475846196) (lf 6272613643467817746454) (lf 120409073868947)) (node (lf 136351858475188) (lf 8043744281021662281772) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332287348821) (lf 8486529212276024311894) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040505) (lf 1103503966308384816) (lf 1040505) (lf 1040505))) (node (node (lf 55528894308389) (lf 139653681234026) (lf 765699904562872352) (lf 55528894308389)) (node (lf 14161584323) (lf 8633913996089433210934) (lf 14161584323) (lf 14161584323)) (node (lf 17114587355) (lf 1103503963624030216) (lf 17114587355) (lf 17114587355)) (node (lf 3162407) (lf 134704133898320) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3490145) (lf 8781505937789120135176) (lf 319495)) (node (lf 103915460059301) (lf 94562295316520) (lf 1071947978161831974) (lf 103915460059301)) (node (lf 99740291233317385788735498) (lf 1035937872303685696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962027) (lf 1130491477735243802) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161240211) (lf 10469310492) (lf 909804095509413900) (lf 14161240211)) (node (lf 1387137825643986964) (lf 1117012562409111592) (lf 936856481612562500) (lf 1387137825643986964)) (node (lf 6107619411) (lf 1117002666804510792) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 1130534359360454692) (lf 2056403) (lf 2056403))) (node (node (lf 103914654638221) (lf 14227767360) (lf 8191183113528157863958) (lf 103914654638221)) (node (lf 105015911276699) (lf 9371999926323713490988) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762026697) (lf 9372063002007264231514) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260675) (lf 1130525564609478712) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 9150359765465805717532) (lf 7674755349754201849888) (lf 1368103)) (node (lf 117111747289283) (lf 9371846809433940754486) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 1103475376589717516) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 630578719320277000) (lf 3178801) (lf 3178801)))) (node (node (node (lf 352267) (lf 3441003) (lf 5534689831825006821388) (lf 352267)) (node (lf 3288719399) (lf 1116991671687872552) (lf 972870984980430890) (lf 3288719399)) (node (lf 1495237412451287052) (lf 1080980466318344256) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906480301) (lf 1130534358689366042) (lf 15906480301) (lf 15906480301))) (node (node (lf 954848892909928580) (lf 11543085096) (lf 693635713455046676) (lf 954848892909928580)) (node (lf 34638441930775) (lf 1144042956669141032) (lf 1071978764487688286) (lf 34638441930775)) (node (lf 1531272257522516036) (lf 1053954470105055308) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798647) (lf 1130517866820010022) (lf 7986798647) (lf 7986798647))) (node (node (lf 1826971) (lf 136352864600136) (lf 7674566195271317061658) (lf 1826971)) (node (lf 35738356244527) (lf 1116991671687970868) (lf 35738356244527) (lf 35738356244527)) (node (lf 121510733373595) (lf 9150639028225121796196) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326221) (lf 134702925938750) (lf 3326221) (lf 3326221))) (node (node (lf 31338833174565) (lf 8633895967397272535068) (lf 6789194542823244169252) (lf 31338833174565)) (node (lf 8412670172895966150788) (lf 1053942375477149750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603336999258325028) (lf 1130525561656688652) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522875) (lf 6125012661583527231496) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 738665110377365512) (lf 1597573)) (node (lf 89464347826477860678582280) (lf 8486403079600620503068) (lf 1071946878650204196) (lf 89464347826477860678582280)) (node (lf 57729796874309) (lf 900822186498523194) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857387704486) (lf 1103489670777962516) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 385041) (lf 3383707) (lf 675616916899020812) (lf 385041)) (node (lf 91882494649641645491159056) (lf 6442975272) (lf 936849882932101176) (lf 91882494649641645491159056)) (node (lf 5436465223) (lf 136347495694400) (lf 5436465223) (lf 5436465223)) (node (lf 1144046262788374758) (lf 1103503965234642976) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10404224881745549475850) (lf 11543248940) (lf 765693307493105684) (lf 10404224881745549475850)) (node (lf 35737953558581) (lf 981879282807078956) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232641372183) (lf 9150611997831264501844) (lf 52232641372183) (lf 52232641372183)) (node (lf 1810621) (lf 134701583761450) (lf 1810621) (lf 1810621))) (node (node (lf 12013838499) (lf 139652607492186) (lf 7453223284083444187168) (lf 12013838499)) (node (lf 4362592305) (lf 8855464075059188760628) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701911) (lf 1103483072902791176) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 16442523718) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 765686710423339016) (lf 9463472261)) (node (lf 1053944578930204834) (lf 1035913683048071196) (lf 7674674288259443916838) (lf 1053944578930204834)) (node (lf 118760746287240) (lf 1116994970223116346) (lf 118760746287240) (lf 118760746287240)) (node (lf 108807456308923179341512744) (lf 1130504671606538262) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1204243) (lf 954865381221548043) (lf 6789140486433576091660) (lf 1204243)) (node (lf 12550856883) (lf 1035940071326973992) (lf 104460584534078) (lf 12550856883)) (node (lf 101553310987325458780586000) (lf 1144050653250650176) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507124990128) (lf 134701180829732) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 18143888236557) (lf 12214337590) (lf 6789140491931134230550) (lf 18143888236557)) (node (lf 1531963) (lf 1026915279752134700) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 9372026971011221946454) (lf 66526963769431) (lf 66526963769431)) (node (lf 991345) (lf 1130534360165761072) (lf 991345) (lf 991345))) (node (node (lf 99517413499043) (lf 85768349745180) (lf 7010591498306157215776) (lf 99517413499043)) (node (lf 1017928978064244931) (lf 918834384642506806) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6510338137) (lf 1130534357481406472) (lf 6510338137) (lf 6510338137)) (node (lf 3309863) (lf 134704670769240) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061023700435124228) (lf 3424613) (lf 882780300735184904) (lf 9740061023700435124228)) (node (lf 97318390243469) (lf 981879282806915112) (lf 999890383721447462) (lf 97318390243469)) (node (lf 119860459299010) (lf 954875276826345536) (lf 119860459299010) (lf 119860459299010)) (node (lf 9224444023324234498218) (lf 1130496975293464602) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 46732801187861) (lf 10469507100) (lf 1071933684510670860) (lf 46732801187861)) (node (lf 101716973740181) (lf 136347495694376) (lf 999910174259494982) (lf 101716973740181)) (node (lf 14698586323) (lf 8855473093253559795784) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 1130500274633703462) (lf 1728691) (lf 1728691))) (node (node (lf 6936696433977169445004) (lf 15301640256) (lf 909809593067552790) (lf 6936696433977169445004)) (node (lf 9224227824150619963546) (lf 819754092523339828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136354006221000) (lf 1117018059967332448) (lf 136354006221000) (lf 136354006221000)) (node (lf 3350935) (lf 1130534360702631992) (lf 3350935) (lf 3350935))) (node (node (lf 88858040197222780681601030) (lf 810733699129049116) (lf 6494001601647080685604) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 9371864823832450269238) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789635) (lf 1103486371706159116) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 6124985639985762959368) (lf 3309873) (lf 3309873)))) (node (node (node (lf 42333143932933) (lf 3162479) (lf 6124985642184786214924) (lf 42333143932933)) (node (lf 4228243499) (lf 981884780365135912) (lf 855780690921766960) (lf 4228243499)) (node (lf 114912724082829) (lf 117654187327552) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574827) (lf 1130494776672829472) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954862087519248516) (lf 524328) (lf 6789122476433113088020) (lf 954862087519248516)) (node (lf 65424633159703) (lf 810742497369554988) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237843) (lf 8486529206778466173004) (lf 121510599237843) (lf 121510599237843)) (node (lf 8120901689) (lf 137999850209318) (lf 8120901689) (lf 8120901689))) (node (node (lf 999903581619568790) (lf 131955086458956) (lf 738675008263716890) (lf 999903581619568790)) (node (lf 34638576148527) (lf 8633977045384704884788) (lf 34638576148527) (lf 34638576148527)) (node (lf 120410684874907) (lf 9372026979807314968678) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 138001863196740) (lf 3260687) (lf 3260687))) (node (node (lf 26940786663433) (lf 7379535384781250838556) (lf 7674638258362913259556) (lf 26940786663433)) (node (lf 98531217785703672605851654) (lf 9371981917422762115126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820260004) (lf 1130534357749841932) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3350935) (lf 6051252706886319079432) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p38406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cdc13581bb0db21b349bf8309062207a41758a6314e6299471c809508d20094385870908ce05d459b801d012204ec0be816f26e929ce531801d0e1e1c2438386d50d9a2bac57b8a730d0a2bcc3608095098e122c0368ab70c062a340dc8ae4951b3af46ca840f1d8129963868707044a2a4c3448a8c94c71c243838a6514d61a2453153759d023c1c72f8f1d1e2a02e413d8075018a002e257856500152cde3868709059d06ee389870f0e1a1c2459b93ab278e06ec13582cf834609020ddc70d0e0e0e5c59b8243275a4eac76b82551e46064c9e393c91ebe4f2c17983111caa01549e681050f1a1d343da81bb0f1e1d443a7807727a23eec9e982cf007a00bc9ba8f90859f1c2c3848019075211947d983af1f4906ee014804703760b3c71653d3832601dc245847f1f223ecc01e83ad00314f4617993c70622395402a816f1d4e4f3408287910eaa1df49e58b37275a095479180770e1a1c2405d817d1f8a4e042e280a915b6089c54553cf8c0e10129e6c0c502ea39da9e5d3ab278e4f247af8ed7275a083c9e553c98e1a1c1c1848396a78f4eac76b93ad1e064f1c0fc93caa78f3c0c9e48f3f279a2cdc9d682551e4609f403b80570e1a1c1c0be8fc5270202a43be87550f764f1a9e6d3ad02de3a9c05993cba72a36fa9e4d3ab1dae3c0c0c881751cee01d49e493c1017205bc75353c9a70205f47e253c184ee015c386870701521df43aa83970f760bcc0ef53aba75a2cdc386870704b2097c0248f231e7e01dc13a817d02f205bc7e28e551d4e4e0402a80b901521df43aa87bb27823c0c9d593c7a71e4f161798396a75707fc9d553c1a75a2cdc12c8f2300ee097c79f827502fa3f149c081791caa01540b78ea7017202a43be87550f2205d473b80c5033607ac9dac2f3020907569c6938103a94eb66ff816f1d4e02b403987130e224f0479193b502fa05e40ba8fc51caa39dc0b2813f018a01549c087090e0e4eb4054827d1e0607ac17981050f1a1e3c3a687510f561e6c0c38121023e16741138a50a76b37fc59b816f1d4e05d473b813f27823c8c389870f04e2066c781827d00ae009405680730e161c240be817908ce3f1472a8fb3270203142b293b4a787226c3cd53c19bfe2cdc9df816f1d4e02b403982430e1a1c2c384825104823b5c012803502ea39dc09f80830eda1d343cc817d02f2119c7e28e551f6603142b28120a77f1c4c387870d0e1209bc9dec2732777067412053b9913220329dbc49f00b202a43bc877d0e9a1d544168811097e166c1fe53b5824202a440fc79b0eb3226c3bd400b82421e6c3cf87510eb21dec40f80a9001611429d9c79f1106207a9d7c7ab030d4eb60628055275d2cde0b78b3705423cfa59bd39d1e462cdc1228ed7048e37fc0248ea7275a36fc9d9813b01214ece02980b904ea01dc0be817902ea3f1472a8e7727024ec606280a9275f1de43bd877d0e9a1d443aa87ab0f361e440c381210b36041a9d6c04900d14eae0348dbea7531e4c9d3c8830f794e96082805f27471e3444c876096771eb459cc89b0f0d2cde59b8b3916754e860218068966f1c2c36b817d02f23f1472a8fa50a66147c59b539f913e222a59dc7070dae05f40bc8fc51caa3e94299851f16754e76386870904794e6e05d8fbaa73311fc23153978eba1efa59cc6d702fa05e47e285a30b3a14cc59c5395807e01a243ac89d10e94e4e3df80a90eba1e020eac1711f8907360e6801d03a94e46386870706160e5a9c7c19503bd4e3614c938b81521f5c9c4c8990ef14e1e05e82990fae1d343bc80a9093e3e929c2c13b027a04fc7168dff2707011c048538189563e929bfc70d0e0e0e5a9beced726f7066c0f55379833607b29bbc70f0daa1b3402180450c054dd69888dbea6e7007c01281caa6e30114988536f8e121c1c35347318d3a1cc29b2d3650fdd1c1637385530e09069e0d281a70dc14db637185570e014dae08d81448a471bd41fd8522a6d34ca401353678dc613742a980f10a1d1fb644f87eca6cb227c3f1536389aa13e29b0c58d0e41223e44786ca906f225c41b4847908e227c3d1535f8e0e1cc29aec6e30e054d6e41a9359913e211a9abc6e30e014d562b493538d96212444b888e907f148c41a889f107d4d46386835d06be0b1411d47a58f4a1f9644b87e4a69f135c2b4534d8042008c2f6534b835608ea9a4c4d509b60f2c00c880511321d2a9a3c539268b134c27b53438036008c1f85341833e0674999533fa6664cf60ce823aa677067412b8238a0df4cec837841320c94cee9989071082e418a99cc0f50042074299bc29b266b1edc44c87d686c31c341b38360a6671c341b0533188521044833400180120014000849f0822146c1fe8107265f204c996c8830f254cae1b282b905d54ca60cf81a10dc14c9e384846680d710e40355325819a13ba991c49d09854c8621b806aa63f05c4989484d9132213298ec0c701ed4c6e594836718354c663718704a62f1c1c384870d18954c5644c882ca62736bc2b28db8a61f0ed49875311886a01aa987c47908bd4c360e481c3004d4c2e33b86d70da24c262ca836f0e414c1e2ca8720a60b068c11c485d913a2172981c44b0ad94c0636d81eb0c354bfe27084e3004d1a0e340868301514bf62cd92fb89ae159a218c53d096e10c297cc4b9097a33ea218c3fb0861) (ReplayFast.packedGroup 6 0x36640ff88f6915b09dc02b87070e121a9c35186070d524cdc9f748a185ce072a3e4c1ff12210c4614483108d23015c3bf87bd01521a440f34755845a02a43ac87ca8e9b22643e44311837629cc02b827b00161b5445680b90eaa2284188807901521de43a6876d0c3e245c014803f008601149df939d14ca298c0fa8dd11d7a11bc0434a65a862504c6ec491780d21d52188c75514e6002c36a861f03761c3c385870900d2007c01f8043277e1afca11831108ce5082450c4af095a05f47ce4755915a06ec5398755114212b46d648a1837629cc4568755017222846cc807714ca24461008dbc91431c34384823d04824efc12c818f286605d49e080751b1d1d560ff87090e0e22843aa89170d1a2442575d41d0056017a3aac1ff0172015c13d87090e0e02a43bc877d0e9a1d543b087bb00be245c48880070d120782532c195278122b65398057037609ec00587090e0e1b54a17816f2836364c0ff861f1d2a12b430788ad15d62bc4a1e867f1d0229949c5543d8e1a1c24120818f278150ee385870908c65074234943980560212a1bc1950c1e079aa1ac8950f755086a108ec4a86707d40ff8d94a863092c1238eaea85f05bc03487130e2200fc021804102ea4efc6e681651cf6382472b8141049607d44dc542da72a3732a15c7af284f22543b24a73a722002ca0f942714e5507e03a941e94e7002c71b8055037650a413d80a90efa1d543c8942500aa1c343838a72a85312b477753d380aa02a49e9810aa84f02d40578d97272a3752a12c0c5283d1fbe44f87eea847182c3078fa0a843090c122939d1e29507e0ba8e5ca83b1c2c38484631bd211fc7cc4d7d8c1235f2a0dc0b9016a364aa0cccb70e6e32e2a0bc7090e0e32b49ed86851971505609d8120a82709146e854119de6183c7ca540f91361dba9c5d38b0535503672e940b8c1e39aa9cfc5f50d964e7c42d54098e4a35529e8c04901212d4e44d87ca969f4f443dd43118e121c1c5a78b530cfe0c42a03c13f01520214a02c77911321db2a01c03f012150063898711007e01040b353ff895212b47ca475f902e02a43af87828ebb1edc3df874d0eba1d8440a93aaa7fb1df405453fb81521de43be874d0eaa1d8440893aba756018a9fcc0a907fe1df49fbc89510214fd63df885310294fce02b80591ddd4fc60c78240a7df06540f053998e161c249cc53ed8e1a1c1c36c8317072d2d6e1d7851f08092d5630783fe96a312b47984af78c920ebc2b2845686231c243838b5116aa1a245ad400b80164efc9ce81bb15ee37640b78310a7c71e4408253e1818a05d472f43119e0e02bc039827b0e1a1c1c7408397062205f40ba8e391e3a4f8472f4af78376002c9e493bf0e261c44386870700ee0a049f1816f072e0bcc188817d02ea05949f6824727e612bc57b80af048e4fbc7198e2f07464fc29f9cea11ce64f5c9f8c13f138d4fbe02a828100ee02a43be87550f2204149f780c51ce54fbe02a81050212031428f8e6aa7db37346e28df71b9202e402a84af018a4f2a547caf3044a2a3a9f5c055016a085405487790efa1d343aa87610f224fa602f800502094ec69d880a8a7c706ec0058ddb02de4f8a9f3c5150b754f960208068a7c70a0403b870d0e0e3a141cb80ad062205f40ba8e3b1e7239849f0c4af027e3c9a005d3cd00154f7e9e980a8a7974f2c05453dd912a1e429edc7090e0e32f465a8689195d4f6674a83a31e914f5e75083a31ead4f563848707154a2aac33f8aa695ef09ec71f8e891cca015406280b9020a2bdc9e9c79127a322543be53cd83364e229e5c77f265a04129dad3b51b42085c6de53b5842a08647ad53b18f020a749d6c75d0fbd4eae00483fea7131b5430b81eca6eb09ec9c6805500b2391255bc07500ee397a3a8c1552705082644c878c8017002c389870f166e09ac0dd817d02f205d40b78ab700ee0a049ba875103d60c249ca8208a6eb3acc71a8e5b1cf63b3c05c84af1e4e04ec09e8091008e38323a8c1bb166e2adc140807702de05e40be87511d0a38ec79c84af15ca4e546ce4f2780aa4ec2572c055005e02cc02f88b181524e243b0475183762cdc0058ab7032605bc0ba817902fa1c4c387826b048a11543a8870d0e0e0e5c17988b08ea31c2c384809d017202f43a88e9b27323a5a458c28100ee22c472b8e331d42031402a84af01521df43aa8e950f22147c08548b1850201dc3838ae50fae1d343bc87c9045a2bdc1d188b116521a340544af79c7e3d5c02a84af01512b96140870b0e120a6414d83a30d6238fc7a880550ea24e647a64ab782de05d40bc817d0e1a1c1c7838e5f1c723c74740827b00ea031402a84af017202a43be87550f2229ce9da839688ab0c240f5400b8e261c3c59b826b03761c2c384801d004a05d4539817d02de0254048846708d204ec0058179156d002e0ba818f003a1c4c3878b3704d601dc1408ae500aa002c57b8e611e723ccc06284af0aca192422a93b302412cf6441879e95ef082c122875100d236ba3a8c28100ee1c2c38484a90c922cf411687cb0ea21dec05480b91cae1594750400b9d66396c73d8ecf1d8a031405c800a841308246ce820f1e4d082610582091b412b96389870f166e09ac0ba80250e161c240be817908ce38ec71a8e2f1c8e393c12286490aca2cf255bd3751c7129ce00e87130e1e)) (q (ReplayFast.packedGroup 6 0xc6c9eb80531c7607fc1ce88bb288129fe0b5805b14fe52cca5ec0b328363a12a59ca7f014605cc0ba86d903ae0c6c9eb816b02ee014ca5981ff03f23cac79c8e851d66526444187930f6252d4a5b81d8a967028ca59828327495286384870d271e077c9f88e80a74b014c9f488530f7e077c0098007274929fe051817700a61c2438694a129660a0ca5e8a7f27d2214c3df938f03be4fc478e53e980a61da43ca93e8a97b5284a598283014605ac02980b30156373452e94851c123a04060938f2752041253fd4a129660a0c05180530e0e1c2453f88830efe1ef40ef81e5001e181c05486a7297712bc9c04a7fa94252cc051817302ea1b640eb831b0e0e29fca5a94bb15092d3e5a781e4a977075c0b586d50e0e1c243958ea72973186c3534a7fa942028c0b981750db2075c18d870b14fd52ce051817302ea1b640eb831b02d605dc029870b0e0e1c345318e8d1eea02cc02f87610eca1d9c44c889511061e343d794b5020a04245f880bf0b3e52caa50c175040e3de4a50816b03f2081ca5580a302e605d436c81d706364f5c0bb80532962526444194b702d605dc75294b51f8552de38587070e1a2fc41bc8bb0a96b1ec43c980530e161c340828109017e166ca59c1390276061aa50c16b03f2081ca5594a129633b4ca388f20a95f02a41c5877f11061feaa56ce8128e239eaa55c0b31d49528605193d702d605dc029949911061e4c3d88ea503b3014c385870d020a061405f94a0814705d40ec82fd014622f61038f7883b34f5c0b5817502e6014c383870d1c663904059828303b2526c0ff839d288222f41c088c8a88305cc0b58e3302ea39041ce81771c9e5274383870d01524e343bc824311324e743eb8e39053e08943549441183552a672594311ca907660b994131b8a00ac0bb8e4f293a05d4720828302d638cc0598053294a02a43bd889b0e9e1de444c87610eda4f5c385870d00be076422481390276020ca53c243054111260b9816b1c661c2c3848023017e032423380191c06391c22481430109504e0b981771c9e52740ba8e41050605ac71980b300a65294054877911321d8452e8e03005a017c0fc8e352826512aa52c07700e638e4a51d4851b8952762558e44814705ac0ba80530e161c2438682fd14c63a34059805f0ec21d8c44c889b0ef21e343b7949d014609dc13e8f2b1e1a4e74a428241048637840108083294304ec09c549d82ea05dc7ba8053293a38740608107293f147c7b3549d82ea05ac74680b302ee3dd4029870b0e1a29740648de1027201cc09d80a9094e1284255943b1ed1526e79582fd1c75504e0b994131c69526613e819500ee1c1c384877f0f7a02a40f386070d161a9c9c08fc4a92f031403b834105fa525608f946729274f743ce5491979a30523acc01901521d643a747d190a61f42759c7090e1a3acc9dd8f06a91b523473b5471833a51c2a47c4671d8952361a08f22a917119c7994809912a2022a44c19d04dd521e3c18403102f1ffc40b54858e121c3412a823ca9071ff442987a0a80b5014054548180920964a3fc19d039551f63bd80a8903f0d04054881f023d4c5605484c5262a1de2a3dc02d00a602cc09e80610f0e0382a3cc0b302d639faa3bc0c3018239740b98e36a8eb3c1c1a08f2aa8e70f5498654718e121c34128823ea8df50ac0c2445583361152a36c341023d51ae02980ab28d5385e05980ab1d0a39eca258dcc9c1b00ac0168e0d1b86512c70b546b81060184a34d4270ee1519e0628104a8cb0d04115546389ae166c2b454618b363582a2fc077045551760b5816896af2d5c39e8b24a8b71c4c38787090e1a4f661208270974f4f645d3545980a602cc0c2810527ba1ebaa2bc8830f9d515641987ff0eed514e3e8945190a61dd2a27ce5b289b097c150544b84be4f424dbc9b70e7a258aa24c2071ce9511e022806e926b24d4a22c98901be23baa21c7d10032214c3ad544182e61c1c38481770d46393c3958e54a87f38ec10c8e52a87b05a409c54318d721a8aa17c20b1cb5504e389871102d60a8412f8168a7af4f5ca09542184263de2a09c70912c54f6639d8b94a7af1c1c384873d0e9235aa9e0c2b105a50d161588344a62f119c7b4531384823c325e6c7090e1a2f349899316a66f1c243868bcd1829300e02b87090e1a4e3c0ef93f11cbd2f363838709179a0dd41c08cb8979b1c1c3848c0306f22f32989c37d176d3af615882d09c0b50747b44d818e86360252ec70b0e1a2972531c70b0e1a00ac0168de11c3a297606481510271248e24580948f0f1e1c44d8762923b397c3248e6c86234c4c6c7429586224e7438587070e1a1b5c0ba817902fa05bc55b83970a660bcc48e93d927ae0a545358a5f0b46297214ac4ab05160a544918e3f1cca147c06293d29247085c1d18ea4923b1c2c3838b2914ae2c7c58e85a31eae085c7e1491184ea09dc76d48f780aa36647908f130836019a188c31111ee05d4488937f06124f946cb82191dfd245e2558eee922305bc389871102c6244418481eb003a02443e488d892231c4c38881631cfe3974708813d11b11f263e489111b8604f46e44911828604fc70247c99c12395c0a08dcc86230c44034817511ee07d43e448ad8d861a8a3e4c70d123a1c2c49180432802396c08d88d886234e74188816f283624443e488ac9223) (q (ReplayFast.packedGroup 6 0xdec0ec84a7095e128425593811e261a8c7d08e951ece3e647ca86b908c650749cc847904de3cc42638f7f073a091c2138b1686f71b5c03b807300f23a046ec8f151e264e6428f85331e32171446741d982062cdc052844902d605dc0ba817300a60dec7868e8101661dbc054877d03b2225400293e28edf2cdc74087070e121c3436b828704f23c8c78386a30d723c642998f130b8a147c69a838318590766224816b166e3a0405981751e1a0294029870b0e1a1de43be8899112a1db43d58791020a076405f839d02723c1c09d82a11c12090c041437b8ede0294224817500a60dec0028a63020a09fc9ef437b8ede040c052844902ea014c38587090e1a0dec09c8021004602fc23381050f26220c3bf8813015209fc0f68f690c0e2d6c7b3476f82d6016c059941b01565334742437b82d6016c3b794bd02ea1dbca69813b0206029422493d702d6014c05487790efa1dfc7048899112a220c1bd87ab0f221fec123822502123a1479581870b3e0e32a69c27f04ea3caa3b7c13b020611249eb816b02ee05d40b980530e0e1c2438686d70ede533470480a904fe0a041138e8d1ef61a8c35c8f6d0a663d9c2e2851f18593826052844902d6014c3bc877d113222543d58791020a030470481d9299f1d240c34e099b9a297470454cda7ae05ac3838709016602dc74d8dcd2732533c74b476f8276529c1bdc0ab02060294224817500a6020c3b8876f112a226c3c8877b021202a428f81f384fe3d9a081cb37014a11240b5817702ea014c385870d1eea3a8478e80b300ee09fc08180a90ef21df444c88950eda1eac3c881d9020a0e7405f800501823ce409c8e2b054204ec52e8243010637da081cb3702ee3c7403b870b0e0e1c2438694c31f56119c7ce8023076a127c25681391f163ed47e2813b0062103c9cc86a31bee1ae4a3582471e71029622480a302d605dc0ba80530e161c2417980a51df63dd47508b3701663c7403b827f26f63b3c017819306f62b9402f8761113220343a594c31f56119c7ce802507520ed40f980191f16181c081840f0801530e2528f9c86f702940bb82f301463bec9bd8ecf04263f0a052c0a302d605d4029870b0e121c3405294791dce39fc48b94bf28423b6c9ce824104860084012819d0272119c755813b1de601e41bd889b0ede020c6ea94851dbe0e7413c820b27190dee3bd87ad01520dec0c25421814652fc48b81751dce51e49eb80530e0e1c2403b827f01521de43be8899112a1d8440894211de6192478186a31dfe017c0308219085a3b7c35c8ef6a97f00ac0168dd514ba3842a59c0530062109c03054218146245c22480530e161c242338eef07520ed428f83fd081e3baa052c70b0e0e1c243868b372842029425384af094212ac9c08f130d463e547d08f9908c6119ca0e84790d72008c0158f7f1e6204e42138247027651aaa10c16b02ea014ca59880d11321d84a66802f297e3a34059942100bd52fea66802f2966203444c8761166e05ac02994c31d0202cca5f805ea9a30a1c79154c3a99a52cc40888950efa4f5c0b5805300b61c1c384807704fe02a4059941b016e3a1474d94c3299f1924a188ea6a99b52cc40888950efa0bcc0b5817500a64deca638eb91cf601dc13f80b30151532e59b86a91e263cc474a8f6704fe02d4a64c39d053d53167b482f71e9952ce1798449296653149bd805300b61c2c3848ec508ce3b041d483b50a3e2a341fe54c7966e4dec75754c5a966530a9e7c70b0e123da42338f67004a0ea428f93cf03e5530e59b82f3089205ac0ba870b0e1207ac01284671d2e3da478a807704fe2b941098faea983147c61754b3966e0bcc22493d702d605d403c94b30c923c34740828726f63abc57294bf84263c82a59c2f30892014ca5994bf2982181c5ad937b1d814df6179937ca9831c1c38481f30d4e066c76b54bf80f22cdc224816b02ea1c1c38494c10d4e01e459b80530c0e2d6c7b38e95297e3c4aa60cf7b1d4e3c8ca5fc27f15c952ce02981eb03e2066c3038b5b294b3b041098fa09177082c10c8ed28893028c9eb816b02ee05d40b980531c6e38cc7208e4f166e02cca4e8e3900ee09fc05487790efa226444a87611022112417994a51c8e192472a88bb27555296029870b0e12119c722802507520ed40f98e430c0e510620783fe889305cc0bb8e4f293a05d472080a31c6e2cdc71c827f02d638cc059805300ee02a43c08853110a1dfc44187fb0efa2254408877911321d849eb870b0e1211249d58e550e5619241c58e47073a119c71d802514fe50fe30381eca757014c38387090d4e181c7228e5308364eaa224c173287e05cc0bb8e4f293a05d472080a31c6e2cdc71c827f02d638cc059805300ee02a43c08853110a1de444c882d0e0e1c242248e35033607b43038a7f1caa1a8c72986a90d723914725841b282717142624a7f8e561a5c35482a8889305cc22448bb82e6028c71b937b1c6a11261098e5281474f5c0b5817702ea05cc029870b0db21c1c384870d03ae0c6c0518a7f1c66390472780b30506527445d94a5282602a46e287790ef61df40158899113622543b6874f0f764fc40fc8e3528e238e40ca844903ce04e4303813b0d4e020c72a82250e562eea9f8c7090e1a4e3c0ef93f11c7122ee0b9817514fe3904141816b1c6602cc05186d903ae) (ReplayFast.packedGroup 6 0x3b6c1a08baf06fa30ba539c70b0e0e1c34a5b837506fa30e21bdc0a51cfe05c477d810102de3b9c36c831b0146397438587090e1a0dec76d8241004a119c7798565122f1c2c383870d178a32541c08c0e86f7029473f81711df604040b78ee70146397438587070e1a1b5c1a08c1b181e168c2998c0c83b3159464a40a58e0e1c341bd93c514e602941bd81d902fa3bec48b9425283e028c72e80b300a61c1c384946728b21e343c9813f1132220c6ea87ab0efe52140c580a91db617141408ef728623c0a539c37b03b2040436a87070e123b7c9f694b914e53846121938283b30764179937e919f014c0fc802f00bd0dee467837b03b1233e1bd81810202028c0bf80a50166014c72e8ee7018a519c46794590f22375409d813d112a38443fc938327be3b6c13f87dd86820e1a1bdc1810202028c0bf80a501661c341bd8e5d1dce233c6ea87dd027604f4708938327be3b6ca10c34112954f7e1218053290a096476f8eab04f2082c017829900be2a36a1387da8fbb233c6ea80a31cba029405980530e121c340c284490f620dfc1a088831db61f74120823d290a06741218edf1d56082c14c48cf8146397403a80a50166014c384870d027e061422487b10682220c76d8773047a090c01580828893031403a8911023d0dee0c08101014605fc05980530e161c1c17e8e67018a0dec09d88cf03090dee05182fd1cce01d4059810100a62a349ef8f6d278e00a4015802f0062378475c8f630122024ca2582430906526c7b481ff04ee12749c640a58166040405180530e0e1c3405282f3072e0dec17e8e6700ea112454693df1eda4f1c014802b005e00c46f08eb91ec6024ca25848329363da40ff8277093a22c403353c78146399c0628181020205fc05980530e161c1c9e353df951a028c73380c5030204040bf80b300a61c2c3839313278f01843b088990f1a1f3a989c029005600c46f08ed31ec53826384870d031e06549894a8d880e2a347b68e091ec6103c7b34e098146399c0628075030204040bf80b300a63824083878d11321db49e384cb08d2122ca1c8de0a78f04f409f8e1d1bc2011c769c48b01253826385870727cd233e46787ae951b10547b344498e261c440c080a302ca1c3438382f3072e0bf473380c5020205fc029870b0b761454083878d11321d8422484071ece103c20a8f631eda122c26544498e261c440c080a302ca04ec386870705e60e5c17e8e67020205fc2cc80b300a60184033802f03fe1124a4d49118e161c1c3ce88cf912a1e443e7d3e7020d0dee3868707014a0bcc1cb8ee706ea0df44a840a58166028c02980a503b2397403a94670f1a1e4c44c88830eda1d843bf837b01521f3c755802f00be084c77f47cf8166014c3e7805f005200ac6ea944b01223b7c12c89108f9f028c72e807501660a2c76f944b05423754121876f80561f3a1bdc6d50e0e1c24a1494b91e05076605980a30d160764730837b1cb651c472f827d28924e921bdc0b30146014c383870903f206449d293e9050a214c73b87bf1519076634581d90166014c03a94670f1a1e4c44c88830ec21dfc3de837b1bb61dbc01581f900bd1a2e05981ff04ee4e921bdc05328ce1e4c44187bd0f1a22643b080b30e0e1c241bd88cf274a017c1428007005e1a2c546c1e314c7181c35348cf83f2081ca5847cf827e020a345cf2328e23b5a1bdc05328ce1e4c44187cf0f7a1dfc03a80b30e0e1c240ca827d0152079c30382a10d4e090c116822b29321a2c1a0817d1ef50766059805303b201d4a33878d0f26226444187610efe1ef41bd81ff03f2081c3b7944d1da51dbe38387091d66065413e80a903ce2d4430381038d4e3cfa052c18101461c4c3888165014a076403a87130e220604051816500a60764a33878d11321d843c988830f7a0dec0fc81ff0f2222543ce80c50276040c090811f0aca11247598f39044605f4a3a4449a90a51347678eaf02fa525c75c437b8166014c3838709274a017c13b827d050a001c0178eb303c6521430386a71e45076605980a303b24e9413b827d1cc2521472f41d9814607fc0fc837a8207028c029870b0e0e040c441879328ce042428a85bb1cd6147c73941038e261c440c080a302ca04ec059810100a61d9c0ec805f03fe07e41bd8103018a52521bdd44f1cc107663de877f0e261c440c080a302ca02cc029870b0e121c3401881d908c64e64241808f1efe3e1411e849f1e1e09f405441d9805e001c762837b03fe07621bdc0b300a61c1c38493a503c60a0c14286071ed21a9c9e341038e261c44051816502c6014c02d805f00c207fc0fc81031d8a0766a268f328207011c38587090e1a118c2338483151a023c012944d047a22849f69474814b1c4c38881810146059409d80b30202014c38587091cba01d406294670f1a1e4c3c88899110622543b0877f0f3a047c09080a51de6118c9cc84831dde3bdc775841500620182052c0750db2159477d817d06363b9c5e68377089a02a2051c70b0db21c24386817302ea05dc0b580a308920294081831b28f23b9c77d8e7f297e508476d939d0482090c01080250272119c09d8ef300f207641ce94b71dbe52d4a4288831baa1dcc04141d9a97e51e40c294590f6251dc4418e110ee629740418dd4820711240b5817702ea05cc389870b0e0e1c3c3848b370206)))) (q (q (ReplayFast.packedGroup 6 0x1c2c383870906f61e043418f688f031cac1a083a107110dee38587090e1a0dec74647758c9230d21d3c0a502da05e40ea80a30e161c2438680b3016a02ac05b8e571d1a3a847538e851b9a3a6ca4293991d020dee74b83410c92159461a40a583aa029405180530e121c347178e371c9e01d417d949d06f638e4120819d1c6a07e43ba8e55050a0e9c1d880b50156528c71d4775814a028c71781d51c9e1c2c384870d06f638e4120802508ce391c2b28e37033a38d40fc949d05f601d402987070d4e1a8c303869107620a0c13b8e411c7605bc35c8e331c96171456a43b1a72607821bdc0a503aa393ca4e8e3705f6028c717807500a61c1c384827d0762395435386a30c0e0dec0f087bf10a61e040548691816a02dc71d86b91c950ec60528e3704fa0754727949d014638bc38587070e120ec472386838aca1924a0443b185f6028c717807500a61c2c384846308ce39142348023003e0ea41da860f1c8600c420783ff101a203c408889911362254402874f0efa0f2c00c80a909e2030c05980ab1c0638cc6e2815501ed0756052817b1c6e07541bdc2071ca50756052817b1c6e05f472081711c661b6418d86d50e0e1c240ea8bcd14e60dec17d80a31c5e01d414180b300a60ec43df88530f021da4054844d094612b45758e4687630a0c383870d03be0dd41be8a9283ab02940bd8e3705f605f4720828300a61c1c38481d503c2181c3538e55074f183c72242fb8e121c340c78195048238e20eac053014a05ec0be8e41014638bc71b81711c6602cc0ea807505061b6418d87070e121efc3db885311321e043eb82fb29360a7c99b86a90d061a8c72a42fb82f602940b88e330166028c71780751c6e05f4720828300a61efc429878101521eec44a87f90f9a1dd436a87070e120bec71c819506820e24118868d06f752e472a42fb814605ec717807502e238cc05987090e1a08f4a4282430ede37120eac07505061c2c38387090e1a4fc43df87b70f76214c44c88950f021f5c3fc80a9070e0d0471c8241047a009412184670532391c71d84a9093a52a2052c6d9020202941bd82fb074e0dcc18d81d505fa1a4445e87bd113a0ec21d9c4ad1d290ec63868f39122e513c5d541d5814a0dec17d83a705fa040436c837306361a4445e828300a602d41d981d50f7a0ec47e247bd85fa1a443de88bc876301d4141870d07623c741a08a7887631c2c384870d048208f4012824308ce4e342548faa83ab014c14182fd0d2202d41d988bd00ea028ca3b83b103aa1cac25794ae83ab1c2438681d5291a29f6121823c87671c1c38486a70d46181c35483b303c922f614180a30e0e1c249f68c030f7e1edc3dd8853113222543c087690fae1fe41c5872b1cee1a8c35488bd1cc202d414f48bd8e121c1c35180a300a61ae47378e75016e128421680a90006018a348c0a3040e39d410381f903fe0bf414180530e0e1c243868075117a3a14a5594ad032a0d045dd83870ff21fec44a88830f761a440f38a631d4d22f617e817128522276383891717a216745e343b18e161c345e28bb0874f0dec1d388bd01460e9c73380a506f6040436c831b05fe514417d8a7d07623dec400c7090e0e1a9c36a861a8763028c73380751c120404029870b0e120a14257875b29360ec40f087bf10a61e0440a80a9100202ac7b48de10aca521464786491e191d6e1428053016a02a43bc877d113222543eb87bb053e0784354867d0c0e505a1d9d335053d0e9e05282ff28a20dec051816f1cae507c9d342fb814a028c9ef82ff05f6399c0b78e5685ff05c40be8e8c85f74f7c1bd80a505f6081c7bc816f1d490bee08080a527be51441bd87110e161b64383870f0e121c349d3831b14fa0bec13b827d050a526c7868f7b0482521435180251bc21ae42338f6d092e3da4236856515750bee704807500a61c1c38482fb1eda02dc25080a90efa22543dd83b303c10bee53e82f905fe0bec70480c500a61d6c0f087bf10a620544008f69094e15941d348018e161c242338f670752147c25584048eb71c1c38483b38c0e1a9c7bd83b18c163de21d3c07500a61e043ad87a10152048405a813b26260e9c00c880107620ecc446c89d111a1b2a53ece09018a014c53e81df0f7e214c3ca949f021529f6388870b0e0e1c3c384870d04ee09f41428f2b1e1a3dec12094850d4600946f086b908ce3db424b8f6908da29f29d3c0c506f6029402987110e161c1c38787090e1a05bc1cb82f3274e3a5c2b2947704ee09f41428e851d023a9ca4286a31b9a1ae474d849708da2aeaa3bc053018a52843df88530f2a042c28f8e94a74f1c2c384870d08ce3a54012851f0482042c740879304fa4e9c9c754519eea05bc75053df86f6029408080a30db20dcc17e831b27be4fb43de94292891513e03a828300a61c24386834102363c74120823d290a063c1218df703be02ac015808328a21efaa24c7070e1a2a14a1cc37914f150a61038fc28f7b0bf414187bca84b090c11547bd82e20314029870b0e0e16ec28a810b0f26220c3de94a1283f081c75253ed9ce605c472b53df85fa04042cc94b70e0e1b5c5e2837917f6166c2998bea978b1c1c3868bbb0b3a2eca1bdc0a50202028c38586d90e0e1c2438686d71cba39fc0b7817106363b9c77d837b14e6159477984671dde14cc012851f0482) (ReplayFast.packedGroup 6 0x9d412387b502fa3f0c3c08df711ee4e643b08fab1132530c55dc77901511ed63ec87df01461c343da8219051e39d4a108f788f6b1f643ef824704861c3c02e86c30d52028c59b8ab700a62aec47b8fa10f6a37ec25293991f5d2aee3ec87df048e09d4387805d0d861aa40c080a3166e2adc02987610eca226444a87790fb602a4a6594c9094a37844e4d3991ed123de02980672966017c20d8f7f0052248c6f447df80ba07643548b3700b63c74790817d02f6086453c8f0d1c72532454688f68fb31c3c02e86c303b21aa40518b37156e014c38989c904de4e643ec8f1d1e423c4c78a817d0432129453c938a8fb31c3c02e86c30e262cdc4e4826f27320764354818101462adc0298275157605f43ef87d9073a39ac73684a527612aee02e80a3166e2adc02987811f3a3eac252938a8fb309d4387805d0d861c4c59b89c904de4e6438486a901462adc029870b0e1a1f7c1ce834127620a746078c150fb61f64226889511363ebc7ca87650f96086420d822b000e018a4e4c05d0d522cdc051870d052a29e43ef839d14ae086473a87bf1e411f7e0298f791ece086420d829b0fbe019c42987688f7f0e741a08b0e83b3060402e8b3701461c4c388870b0e1e1c243df84a1094e12ac0ec8f130d863e547d0846327324c3ca0e84c702ca09bc7bf813f048e109c4e447bf8d521c3c3df86be91772aec75c47bf8b320604051805d166e2adc02987810f7e05fc53c80a911761de444c87d729920a7c1d18abb9e862a4e186937a94f3534c13c8f0c917702a49c5877911321f5ca648f0d048a3ae23dfc05d27921b5c02e87070b3205e429981810f022cdc386839705e61efc13a8e391e263c2c28f83a315351efe051805d166e2adc02980a90ef21df444c88950ec220443c893ab27d6519c73247b5966e3c8413a80a90ef222643eb94c9053e3de41d193c91eb51e0602e80a300b622ec9da937b061a0c240bf476f8b8a10b426243a7956e397c0ca83b083b312ac73541d5816a02dc74286b91d350176400805c814b12ac7b3405d814a05e402e81bd837a0a141438ee6837b3c0c1418f7a80bb0e9c052816d02f2075405180530e121c3402e8f031cee3a9c7bd8fc5270201d4054877911321d843da81d91e46090411e818f033a090c76b81f9005e0ec403181bd0c4a3f220ecc0a31cee01d4029938101521dec44d87cb0f361c2c3848341032a08ac1219385023e048c00a80050aca3ecc23184671f4a11a41da94071f2237fc2079399276e3eea02ec3a7014a05e40ea80a300ba3bec7ba8e7303b23c741a0876f095a3e723b7c1d91e3a06540518e7300ea014c385870901521dec3be889b112a1f2c40882310c923eac2338f9d07520ed4307875ba8823e2a0ecc0a31ce601d4029870b0e121c341208025031e06742338ecf1f5607e425483b10c1e3e7202ec3a7014a05b40bc80530e161c1c257876f00ba1efc03a80a90efa225440887810eb639fc7738ef31dbe1cac0ec475b94f21d6c0ff81f91d6529e60bc816d0e161c1c384870d031e064470482411d661cac7408f1503b30e740ec475b895e014c03a80a90efa22543dd817902da0ec40ef860f05e63d9c3958a790eb63a5c2b28a7294f31cac3ad839d117a29ca3adc075095e1c2c3838c950eb622f62b28f328f7f02940bc816d095e028c38387090e1a39747338e571cc2397c39581ff073a0904464818f0eb50176052817902da1dbc25780a300ee017472e8e671cae39840ca81ff073a1d6a3b7c4af074e028c029870b0e121dbc9eb8e5d0f7e2adc48e80a908ce1df4a068e6b07520ed444a8e69102251023dfc0a300a61c243868241290a51c40c78dc91cb601cc0fc940b07611dbe25783a7014a05b40bc80530e121c3403a80a90efa1dfc44a888310221eec428805d0f021dbc73f8e8d1d2e3a04a56872b0aca09040fc85b10042528428a82f302251dbe25783a700a601d4054877d112a204402e87810ef222643b0876d014a05b40bc80a30e121c343df88bd15261cac53c85651e2a08f4a4282430ede37b2549c0750e121c34786823d290a090c3b78de094f30e9c052816d1e26028c38987110e161c1ca42947102ca28ec09f88cf1ba122f638987110e161c1c7738ef31db61cac2b2948502ca375409f8a3a8f7f12bc1d3805300ea02a43be8895102201743c0877f1106214405281790daa187c3df8ee71de6227639585650b8e16b23dfc4af00a601d4054877d112a1eec3bc88990eda1c24386860f0f7a090411e948528e2063c12181e103f21dbc6e847bd8e161c1c7868f150e5615946a9478180a61c2c384870d08ce00941d483b504823c3c76d87bf1e25017625783a700a601d4054877f11061fec3be88950f7620443bc88990eda02940b681790e161b54384878108c6119c30f846907521ef41da84b12732227445e805d1bd204fca1d48bd80ea3bac6ea8031027e021202ec07500a6183c9f783ff00ba103ca038de4913b014c73f8e951d221efe30794408f7b1c2c38480a502f205b4257805300ea02a43bf88830ff61e0423383a90efa225440887bd1cfe3a6c74a841516a91ef6052816d0e121c2c0bc84af00a601d4054877f11061fec3c0846308d21de444c882d0eda1c1c38687bd0e560d041c48c471882060c2e2943b0c1e3bda3decf6d1ece171420a84be8f03)) (q (ReplayFast.packedGroup 6 0x5f420d8e651cae14cc7178e730436171428f839f044e30b2081c00b0e121c1c35186b90d4e181c3e78f791f7205e40be84151ca6040c7e147cf80161c2438386a30d721aa435386070146017459b8ab700a61c2c20d87cf05fe27547468f6d02da3904062851f080620344078899113620b43cd84c108d2118c7b48565282a06324eac41b00ba014c9e4816f02f23a24719821b018a147c03393a3020d0bfe17f94508f9f106c38487070d4e181c029870b13aa16640be8781018a27fc1ff881311061e4c3e749ff80124f1a4eac41b0e0e1c24353860700ba014c4ea8f7527923d5c10d80670ec2226440683ff075e1d6a4eac41b00161c2438386a30d721aa4353860700a627fc0bc89d50207031408149ff8e161c247b685c5098a20bc44a881107fe0ea41d7931693ab060400587090e0e1a8c35c86a900ba028c029817f2792392c71f85c50436131403381d9a84e20ba081c05313a9002e02e80a300a61c1c38481d91cc2040c795817902fa002c71d8f390d4e03143038f3d1e62106c25589d58a3e041c99784028207017459b81d91e0e028c73087130e221c2c383870f0e121c341a0810316a23cfc35186c31e7a3cc420d84ab094a3ce4799817108c64e6474284c702ca376c09f89fe820707640818f308fbf19243938c4a889f09fc1a08015002e049422782308207028c02e8b37156e0764783827f00a602a43be889510221c2c3848f3d0836040c1ff83a9075e522a081c7070e12181c30481028d07119c1c4c02503d50e1e28f872b185d0766051805d166e2adc029870b0e0e1c3c38481d9070e1a9c35186070d521b0c258838904f21f7c0b681710d0602a43be8895102227545478fc31ca62d6c28f8faf080a0ea42334a8f8432106c1cf49d58146017459b8ab704f2014c054877b11361e6c7358f9d1e2639147d08341018a0864092938b0aca091c45dd41d1f291a0e38786c30962017459b80a30e261c2c384870d0d0639ac7ce8f131f42129c1a08f9508c650749cc930f098e091c1378f7f084e2c42341c70f0d86017459b80a30e261c2c384870d095612949f68f1d1f863eac1a0841b08c64e642638df704de1a0a3efc38904f21c2438383870d461c3c02e86c30d4e181c0ec80a3166e2adc389870b0e1a395c7408ea51d2a0d0410c841b073e129474b84632732131c1378dcd0d07091c588439f80a64fea1c4c38700ba1c1c38486a70c0e07640518b37156e014c17f83891d023a347528e951d4209d40bc841b095638cc054851f290d0e260ec82ff070e017438387090d4e181c0518b37156e014c0b6816f1c8229e47bc8f671eea106c28f84ab0ebe100a1c3c1d90146017459b8ab700a61c2c3838709001629e41c382ff1d1a399c7bd8f0d1eea05b472080c50d0602921c3c39f00ba2cdc0058a7903b2028c55b80530e0e1c2438689d5076602a41c3877d1cae3a0444a834118363054408864911750e1e0b881d900ba002c59b8a79073e27540518ab700a602a43bc877f1132220c3eb87fb07121cac9f68f1d06820e1c179937b0fbe3b3a1c4c0a300ba2cdc55b800b14f2014c054877f11061fec1cf838b05e60e243bc88990ec205b40ec89d5151e531c017820b00bd2a3e051805d166e2adc1a093d7044a4deca17937493ab028c02e8b37156e014c7538f23291a05c47e2938101521de43bf889911061f5c3fd838726fa1f7e105824505310e7e02980a300ba07640058b3714f20e7c3ef48bb8766014c38587090e561a243ad81711d2e119c74a83a9076a0ffc2078e908eb7014c38587091f56119c7ce83a9076a1d6a1d9c3b3095e22ea47bc245162922ee25681711f391f7e59b8ab70e161c1c38482ff1d1a399c7bd8f0d1eea05b472080c5014a19242b286878e7a3552052c0a501521df444a8811279e0bcc7b3851f27a51a0602e8b371e1a028c55b80530e161c240178193003208b41d48649262d076602e87070e120764351800b0fbe1a041ce8f7b0d5a3de2340c1d900ba1c2438386a300161c4c3ef88bb166e29e40518ab700a61c2c387870d0d0e1a0473b8f23291a1efc6078c1504d609bc0cd88f7271a4e1c2268fbb27323eca47bc05d166e028ca468e7700a608540f58f5f05e60c341c38e550ff203143ecc89527c51a06051805d166e2adc029870b0e121a049c6820b0fb207aca639337004a066c324948e8fb3028c02e8b37156e014c34080a90efe220c3fd82f3071619fc9eb46878146017459b8ab700a6399c7bd868101524e343be820b042a1f62340c7070e121a043438cb891771c2438386a305260a4445d93d51ef522ee14882930e1a2a1c14882930e121c1c35180a300ba2cdc9ea948c8fbf0174384870703b21a8c0058b3701461c2c38687df117632f46488c17196a08947918e5f1e1a1cac08e811b07023c740bd94591c7122ee59b87090e1a0e741478a8f1e191f7e02e8b370e121c1c0ec86a3001629e438981810146014c388870f11760e743ef8e6700f604fc0b2826f13a922ee55b87070e121c349d88cbd182e32d4346948d1ef51f7e1ce8f7b0fbe128c25484ad1c091f7e1d1839d0146399c02e8b37156e014c9c580a904161df43ecceb9117622549bd8e410f220bcca3347b5a7fe3e942528fb28f033dd40bd8e4083b307640c080a300ba2cdc55b80530e1e1b0c3ec82430fbe) (q (ReplayFast.packedGroup 6 0x40c54780a90d0606342d64b118dae14cc383870d1e4638e41c38f1c8d070dfc081805d01461c2c3848b5508ce27fc1da8e688b5b06bc051805d166e2adc1bf805302062a3c054877f110621443be88950f221de444c87ab0d062c547918f191d02300c5888f1d0e5617142d64b158d06028c02e8b37156e0dfc0298103151e02a43bd889b0f961e6c1a08b15023d3086285856098071a0c0d780a300ba2cdc55b837f00a6040c54780a90efa22543c88779113220b43d5870b0e123c64740841516223c742b285c51e2a12fc5e2c46908c51d6e02580908d071a0c051805d166e2adc1bf805302062a3c054877b11361f2c3cd875b0682049458ac01317891d6e09d81af0146017459b8ab706fe014c0818a8f01521de444c876100163c647408415027e3764a258eaf005e0182341c13b0146017459b8ab706fe014c0818a8f01521dec44d87cb00160a2408d875b162a1a0c003802f1c1a3abc6e88e1104551a0e02e8b3701462adc0818a8f06fe014c054877b11361f2c08d877d112a1d6c58a811902761e4438587070d0605ec2dd8515180630840838e32984304f45dd8e029807028c02e8b37156e2eec71c8dc51c6a4e0c5e6c19328492eee0298106962b04fc7408e7b03260924115468382060dfc051805d166e2adc0298a8f015206bc08d875b023204ec3bd889b0f961d3c1b987110d9a1c2c38787090dae05fc58a813d027e300c0638bbb0d062f3498e850d07ae119c0138497031e4e0c00c8243075e08ac78a4c038e0e1c347128e2d1c5617143958c408d0706bc02e87130e221b3438586d90e1e1c240638bbb01ea03dc175850b179a0c343418494979b1c2c3848463012637b42b28df69777017459b8103151e0dfc00580a3156e013c0238dd91776379258ac05d166e040c547837306fe002c0518ab70e161c247538e811d422eec1bd8e91113b0ed4233475ba79a01720d7c0a300ba2cdc55b837f00a6040c54780a90efe220c428877d112a1e443bc88990f561d6c5aa8bcd1e463c542d88e81162a22741d7877b1136206c3a78779113220143b0837f0016028c02e8b37156e014c09d813d2896384c7578047005e3b4c0498f0f08d2103c22883cd00c604640d78018979b040c3ad8b550146017459b8ab706fe014c54780a90ef6226c3e58341179a2f16115824317892f36081805d031e4e225e2c2a100152eee02980a90efa2254408877b11361f2c20783ab07fe181c0f6818f294e08aa5d8c6d70b3214cc38587070e1a30e461785650a3e391a5aac05d166e028c48ed3d7123a39da5a8c64908ad2276588889d1e392c46051805d166e397c0298b10962b017459b8e810146397c02987130e2237640b2813f15d63c74588c17b1c72519c2248b0f86ea0612575c70b0e0e1cac2b28a3a8b6305b40b88e391e3a147c39585650b612a3e13f94d08eb70dfc08180a300ba2cdc55b80530e161c24222846308ce11e49cc84690eb63c8c787828713fe02a23adc3a9003e008c012837f0206028c02e8b37156e014c13f80a90eb627fc7c88e691bca1cac1a0802b151e501c0b68e90951f1664383870d0dae14cca608e4293ff1df444a881107520094029840f287e0ffa3adc0a300ba2cdc55b837f00a609fc054877d112a20444ff8171287e1d6a4ffc0a300ba2cdc55b837f00a609fc0548779113220143b687130e2205944ff8e911b9a00c420783cb010a13c407b87c893ff09fc1bf80a300ba2cdc55b805313fe05ec7398f8b151e37da4ffc27f06fe028c02e8b37156e014c4ff8e431b8a38bc547c031280d27fe051805d166e2adc1bf805304fe02a43be88950f221de444c876113fe39a4018840f00c127fea3389d585e607aa1bfc10300ba2cdc0518053095a12ac24f87b51cee3c8c0dd8fc51f764e647bd817102f637fc1a08ea71caa04fc22441038016017459b80a300a6016c38886cd0e161b54383870f0e121c3435186b9020612ac252849f1f6a3c647378fb91f4e05f40bd841b08c6119c7b68e4b076a0d0421e85fd1f0a126c2248c21027617c4a258ec88207002c38487070d461ae435486a70c0e01740518b37156e014c385810306fe3c847dc827f082a02a44ea877d09822254234881108c60ffc1d78fae86ff040c00587090e0e1a8c35c86a90d4e181c051805d166e2adc029870b083627544ff8a8f06fe100c1ff851f07520ebc2338e4702da3a5a1bfcab70e161c1c384870d1022204c44a88830efa1e4c054827f1d02397c78c816d098238e423480c50a3e118c0858f15070a0dfc2b28c38951f014c02e8b3701462adc38387090d4e181c081841b15d605c45478f1c95d727fc029805d166e028c55b87070e121a9c303810308363a04547c27f01521e0c40b8a8e93ff014c02e8b3701462adc38387090d4e181c081841b0e1627fc547881110262254441877d0f2602a413f8e5f1e3a05ec2dd8e390a2a03140834a8f80a61c2c383840307fe14541d785bb0eb527fe0c0805300ba2cdc0518ab70e0e1c2435386070206106c4ea837300161a8c35c86a90b3205fca098f1904fe0e7c109821b1d922a4c7a849d58e161c244178833112a1ffc408878307fe02a41d483af04fe119c78a47cf8b8a4c52081c00b0e121c1c35186b90d4e181c02e80a3166e2adc38686d702064f5c7338e5f1cea39bc9e4816f02f2) (ReplayFast.packedGroup 6 0x5b40b7817103e606bc054877b11361e6c08cce451e263d9c06283410249040e0818119045602942248fa51d2a1ed4251813f28391126224805d014a040c0be81f30016028c59b8ab700a602a43bd889b0f9616c2115c05d014a040c0be81f3166e3c4c08c8f67068208aa081c0a7014a028c02e8b37156e014c383870d02061a040f9817903760a0471c93e10ea204843ce88950f2227fa3a8c05d166e1a0408180a503e606ec1408e8102f238e400593c91e16014c383870d027604fc6ec944b1d5e00bc107805f0ec222643c689fe8d03040c02e800b014a06bc05380a3166e2adc02980a90ef6226c3cd8751279205e43408121018a3912340c13b014a002c051805d166e2adc74a8e451e9204fc6f4944b0d023b023a8c77b11361f2c3cd8ab70ea2048c789878386823d9a3a8c7510b633d9c1a085b08ea31c2c3838f0d1e3a3c8c1bfc72b133d040e02e800b014a06bc0518b37156e014c081837f106605e43ff81f3022f1e0c05440a7814a002c051805d166e2adc02980a702de05c47b381f3035e02a43bf88830ff6045c3a8476f86821c1c384870d0fbd1d9672785651c8d1d4659b8f1306821c2c3848fa51f3a15943958f95071a119c1798388822f028c02e8b37156e0294053816f03e6014c0058171035e02a43bc8899105a1c2c38387090d461aa435c8fa11f3a3e64216856509822f147ca40a7822e029c08cc17b02fa0294051805d166e2adc0298e450232031448841f383e60ece59b8f12823339147898f67018a51b2053c11b0232029c115875107663a9a3a8c0a5027e3e9425184a911751a3e44a8752845704ec052800b0146017459b8ab700a61c1c38486a30d723e8474a8f131f3210b409f85b11bd21f34a258895294a08aa08cc11702f605f408c4683951e2c422d8c13b1d2a04f409f8e211bd2512c9c18bcd1d81112602e8b37014a3c4a08cc13b014a002c051805d166e2adc74a8e451e263d9c09f827f1bd2512ca528ae51d81045e052800b0146017459b8ab700a61c1c3868f13035e045c0bf837f03760a04054877d112a1e4408c89ff1c9d046608c805d166e029478980a3022e05fc1bf81bb0502002c0d780a50146017459b8ab71d2a3c9c7224119814a3e74051805d166e2adc00580a5035e014c789811702fe0dfc0dd828101521df444a87910232046c383870d1c8a2eec2cd85a318810dfe005805d014605fc9e480a5035e014c38387090d46040c35c8fa11e9220bc7cc821b112a10b4115c76500cd045e00580a5022e06be08e94bb1f39047638387090d461ae47ce84a11f31045e02e8b37014a3c4c0bc8f6704fe028c55b805301521de444c882d02063e747b383411f4a1cac383870d12a1040e052800b0e0e1c2435186a90d723e7474a8fa10ede3e62052c0a300ba2cdc55b805302060dfc0528e771cbe1a0c14080a8814b06bc081805d166e1c2c384870d023a02941158c35089205f47868f7b022e16b63248f6888931c2c08e80a50e121c341158c350e0e30e4347810301461b540bf81bb0d12185c619422b823a029434781af00a608ac2d6817d089239022d6c11d0d1e0dfc08180a300ba2cdc55b805302fe06ec2d680a905021e4c0628e388b5b04743a8422b823a1a3c1bf8103023208ac0be87930b59047634781af0206017459b870b0e121b5c0c0816f02e20bfc7868f7b022e3904299851f1ed219242b28d26814b029434781af06fe040c051805d166e2adc029811d15ee02a458a870b0e0e1c2436b853302fe16c40dd4af78d1e028c02e8b37156e014c3bc877b1132226c3b0879b0242001406280610836394a08ec68f035e0dfc08180a300ba2cdc55b8053023a2bdc0548793162b05f4588cf0d05023dea3c9c05d166e028c029870b0e1205fc0dd82811c723c7428f856517763c543c9846711060ea41da881307fa103c7874af7835e1c2c383877d112a1e443a8859902fa1e049f38bba8ea31df444a87910d1e028c02987070e1a05fc3a889ffa78a519a3a8c68f06fe017438587091c9e1594723846713fe0ed4721468f835e0dfc08180a300ba2cdc55b8053020205e43c08f0d1ef60a04054877b1136206c08b8af71ed1045e051805d166e2adc1bf8053035e040c7bd8f0d050202a4385870908ce27fc1da8f62814b06bc08180a300ba2cdc55b80530e161c2436b811b022e1a3c0c0816d02de05c417f8e410a663c347bd851f0502349c32480a48d1f08ac0be8103045606ec0bc805d166e1c2c38387090dae14cc2d685b1850238e478e851f1a4e1a3c69545ad845605e4005805d279204ec0d7837f01462cdc55b805301521de43be8899112a1d843c885ad027e16c45dd851f1eae37dca258ecf0d03083c57245b180a638fc6e2944b1c6a00bc107805e8b5b014c17f8e330a3e041a115c13b035e0dfc081800b0146017459b8ab700a63c347bd8e8d050204f409f80a91c3a37843bd944b2706226c75c82430e9e1f2c34041af86fe040c051805d166e2adc0298a8f01521dec3be877f11362254441879b0f96204442881af0d0616b40b68171162a16c408f8b110026030c062822b1c06090c9e687511c6a09246e245b182e205b402e8b370146014c3858709291a0d042d88f191c723c7478a84150a3e119c1d483fc962b04ec58a4c038a16156a58ac0a300ba2cdc55b837f00a6))))) (q (q (q (ReplayFast.packedGroup 6 0x20040dd8f670c1e002c6d286d50c3e1c4c38887090e1a2d54622856502363dd4526817127ca058a224cee7100206ec7b3860f0daa187c38987110e1604040b687811d1a15945aa86491e1a22f4a42813f02ca28e21d9c8010daa187c36c87070e1a11247798fb328222d444008fb328221b5430f87130e221c2c383816d02f63eac39583b31aa60d0408d8f15149e52140b24449900206f436a861f0f6a4fcc03a87130e221b64384870d0f7a0c6c2d681711896128c1119471290a08f412081650486063c22485b11dde38dc73f89c91d560ebc062813f006a02b400c868f010516c617e8e451c6638d46e2860f015a394c0fd83b0889316c422494230b631c2c3868bb517da046c4fa44a38daa187c384870d1222128c7778edb1dfe0d0432485b098971b5430f87130e221c2c3868f031caa3e9417e8fc90c1a2ed45f6948d023652140b289f48b5b2004384870d0b592d4618d8e4705fa2ed45ff83791795128e17e84a3068238e2488c7090e1a24443c9c3410f251ef640087090e1a05ec2d6cb510b5a312c3de8f1c989730cc1204b518daa187c005870b0e0e365c6df8dad06222d446dc468f8d1e1dc2619c01d00d12edea02808693d727ac1be89fc89471c2438682fd1c8a39545e284a292233c8c36a87071e26187c5db872717fd16b61a087070e121c34488864918961cac2d649118daa187c7d28fc50aca1c2c3868341169e24446194d279f4e02ec74b4cb99eda02ec7464c918016364c05d8db28f7b3c8c36a8f130c3e2edc3de4c39a72a376261ac41328251f6602987d9015130ae2528f668fb3014c3ec4c278d62130260ec39d03092f165e28e54979b3ccc78386491e7d295652b8a5506f229aa53cd4d314f23c1a3ecc1eb0efa0bcc3ec4bc58c9238e25dbcf230c1e3b6a5d8d3b90ec11d7e02980790ebe07ca5aacee703761c2c36a87090c3e3d9c3078d4e94e70e74607491794e6245a446c23d1e191846308888d10d12d46395860f1aa52d3e38587070e1a0d043958c38962b0ebc5a8437b8e161c1c386837b18712c4636b85330e163a0471c85c50a3e348a1c1c5c507052bee746827f1d010e0e38587070e121c346188d4b1a8a089c1c18f0c95ef2d3c0544af384fa4e3a575c7070e1250c2547c13f15d527fe44d881a93933b6ca428dd492233c0c3068fc8917b3784a428f0c915b1c1c3878709115922ee05487790efa226444a87611022018400483fc8fbf1c2c99347bf95da2bcc3448afa8f2719245db478d884212fa3c1c39d18291a0603a86808eeb0bf49d247518ea201747894751894a017478a469184f20a0c76f4681818a0bf49e945b18c1231122d6cefb1f8a1b54384870d1f3a187c251c60f1889112677786091dfd06ee0dd8f7a888f00ac04343b39f661b54383870d0c3e50446234387a84e1f320f9c49d00a60ebc0f9422b80a607ce20a83fe820720b426040a79bda09bc052c2470f7d028e386870904820094385846680bb1b543838709166e52e2005c7070e12028c00580b5015602dc02e8e611b9239bc9cc943116a9017600580b7015602d438587090e1a02940b78171014e507408181af00ba07cc7ba8fab1f8a0d043ba41f380ba040c00580ab016e029ca0e80a502de1c2c38387090e1a07cc61a8c3904561cac2d6437b9856167c618422b801602d405b80a7035e3e920f9c0a502de029c3c1805d80ba029c1d941af8e0e1c243518f310d723e62081c0a7001602ac05b941d1f2a029c05281710aca3e72053c0a502e205bc0b6800b016e02ac02e8b370e161c1c384870d0dae14cc08180a7035e07cc1a08c35185630e411586490e560dec1c38e4e84573f1428f8e5483e71b5c299870b0e123dd47208f7b1eda378428f93990b5a349a0d7c6d70a661c2c3838f0d1c723c74791851f0e5634aa053c1030dae02940b8816d0a6605bc00580b7015602d402e8b37035e07cc1158341070e0dec2b280a71e710e1e22383871bee4e647da43878e0e1c341c344479bfe4e647dd437b9f663eac3958bb0814f017459b800b015602dc0528171035e05bc115834102da07cc0628103013e028c55b83af0aca3f146fb8649014e5134767422b9eea3db46f08565139107ce3b28dc52732392a0d7cf1d1bb23c642b293991e29040e36b80a502e205b4299816f001602dc05a805d166e1c2c38387090e1a1a8c3488103035e07cc35c947503aa3ce20f9c70b0e1a3db47da834103ab147c61541af80ba2cdc00580b5016e1c2438386a3020602940b8816f015607547b68341035d075635c8ddb1e724e6445e41af814a05b400587090e0e1a8c34886d702e214cc05b80ab00b61c2c3868fb51be23ee42b2851f08363e9c60e8463090610f2081cf070d723c62052c00b016e02ac059805d166e1c2c3848e811b9a3a6c9cc8e97014a3a9c324810306e60bfc2b2899a8207002c05980ab1b9a02dc74d93991d2e017459b8e81014a3a9c324870b0e121c34746810306820eb461a8e91088e122c6134103801602cc0558dcd016e3a6c9cc8e9700ba2cdc74080a51d4e192405a8e85013e028c55b87130e221b64746837b06823a840bd8e33018a029c70b8e7b02c6066c12f804926f6228418a40a780a600bc0c994430461029600580b30e0e1c240ea86a28017028c0528e6b014a002c051805d166e2adc02980a70206) (ReplayFast.packedGroup 6 0x1f2c11794650026001c0c9812508962edc38183a709823a542098ea48e073b2412f8df08d5f015402c817b1c890e9e1a0827f07661aa41d380a90ef21dec44c889b105a1e6c3e5822f28ca004c092811f0896060c991438387662cdc74083831e3116b60229320889f02ec0568df08767129424e8f98874f09fc054877f11061fec3ee82f3074b30cc0f543839e423c4c05d841300b20ebc1ff880d113220b4260846d18710dee0058d99192236cc6d68dbd04fe127402c83af08264fe208cc05d166e2adc005870b0e1204646d28f691e1a3a347ba84a70aca0dec0dd86830c9223447b38b151036226c3bd80a9015a4e546f0437b9eea129c0058da51d1a2cdc5758f6d19723d9c1c18059075e02a43bd889b103611442358f63037b0114034411980ba2cdc08c8fab1e2a0d040de8fb30e56017459b8f151d2e002c6d787130e221c1c3879395274237b40b282711d8a04fc12489d8837b002c6d78fab1d2e1c345758fa70b8a01a4020803f28021f24502411980ba04641d986d50c2e047661981ec8233017459b8ab70d9a1c2c3868aeb037a0e9408e85ad05420aa412186a902321c0c1d3837b01763a047508e890682159461b8c0f065e2a221d3c70b0e1a3a6c7da8f191ea215941a0839b181d0dee054877d112a20443bd889b0f961e6c3bc8899105a1b34381870d06f63a8478e8fc31f3a3d5c1a0844f08260e6c60c83ff0c5a2a1a1bdc56506f63a047898c351e41046615486a90542090c59b85ad074a0e9c05487790ef6226444d882d0f361f2c08c8fb51e3215941bdc34128ca004c0924119966e046478e8fc31f3a0d04a328413045e004c260844b0249046659b86d70aca245c186853302320dec1a08b108b5b09fc57d8f1d1e3215941c1411d894a04721d3c3a71d3602b49ca8df0874f02ec058942c874b1c3402c8f131f3a3e6474a83410b8a23021bfc71327422cdc38782a505ff4e5413841bd801636641a082fe80bb01740de8e671cba39840058d8f0e261c1c387870d27420e9c72d8e5f04d607d41228a5480bb06f41bf8f6900ba05c47738f750aca3cac0058da527423ae40fa83a71e563ae4389870b0e1e3c34135824514bd01761bf81bd1ed23a3402e81bb1e561b5438786bf0c323de435683a527b501767958e8d01723b9c13b80570016369438387090e1a017445686af0b5a1a3475c8191099e1aa4353860703c21edc44c87d70536090c122888c8d5f1c2c38386d70d1f10e42dd817b0a5d1a36021806c8b5b002c6d281f500da010c75c405d9d1a01d47ba84a700ba3cac05c805704ee02a43be88950f763c347bc820127de18347b3437f86fe05c440081bd001616b46d78fb31f561cac1d3800b1b5e4e8434643a78e121c349d083a700d11a367628f330e261c1c387870d1e2a09ac1a088f6874f007401f945b047d0dfe40081bd0d2201d436c87070e121c341bf8ef31e663ecc74b8057073a02e448e8fab02f60c6c723933705fa2eac5e883410d1a19fc78a8a7d27610dfe0de88010db21c24386837f02f60c6c1d3823d0d1e09643578e7f1d0a3a9c7198e7b05fa07d4a2487928d5f090c36c831b122e1a4403a87bd073a02e499b844d1222272471b80550d5e4ec24e4d3370e0e015c9d8938d0cfe07d45e882fd1c6924467818ed700ae22f60fa938c8f7b1b6418d8edf1e7e526c1d087938e0e22f21d3c6d906361a44384870d074e1ef473f8e811d4e38cc17e87928f7b245c03a8707073a02e499b844d178a0154054877f11061fec3de864912223b6a3decf031e460bf43ee43a78e121c345e6947529210dfe0de8801074e1ef479f837f1e7124760058daf1d2e3ecc03a870b0e0e1c34a5d872b0152325460d87790236226450c87ab280206242e285c11f4e01ac7d4491185fa22f63938bd08f7b06f4400868f272a002c38587071b7e364c1888db9073a1e0e3958c948f031df444a881100da101c1ff468f8e261c3c384870d277a08f21bfc70b0e0e15941bf45b18e762862251c00b0e121c346df8d991b2619241a08782814b1c4c387826f001636640528d9c814f3c5479987130e1e1c3405340a580161c346c980a51b0911263bf80a8874f06f41d393950e261c44387870d04de05942248341094616c42b28ea1014a37da2d8c70b0e1a303c589839d048e3732251c70b0e1a3a146ed8f39027e159450144498e163c1c6ec8e811e3a04fc1ce8565141d0e9e005870b0e1a36646ce8d9306220d0453941bd80161b6438387090e1a1b5c0de8e671cda363c72e807900ae0a0c1d3891d1cee51c4a42823d048212a472d8dc90486007401a8449176e02c40568e6f27da395c2cc872b02da01ac18d8e2f1ce214b417e851917d511260058d8f08de11b473493111cdd0e9e72e828300ae39b403c87070e121c3457586a71cea39bc303849d074e51c4a4282411cb637240c781fb08910e9e7368aeb1cde127438387090d4e181c73a8e5d0016363c1d380b1272a37221d3c28300ae002c6c783a703f64e8472d444981620ec21d9c00b0e261c446df83111b72364c5a78d99290a05945478d8485ff002c385870d062236e46d98d930b8a30c20dec07527e620043da81bd07663da477381bb1ece38241d7860f0892390406284a30c923c3445e94711d7200d400c874f11361dec40780a916b602b417f44a39dce)) (q (ReplayFast.packedGroup 6 0x2c6cc8d9d0e261c1c3878a5d1b0a09bc123817716521ca46dc43b380ba002c1bf805d00160ecc226c22f1b5d0ece02e81730db20c6c0d7822f122e4f5c22680790d2205cc0ea800b1b2e3674a0d8d8d1b260bf41ce80a914f61df4a1988950f220dec6c482e706650dee0608104835f01740b5805d00160dfc0d783b327ae07ac00e8069035e2cdc0058daf1b320dec3248dbe8767017411783b2889f008c1fb43b385e606bc59b805d02e6002c6d78d8d1b3201e402a827f06f636fc254864902ee36e439582a10552090c35486951102221c44a87ff0f221f4c116801302090dee03c8b370e0e1c245758a6306f506be02e816b035d0e0e384870d048106be02e81af00160dfe1178da485ff1d1c0c541af80ba05cc36c831b035e08be38987110e161c34034939500360104a1e41d580aa015c71b41afa7ae05cc005870b0e0e365c6d78d931b1a015c141807905fa02946df84a90c9236649ce9471290a090c6ca8d85015a00d45db844b02ee2fc43958db8814b01e402b800b0e121c345758db319221274054877d112a1eec05281e7031e06541208d98814b002c6de860d1b59017602e80a51cda39ac02c84a5035e3984733800b1b1e2cdc72f827f156e4e840348e5b005200fc02282451b9239a4057846f176d06be052805d00160dfc6c740a5814a01740ea8f2b0016369459b8f0d1ed21c4c388870f274201a475c826b008200fca008045048a38746f081af1ec50756005837f1b490466389870f05fd0296052811900d250040c64119845e0d0408c80a500ba2cdc00587130e161c3c3868d9d07062a24607828f07322c4c6d0826b033607521c1c00b263d07560058dad0e161c3436b81eb061a05c46c683111b7214cc0ea422f8232017459b800b1b323c5478387130e221c3c9d0806904d6010401f9401008a384c6ec8a651e1e06be24c814108de272a08cc05d166e1c4c3878119035e08bc17fd3a105fe0a82117c00b1b5e1dbc6df41af80ba2cdc0058d99272a01740058b37045e366208cc05d001604641bf8dae823301740528119035e0dfe9ca8b37045f1c4c38793a104e20a820ddc02507ed06be1a08aeb0766002c6d681af075e002c6d68aeb1b6636f4209805904fe2cdc55b87070e120a84a2682431b2a064ca3287cd112a204453183fe835f002c5758db30e221c2c387870d1b0a125c2368c2502e20c4208ccaeb00ba2cdc00587110e1e366478c81190082010c01f940126ee01147098eaf092e3764787846d02823c842f88a248233002c59b80691b31029602e8b37156e04640528f691e1a06bc0dd864903763cac36a870f0e121afc7bc86171ece1ab46be41af9e563a3405c800b1b4a2cdc53c87070e1230ac7b38059075e02a43be8895102222b435386071ef20ffc20693711ec5029e6a5873d1919029608c805d166e002c0528daf1d2e4e5405340a580ba046405281af06fe08bc1c143a78336073a1c1cb3714f23c8c59b8f071d020e741c18f1d0e161c1c36b8f13074e00fc34143a789522adc7838e8101720164054877d112a20441d7839d07063c7438987110e161c1c38481651bb204fc50a8a190b761a2428a840487071c2c38385650f050dfe02e8119014a2cdc0d7822f0e1e1b043838f071e463a0478c839d0d621c9c65e41af80ba04640528b3714f22adc38387090d461a9c3548607035e08be1a080690e221c2c38787090e1a010401f9401008a1f2424c8a03140e112c50041af9e0e3a043a88f131e4202e402c83af01521de43be8899112a1f5c40894c907fe0834203868d1d5d029659b800b0e161c1c384870d1b3236746c980a50682128c1ce8c15181e22b43518dad089630246de84c70916301c2068da88233017459b800b0d9a1b543878709035e04646d28f691e1a06ec324822f1ece185c7bc81ed0c1200740cd93111d7217fc7b185f11ae508be08c805d035e002c1bf8da4823306bc02e8b3700161b3436a870f0e1a04646d78f151f660d041178f950c2e3ebc0f68609003a066c9888ec50bfe3e042f88c42845f04640058daf00ba06bc1bf4119835e046402e870b0daa1c1c36b822f07060e9c227861703da0074341c68f00d9113e3b7939b1d4d0e9e59b86cd0daa1c3c36b8f231d0202ec0568f191bb200fc789931100da05ec21c8e391e42185c2fe87011e3614bc304851b15a234dc31b8d3c8707017459b8ab7035e08bc34183a706820e0c3bd889b0f964e240c794a728c90e9e59b8683166e3c8479184a90daa3c4c30b8059075e18240f680a9003a1e021c1c7090e1a1ed40548059118a19247d2437f8e1e1af41bf422f966e002c6df876f1b3106be00587070e122bac35186a70d52181c0d78da51ed23a346158f6d19723d9c7bc8059075e104c1ff880d113220b426284c10b9611ac7b885ad1ec506be02e87070e120464353860715d62cdc55b870b035e3c547d38d271f2a3ebc13f8059093e104c054877d112a20449f38402835f0174383870902321a9c30386a30d522bac59b8ab706f60ecc1508243070609fc357822f035e3a6c74a8ea501620ebc2098dcd07fe51344078e7b1136064c3e59464835f09fc1218aeb07661c1c38486a70c0e0a2405d80ad089e06bc381803f075e064c0369465080e1f4c40b83fe845f0d0413f824307661aa405487790ef6226444d882d0f36) (q (ReplayFast.packedGroup 6 0x4b7a57bc6b9055117b62f686e095e71c7435e4aeb8b261c82568c1550319207e03b827f103d0bae1b682ea83bf0bf418893a903bd2246448834295771a1c1f8426d84c609b255bc80d151f21242b342ab807e1a3412f8095098e0aaa500c7cd0461078e50081e2951312844014a7f804203d253ec02b084211c40308a79a8d20212539c6690cc5299623884c094c7006c0344a5f8bba17f235dc6bb0e4129761a0827f035e1d3452a8013046129561a0811e949f4f0c3d681849477098c3904a398b9612fa512c3ab07f9283e3378720940f1a1c1fa4a038bba198a500d3f5080527d621a84ca939310ac2e58067123b50ac0c34917835e048244ac89501c121cea13878927ba21cc030491185620d0a47bc471010923463a48184918b164428748c1a99e0612456c5cb030d22860ad8720913f057424680929133200c08b8761102e226244dd329039d2266031800907f9225e3718720912b08243c2464183c21ee43e08781102e1edc1e784010a761902449c803275d040e401810291231fdc365488f89ea038a446d3410395222e0839493024122262c88720910f1ba43718336910b1d5c3f14867893e473a3e6c8670f99220e306887f87560ffa136c48f012909a6136871d04d121e626386c28ffb1ff43bf4683827a00b4341487381c614e4083487182ae0564390468787720edc370426784ce1a1a437c05f27461de2436c7ed0fc5219ea1a877a83cb0794430d3f507fd217e2578a7e90b301cc5db43b180ae0ec242bc05715ed2156056940690a713649a4475f894a1d7a3aec0590eb908be13f822e8233015c08c485180ee51923c6c0b70f1921162509412908309e4a64468185061a0241dc059286d20ce2538b5a9053030ca3d482780e651aa40dc04d267108ae24f822a888f01cc2234819809a2282408c42b2661018e029806280bf014c02f406580a60192030c05300c1019e0298066823f01d408f41df80ae077a043c073010d02260398088845b01dc116412180ea0482092c0750249100602c840087ff01641ff408380e6020a229c07908a50ff602c83fc880b0164202440380b2100a091c0750245078e02b81e283cf015c0f341e180ae07820f2c05703c9042e02a810a820f0154083410980aa0422228c07908a102160398084846301dc118445780f2115a1bfc6e306fd0bee38382fa901b225c447480b912e217a3a9c8950ea5201e44a886c8f1322543c4480391322aea3a5c8990e95200644c887e8fef200c3fb47eb90061faa3e3c8030f8d1ea640187a88fff216442b47fd90b221023fdc85910751fe642c88288fbb216440c47a790b21e9a3eac88910f11f4e44488268f9722244304757913e1d5a3e4c89f10e51ef644f88668f771ffc44347b78ffe21c23dac7ff10a91ec63ff88448f3f1ffc419479b8ffe202a3ccc85311091e4e429886e8f23220c428478391061ec23a7c89b0e9d1e0644d88068d97224c365477f91221b2a3abc88b0d9500663ab80188ea71d4c00c474f8e9e00623a5c74b00311a0e05980530d051df602980b503fe00b409e86828ef7015c5794779818a041602a81048edf164c9b347318e0e1cc22ffc6e50bfd0bbe37482ee8cbf1c2432f47358e0e1cd21aec70d06b91cbe383872e8e671c1c399450f8dce143a2c1c70b0b05198e38486628b0b1c2c2c245878e16161a2c0c70b0b0117f637285fc8c0b1b9430246018dca1802301c6e50c05144e37385128a1b1b9c28645118dce1442330c7090cc11976384865c85db1ba417642f18dd20bc2175c6e905d50d8e386836286bf1c341af435b8e1a0d6a2c4c70b0b11029622280a48ecb1ba49954751801636e2393c00b1b651c3e0058dae8e07002c6d64701801636a236bc00b1b411b360058d9c8d5f002c6cc469580163612348c00b1b491a3e0058dbc8d0f09943904683a8de017a2f4c075018604f408f44a38bd2009a226c6690e410ece3f3839991121f521c1c6650d850586339872082bf058438f815e86ff1554380429984f202e41ce8298845f01dc1a0822f023d0c4602b82fd28cd08be117823085f71a6c39a422fa8ae1e7a0ead3e910a61ff2054c28300ae1f74054938e82330a0c1a0938f071a02a63dd88950ff1029602e817500ba1c1c386839700ba1b640528179062d0296179805d02de01e40be80a903aa046417980a500ba1c1c0be800b0e161c24188822e814b02a402e817d02de01e405281d5a8e252149ce838304860074034800b1b1e364c1888d951b0a031401a813f015a020c090876d035f22643cc40a580ba05bc08c800b1b2e366413e8649014a36fa054c05d0e0e05f40b7939103aa1c2c3848e371c5e38cc17d8e4f0eca129c0d780a9045f1a1c64741af80ba4e44383817d1c5e1d940b78e330e261c44385948502ca371409f8a0f0e7a28ea054c0790e0e1c2471c8bc504fa2bac3538e4b0c0e02ec9c981e680bb1b6402e8173035e0dfc18a80a91ed23ccc7a68e47298a0e6453d82171f5d02a602e816b00ba06bc1bf822f0db205cc18a800b1b4a36746c68da104f20e6417b80a914f62cdc0fe8d9686ff01740b5805d00160dfc02e800b089a06bc1d98b3714f2017411780a980f205cc0058d9d283636346c98055073a128c6c480c102ee36e425380a90ef21df444c88950f561e440c58105020e0bcc2cd89168947) (ReplayFast.packedGroup 6 0x40863cb87b50b5d3f6e36f853283333f6c0cc5005882e108c82c4fc5a8d2233a217cfc5259e10bc9684fc5884a3f127f0c40f0836106496c4fdb8832106c20a92f49f93419c205905e8e1f3f2483240a5814a1c3a7e7c42d25a13dc637286731ee13f2682e840d20e53f1621392ea83330664215842d25d50666972842f25cd065e0cc81970ead3f0e206905a9f77176c2ff4f819f0240da7dcc6e91ee1215603a88548eeb0a0c3ba4fb5a4ce091c93c4fb39f6645d40a090b69f67050c09e90a89f5f19dc047849a88a30ebc2284fab836e3af27d4cfa71fba3f2c09f8fda9f4f3e9c7e881411fe53e9e0a1813d1f9d3096337866508c1001e00b80071849148e2eb85229f4b1f941684fa188d20fda7cec66d0bf93e6601880611f2b0f343c087629f23174c2f94f8b986202125dbc3ab176d2a3644282d085372a3414d410b83ce4ea40854f859f0a497c929860924c13e167c292ed0c164bba7c2c60d0c1e4bda7c0c1f5208937861b78de09eff0bf48e34f7b8402405a7bcd00d23a2106c8ed4f7586ca1c827b8c36d260d3db6800820120093da61038219234d3d9e12882a09ec7163c3904f5fa24a3f8410391169eaf39949e04f51a3d2081c8104f4d83fe07e48fb4f498cea18127a1c1f920e11ff62ed861a8a471bd43fe85229cc31c647304f3f8ece204c20a83fd0012018232dc6590cb6185a3aec75d03c13cf61b3835c9e730eac20583fc9e670a140f04f31807e01b240ec80910393cae8de81ff23593c9e2f186168e5b1cb43534f2389063c861da845e9c1b030c0a081209043069c0f547d188a61a4c3cc88208f430d0412387a1023e00140098e0c8f431e8459e87d10ee6214400380829e3b024404a8f1b86d24c1a78cc5650249383613a8e0c9e2b03140854f13877a1b82787c27d03cd3c3602783f307ee142c220488b818a04f44454f0b8dc23c1e32a8f03877a118277fc7d50c953bee3ea884a9def1f243f14ef38e821cfc3a18c9c926324c447580df1309246e48d808111b93bbe15a811b26a933fe2ea85d719fd211e42381469dd71a743974ee789ba1b8276fc04100dd0b561e384fd107220f43e587eb0bee1b1c16a4edb878e3b5e2ea85f29da713942994635878a18d42f94ecf8e3a1c6c0b28163008e0252764c45b09313b162ed85fc9d831fe44314dbf8bfe17f40288dbe9b5f1f944058daf05a53ae615e80eb05dd3ace1ea83e5004d113e00d844e9d5f012c04c4eaba05648e4753c40f24753a962ea85f51b7336e44324ea18056216274dc675038a09c274bc37326bd3a562aa93189d234a5c8ae82f924953a363bf8e898ff613da742c7fb0efd3a0633687209cff165424b4e7ba1fe43ac09f90849cb7396c3f44e778f961f9a73ac2af05a539ce8138213245939c684c90a105fa4292737c5d50be939b62ea82250c9939ae2a993569cd343ec7ee82072215399e1698e658fd620f2730cbed04e1397e3ea87f29cbb1f2c2f94e53836a3762615c4a51855393e7298e4f220205048594e539ca645c272dc7fb09f1395e2728586888f00ac0309469088d39560a1813d2155394e87681432149393e09e813f210d392e0a090ba9c8f068c0f64e45884e084c2f88ab29c8752cc9d181049c83012c04a4e3f835206ac3704e3b8dc206ac9994e39812a0dbc0494e378c1e100a71ac28327f938ce05780b91fa138be2de85ae9c5b095404a4e2b84a208560ce823883fb07f48228203246907f610b81fd042a40da6c1cd830e721cf465d4d839b061d1c65f4e2589ca3622710c5d50bed38760288a069c2f1cf449f4bab97560ff2709c02b08da0212706c2471c1937de0618df69c23013407d4e0d8106514ca2f4e09818a047a702d4690105223e01d888e9c074c3c8464787884a13d43c380609bff030406290788f0f1e1c0714dfb891e025433884cc9bef047ca4981069be3091c0ca945e9bdb01440134de98bca1b826f2c4ad0c120ffa14fc6b1053d37862ca808f02d1376e92082f7229137662e985f49bab134c29b84f88f7b1ef442d4dd18ba64e7a07fc4e50b0503e607f801b01f1373633287209b93202c43b4dc58cda1b0a1fcc5e1038217fa1f7c3ef003e0fe26dfc3b507e136f61578db98fd60b426d9c58b09be143a6d7c6c70be536b626f85109b5307141774da58262059a6d0c6db0bfe17f402883b707e1367626e850e9b330f9c3014d97a6ca4f026cac67f0c9d364e41b87f09b1f163422d85809b1b163c6c4c1310b0536162f080269afb17842ef80269ae7137c2c04d5386ce1c826a7c0f105dd351606f81488f471fbc3d14d3d8bba17fa69bc7d3109534ae15883489a4f01e403b8cb98baa1942648c4d50ad9312e02b881527ee4e5c9fe800f03c1311603c84a91005310e00d81ca987316342c34c378096024a1c6c341071930d6173804d03a130c6a07880e98570ebc20d8c2587fe2ec40314c0f806601540568bf106f63026104876c97e3050c0414bed8dd21b940e84bcd806202d410c842700c52f162f1865c976f00c420783ff17572ec40304b5b807e024a5aac6b90d412d4633b8498969f1aac3048692966f0bf40824b15839a0db40e681cf05760bb2589c0b1006e11c40434a038cce280a500c27d032a0d0417e8a00962310e403845eb8d72133a251c5eb09452bee57d84a109564b6a57dd2f3093e)))) (q (q (ReplayFast.packedGroup 6 0xb4c0a283a322412d9e620873d18212d866b5873d19352a2e5b38b6f172a088c222873317360de41a387f30faa36545cb83498d8611e430242cd82ea0b3c0b981150b1a11643858223088a2d8470a8e8b059a11e45458349187e3572545c223022a05cc1678b61166e28cc2638a8b187e358439b8d5e987f1754328887d0fee34ac6208737187d2a2e68a8a411ad6356c61d8cd31936037c1e3837922550b36111811502e60b3c5b08b3709360f041fa82cd06922a2c6aecd610e723572545c5d50ca221dc43e880b0fee38840db8d2b15150d266b587371ad10b3624d83c1166e28cc1678115044611a4121887904a61c840348d87288a24c42ea865110ee21f440587f71c4206dc166834915153a2e0ba87329cfb34643a18c6e9c930f1c76d93470c4a34ba718ccd70e863152714c74319353856385857f1c29389e3a38ca09c3735bc39e8c9c96c32d9c5c98b950baa194443e87f706920ab415a831b16c1383e06f88e89b0f370470780571b0d362e191832d11f502260ba80891b1537ce3a4874118f1362e399873b0e9231ea0eec73718f1022609a8b37011211e445e858d08d2362c0ee4b798e921cec5bc41dd966e28cc0b9857f0e1605ac70a8e1b03ba1c6470341dd859e1c2c3908ed30ab23e1c7138df31f363be47de8e4d1d3a01641d584ab03b9386e29a852d13b938563718e079c7e09026c5c4c71b15360e3a08d829b1705d439987450e761d2465e4ccd8e8a1d245ba4b37803a0902044c58d0e160224372872104a64d2a51ac74912ad28ce06480fc93bb150c2a28537199903762a1853712dd022645e858d093604d422c870b08d2022412980dc93b714fc4c040dd82ea116406e83f48d831d2446f40dd8e6621e4360408982ea05cc12187210dc61ccc4ed8089048200840d180fd02d6385470380331c36050c51a8737146502261fa840702ea05cc12182410042068c07e816b1c2a381c01980df01ba209c044877127ba277497b84371b5636dc8758d8a93bb3bd47b58b371c91276e0ba87210e66090c369817502e6090401081a301fa0c6c0b58e071c2a00cc70d814313d227744ed83811ed617147b94e1b9d323a7c7458e311cfa02c4250805505062162703ce291c4617147034e159bde37d42e28dca9b0f38a47118e1b1c1e361c25080b105063a8245ec58d04b2095423f825b011a4d540ba870b04861c843718733026a4d9445e8d190e6e346a45ec6e302ea1ccc9b38175048200840d1816b01fa383c7038e0b1c52388c70d8e1500ae0a0c05d84a1073a22f29b3c0df148a1cdc523536597321cdc5cd535584aa4d2e0ba87330d861b0635186c0a5ef4bdc2de85cb1d3d4c5627c831d0d920b4a360c73b0e8a1d24360873519794c1e2a2853717214bde74e85c51f794b6e39b8b788fa312a43e847a184f21e8278ec70d1e39272605b89c881cb00ec0724f69816e4b6a730c7151cc13cfe05b8f3e9e573da4795429f817a0a7a71ac0571c69416e05981869c5f1284717438d84fe0e325a7c4ad169d077e14181de8ebf02dc3af4fe18dba4c1a663c4b1198d00d601a905a9e9b080c7a64fc388363f0a217cfe1085d3b262c68ec89dcf1b9c7734e37895a38da47bc0b111ed2fc60198bf090f319bc43c4a7d816229f2428c27f10a1211605d8844908302e4420483b850220ea419c0591065209e0158826a157162c98a4faf834a4bda72fc033215538ce2ca8fae9c4b02d47194d3d8b1e389246ac66d1a790dee02a837a91a71c2c386813900461c24233817500b9227e023889e9197195c9a548bf919a232c72f88be9187234c46188d51cbf4c8c72f8d26a693118c23084df26730ed42884d8988c6118401283bb1b1208fa99bc60f000d4cd604a801f08c14cc638e871b265704c4993c5830dbe4cca991c07500ee34aa990c23b004a118298fc095262f007411d531582622792989c2bf0625394e3138e528f8b21743e240e589ea0392988c0210036074245dc8bb000600445d5530786ba0d8c1b3934aa5ef0c140f752f38bba199c2ff52eda74601828bcc2b906ca0d72200c3ab08010a6612282988ebb19643504007800e1d72787c1951e1d42b627285b30a5541be2d980fe9c97013407e4ce38792388266ed0ad1c9645e2663c4151f9d19f63428ce30cfa33a2342c6850cfe33725bec5db0c2d06660cc906e90230664838881120e528765be8cc701be2872975d00f1fb23fc46078fe6938300ac4e052db8856172c26252d188723cc2702c19d039d279626f858293a3179c01349c5834608ea4e0c0ab1c0a017a4ddc03d083e17c41e649b9937226ec4e281b713a126ee0d981b513c926e64dc89c1037226ea967d2cf18de14ec64f52cf8a6e14fc63c52cd833607ba94bc279017a1ad498a4f338c1e3cca930c6e724a71b8c2b0524b8b221442916c6d10a6547a60a78092a2e3135427b515d8e86062a1a5c34b267545260e58602a1db103c96b50ad828604f485647538dbe0c6a0eec03300e6030485580ad0ee21db49ee87531006077408250eb8a3e041a6d9c479261e36cc1f84fcf9f9e108421392e6a177163424b50ab828602b404250a981c61e243ce50a588de021284cc5fd20cb1b6c288505d8b2213742884fc388263f0a345c2fd0d15416e12580869f9f3f3c96650458cda3b123dac5ab0f6a1e5a813c28510b1) (q (ReplayFast.packedGroup 6 0x37c52987491aca2fe42eb82af063e28cc3284a5399622f3c2eb865110ee1f9473a8a4586422aa2521c7410e8632645088bc70bae037c3f98ef70ca122fe111808904ae11143928eeb0a4622fc466cd310e8238a245fcd15117e230c46680df142f29143a48a16919b233464f8bf91abe0abc18f8cb914673bdc16948cd8e9232a465c83c910ee21ec41b87f9119313f4463c5c908e5230e635874919f522fe3a187411a2a325c5088bc71932319465c83c901be0c8c3118daf10ed22e6635873d1a1122de529873b148922d645987a304a23c0c2ff48b38bb617f4455c3b508c122a627681370b051fde0db8dd88f471a9c35f43558e1a1b8c39988970e5e0d542ba8f0a8a470e44399434787924d1212bc58f026228ca044c0890a46095c1c983470dca354c23d84811d8a193e35386bc868f0224291825706ce193c242834704e1193e044852304ae0e4c1b38c7a84af0d9c1ad86d30dba354c242848104e217f412b4523811216341b38135264d0d1e0ba84672682337a12bc35b058a34840e8414789aa134c69240898c9e148c45581ab011222ac3d18223028e095c46187490e76232212bc0891156088c3d18147117e193c7458256828f01d403988a9116e22cc693887d0f521fdc0a38347074222d2455c64f026a290a3d1c07500e622e445588cd118e35143d193229b27438c86786b521cd354e3868d529b0f1c1c3704d83830626826c0c02701ea4ce26bfc18311dd35be2cf8d249a43007c23340898112193e3278caf16ea16541b78c7b8e1a1c845cac6e30e49193e3278cae95632ac43a48a948c9f193c5ca889083bb31ec39e81dc98f731ec3a18d20972b2e5468dcdf31cf91cfe39f87390e6e35b239fcd831ade1cfc6b84c9d993a1d1c3a187491ad9327668d87410e7e327268dccbb0e8a327a327c2231a362dd43274d7ba8321cf46c0464f936e193c392c7251abb1d043a1873719411c96392873d0e9235c2392ccbf0e76327a327c3670e1a111444b84810e4a193c39e87491a96291c26a80df26ae14d427c88390faa32e43288b670ba217f2327cb7309a635746508a11191a193c06f84f91ad714d49ab4d5d8e76286464a80df194d1c9639285351aba359e39e87491355357669f8ca1191a383c26a864f09f11c966ae85308c9f20e441a87d526b2193c39285669abb4c6408883329a7f1cec4b44d31996e1d246b44d1b9a3627f25d4cba90e864b6a5d4cba90e7a2dda68dcb951a2b34543a0874316dd34565cc874916ed3396011801f01f5337e00f81d099a71fec4314cbd88ce32d61de83b50bf906ae12081ab033a17fa657c241004a119a655c3df1d89329e97e935b1ba931362aa852a987f1b8c38686e0987b1f9416c467f8cfe1a2466f4c3b81be23d25cac6e308ce0eec1de8b94985b009c163881189d21b8230cc5d50c323b6a0ccc199102130a626a8c9126b613da60fc7371431306e274810f0a65305e06f88de972f01a421e4b958e1a1b841aa873296eb0e4c39940898112148e095858d0a452d9e5b3873d0e9235825b3ccab0e76325a488cc1b0e76304230ccdc90ca1148e9858582811302242918a43088a1864448c8910e7a1d2468d489198de1bc639d8c7a8c33088c399872f06e619ec30c861f0c9e21f43fb891118521d24605461f96d61d245c446199a2a1d2463a45238112290c167858d0b061b6c36884d101fe1c2c11184451122095c4fe8b750d461864120819d0c060f041ef861f04861c84378873d0e72316460b8c8716ce32bc29c82b10e52148a378c6f1172e1d1c62e8cb3172a4c6a5cbcc4d19d635fc5cac2b1268e175c37a8e848de3322c3a38d3e8c33088c12187210de21d1c39e8c4d1a7e35ec15886190baa35fc32886f505991bc65ca8739182e321c65382b10de2175440688770ca12e56655931b1916175415886510c3221dc65986f510192dee5bd87470e92386a5bdcb7b0e761ce464e4b7b997a1d146504b758e161634167872104a652e435f4b7399162d9639d8c7e940b067430149fd96f22e6c39e8b6e84af290c12b84450e16163407f858309a21b4450282230e661cbc1b9867b0c9e21dc43e88370fee24445b289fd0e8e1d2461e4b67982e31644888d93268d281611187210e661cbc12983730cf6193c43b887d106e1fdc4888b6513fa1d2450280df09f221e429c8c1e93fb30444fe80df1ba92d9660687491859095e222870b0b1a03fc2c186d10db6290c12b8b5e96c30f1c9a34b5f96be1d1c3a48b9696bf2dbc3a28b7484af3bac39087330e5e094c12b867b0bfe088c3278877101620dc5af87491726392443c8b7a96bf21f43fb837304462d941a182b5072a2d7a448c089148616342c180ff112226da342c68519c9224654586db0da213442c6870b04461c84399872f04ae0dcc4488b37966e1d243a38d66966f326c3a28cb491231a742ff8b370e9234c461d8d631122356a59bcc15190a3294656889185621bd42e9889095172dcc3a48b9494871634519c5830da21c2c6a948bd863e39d23fac05109351fce1918e748fe3071c30143a3898e0f7c21e4349836e4452166c80d10ed022604488bd022a16343858445026a2cdc0ba8a33059a1b94390825304ae2a2c399834904462d845b38d2b0fe21fcc3fa87e50faa1e9c1d18d951c4d0e8e1588a431a2e35bc64e80df06f2) (ReplayFast.packedGroup 6 0x2842412c73d10f51fe65fc882516851fce38683690262349a364c9b704ae052c4fe858d1aba0c065b380df088a1b2418081b90e4a1ca63f985d50fce1f54325867b0f9638841e387290e76093c62a47f38fda0b62394cca10fce1fa43e587fb1c4237541e38b7306fe3172180c70d067e0c0444b931b0e762c82364c4450e7a1d245a2861f83721754570832905b21f9c3e587d51c42192c1e3867b0d7a131c66c44758dbe0d8a1ccc2491971093e26386bc83af1394295414b84ae11140eb8eeb0a461b24690814b049e27345188a2f13e2283451689e10372175c3f9424f84ae075c690814b0a46111430f8729166a33bc5f18d1d18ea06e4040887d0fce0e643e9824f1a0a11d2394c523088a1ca46388b1b18be2f040dc8081055e20ac3f382d106422a62394c523088a1ca43fc8749166606e4040882b0fce2f8443ec2af063e0b42415c5d50fa61f544598474904b0abc18f81b905a11fe62ea8b2d0ff22f62394c7491a25187e12b8d210c3e052e12b81d70d92148c775814b0e52209451389d3149a27dc5248a15079206e42e982af063e36e42fb48258d9211144128a13138e282c2ea887c904b111429186c90e9220ac2ea882511b221f60dc8ce313b2216a415c6c9147920962ea89cb13de1fe60dc87f3855e0c7c52982d08e531b244ef874913c51b262c78d890e51052e0eb8eeb04ae11143fc814b0d9231a45928ca5195a0f240dc80810ba611dc76085f68d93111429180df0e92356c67b83c91682020423b882517ee1f9445e42d787920204415414b84ae075c3fc80df0a4611143f9814b10fa23241e488b90fce20e427e84fb0a6a1b2426990ad05ae06e458e48c98baa2efc58c82af03721cbc16b867b1dfe1f9a43ec523088a21f41e488b90fce20e427e84fb0a6a1b2426990ad05a60b5c18f81b9160d22e62ea87d30faa22e2459c8b30c9521f63a485d50e1a111459781b911861b8c230872f07760ef433d86e10c960ab443b87e505ad052e222825703ae148c3fc87f31dd6232465185d70e5e19ec325887710fa1f943d4814a919311140eb8eeb0a46095c3fc80df1192273c040813b0e9211840128023003e074c04c80fd20fa27a60d98ad8939f2d1c60f89ce919333fc52988c88297037c46489cf0102052c4f48ca917921fb473a49e9830622f45f949cf961622f459148c997ba22f463347f39dd61fca3fcceeb088a1fe45c28b01173a2e8c1e480810ba611dc412880b106e17cc3118625174a2dfc9ab837f0a6a4d145c747f9888a1fe42ea88c90792273c0408477104627663e48a42939f2bf43a48afe91932da43a48b828ff32dc43a48b928fdb0c749ae41d79122342439481d714a2095c69082571a121ca40eb89e9088a1fb45148a4b0baa06e41e48ce310b6218c3e487f91173192c459847290f71d2452347ed93b21cec4e747298b1e0da499541d783ae26da1a6c3bb1e25075e12b8d2103ad0c065ae873b1685075e4fe80df1a12095c2228d9511922cc439d834d0e3e15d42bb835f26660dcc15686dd057e1ca4040887b17e61bcc45c82d30fce1f8c3ea87ed0d120c046ac81d70c3522e61908ad88e531cec67d8cf517b62f7c2ea81b90de61f9c3f187570f96134c7108cf1078e3134660434d84ae27f459888c9088a365406f813b16121cf463381b91152095c38688b9112e1184012801f077603f40e9858322260d34394910e9663232422289fd14d62c26040887b16cd29ae636874919f9232622282571a1227f406f8b311c2a1c7c2bb9333055a0afc464873b167e2c2453582d30fce1f2c6718b0d836e2982535c32114c123265a68b45161a0f2453582d30fce1fa43e987fb119129ae1908a6a9c2b095c4fe84451b2a2cc406f813b1c2a1cf459183c90e7a22a412b870d164e225c230801f07760ed407e8583225a0d34394912a9c2b095c6e4cb291b5f1d245a2482b81be11dc412882b106e1ea427d8d4509a204542c14b3196621cec5974d958e821d0c39b8d9518da02046b0887b83720f2443d4d958e6e1d0c5944d318a8a34b2690c46106ab009400f83548d13175c344864a90db21b498b931f1a41349e2c18d258da21c82528ca510e762902514ca290e76288a525ca4b0e7628f24f4c9e90e76278a682c28909621b0a681ccf70e7634125efcbdf0e762f6c6818b2e97bf2cc45ef8d0383720abc16b4cf599ea1cec6814d2186d204c407d81669a13095c9904c3f804a08ea436c02104750d561de83b52291095e1b3870d0112095c1aa886d112e15dc99986dd058a118400f83b5012609c42fe81d090db346c4668257088a1c94399852306e634544368a170e821d0c508486d9dd6037c3f98c3f179e32c415786f71552076c190830110da39d263dce7705ad30fe06f87491aca2fe42eb831f14a639d23f9c0df0e821d0c5e38c990fe6307e2eb8a538fce1f54521c64b0cf61cba45bc8b70e86307a45ac8b505ad22fe0248092916b1b2427d48b38cf612c435e487b99c63b0423b435581120d9c43d8d1b06aa224243dc08904ae0d9c4598355116a26dc111844513fa2d9c65c887710f620dc3fc88bf1486291c39e8a10948711141118b67197221dc41b87e501be4d5c9ae8535262928ce15f8c3e917f1d2439d8a1918da037c1e488c89167233445f80891166095c22282230e4a34542918a43142e))) (q (ReplayFast.packedGroup 6 0xda49ae861b138a290e184835a8fa71a9c3e947f386d204c458d8d8c88ef1fcc23b85fe918f0a4c1488a9e911b066c30d47d38cda1bfe15086be859b0b3464e858f06d21c345a342cd859a3452169c59914850b361668a4b0e821d0c64642cd961a0b34169872516ae1bfc3a48b6906d237cc64e88c3119a2f3c26a835508960abc08a930310961f4c44683c1118e30a2446c66d208a330437b8cb08dff1c945ab8bf9055e2d0c5b48369193a2e0c1aa8115111a32aa1aac66d18be1fcc16282c71d650b4e16986ff0dfa1d0439288cd16ae2c343a18c9d18ca0d54225833525550b4e39288cd16ae2c3466584d50e861d041b48c9d178e2c74632866d055e1bb42258cc107820b4a665c7430e822da46374cc18fe617f408a85d126a64c0a5f9c5db0c0126d63368fba90f719b430242cd9a2a2c3466582cd0e82292c3a08b69064625dc26a87490e8226d42258cc118b50c8e3a088c2859b332c5868c6d16d20c8c5fc8cfb19ae2f8c6a48d69055e0f0c166887b12ee45c2446cadf109206cc7d2487b99f6112c41c88350fa64d64239856725f216646b68eeb10f63592166ccfb089635c437987391ada19b416690451f7601446d08b3503950b366b282cd141911de028888c86471d0c646874318ca2f1c157832317e61d0c466844b05a60f0c62a42d386d245c46148839107a04543e987eb17ce11dc16982d100f6036c0d681670e3617fa665cb691be62da473e4cc589aa112c2a18cc1878612dc27b84730fa620e265cc4d50ad132ae67d8be31a924c0c6b44ca989aa4c0a63ac01d004a0fc2636c36917461c9262fcbe7267e17fa626c6e50bb61b8261eccfd078633625d2c5e10bbe2e9260fc5b31a792fde2a28bf38a8e25c25f3c6dd0bc2291a5f1cd4909aa34625f0c4fb1a310cae195832d11fd25de4d489770a8626325efc32912290c9e522892b125a0c9c49c4bdd86560ca456f4bdb963a2e0a4eec02109de2cd24b7c94706b515062a089dd12de26322a0c54117ba2f6a2a0cd0b1a3215046624bdd8a76151c6654a459b160c7e18f8a4497b7335c29c8d3297b313845e4c4e326192efe1b4835d02de058a5d3c94706b925be29f854912dd2e961b48947004e04b45234ba382522c224a3c2c5058e009a18fc32b063e251a522ca45179d2da65b4870d06d2164c5a38749173b1d144b24b8f88ce12625abcb570a452e16855813116352e0e5fc831f193d2dfe0bb8b1a96d31c341b48593168e2d764d3874712b90b362eb82cc8dd71bac3768be696af0da40bb8b08969b232c3704b478dca3a0259ac6e50e1a0b142f086e0966719b444b4b318a024d5a597c11526051fce2fe87f30c092cb626e85530a192c76191832b178d2c6e0be9350963319cc6554b0d8dca19cc45a4b0ba652072a584c2bf07220d72583c22316030afc1c8835a94a713745294a6b8ce2354a51eccb508c128a63868a3c811302245148a6b08c52a362ce8d6e94d71b9c3378591116a119c0128023003e0eec6c046898e7a1a2464c4a5783722c32529c5530a551fe63fc8c9e94a32aa43a48ade949b352439d8d56949735243a48c9281eb008c00f80f49493168c2ce8d32948f08ec9994a3d857e3b9a518c5a31a5928be36e835a945b2d140d98ae0945302242c584df026a160a513ccd11dd6336212bc2571c41284e0dc8b44941b35c43448d64941701443e2c04d0a2108763e2821c811302245ba8890940b19b435e42d785ae08ea4fbc2bf06c527c61578a8c93df278476b49e3878e3b6c4f0ce8910c5277e2698d2886ab19b41aa49d9837206dc52b49d39abe1d24654408996ea02224e7c7430a7631fa4e6c7410e86325a1ccc7d30faa338c1cc847682971e6440a408982960224337846285af178450240898e4a1b8c04482d7116a16c24e3c73b142122d63868f1a8e5333b439d8cd68c3f01441fa4301822a088c9994089936e02240a5830106ab0d54233430185ae02244fe80df088a0c0439e873b16ce1c9459081b90e510c0616b80891aba27f40a5861f08f60c0230fc13b088a119c0128023003e074c07e80df16ce37240dc91132222170c30f8ca08113052c044846285af118c0a5c14b0e2a1c6c33788b505ae224245ec51f212522e638d8d8926610b5e16b814b0e361c5433788b58e1a1ccc39784611e0e0eec2c183570dc121b61118cb885af052c3378671088a21b445a8a510cde1c6c5d388b9117a0b5c68148bd8cda35e439d8d5a917319c45ab48b5829619c4337886d13fa22e445e89c703720f24671886310ca1fec3f588b518761cec70749cb9cce13f24e3c14b0cda2d9a464c793102922f60a588bd0e761cf43378c64917b19bc53548b9829622e439d873d0ce22c8245cc14b0ce22ca43388dae90db1c6c436933082972dd40a5487b8bae21ea459cca50e92356a454c2af10f71bdc3ab46c98c0a17fc1f58d848297052c4484351855e0b4212bce7705b1052e0a582570d920d442d883690b1a04c42c186db0dbe4cfc1ae8603090605bc0b247f38dba4cfa1a8c70d04ae052c2c688a90d9204ec3f986e508b211144fe8725136e1c8406f8d6710f61cec41584e501fe4d741a8831d0dc217842ed802719320fac344860510ee06b461e487b9ace25a2415c725104b156c9ab47f387be131c24d940307451b260a5858d0d921fcc2d8c8250b62) (q (ReplayFast.packedGroup 6 0x399427d45f999ea1f8a1e1c6f9055e1dfa180c44b0785095e0a98257060226821abc69d0c2d0c0612b81530e92257a12bc15306ae1c141808619194617e44db80a713fa0dfc52b86790b26095a33cc7d316f626dc44883ef09aa0f242258e2110b64d642b3859901120f2422581cd24291866180870506ae1b8c0a983690e1a18642c987210cf217e43f989b70fa6029c2dd89fd089602249b681cd101a1cf45168ae10d123362406cc7f194227642d192208e7f39dc71046898c72488a30cc3010e0a0d5c1b485f90fe626dc44887d3014e13542258619057e1cfa30cc5d513fa029c30c873d18fe2f1c2d1880c8c3321f465045f99a120c061ab85f90e7a26ac344876f19461c141ab8369134a0ae41bf8999130625e44b8890b089618e476d86190602216a344c357134a0da415c868901e20bbc0d6870502a61c3437185930e4219e45df8131022a17e439e8357130233f469a8d4b168a16ec570844b09ae15b4424880b1c42394c1e2936d144d2606344870506ae4db45df813112f225c44cc890b0c7227ba344c357134a0da41ab82b90e0a260449289831ad61a2443689788d13348c6798ad509a60f2434449818e0a1fca39fcd6b10d91c1638683690b2a314c1ab8d530bf11a260da84f719a638822fcc95d06af1cec3a4835712d1095e382831d04ad11ce69b847287871be426b8c6086af2d5c690874912c61d241e1835706d2054c9b68bbf0262256c15c80f105de06b408a876f09e217e452689ee8bf31a242fc43c386ae164c3a4874506d21c345bf43578e921cec4b4874912c62d5c1e18b9b146a2c7c3a483571302256c4aa8cc512a50d5e51a8b1f17361cfc1b48a8f0e922554596835719491cfe3a4895a87872e6c51a8b1f0e92054c1b482b90786258c3a4837f187a256c26a886d13ba1a2654b863918a10f0e37183c3022a1a246348c85191e14dc39f46899ad61a2443689548d13318c63e86890792134c4f08ce297372c7c3f949dd8e9227740ee8c5096ff314c4b24b1f8e8a1c341b4859518a61d244b24a8f96fe1cca442c44b163d20364068a8e90fb352c5a285d517f634d45cd81b9055e135c37c888510f9330637c82af11093196646886d18c92efe2c982b901e22efa652c6e306d20f0c15c8d08994716d469e480d855e1be440647dd8fba218a633c3c922e131869a992fc98bf16546294c5786624d72596ccff10d9095e2a98b2d1b3a0f0406d825693230f042fb459d8b3a167c4c84c538cde225a58dc5d50c991fce3f986df1635291e3868e3b148d2c6e0988369163530f62a18952985319342ea85d71945184e0ed861297cf007401080fa96d30d342334b1f99222c7677d864a961b00942774a9589f6334c76b4355889611ca180c30106a929362ea82b916ae0da4526859301e20bbc5df81ad022a0d549bd885b0bee0f041e28511152a1b6c313861b18ad29366298639153127be2ea82b906d2164c07882ef177e06b408a85f506aa216a436c44b079245c46148839022a1f54436933293c7014434383f293bb150c4f1498186663a5239fcca5190a0f2466894628d132c7c0da8a9c87871c34523933300420f0a2fccc6718c217542fa946326b2216a2a3d3a108790f0e01284ef1c7d0d569ac87c919950b361e4917119a617e20eec3c913dd054e1b4870d16d22c34682815307860b346bd82b91a0633bc3448115025a1cfc1aa898103ba277439b8cfb0a8e335a4eeccfd0a8e33624c0cd4b0e6e2932344cc5f193911de1e08f9c8787054c6828b0d16d20da438689b716f62244599858f014e13543e9844b078611dc08a930310961f543448d6b18511a265bd83c1187a411434444779302054c5bd866d06d22f9c23b498187862c344c043c382a62dec1e183551a411f4e632873d19f90f0e0a98b7b163a1f4a0a9c36907860b3415c870d193a2d1c62f815316ae0cec17648b991861d0c63243c39a0a0f0c5b48c6f0e8e345c5868b5719da34821e1cd0913ba22e46828b0d16d20da467682b9166e34fc67c8d2d0786112c9ab8cc10a6a045461449dd96ae4d744ee83329aa71d1c4d34d47808e03ea4eecb6911720dfc4ee8d4699f333e43a38c649a8f0da415c8129148d34fe64687471a8d277601289dc9a5b31543a38cd491732c3438686e506d2163c39085b7117134166828d278e9234fa690c33326b934762fe80510395342e37a84d31d19341668282cd1a134d745ab83329a0b1d243a28741161a2da46828c7919da31da682cd091a0a1d243a08b0d119a327452588c3198a0d5462d4d0996d22c343a4874519da2592682cb0d1a0514f629e896c8a7314e44b84d0386d20ae40988b1ba6662c6c2c78d890b0933fe29b89589173163c09888b90b0933b61b482b918be04b4386835519d9317e3368c5e99e319ec2cc872e9953034c0894ba589ce361a1aac369057233bc5d2866d06aa3e742ff812d28e5283627386e08a8f112c1e18ca91852212c2a385410faa33c45064cf79672203a678c5db0dca1b842738cf099eb4d642b445398a72264a4c0c36905722da40948cc08a7b14f44c04cf187e24c343004cef81da07241774ced8dca2ccc33681531b420bbc37085df26193346424883722e10dce2cc83730e65332e22593030ad61b141694cc197ce291c99f801d004a0fc43004cab9d6617f258ec5db057e) (ReplayFast.packedGroup 6 0x39a525c32b12590e360618a5529060e32523c12702c605b406c49df989e0dd460248fd868223f212bc25713be3442095c12b0b05039e98682bd01cd22e64c886e08f931f2445c4a4585421b0a073c0e705d928b61bc8bac944f00b403049f18c921f424f7c283020525464a8943914f51fe63fc90191e9a47824f0c1b31d792776209842d208d27462929328938308e433149b78bfe1b742ef85e105de267e0738026932f1774331947f0bfd0af615d82bd004d22ee1b683db1175264616089909247012c49148778a4e1b823fcc8770ff1264616180269303132c361496da50241540ff924c92a30df41c08a8691f325b42a28970917703c439f48b998320e045e748858b3e34a215bc2f105de0adc19d487d9916166c64a473f9d720bbc15d8026865b0cb439f4877841607d4815486d81e20bc242dc43326ad212e825927d03fe4912424c12702bd20de0be817b063520360478e7e8b470de41be8bae8b3b0dd44a8453d8b3a26642d1899281bb037429e480b933e166c4cb47f9a45e3d3482047f380b222ea3f2c93917be259a197c32f11f11f261be83791771085e088853283fb07f410d8217040a40a2065c0cb019a1b823e2c66b0e121c8233cc679245e081c820477f8b2a2d423b2c32912150cb65ee8c9f065a2a7a39fcb9914e20cbc5b746ed87f64a8a375cadf03b63592345c4ed0b0519e61008219205518d623e87208b7f14bc0bd852a8a1b04c42c34473849627021ccc1b9036e29a219bc5d50c950c7e80c913f23c247dc902868b23310c061c8873085a706dc52d425789aa135c687415385a6054c1808257139a357a180c74107320b4e12b88cd06020b4c15686df063e164c19b85350a1e143406d83c108e616fc49245c98e7e0b4219bc6790e8611cc2e4831f0baa0c0416982bf05721b4c156825717b632745908c8d0d1206e445c82d10dd6112c3f384630f960cdc31a92a90aa238c233cc30104ae17246a482d305722e645a181b9063e164c15f82c50da61b7c0a98b830ff232743f386890f9633ec23183371c42112c90483c10f8a074a2e4c5c9063d0c061808257119916fe0dc8c7b1c410c063a0831f06020b4c15f86d3055a1b7c12b8473148a16fc2c982d10fce1f2c71083c10a1a15443a48c9d18b61a241e288c286030c7c2ea82d3057e1b4c15682570e9232746448bcf0d12230c2e48301149517261b48b8488e70b4c15c867885a7095c466831f0b921bb423985930dce095c1b485d50eca1d0c3928c9d1642323434481b91172112c37584dd16ae291c5ed82d28dd71d0c6468c6d18fe135c37547658baa0c7c2e486ed08e6164c373825706d22d0c0dc8d490e4a32743448cfb08961d9426e8b57148e2e0c169c11505a51d966a485d51a6631b426b87648e0b1b8437ec5e513a11bb618f82571a2a0da407882ef02524cfa363c3d70a21194601281ce88e71d0418f847309ba1b9c1b48129148d0b4e328884910ee0b4a328c80b0fca0b6416880db0d8e2644288447384ae31b412b84730ca21bb446645bf837216fa376c679063e1b9c12b85d5193a1d243448c89179e230c15783008cf3095c68a4651863e095c52585c982620da437384df148d11ce18f874104ae233412b836901e20bbc99f8131022a06b417686e90baa1c9464e874914961a24635844b155211cc2fa885b26b21f24169c2d30ad511ce3138cb10e621a7422a861c863f095c392831f02a6273418f839982a6095c4e9431f87320c7c328831f0b9211cc1cc8679183e095c1b488cd0e8634542ea8c8d037213545d186eb978e2f6c37689f08ca31d0c59045c988e60e6433c8c1f063e1722326d455097d172615c86e904ae0da44668c9d0e8617543448c8d1172319426a83c90dfa2a542f980db10b60bbc9ac8b2f267d11ce18f82571cf90e6633c8c1f063e095c68c8d4917c60e6412b8d690baa0da42398b9926be1ccc33d859926a204542b4884910961f943ea87f9160e1932239c6e922f2045464e935f0d1219ec44288b887330c7c12b8d690baa19e460f8be307222fe41cc8b990ff20abc3f187570dee32743658d6487330c7c12b8d690baa346433c8c1f1a922d0c1b486e9193a1a2445c844b079211cc08a8c911092212c405839888e70ae45f18d6926664cfc11182ef0ca2036c43b883717c10c7e3a0831f0cf21c143a4847309aa095c60f815306d232dc64e874526be1ccc398867b0b324d4408a85690b92212c36987d506b6088c614447384ae307c525431f84ae16fc12b86790e0a11cc3a2874907222ddc65b8bcf197606e415786eb1cde0c7c43246eb8d9632c43138aa88d9705f477544738e8211ca2e4c5d5192632ec344935f18d619ec44245bf8e922c9a239c2b90dd2307c12b8369119a32743a48a4b0d121354635886d08960f242df85c908e6159a33cc2570cf21b2c4668e7d1a2a17545ab8bdb0efe1d0c3758b2118fe2f1c0dc84d313e11dfe69984d30ecb2fe466087f88d9719e412b8705119a1d043a48d150baa322459384d303722d5c5e782af0df21b2c18fc7eb063e0b42382c2571be519e612b83690dd20ae433c8705193a1a2473e87650e8626a23b2cc9b18fe4b3c63247058cf20ae4374825706d232746f987410e921a246498c89196e31ac967886c8d1319bc45a467985720da412b8131267e2c2419d87648c33)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4222799cf7b20253c6e09f81869e27142c1fa4f0ba0363fd41a090148f4304fc3d046c98ce61b221d1c67307453c0e33985fc9dff19c444b40af8b220f9c83280ae84670d9c77f823312dd3bfe0138137174d3bee0118235058e280c1b0813708bd1fc633a83ed0fe13be604982709def17840e080ae9a3f1d0463f4aff9b762bfc7db4b9384aa500a4a1c5c5031524ae37386e91256250c06f88dc967f01440e84aff882a3e7a538cd1f036e2b2a52bca71172606d457f49e994ae27a459f49c3836e270a773d3b91085344e37286e70dd2344c56381b717113b263718ec9192a2652764cec90dce3b6e3a089829daf1d0c4ac4ec98a8a38ea760cb5d13453a865d88ca49d33503c72f40659762019274bd3b910093a5624183f69993122c61b4bab816232942368f8a970302dc5d54a218dc61b9c3748cc91702037c5104e898dca3a542a28e890c46268274ac6e50dce261c31189849d1315144d14d658e923592740c749179d29be53780df137939fe3a48aa8992b14d436885be901700ec64a453d8a7a202c4d546138dee184a73ec69b1be539d6373836f15d50eee1dd857908cd39be06580269ccf05dc2c04e659c7e08ea724c67b1d2d2d767248b5c8133011c04c4e499c9238ec4d44e4986ae1b3c36d869d0e621c1c9ae861d0612208271dc74312b938c633a85fe975b2eb40134e298b721cca5bbc17716ed124e3728871092619d47204e279c4e3e048124e279c4e07fc0fc92029c4f47b41059234856f0adc19e4e2180a6015402c8fec831317140c44e1b89be341270ac6e70e16162c3904df38e5e05f49af43a387be0e8c9d086049bab1ebc0c3481d8e361c7c1374453875a114c40e83cc9b3300fc04a4b7f8092025241fd34509a620fa2f1c5e316fd35ae6cc8d6b028245ba6e4c6730c0936e606480cd0b0536be2c98510978b1a645e24d9d8e321c5c0b14d99828635aa659c143027a4282609d2930c1a48da0f2c60d050607925e5ccb318260e045e54d95895a4cda6c6c51b160d362e01883ad08de3e546c4c0ab00c5361605d81168ff307f43fc45138b22144a2f9c3c50be536066c08141027a42d26c0d0a7028645ca6b7cd6f211535b66b6907e9af7424487a813f221135e6877813f220535be882813f21e135b6874813f21f52eee844907f211612b40c883ab08162eea6b5d0b1027a428a6b4cae914ee06e45344ba1836606d45d04d678432356e0ff90c69a5b00bc6964d59805e018240dc2e71035352e0d381ec9a9303140834c35a65230d269fc0c5024134f62b18f209a6f38fc11c4d2d8416017a694c3af094a0ffa691c02b00c1347600d802307e53466012802305921a1a68bc79b0eed344633a85fc915b02ec4564d0f834607aa625c04101f50ec662583ff0022005c1d84cf392b2060c47348f592d226ac0c188f49473104451c469399e6161c455860082971824202814b0d2531b63338c6c9a131c743614d0588b630e2681c0df1ce933fe24e84c099fb01440e94cfb83d2072a67cc36505dd33d62f2861a99e71b6c7818586909f1c2c2c788968b5716ac09093c3109d117622e85808a5f13a42974cef80a22c7a676c47f0999338e5d380cf004d334e2b291809853183c30592a48fa30ebc30487d0984f02f46134019875a00f400c40a3814619646698c2919c61b4438b858299c71adc32c8c29048208f4012825326c21182669d179011133460d381ee999700b4061813d01662e160908b8500c1331623589ba998314645834caf89563ce2652c4a5075e0ff2651c5c120b51e1e0168786992b0eac20584f50795302672f8c0906f5323e21c84ca8d4719643514c7d88fe024c00f845e98f7427c7e68207213531b62ee865e93cb162c4f24c6985fa4a52632ce651ba917260db85c898c702cc1bd802d25d904c609886df06b92c6e32c8460830b02cc0c2942b00c121761f08f9c85ef0bdc17a914a8eaf0ac43ab422390ba21d46ec8b1b035a088c1354c618dce1b8428182ee98a31b7418d4c4f893e3cfa14fc27b053d2bee2cc8afa96ff19945bf477f811e1dfa286c58f0a19310e1b68cee987b1c1c5a34c298cb232ba057c6731b3100d60578034983f19a47644bf1815a2fc2097c58f025d0fe633a83f890bf0a1c42f4c0580aa4f2a5ddc60f10c23cca5d5c42100620182002cf3f082a4cb45dd8015000a2eaa5f1c04326d11b2e365873097c3037c9e04bdf86d61c825eec04f07e12f6e025804f02bd1c3e217870e977f043c2974baf821e0c5a5d6c99110212e8e2ef83db0bf92e6e05787a0952b2a543024b85a7861d8a49ec3791279292e0bb858691770fb445d4a498d3209024efc04f01f5221652488851a911f964ef8cbe8d2b05bc0af43bf804e04b45d3432f89ce0efa195d22720e607e492e424d8fca292c195832e81cf07240734225844a093214ac6cd052a1a525c1c3db09c214425bfc6990cbd2dde0be835c8d171c2c4c88b76825f04bc3454b7789ca1b821a1c2250685265e2ee85ff165a265a357c66d0bfd0a569ce8295048e1aba47bc03711ed2d160ce823e96871b740cf8d1c965f00846214b2d80a217f2543c16502d22a1c0648175009e017458fc3b5004d2c1e060810695f7129c57d4a9587e2177c2ff4a8f8c9208b2543c02502ea29ee3ef805c94b70eec22f4a4d862e05e418940e786da) (ReplayFast.packedGroup 6 0x25cc508c96d138346541038ffe92e744ec7bf91ac92db084c0fd90008de725b437988f52346477410990108de71cf4379873b191a284460884d51ddd25b670b894f97a21d245fd48cf9cfa096c448488b98be132a42bc37906fa2eca0e9c1d30dff39f437f87490e762aaa3e1c90b11fe060c46b47a18836103c8e54795a002401c7f9900314023fa21d9d35704b61c2434c83b304a71b8c6a541d3a6ae096c33287090dc6074c12986bf0d32352c1d9c5250ab5094e38486e30542094c2ad85e30a4a352a0e9c11f26ae4d74588825b0cca074c35c855b0a520a84129836b0cbe0ccc36e817d0635074e9ae822f03a60b8c19942d59ebe0b547f381ff2235074e9ae822f05c6199435f81d3023e4d5c12d855b0a4a14a41d984ca8a43433460791528a3b303c8a643b38d3219940bb846905e608bc6828171106e05f436e82bf2676198c987847f14be057c0e68243076624c428e8521043218e43138fa7143d14869758f2b1ace07fc604914c8a3b14748de90cd1812454a28ec6390c4e25ca1d9cf5f1c4a0b544b6910b212a447c3d090f685ab3e941008fde83a74d7418e811f26ae14d438f825b1cfa199438486e301b60b942ad80f90a4a0dbc1b4815b1dbe074c16a8a5f186a148437083051a6e197c35c851d045f389c11783b31e6514760cb851d0dff2a7c39e8ae08a431484265457383da0c6a290c6650932195437f42d58e12013c4ef802305a9074e9ae82e504b603e41b487090dc6074c02789df1a320b5606585dd07e9074e3328a5f26ae4d7412d82e501f20da41b780db063a14d473e81d3009a0b520e9c66514be4d5c9ae825b05ca03e41b4836f01b60c7429a8e7d01f600840e982d5832e1474290889116ce27f439e8a1305a914861cb8c9718de2dbc6508bc7164230441e381b90702483228ec89116ce27f439d874905aa06e459444b386fa28b2202cc2f17d60dd4645431194da2764550425b823e39f49ab85530b76132c0bb8e1a845f389c106821303f640a2110cc510cca1c2437186e114660b044e0411f823e39f40cbc19718ba1d2466c41978e7a1cec62a411f8966511c33286bd0d3208bc12d84b302e239f4384811f032e106c209900d02fa05dc8288ffb04420c44283850b0a0216ec44b85871fca158c32c813d111640f41fd834111da0da44a743118cca1af434c822f02fa047c0cb841b0826414412d84b302ee3fec2ad82218a2a154c6bd90330c1a0a0c17e8f150f2a1e5c9cb88171e1e079c81e80170cb21014252906a823f05ec117811f0836104c7f7411f82f608bc08f84151fe1065e117811f082a065c0be9054832f199435e8699045e047c20a84b304b6065c17e8311206d065e9ae86650d861af434c822f04b60c742598171023e105480780bb093e0a241889037032e05dc7fe41978506016403a868127fa0fec28e8521286a215c0f38191032e1f0c110411f8cca1af43618699045e096c259817120e2476c059817d02f605dc962916b232215cc3bc932d0ece020c870944d244a233c188925a810702cc015813f023e529c041457385e60bf40f8925a823f03143b8876d0ee64f740d787830ef22c3c08f44b3845e01c47e1845725ae103c8384457882a102482f425b833201b4022825b082e103420992d484b7096c96b840b25e9096e204841125b108be11792e700e2419c7e781990cca1af434c86c302f605f40b8817722ca4634188825b24a90c4638486e31af614046a5425b816e4afc8e980c500ea0a0c17e825b0622301486e93dd096604fc6ea425ba57e191ca26921d0542095493981f9140108be03886650d7a05c434c8e7d0332096c831900b083e416411780bb0b7605f40bd81770a2a154c8278fed1ff235ec062902f14ba0bf424e8f1520c21e3c32c8f23278640ec7eb813f14a908be33286bd0d3205c48058563045e40bc9bc8d7b203e13c42858fe302f605dc01c8fed1ff2031409e90a9024108be3328e7d0d861af434c906302e2402c22b81770c8e3fe42b9845b1e0e196481d819519fa142c7f1817d018604f4117904e99fb36fc1f745738b0e395c598855a88af02ec3238507077235ec830902f093a29742b1858f0b1a15cc1f78ff925e6280c028944b1c560fc47eb833f075204fc22b93b3024529762dd817d02f605dc28a904f1fda1a047fc425b8cca1af40b886990e121b8c7e7842d23a202cc12d87210a0e35ec928820702fa05ec95d877522c10ee624085711e41096e33286bd02e210b48e88fcf1cfa191c38f825b09e2154c28585010b7644c40bd817d02ee00b48b092bb0b0e462c0608659027a49bc0718a5d0f09096e38f86650d7a1b0c0b891d10d3235ec9288fb507de11a467e92191f8a0fd41dc83b5092e0094539825b1e393f16059804f009644c486c8fc51cbd3c761f786650dc60fd41dc83b5092e3c744e04cfd8cca014412e83f5004a0ee41da8cfd06ca27027dac6650d864bcc7d9c25d054135ee384937925e61b8c9ae81ed1f5e00745034cdd99ba35ea397c6a10e5d2c762258b1d0acd093e337824e9f4b081c10c91168f6f19dc9844645805619146c487b70ed53e5620d8fce8767081c10c821323bd08964f083b304493e2e30690689f03402c30690009ef705048574f6b9f6a43426b7cfb31add3d36821860d20513cfe2ed861b26f63eea79cd07d0be2)) (q (ReplayFast.packedGroup 6 0x126c3aa8def1b9e1084128852100c21dac3cf88451bea1e846f5845f0ac615f46e381651996392c6e047a188d633fa3aac01904860e1401887551d8e1e84589475580621b9c3748061104e1d8c09d8143281e392c5898e228c471b8c3748617867a0934743460f8d721b3c30b83850d72014c37286cf0dc619c4307937903da391c7688ed5004a063c756865f0c463afc30489728c471ae476a828100ee090c26384611d86192425487548c1f222c1c286b91256094431188551f1a195c7e38efd1e3e3e7c17983ab095a20ec307886090ab1b94371885512e7338455a863719b5188e35c86710d9e0e14445892b04a2197ca26852100a6090c35484c708c2188c7c68fc71bf23eb477e803108de12a481346238dc626c47c78f011bfa3ec41038d8b08de25cc3118ac2936321544b982071dd2374c76c8ef105020eb423789f092e71b8c5778743154524ae37286e71da23b547548ebb0c16081c5718ab51592131c1e48abe91170e1435c86e50d9e1ba44458617037607b459f8ed11daa3afc7548285040e36520ddc6e50dce00740dd48db8d9e185c37186e9067a09347ac8f5d1ea63d1c74486091361222e1c28671048611a4263848b0f2a09442238dce8f431e843b841df93be382a00cc6e30dd20cf437486e3049a236c06380c91cc61ba437293111d6a222c02980bf0046006c01087170dce1b440ef817d02de3d542c180f91cc601d438b86e50e321b9c09d816504aa023c78483f708be064c7a28f4b0032159459e812083bf38f436983151e8207ac77081f90322077a46dc0210e2e1b4c38c86e30dd21b4419e824d1276236c06c8e3d148e05d418a8f4103d624ac17e8ee091b71ba4371833d0dca4c441268eb51276033c0b68e630dca1b9c3748e871b3a04f449888db036e235a4a7c6e90dc6093419e83851eb2084c372890d120217c42198f44927b1b8c3748335064e3d4a49dc6e30dd20cf41268e18919f02dc21584c503b2018244ac7d11d91222e00d881c8fa31b8c37386e911161f4429b853f17151f4644586e30dd21f44689488b8dca1b8c4458d130a76357c0db8ade91171b9437186e70a6e14fc538485590aa182c3068fa290ab3c043048eec90971b8c3748335064e367a40ec0690cf11f4629d8b988f43509c03046ffa8aa1302379ca6f155d0e1620383850de61bfc7db8f831f2e106ca238db08dff1bcc37f8f8d1efa105c20d8f871622369a37fc6e30dd24dc419e86fe8f2b1b9438c86e704e2148430f46ff8dc61ba41268f471eb2106c6cf46f38dc61ba419e86f3084e1b8c374824d1eb11bce1d986798dc61ba419e824d1b3d195e37186e9066a0c9c7ac4521804a007c73043b3880e01c21c2c407070a107c21080711b750e1620383851e6212c457f8413085a36aa1c2c67109621af420387170dca1b4c38c86e70dd20ecc1f78385092e09c432c83b507ea00741208b7701110ece2038f8d085a01c46d343858e2e1b9437383ef00a2125c1da83f485ef00541fe425b84b6482c92281f92095096e12d820703f6406212dd1e1042640aa107c20f23da086c809420f841e084481b41fd863a0bdc74841d386c205d41ad4197832e074c7ea82011fa5074e10382192185065e8668d5b1fb1052e0fe86791095020e73e86650e121b8c08f825b03a61c849ab935d1116156c28a85250a5205c404186bf0766065c0a589d10dfe2c4433083850596315c16e82e702fa1b842ee8657103a073c014817705aa23d429086f302861cf44e346f398f639c40608b07027a2252290c93f128a060c46e451d927a24fa1c2c6650d7e1a649ae80f906660bcc28e824302fa0e1228ec2d50cc21bcc975851d03fe148228ec51d218d1bce37982070432451460790c28de71bcc1008feb181e3f4a379cf4d1faa050c47646619e563db4807465d987624ea1c2cc570636094e5a181cc8297047c33280830d7e0ecc9ab814b04432c44117414b823e132c9ab8b11023e1c2433286e303a61c840bb80830d7e0ecc9ab825b0ab61494294817d032e09cc23d8221111605c49ae86470f860ccc8bc8d37029646dc8bd913b235a28048e3414b823e1c2433286e303a61c840bb80830d7e05f41d9935704b6156c2928529032e09cc23d822126ba0ccc8bc84890295065e24684ca82971c24332811f0dc6074c73e935711161f0c04186bf076605c412d855b0a5214943238d37032e1e543d084272391020e46787090cca39f408f81d3111605c4371935704b61c842ad85290a4a14542cc86470d7201c42658469091a12242c6847b14be2f1432e866102fa05dc12985d10dba0c6c5bb8e2b0d52020c3e1814b070a1bcc8ee89730c1e474a379cf811c8a473430491c8870b2bc439e8aa28297466c8ca919d233e0eb425291a323420a140a540838d521bcc1c2894f0fa2020c50988550c16081c5ea8bfd078e407242ad1e323ce479420684b2810740948bf91432422468404190c08fa338843e88973050a07e4836900f1fb23ff482f84a9006e21524b9d1ad206e49348c190c7010645323e8c21303f640b48179031050e1f421c2ce2112e623d439e8a2d070a084c0fd902d143e40ba1c2ca5d206e49348c190c724b200bc1c284a910a929760ed81f917964152516ca13228647b417e92109427284c8f191e7143f18245e54a138c16081c5e5901a92e7) (q (ReplayFast.packedGroup 6 0x41f23aacd9706891bce12f89228cf319bc767454992ee23e45fb85491305197602680f68caf26a43a489668c931d0471d4637939a274a30bcd6b1cf516765e58c4706ea2ffa28ecbcb06fa0de45da4387870a16744b443858a3a2522193c7c90fc90c5e5e38381182109d67638ebb08e2373a0e9c36703a5006600c82a0846319744c7422d9242236406f89188257163c09541bb837644cc237908e837711c4235908c811b0d041184039807247bc13c91f2807309d413f91f88033023433c86e30dd20cf438b86e50ce214849d08eb500323d4c2d68b11272a08b41c38f591e9e126c2f8847112f5006629080191d0e3b240b68e3d0a363d1a00cc08d00321b9c374803905e6212c625808d00720bcc42586e90dc60c9c19a82431c3206ec6ee8bf10ee24fdc18b86b926e20e1432b8f5d1e8a3d1c1bdc3ab1bc90c5e37486e300720bcc19383351c32090c0dd8ddd011a212c33886a91e9e0c5c3798e3c862f2fc43bb879f0ee61e0c3b893dd028602b437486e3064e0cd43738b07115a145449e8559086e101c7a38f45093e29920ddc03905e602340dd4039811a19e400c86e70dd2312c18b87550c9203f431b87190dc61ba43388617064e343c0f58e3d1d6a38641388f09031e0154060837b00723cc403b878f086e1d3c7a383ab1e89185e18b875501fa18dc30b808d0da61c643388315103a007401f81ed04e21af41c78a488eab010c3aa46378c920234338867927ca18da30bc6491622185a324c6490c2d1d5637286e90336074218bc08d0cf20c5c33893e50de718dc324c6e30dd20cf412693a11ea6225475a463783021c5c38c86e30dd205ec07e824d16224e542d6893b070e3d546ee8f4f02d2126c0a184710b8a288a311c51b0211185e04686788c1f127c2e5841109890c5e30786e30dd20cf404680190da61b8c37386e904860c5c193884b1bba38f46078c4b1c31183e04686d301fa0c5c0ddd395109503f637486e30679023637186e9067a06ec12a808d00321b8c37386e90c1e03f449d824d1e1205b471e818d112a04ec0a7816f1ea6398c7a0855d068214546fb40fd82aa03f2307c1bb011a006437186e70dd21aa42908e870166351c49d88951ea615844a784071e9e3564307876b04121e7c30b88451ea9185e37186e70aba05ec28a8b071c79183e059802f0ec2183c7a9842b1ab1183e3b080b30dc61b9c2b0840700c1148637186e9049906ee11683850486209c09d86e30dce1ba419e824d01f206ec49d44478e822b620ddc14302823a1c0b58e62811b0e140dd808d0459077e02883f6811b02340dd81df04a21484121860f088e11c41c3c6e30dd20e1a223c0b7088d183e05b86e50dce014430b408d8376077c12885210dca1b9c3388243011a1e54028840707ee11a42638def032b02ac223408d870a06ec0ef82510a42023438b86cf0da219c40ca8def0d72197c3078deb08ce05ac0b885828c1f1ae46fe82510ce21b3c32f8dd70c9237f438b86d102d605bc0b88dc70b064d7c6ef8df50e5615946aa4195848602ac22381bb032a08b637186e9067a09346ee419588d206ec0ef82510a421b8c374819508c208b42378387867a09347a2422d8dc61ba419e824d1e95065601582510d9e19c412186470bc6197c9bc86b91dea3edc78b819504fa081c11683871b11077e37186e9067a093475a41bb8c4612c40dd825f011a016c00c86e70dd21aa475f84151da2077c21e860f0c6e382c07ec04701f918de37286e70dd2288450e86370de5183e12f8ebf011a06ec311849f04aa3ab4029813b029e055472c8e0b0186207c30741df882a127c12f804b03be3b0c3aa8c370276053c0aa81711cb2382c76680c3005a15945c247558dce1ba4234808f098203f44178e0b284e289a0efc04b0dca1b9c0ef46238376097c12a8ead011a3b1c35c888b070a3b541408ebf095a188a0ddc25f011a027c05080b71d8e1ae41c281bb0c473aec35c8ed51da21aa475f83ab1bca182440a879902e21a5c766872b0c1f05bc75b41bb8dca1b9c24583ef0866236a046c08d016602ac73c944d1b9502361c2808d0c1e1b94373824303763b1c7c1944d04a201446f785210c2f3e8422341bb811a183c00c86e70dd2090c0dd86230c2e3a3c6f188270276050c7258e1e8c2f094429087170dca1b8c37386e90ce201441fb84970c2e1b94374805103a2066c0c786e704a214841fb84690032090c41d8e4b088e375c6e98dc104fa00b403087610ed61d343cf822d0eaa191c6e384670ac6332a41dc7170e32090c09d8165104e374c3aa882f284e019c1038df88eab1aa442281771be9188e37386e91cf23aec6e788270276050c70581f3809e03f20ddc08d0dca1b9c12f8ebb009606ec0efc3b51d2906ee046825f1d76006437386e90d523b0c0dd8061005a077a0ddc49d0ec21dac9dc879f098211a40dd8ebf03e63b44303860d03da3aa2046c60f0d520f0401886230eaa097c763842100c2509c3b5882f011a1e84761408d84be01843b081af1d8e095475680190dce1ba435488170f3e2114766883b10aa38cc04680fd02ee382c72c85e902fa0d0475b485590aa3b4241dc5630afa20ec72c485588be118c01283a91d7e178c0f6849f07fe1834754483b8dce1ba46658d471c151d56307862300620f0400c87170e321b9c37486710d52) (ReplayFast.packedGroup 6 0x11e4265402982f205d40be90771bfe43ac8494009801200a40bc816d210e41ec0178fcb007a0e92017c02f005205b483d80b300a605ec849817320f205e4843800900be1d843b494270e9a4eb404681eb1a1e063c0cd908120fa0a6431f8851210612bc2508243054a425c35c908e811b00a40b6907b02f2421c004803d861a42141cd88fe805f00a46e18dc1005e00c483e9089033607ac187810d0c7900a601e83a5186600a201ed077007a0024046907b02de421c0b59079001206940d1822b210100f67e58009016602340cd907d005e017c3b08209007a05d41088dff020d002600483a50012042483b830d210a01a4021810b20f904260d381090011069e0f5801d033601a40ea8fca824b05dc3994109823a07a40808028801342547e58dc31b820adc109821b0432424c83e908521064dec9bc830d06120c141799077210e002483d816b054241e46ff82a904a21de42f190810f1e0d049e18f19024a42342b18b68811b07b484a908b03d60bcc30381a704f63f2c20d8901056e424c255829f20ee147c046932f02110a7e255817902da0c34843907b210a02cc1cd8bb700ce42243b384330f060a7c84742b782f605f40b89077001241ea13dd09500d216b40218bf31e7224320d3d08b03da4254848841703d60bcc303827b034e424c0bd817120ee41ec004851b0c4601a43cb8045102e100484441a7a11607ac2558517034e241c088907684f742440bc817d20ee14c48498519120d08ae1b188fc83ab41f41099094834f14640f681eb0c0e0bcc84590950212105c3cb8817011b147c201403da12a00267e580b3210e370c6e081d5212e00f4109821b20fa42140cd937b26f20c1417986070c2a422c370841b073e424c0bb90791bfe1de47218797265a422440b87670c7a0184276800904560ffc84784a51c0500f67e580b3210e014c6e18dc1007a0bcc9bd907d005e07c40f58d0f00be181c0c790810ec2509c0d3908b04fe18fc3a68c2b0956423484983bb02ee191c0469078807b3f2c059827b20fa00bc437805f20f21d840bb8209212600f4084427b9f9602cc843908b08360e7c03390930ec205dc104877920f107567e580b3210e09ec15b907902ee424c395838b21061ab410c81d510820bcc3ed937b284e34b483e438b9f9602cc15b907902ee424c13d90870716084c83e839f21150e2e84984af07160bcc9bd907d15ca343c03b90808717421c849872b095e19ec05993e90f32217c303873526f222bc572907c83ab02cc1ce821903aa0e2a1cfc0b30836147c25587f3000a0a1c13c827f211e425c84190810d72094415242b784f63f2c03a908b0c1212b420d839f056e084c0cd907c856f031403a87d884f73f2c04f8281050e09ec84090872106068c0bc817520ee41e415b907d005e084c4ea886e856f4dec1c78e2a8423422c28f817d212500f628f908a805307b40349077212a007c0148043008a3ce45f982110612421c21d9089212a423c20f803d20f602ec02a908b093e0eac15b880f27ee1e0431f83cd210211a40dd865b08c110ee02290890c0e42541798b112122108c845851b0c464cbc2004211808a010c79c907d210a0844486429f816e250a085c211212900f6085908b0022425401e90910876423c9b893a100d23ce400e816d20ee146c0f68bf302e214c4567410b82da41dc845801102de421c84a93a100d2042c83e8f39003a083414f9083211e2bdc588817103da425c848853121261cd45be851b0e5634ea0f3c6b50f41042e2d6909126e210ec8474011a0fe42540089097274201a483e804503f600f45dd9090802341fc008908321164254100803d212210ec847937121120eac20b860d04ee01a49d0802920fa3ce40c88640807b425458893a1211e41f401e908a8023425415486b9211e0044845403d807a10ec3ca400f875a3312006c05505fa00349fe93d3286a004c0f3400d801a003c08546ab89421f3a34bc279100518fe03b827f27f918f63438dec856f0ffc303860d023a41fa051c60d212900f61d587bb093e00f41fe816d20ee05c445e403d8be200f41d5880f0f0226ec23480a2853f084c1068fcb0022420a051c8170ed620543c987bb053e3f2c00890830d6a028c31f429f816e018a051d3f7093e016405e869702de4ff413c9086802310ec84885ad21124e8483e803d002205c484983ab0f76127c02c82a902d605b40b7907920ee01d4062851f07fa203c3c0874f198a064c84680a32101004621d90910b5a42241d587bb0962425c00886091bca1aac841881527421e4c83e8f39053e18f410886fb210a0aa457982b6887712c429a81bd087601c23ddc415082210247e58795a12216b484446978c0e01d483c8079211a01dc8408dc10022183484b907f0cb21d741678463138a15dc535429f8c12422479c840d1bca232431f429d88f222aa008c27b0d6202f424f805908260a746f283a900220ebc08b8103211a1eec2348b4f0c8e118214ec7e10d2e0a7c100907f0d6202f413d829d0486127c02c881527ee1e649fe8b4f00ee191c4e290808d2f1a5c10c820d0f2a3f2a34bc6b104f602f43048413093e1f944178881098a1cec34b47e58d62182420988070e86190a3f0c41304f6127c3ed87d70fc24fdc400879f1bca2d3c61383a9075e191c234846121191f260fd8795a742)))) (q (q (ReplayFast.packedGroup 6 0x171c65c49398a6a4d5c3248966925b24e4496439f8e3e1c741cf49439cd6255a49ec749130524ee1b5892d06d624e63a4892e92671d244cc492b8966308a490c9210bf91e9608780d8828b046c5f087a5028924866be81c70c0924661fc8caa92230de44f548fd82822e6a1bcc37914320e044f648f9863a3d5c9b14283931a23cc06f893881ff0a0c07f8724810f02b4043437986f20dd44fd48db92221cf43a48c4081ff4d5c38f80ff0b6a3b4a464d10b1fba086487e48bd85620ec245ac2b11d4916ce36e82c319550a0e272871f0b6641bc0b9853284ff0a0c13f922a8fbb1f744d248af934e25940c188f081ff14a40b980fe868b0de41a2489d8da61b6436f8e068e9f1d3c2c3489581aa04e2314c8851aad1856314861484ef09dc6f8469b80621a6a307c0bb0c1d115e209845688a312942284029893e00a21c5c67707151b1e2c886c6852b4efc14a488b8156348a441c517195d22062c58d7290ff0554335487388723b7a437c66714bd21861b689b690bf030443943bf86d20efa42ac67127b121463898a868f6b1ed4583484b809a4da241dc0ad1e3520762be8466902b196499e437b881a0dea3eecd7f12c511de26886db08ee13da218c7dd086120363388e74900f07b49bc85e10bfd20061b78efe8fb71f6c5b047e58ba6184a3f0c3e720891f6e72e88388fb318bc0ed925489fb037c27e414581be051208fc11f0c9d1f3e0d981b5173d0b2606882c88a730f7c7ce40dd81ba14e44c147c9809e3c4a3e0c04f0a164d0c07d47bb962e1d2459547998cd222d2084c66702111e5624f84c08f2300dc1e58d1701090d1e14286db1a09081629b834683ef08140fb4005893e001235bc6b70e411e1e36e82c305821de67598f9c84b3177414286730212307c024825901211dd61ef8dc88e9f399c09c474d803a008407b473f8042009463a86c907e91cae0278a068df70b9c70846ad91da261c06f89328d5712ac2e0851707fa3b9c2a546a584fe0a0c8d246a386ea0e0462e469b884a328ca1580108d2b22b459d888e8d27030c3c3468186d6071439f4679a17a11bc8e5466b808e024a0c8c6e903224d7232dc4ed09d64c32320c6e9057a29ec37046238b462f0a12dc8851ae1083e31186210c522aca102c25b040a083a311cab50c622b8a30ac6250c5e2b9a0fbc25b041e080c0fb90248c0719c433c45e39afa18022e4c59118a5131633288d500a2297a256c4ad098a27042e485c51ea117268f58207204513164b6821303f640d42e29032895b12b48d092290b8a4892256c4ad098a07e48d685c524bd131680785c520e912b67a1925a88930f242e4443b8d364d7a200c7091b990ffe30086050dba1c7417743e987d2492a1d9c36f02c50ec60db8ea4874b0dac6d4439f8936227424b421184224334860824521950e6e1cd89a9131a14dc4ca439b8736273c4c1439b8a8a276a1c5c70b0b1a0e1e3748bde870b0f74289437d8cea180a187c36d1a9d0ade3c480e2853f4bcc34942998cd608d4331428588b629ca13dc3690e1a1b9c575422b8cee203210dc385070e0df41c0894a84230844932824924050846125824723e907960ba869483c71ae415341e188fe4cd20eac0bb151106ee23f8096834f0ae467c41a5833618f20c8c2dd0dc1042e24f840910fd04262ee8602814710cc265408d8caa017e23384610b1a160a02bc2411e7a08ea01ec6150dc1005e79e89c506c500460598060801b0a0454740098e8e2112003d08b001241fc006907702f2421c1418017211e05b483d80bb00223f2c20a849f007a001c103909480230044038402988122892008c017211e127c006907702e641e403a800920fe015c0b6907b017605e4843828308921e449fe93f702f6424c20386ab0d5200a484885171c5e100c71b87230c0e1a9484b400d802e423c24f800920fe004483d80bb001a147c849817d02ee421c83c8dff05060bf403a8c048053101c21b909511064222006c017211e004483d80bb093e002483f8057000a3f2c006908702ea41e403a803d00524ff49fb83b3080500a601e8017211e004483d800d210e05f484985c5093e02ec0028fcb00524244004907f050a09f484b908100be101c21b84032112204c9fb8791105e16bc25f84c50e4606ec35486a280bf005c847801120f6127c05d8005011900f600480a320fd003600b908f002241ec24f80bb001241fc14180a30019004600b908f093e002483f801102d605c40b78fcb20f2424c84380b70a3e1a02014c017211e127c004907f0a3600a483d801102d605bc7e59079210e02dc3404029802e423c05d85cb00521e5c9ee879f0f5e0bfc3074017801241fc00b8fcb212a1f240d2909100be1e5c0849077211600a6004907f0c4600a401e4109802e3f2c0849095001241fc0bc93a1210e41f41418191021607820d2c01716223f2a084c7c100bf205c0849095002e3f2c004907f080e10e421a90912116422430684010a2e146c02f9092821718348454109802e02360388fca80bf05ec83b4017a12a002483f805f011a02cc83d816d20ee05c4849816f210e422c17e82070c1a106c28f81e5002e078a046c05f001241fc103908b0c1a106c1d88283210e00a49d1806680bf002483f82070142017c84984ab2115017e004907f02f605f483b8775210d00f617e9086805f) (q (ReplayFast.packedGroup 6 0x18229dc53b170e14fc5c44b1587ce288a589c675070d0fa650683e886a306dc1a84afd8b2a2c4a2dfc5610b7d284e1548a12941b28341ed80e6857b0f6c15e40ef982e255a074c0ef01d235f21f4c3e901e228340288b1493b3276418881b515f917ce2f9898a8d471c1c3514b3f834e22741774a9f8e0e2822430c6750bfe1b74621886094bb1c1c40646818cea2e8c1fc860507da1a024cbc8eb1b06257a142c70d0509023636d808c917702ec4cb418981760622002c0b300091b2636386c88a0b22ec54740cd8a0a033251cc58f14b909661b3825890a31c4442846c78bbe2a7a270c4e10d8d226602c889890bf1c34616473f805a217a34bc01d0e7d0ef605c8696811b0ef40464997893e28e2076c667132d039e07380ec967b4afc82a840f256d03ae36f82df01d5162e230858a96771a1c59ac04f07ed21b637086870a0a2f721f4c36d10d903ae36382bb01d60fa415e4b2b82de1cca547c0f114922f646d7454584be025229dc5450a762e321f0c3e110f50ae615c81d2908f1c344234a8d951e2b620bfc18d02fd23e654688f8958f04d45634b29826a161a0e9c25103a5167604485848a3b14742ce4a018da62802590cd6f0c1a24466b68cb31ef645b21f1c2c712210f4e078836d141a0bb41f183d305790bc636f85be81db0db417582f101da0af258bc99f05dd25060be81790a6121260e1930d133e212248dc91b12811d3615d874c911b223498049cb81be272a589cc3d0e49291e2c980f11706291c5e4850e961f19dc4444b0d8bb62ad220fcf951f86416420f906293bb2774824841b253d2bfe274930c95f31cec5e947418e8202540b44aef8dca17ec5774a9f87b23c0a3a1c45f14050c5606983148e83012402681688c5b3bcc6ae86cb0e861d0454f862d19312bde2748bbe957f0f6c55f4ab587ce3c0a066c0cd13bd246633a89189287250c55a4abf8bb60fb455f468181d61a02578c8ed0306268a577c5010dc12bae265864e95cf0fb46be4ae38dba2b8a572c68d288e1812571cb430bfd2b3e2eb8b1c959b4d340654aa3954634c46864ac98b6e1cca563c94f0b112b16012801f039d23e647c8d428b17137c2c5874f0192161a561c74113a10a5633286990d7902960528294957f1b9c97f88b8956b2b1429f8ac69567021c1384aaf8e2a1b0a554ceeb0e4903ae07980ea950f09ac543826e8bf317e49e040eb81d6009a551c53b130907a60f4861a951f1d24550470589ce1c12544c0c901ed24ae1b7808f0b2a0592351c66f1f7112ce2598bbd09661a8c60344b392560dd42598bd6950f01240e845238722148c21d82bf02f605dc00b831a945b05cc18d4847901a1b9c2c98a2c8adb211c2b64a2d86d228b22fcc11b0bf11a86350935e94e70b7431e4a719a3a18f2537c141104d29b60bb8e8a82cf51740b34a6983ca1cca3a6c74d05dd2996434861286cb0ae41b2839316ee1cca15ac2b51d19254e25084be9073254c3a48970828b051473b8e52906b31643a48cd48acf159c62d874118a9159e3a4874319ad0cde22583c909aa4d5c29a9171107220d43ea9359066e33c42b34a5f8a66156a517c021161908de37282368f9b05f46c74259846a28bc14c413186d204c428642378cce0a142ee87cd046e0962142c3691ec508de14283eb046e0d3c4b4445d929e11740134a5d86d23692251c4a30dc11f362c6844c84ef1f3413b499f81da267a52dc3ab0795295e3378888949303c418786df1b5d291e078830f0dbe143a518d32d189d28b620081528fb70f1c2e987da9447162c6d64a119422468480781f9235928863308143032d287e24f83fc943b19d473a4a1982c638e40af4a1786de09aa509c36f011e19dc1394a0d81e20db46d786df05d92826338838686b31b841ac8d3688af115c83890ed25cd280636e86d90dbe208430d4457998e115c83349fb9c8e4c4a4f8c17b02f21cca4f6c67307ce164484c49eb87be3c0a4f4c6e50e1a2cd461649db8bc2066c2ff49d5872a38a24e9c391087527464f48a56939f273c0a0813f220d273e003813d2171273637385411f7d271e1fa83f10ce63eea4e0c57914b526ee9ae855c936f0d9c1ad46798cf247624d8cac31a0e18cc680498f851e0a5c5ac407780ee01cc03c90c8931b4bfc2884987941a2eb24bbc97722be129c8b14977895612948b4497389ea1aaa091d3c3024525b61a08c18879f13d401d83ce92d31c2c370894f89da13ac0134949873a4ec24a1c53b0a8a2b3249dcaf914d20a4c5544939892230da49bc3fb1add248628580f8922304dc27680d883cf02f420f81e6853702d410c829b17990de64888379141123e65188d6091131b9c44448f1808239ba3b2c04507ed1396272852c8eb7001c88e8247224517ce47880df126d171e28d923a8b5f4cbc6a44065881e289401880648ad319d449083f91d65125624b875b092913ee31285d30be50d163138ea4828b0ca47d540ff86de285a043c649010e26a43a485c6810f171c3a480ff06de0d9c2e3893b04862664735894d11d2260c08d851509aa037c3b2814517c21f8c3f493590fde1e9c3fd8c910ad20d146a284fb094e11bc01b80870b5e21343b645c78b8e25723d4d3570a6a23e49ae45c78b8e03fc4ad45c78c92259c4a1893b06de0d9c49c88df01be4d8c41a883d26b21ea44a5811b26d6) (ReplayFast.packedGroup 6 0x2060408a8f05f3156c1d2408181020df40cb833b074a21bc1ff82e303922dec33688971f3a177c300809105f2156c5c484ca8c030a846e2410986f22cf204cc0af099102060cb82e7133e0b9c0848edf0dd218143008dc910f619d436d82a319a208bc264869f0132107c33e87bb137a2ae40408aac874b4d5c19d4197867607c40cb935686fb0e940e286dd06f91c164808907121e24dc46b4197980e3014607819705ce372443d84c8832f303c6038c0507fe07140e4855b0a0a27b40c680911be6078c5ff81970e0a246c4708c1191da1f644734c0f980e30142ad8681057a2bbc6f981e3181308bc5ff4c079dbe1a34a2383fe980b2e9419d89f10dd2156c59882bd07da142c3708d7d14da03625ffc8ff0e92242a5fecfa9139e10546b74a738dd229ca5fdc7c50bd92fde91d84ab24852ebe62b8bb4973f257c3a489a08b3f316c63c8c9f196232242cf8cbe939f273c8bb89cf1caa43ca334c991004e261c469866897330fe401381c70d911fc636d87f125fd0c5618a86e0963b166c58e450d8a1a38ca334c2c30cd12e2e82289b50ffa014467d475b850603e43ad4b5993222bba581cae701d12b862fe85ff00a2261a4fdc1ed145e352a1ecc3d907d626423f6c7ed17690c0618089fa94eb1fb41264a678e922a92526ca4d1606299a526c1b5037229d2497c90b12ba0ca449749038e9227421e2c90b120e243c48083c5120527663a285f2934f240c41fc3c912091bbe3a2873915c113861618bae81eb03d42704431973e10c44b244fb8dbe2932218c749134d0f161e2843109f5167e2a186ef07f6167c41f47f597324c1c5c547a58bde2762334c4e90f49022e2ca808b0fe91436047836f0b2a37845ac816488bb19a42ca870906d23494286412f8b1e04bc22e4b598192277a286c45b0a191f360128cde84b3116c14c82590db61f323f2c6270fc90d4619083508fb70b0c5ac42378e1208da1acd39d06b118c631887da939b1b8c4e645b3858216ca5f5c55d1ea52f8622f8298960706dc5814bdf8e16137c45c4b01857e28b41ae49fb86ce0e444fd8b008eaf134c3ab40e98db603a46d7420ba22a44941058fe6863305ec18c43bf87ca0f541df467386de19ca5eec6751f75186606f86191a05162e07a858a97b30e0425983fb0a392f5612590d097a70c2c02e4bd183f21f0a5e5c2411df12f265168f3c962f0db436e85df0bc22c5a521ce471485128e38484a2931f4f94177493b931e24ea5e3c8390996107a5e2c6cb03d92efe374889a96b30e54086831a964f0e54532cb590635049658483910249283e3838a0e948f0a8c11741618b1a05824c7c98f1976263c532470f907215042ac870e941b31ac65b844b192524560a589148bdb4ca42f6454580921512282c505141a291c54782dd15dd2c563838e0694cb0a445934681838a1a020eec4d30a6e0772111c6270baa088c53240af962a02ba3bcc1c30ef12ef69f2843e977714dc5f2494392862b7c569853715951de66be877894a3192452847d987f61f625dac6490cad168e2d181668df31be42ea8e848dfb1bf46304bb38e8e22ba5d6c01d01212e9620f88388e871d0c1da8a02973f1d1c3a2895c800f36046bc80069187230c1e48d1a856b1bdc26982b4971b35946584a9f953e19c40ae8272965705c4595486d85be21b24bfc45f0cc525c64bf897090af4e0c5c7442f885e20e22d1c04b17190c5e2d18857062d2e1634c8f2693370d6c0ba933292cf142c4cd48f392ce23ca59ecb3d170a413420d92b4970b109c206904e93372e144cd42bd87da0af2578c53d15e12e3604a816696fb4c641cd4623a5924b0420d90568b473104650837517f51016138815d070d0e0620286230702168c6064af1a0a64af420a92c280bf017c2c449679352060c4b3444d8e1211324d9c17302f20d724b0caf112c12216a308d4c810302046c946298e7626ca12dc88504b618a42cd8d4095ff1a3476f82ee8b7f4d742df42038c2e3ea4101891086470c8c4bc4861838a2182380c701081a1a3a560c3a5038a1b747184a21a3b610548e948fd8dd2361c5d28afe885f1c3c217900516f92046947919324ee4b1c89a88fd21c91c1651082d4897335bc7d4840f1b02001c25c813f21dd12f64088705004d12e6881840f220912de25c84b7097a2b0225ccadd09722af25c3c9130e8a242a4cfc60107fe17842ef899e87df164c2ca83ee92eb295c1f9497192ea25ac25d897092ff25fc4d384b912f11a165c3902a8cfb19f4342497f896e12f44bf4b898b221262304c6090c1618349534609a4761824923497d92fa40bc3049038970f48ec20a923e9337013c1fa48b799ba22da4c4c47b099525f63058f8a85f311ec23042f592fa0bd4634915485eb0be417a915a92fb376c92441fd83fa3a448ab82fd24850b364c489af13360b344be46518ca20fd25c2c023003e03da5c1c251267919fe016802b000d19f633e867e88af02cc0c5441f883e115a5bec42f1f91223636d888c93bb277482592ad082a4a925acc17b0e6519fe33f8cea96ab4a9c923860d256526365aa8df28d0b1a1467446738e162d62057c0af07ce16443398b83171e01244c68ef701212dbe6f486fd11712da676089aa95fb0dbc57e4b61815e0f9c77b81c713192d6633a86e51ec52d3e3858f629687176c4b4453f816e))) (q (ReplayFast.packedGroup 6 0x24640e2817f021a05b406393a10666094c1bc8203047d094e72785b083af075c3368cb50e161b9435b85751f3a01441298641165d094e028870b0dca4da20ebc66d025e1af20cfc70b0afa27042b8829f1f662d1a0cec37104a60d8a097c66d147a21bc9798f21069a0e0c097819f10de4bcc02886e5076a1774345878710ba10cc384935705921b844b484ed0afe066c0ce81c10ea631b435c816d1c220e6c0af881119ba18b43ad89d6833f19b451e886f070610cc790834d03ae19b451e85dd25e621bc79083b500a20b24137886f25e601442ee8709033d0b2632d8640833f0b244a3819e85931b9465486e0833f067c164426f870619b451e886f08664d5c979834d1e4204bc2ee885d086a01441da87090dca0e1c17a8cef129e25a41f1864101aa160c19c866d25e61c7c63686b904de094a19ccb1b1c561afa17ad2f309ca066c0ce81c318da1ae41cd833905ea052c47d4387876a177438486e501964c34708412f80a2390445f81c1025d0e0e3368a3d10de1b9438485dd25e63c8467e84df069a03544f2438187020e0c8338201205d0e0e10c81ff24a90e069459043040e48c206ac6e126520354677437d8166019a1a6c86f1e4215f497980510772177438489c105f61b940b885b5099610cc42e8b471c724d5c028932919de032c50c839b116d0bee1a682fb10de16dc790434d8cda28f2188cf9d0bbe0c3e2ee8460823f19b408f403d9a9600f41828a0082d3016403c84a527f905960b481650192312a168c7a506222dc40d98b22842b1c7c38d82a904e5083e359820595ba1d2455341e58e92255c4af893f12aa25644b1820509a61be20c0c191170d022e028804b27b1010e0ce830f008619bc263808b1c0a14e42ee823a825335445f781db15ad029e10788f91a75010e10a8847061e0df4702804d009208541a68a391cfa0da40218051035a1c945b3889106fe10fc21e8535096204a40f2815f22f20d740c089fd055a4d7418e82d10fd21fec3ff83810fa6319c05343818e761d2443e85ce86fb0c3c0ce834d10de01441ea8b7f042a0efc0b7884903950d360a98b44861f0c3c10a81531cfa1c9218bc6650d7d037606e840d084e402a187cf67033a08e437181530d1219944c042f989ba0f6c1f689e885ef0e5c02e42e5893a11ac3c642bd88121e52148c2092772147c25582f721d5098e5179328841f23e4442419988f618d20c8c191123e0a5c147892883230a441478964821334d439e8c7e81e733cc4c940f193561cf44ae4081810203c438687070daa0e5c02e861b07121f7a078c33b010203c408481990a0a176c0c880f2833303c419d810901020be4107826300a206640e783a70342186a131cdaf0db60642107ca01061d042619d808102120b8c0c886db0bb6179417c820f00a20fcc5878bbe841f03c419d80810212064436d82f924961a345e34191911a0642084c07105f20e9407880811402042428086e90dc2179c107423f862e25443a48aaa841f07ac177836b037d0426177836b0e3e06340d38a230a2220e427181392602107c00e80910972042436584ce82130e5c08440f387fe1ff434b81ea81e30b9417382df01020e942ad8eb901e61bf2075ca9915422a5c5528337153903768e4841b2011020604086d90e262bfc3868707072e1a445ec8702810303ac16e82e301ba020419d86e901e2083c346855b0b922f1a078c0eb05ba0b8c19d80dd01021ba4078820f9c3a17244f140f181d61a3421740eb8676037417c80eb06da317c52480f1101a164c2d140eb80e20be406e83a501d6141c2808a090dd233440dfc2a1181103ae0df80eb107203740f8820f1812086e35c8df2841f069c1cb821b167906fe07583a505f2037437482e50a12140c35d8cd11811065e1a6846081d70e9417c883901ba020437481bf083e141c2808a0919a203ac3378a4481d7107c0d3818d1d5e03ac5368bfd032e1c12075c41f1a3a03ac3a7934905420e0a0dfc967083d03ae2dd839704362bc206ec0810676037404c80eb00a2066432881cf03420df49ab419985ba1ba40df87b714e103ae06e808101320fbca23836d067620e4107819905de3ebc0758a13070e098c117823e84c7098c0b340eb86da511c0cc82ef1f5e083c151822f26ae156c075823f878a24320ccc6e905be03c439540dd81021ba404c80dd00a20b7450380dd05ba026402882e30102206c41c94470dd20af40df92ff047e066446284c8857b0cec37482bc86fb14040c842bd80a22cc444d40dd810220e41078099288e0af41be869703de0e0406e855b06550e064828907121e2434318891286fb083c0c6837d06d60bbc0758faf099225c4838922524b62f448ed437d854607c460442bd8676259c9ab423f8a0e1a1c5fd420f841e18ec30a86391ae9083e30a820f15d9026641c84cf00e2107a040c09901020e94601855b15820f9c2658600832f304446e40998102511c0cb809910c23dc428282a318ea4d0c0f7811314e62c5c979822f0d3e12dc0d38397047e0af41be86230a3a0e044a883fb150a495c17e9166896f1ba4436409981020e946018ac101324bcc16e8aef0ab5026604083a518060a8c04c855a857b0e5c151869f0cfa12cc52c921324d609149414099a88e1ba415e83e70a022bbc04c818d19a208bc3e18ab1096e3de21bec6ef0f7d) (q (ReplayFast.packedGroup 6 0x1ebc3d994270f3e222c6ac84bf218a4784234854502950a2e272800524821464080923f0b7a1664145428da47e001492085bd0b32056c91c804f00d24c748a38519051714c44c941d580d22a240ea88e8800702ec41788310006509c3c1888b00ce356422b90c505164784a25922e82b7138c00283c1096a016c22140e7a056509c4458067218a052ca2681f6800b48fc07384e3000a48e48d480bb096a101c5c0876b0f3e056c170828d248617144a942e188d211c433590c4851b01a421789ba82b7001491c8b810ed61e7c3b387830ec206bc104805b235202ec25a840700d2036c771813b14fa43140ad815102ba460403a81870b8a490c217817b0aba451c2b38d491a7e0a344c587a1194d00168d480bb096a10dc815923b069a04ec0029147018e14740bd92430b8a242c0c381f70f060b84627851502f21372002c4b5247610dc815806900090d3625a923b086e40ac02791a900d203dc0639147000b0014153c5151375039e91f84b5080e01a41539239009e10dc815923b01ce05c407b931d248602fc8a3851f146243aa073d23f205602dc09d8155029a43148c0802b11161d843b181af281e02147098469247a0ed478680e7069a02fc69e8120854f138c0c6813b02aa0a9a25ad35d0a110a9e53e90c4851b02ec7708ee32056014c0188b81030a1d843b38783030e12d4401828d245e28ec15345678c06225a2a9d4b32489142628480690ac11426920806926321522062c48b08f243142e7923c80d349140349241018a48fc98c85090b9614a62de84b72351142631689a880d3031491f84f10a1648e4284806908d2138c28285288a13031491f857508d214242a985668aeb031491f850b247214142788edf205614a601885291701159e285923908e24314798902b0842159a034c0690aa2155c76b899480d3031491f85150a12155c191850b247211c4862887f008e19ac8d4813b0aea01a4815457581762e043b3855f8f0617340c34509a476142c91c8509018a48fc2048ee312d6157c4b88471218a011c335880101290f7628b923a818b0f7492080c5099615c62ab8bb487bb031426583dd0a6a2ef21eec0c50ae210d428583dd09991536773854c87bb4914316931907ba1ae448a4571818a132a1eed24526321874304862d1719031691d8571248213c41ee91a90aea48e420583ab0d56490c0bb817b2302451c062851b020e1e5c3d886490a9915d61ee91a90ae249042788479247a0ebc2ca93712056106435585748b9f10642d1459588f248f41ee91a90ae2490427891470b2a105e20b92448b2b146c1d786ab194a490c409932d02ee160e6a4918087bb15c42c183dd0b2916be20c851b0b473a844454595a4824dc481584191071160e920923902e205ac0b692432302451c28c85af110515c623484f110e6142c8159239006215c491d8eab14b61e6c3b5888b15a243122b8d23910e640ac8d48ea70ae115de28d8517228e15d60bd92428ae302cc01880610a5348ec3b1878114b510b621692448a3b031c1a6451181621bfc0424505880e1084038902a89f705ac8c044e582da451a25bc171248506262388790814f298c2d6923923024464061813d00ea05ec9218071080e10e491f924524762fdc05d85c500b212dc862803f0312044c0bc84fb246e4a5c40f922f24564e845c991e10bc604ac2f88733014d0626203813d0a2a00a440993f70f0620bc004818889c74f9481544dd8626044a264c173230112de238864d11ed12ce02c923a8963332c8c0442f885e48ea23dc49f24750a5e02983bd052d117624e923c885f14542948005228d10a6303862d0c85075609f91808007014c417882d284e07540018060883f10a49224415a88e48e2209d02b24760ffe20d924487df106491d43eb93b607aa1f1cb170d5d0f7e4c1818311c90a5e41687ab016a172c0c582971ed10f1673b8ebc843b087472943bf88ba054a1d3c9b30a650e9688a8fe703f2446a12bc4d10b0e095a115c6d5011e19d43638e310bfa0f7c115944b09163cc46e286cd0e4e1a3c35a883508261c0a115d4470e161c2423380a580ba029422a87ed0dad023e33a86e5011e08ac3db86d510a217f2115c59506de1b94226822a86eb192465b8c0106ea3122115c3a504561b943db86c70fbd0e962ca836f0cea2bf477f884f02de1b1c233805c845708ac3bf83df099d0e6632f8460871327e406f8be4870f26943a48962870715f422f43798db61b7406c434d8a16277a19cc671142d0c3e26b8b1c85f7007453f410d821a0bec20d841320190bee8e8842d20150bde0e68ed105eb35a417a8ba107322c1217acae917422d2a036c01f0e1a1c1c03682f505ee007c0118025163e1c0438142f5803e01b4383870d26fe12cc34842c9940212f214fc33101010a569ae8bb484070a3c101426f86ce0fe40f68b0084a71b943868abf057e2aea112c5db0d8e2c3478183eb0c3633ec4e34203836608920ebc41502fd070648182d081ab19b465a845f025e03546e2419f838e0704013417f8cfe0182086ca21201d03560bf810d0afe1c2c09786e5033e2bcc78380d51f39067e08685770e162d1a0bfc66d025e1abc78386bc821b19b40bf85ff02fe3ecc086417f8cda32d4187410d825e19b465a8461052a4de470a8dbf0dca2d3c0cf8f9d00a22e9c2a282fb03ae) (ReplayFast.packedGroup 6 0x1048d480e1018e490c87584e4818f0004058807b2476075c3b5879f093e0ed4063817705ad03868d4923b09760a9c25b4041a47e173402040738b5a005691f92390a0a48fc91c88f70ee21e24000911900660054279828d01c248ec47b877110124fdc3b6847100e6016417283ab0052042c1e6874b0dea06c431082b31ba10a3600091190313030406184c9228d005647b87710f1202c40198189002a038a01bd23f0162000488c803305c2490401b9239083a13d447b81890ee2005415b403785c24904354923f0162000488c803300f648ec208849f0a2211a4236923d076a00dc8d482e907720e0c4e08f212302143c2b182eb20560a340eb42eb876a05bc06a876485d348fc91d849f24821aa492185bd119e06f481540378162172c307803710610b9624f82e485c348ec354923f00024464019849f05c248e4172c47108121442170c5ad0d5248fc0009119006640ac53e92390d0a222c02687610ed611a4236879f247a48ec153924302ee3c8416bd1810ac60a32153c845052213948d44297a056478491787f908e50a3600091190282030c48b87608517000488c8b070f1e503c72f846908de27d491c41d988fe0a2c86287710ee64f743c1828d03b24602146c0ad000244640a188d1107507660bb923b000244649218185160e055207bc0f7191e40aa07bc1d92476000488c805b051a1d843b393b90f0603dc09d8143218a31f4664857d1d56490c148815481ef028c91c84cd248a0dec92386b9245e068407b428d8166000488c802d24760ffc03041d9800244648c080c3027a323c815802d01660a343d787ad284e4f0c030812103b23aaa146cc8f205602cc0009119230204f4460428b80024464234847f1cbe43120fbc3b5008a10d46d941d580024464061914703aa40ac059873f0d261e7491c812103b3158c98741d58002451c88c80c326e248e444787850412363491d41a1817230720ccc0c10a3e40848754195910633dc44741858a3e05560b9914682a3000488c817102ee46a48c0813d030d05365c081d905c904be2119244806300c400840f782ea48da063c45f1e4611a486280b1097d01a67708ee304cd019e9b8902a808711a4241845d097d0106055891d111500de3c18186806b061c28d81070f5500169b89238800312d40008407006a04ec0218469008211fc8628005247200dc271804d911602ac53c4043a48a0004266804d218a00d409d8005247212d4203923b0756019c92088732056222c413876104864ee46f292470d7248bc125824723c2010c91540658a761fd2026c03500ca000201ac041000200d423f866a806b00d427140479906189c6404035896a431400080052472011c0638035018e006c01084b5080e001491c8001008201a407b84cd009a11a423e922f032a091c121922b039e21bc16b40f7898e0c444d3890c818f12d4203888b0ec249149dc805b0002001491c814b009a1ae492380c586f648ea026c4b5080e00042668469032a090c152404780b601a4023865d03ed011e86280010082001491c84b5080e01a401a804d1c960ba402385ef107e06541218ac51c0a073c91581a1048e48bc06284c7184a1ae41cc40c59dc23b8c0cc84cc808f491420380ab2472011c23484cd0d520c442238644808f101c7cc83ab247500d69228407218a222c3b1940f23c217c40238469098e065401a8243054a48ba023c4cd0c921aa43224041800a48e425a840700d248f402080c727ca40ac922812f01ee011c02680c5218904be002923927ca40ac018923d096a101c09d812f218a222c055846f14f104be020817b248648f4000923b094a49149f2902b000a48e444f815502a246a48c08585016615945db89090c1218ac0a586b91339019e9f280050a6a10fc25a4065808e37ec44f8ee11dc62282020d147247a001491c84b5080e4914032924100ce011c020804d218a40ac062d1e103ee17c46c54065800a48e400084b5080e21cc815923b094a04bc2d18ca500ca4314409814b03ee4cb4062944a825f01a4153405580620154059818529661d840d7880302fa48dc1bb81771c124602033c0670a2a14d40348b7c80cf451c91e8005247212d4203923b194a203c409940f265a35248c08067027605340a891a9218a00dc05690a480cf12d4203923b194a204c9968d49230201a45444005800212d42038069009e10cc21a9241205648ec00291470a36019c91e85a3194a43144098cc9265a03160a8858280cf40ac91d9241228e146c06283b507ee1334097931912820e6a002c001009e01a40028479076a13341fb8179025d001603480c7009e03dc91e84b5000210d4815806902da46a405980c708664904027840701f62df491d902b0a2a0bc42d18ca505d6431440b86f30ed6052c0334001a47e0014920828b248600042e5815b82e246a2000d23f02b605b48a3847b000a49042e3923b000a490491f84b5080e0004083876127ca14fc815415ba7ca056a083d3b904120ff400a810682b748fc8d4828b2486056c91c804f000a490425a840720560a3414b81d521890a5e05d866b08d2120c91e8079093a12fc417942700ce35648f0944b245e05f414b9236851b46a409d902b000a490491f88ad0f0648ec2bb8c4e85170014920923f096a101c2de84a1051a04ec9f2902b016e0a2c8d48ca31392))))) (q (q (q (ReplayFast.packedGroup 6 0x46a40149181027a01d4004800308fe48fc2428469005e48e4719816306d202740be9237050e09fc92380bd8cb208f204ec409093e016405d81030e8a224a014c1770013000c23f923f005e48e4204849f012e46a405d84690002446492180e10b8a061c25f813d105e46049fb81850051000e91d8009205636641218b5b027600fc04e923f093e01640018097235202ec000911902ee46041d980750186163c231817d246e207c91586591c5a491c91782870d622522004c09d247e127c01792390756016405e80030b32025c8d480bb0002446401d844517022edc3b093b9035e00a437a8177230201d4061813d105204842f4874b25f6135c15885d926a5000e04b91a9013a48fc05d802f2472490c2e280e1030e062c09d8b5b20561084001800881c348ec3d580bd005e48e43d79427170240ac9fb9243012e46a402680010052061414880a7814e451a05ec02f0a0a48e204ec097235203dc026409ba1d612da04bc02f2472000488c816d228e03040b8924324762fdc875851f0f2e205c512807b881a4912034d0eb0a3e1e5c40b8a24805f0134000911900d2431491d802f247e00540588143235216b4815868502fe1d840b69147052212da017c04d086600ba034c04b0906024c791858f090639040258093076a02f4230404d80f64314026803f00d2490c9208001223248ec28b8097012611a423f8483247e48e40148e971015025e0349243248248ec28b8bf7009a000488c809b2302030c03d90c50276065491c848303ee48fc2de8d3d0b550136034924300f6431492084451dc23b8c815804d028202d4059923f245e46a423f923b0832025c0ac81570d76133204bc517000244646648649247213d42a6888280d3025c03d90c5000244649208483247213d401d847f247e1074234809b2302030c03491e1013a223c3c5879b248a17c41e8409d8002446409e815a80d3025c03d90c5013a1214034409d8002446403d90c5012e120c91c847f247e144c2438469013646040618ee11dc60274048813b01c221c48d4409d8002446492084f50076107401f8049205647845c087630f022ce41e880e503720b4a04bc0012232026c8c080c300f64314920809d2472038c04b80950276007c447845f0f0a158c48b40e38002446404e92390136460403d90c52482038c00f803f08be40ac2b184251996056a071c09d2472000488c809b2302030c03d90c52482024c09d888f0f0a06bc07091a902b202f423185630241038600091192482026c8c080c30d2a042c91f40bd86de3b843e2409d80f643147708e41077222ac61b836f0f89026e04d81772485026e071923f00f643149208001223216f404d809d029e46a405d81870f5e4f746608154813b026c03d90c5088a038c91f8141248216f4000911916b6120c91c851309ea28aa04dc07b218a1114071923f028249042de84a102762d6c23484832472107404d84bf01c220ba04dc0e3247e490403d90c5027611140a08b5b090648e420e8001223200ec23494030b7a128408a809d013602ec05e91a9245e05b412a944b228e48ac8f0851903261ed4429856c828340ac05b804c81c701ec862844508fe05dc92180e302762d6c815804d016604ae0b591a881c7038c2bf807b218a05dc921847f248204ac0b58b5b199246a4815869b2471038e03d90c502ee490c23f92410002446463e8f2308be053c91c923b075246a427a840b0d5501ee03d91a901c6490c0a0818982ee46020a0c07b2352038c92180012232050c00a9241021705ec0ea407b888a042c03d84b682174904000923b028248e40fb923f0822042a0a0d24102da451c91d8001223212dc660932f1105042e91d92410002446491f816d228e05c492185bd0a36127c148819910861cdc2a740e3888a01ec0009119248202b40a185c1002a061c0fb87af247203869fb807280f740ac055804da48248f40009119205600b4026923f085601843b093b900f64904026923f0b7a40ac21584a10002446401680610ed61e7c25f84691e42158c8159241247e10ac0009119005a01843b0884d0b7a1284467923b0a2e1ce42d440c7800244640b68173096246a2026c5992482000488c902b005a0134265840700c21d849dc82091982451c063829d24762fdc9228517080605e430487f3246e196413f40c7a48201ee91c8073910648ea026c001223200b4234847f08f2431491c8425009a050c0a084fb235101067508060802b000488c8189002900de06184c8802b005401b923f000244640198041248201cc1da841f00f640ac026888b104e11a43b18b3901c613c4063805108820fc2063c243054a0a5a03dd23f002a01049208073083e000488c8033247601ec23480c701c61e143c581af0f62038492185170b7a152a070c3b5000244641c18f212302158c70640c780e600541da807b08d213c43b2846127424bca03dd23f2476127c0209241083e02c40009119006602143bb879f097e22ec29440738082490400a923f0162000488c8033247a11b404287710f12038c039902b00f6101ca23407b80024464019923f248248f423680b1010a1ddc3cf849d097e14dc5d5923a80e710ac0264041a47e000488c803300e640ac020923d08da10b4026404180e640ac00a923f0162000488c803300f648ec34281d7009a1d843b582090f3e) (ReplayFast.packedGroup 6 0x44640608003247a129401f8b5b00d604ec920840b0a36223c0838784801f451c006923f08d248ec00790c5002240ac2d692410a36000488c8003247a2c1c3cb8817082e3292008c003247a028c2d79240801f451c006923f08d2000c91e923b094a00148d4800122323b84771800f245e4dc4815802d016a004405192408023106428d8061020e1d82007ccc9009609b4438400d88d2000c91e8005235211b423590c52472012c61b91e9027646040009119018200148d48003247a00343c793c30242159425b400d80024464060923b000a026c8d44005800a003491f80150176171486280112472004c2348c370276061c00787ae8027004c8a38029001f003c0068015218a48ec0178f310d0900be001923d075e509c9fb800d247e02ec0009119143e00c4513902a80530034002923f0b8a02ec00091190f5e061c09e84c880270034002923f0b8a02ec014801327ba1ebc17f4013800244640608013000900a6000911901820034002923f0b8a02ec001923d094e130c41793dd002743ac91d4011801e003400a90c5000a48fc2e28003247a0534014400fa476101c0068015218a001491f85c50176000c91e83af002248e400792410a2e287c40993f70f0620bc00988ac8023000c91e83af000a003491f85c50176129c235814d097e40ac417803127ee287a007c407001a00548628005247e171405d843701ce1ebc4178013030d0036001923d0002446400692390076003c008802f080e10e4815923b01660184a138168805f003491c8003247a000488c802f218a11bc72f940f006a48ea017c011001a48ec01792d11d5500be00780012232003491c803b000648f4017816927ee509c0308ca5006240aa01ac00f000648f400284a700f20164017947c80234904008884300024464002800d247213d42e083dd025e152a008c00d247200149dc8072801f003c008902b247600c600280010a2e061428f80a72481004600692391d4e003491c80052476000488c803b013e01843b08291228e000c91e817319a6031a007c09f0002446400692390076000c91e800f205648ec7558040801f000c91e800d24720eb400280012232003c2038439247625cc920400f801e451c0009119006e003c8a38011245e00c491582810bd6491a018c00f228e0044917800d24720014001923d000244642f59247247600c40ca924125a2431423792451cbe30c41bd40318002446409d814317264312008c27902f248da007c003247a003491c800122320014583800f20560a2c8628f31000244640608003247a129c20380692475003e9968767013e00342a99238801b00349b88412801b00348c08173000a000488c914726e240ac01680b300c21d84148923a801b0014001923d000244642b28ccb00cd0016001923d000a129491d4005801e490400683ef2056001400a8055218900160079241001a0fbc8158005001e4904097800d801a491c03a9237001e49049218003247a01e40009119006a40ac01680b30022010c3b1876704f209fca078783245e00c40a88177218a172c8c08255247e04f43498923247100d600792412486000c91e800122324e840bb91e12302030c09e803526e2491491c85f1075a223c1e7879b0f1500d6000911924860034923807b02ee460409e817b228e003c920923f0b9600d491d407b801e49040009119017602b405c923f218a48bc01f86b904da4914155937123c218147989239099a17c41c284f5130900c60009119028600545f881a10486078c917400d80ea48dc001923d00f2000488c8287001a48e401890c5006602b400a807b00ce010e029804280f7003c920807b07de40aa03dc407001a1052018c00f248200c41f78055205500c603a9237050e000c91e807900024464018902b00a600b4059804391620042018c00d247201d491b8287001e490491d8059006248fc24589f48063000c91e80790176172c6c288930f3e004e09d8043186d00362598003247a01e4007924100ea48dc14380312056000488c800d00aa4314056846f1d3251f2006c00f248201d491b800d015a02e4862922f248a004c40293b90189004e001923d075a000488c84f500760f3c1e585f108d215148f0400d800648f403c8287006240ac1d68001223213d401d93fd28fa31143c4880916a61eac1e5846908de431401f8b5b1b3204ec12181a1111e48bc0098e2d001a48aa018c053084a02cc458803080eb05f49214055880e3cc2026c841077a1f5a007c00f2476013403d9238809b003c91d85ad07fe40aa007c00f24850056000911902860052017c0ad01664314014cf312055003e41c800f080e10cc21b923f0176039c3d785cd02a1003e2038003247a48ec25280790002446491c800f087240ac922817702f646048a3813d00a9003e91c8407247649140c48003247a48fc23580bb0002446401d83af094a016403c80c3027a0054862802f03ce00a491791e102fa003c2f89237100a114c40f874b0c8e48ac0c78255047500be09e80bb0abe20c2014c003247a11ac15e81e70d5248bc12f82a48013292c2dd40038006431404b91a9000244640a18015009a076407b4003a476025c8d4800308fe48fc2348001223200bc91c8029230201d409e809d01c200240be9237050e09fc13c9247245e196412a8bad047503860009119012e)) (q (ReplayFast.packedGroup 6 0x1c14a82e3176a213c73e83310d964d5c351803500f20e1c5ff806b0e92255c4ad895f066e2552035c14d134500d614a89f100660b9c003866d0bfa049c0734033800e1a8c14a82dd176a1ba43838687018e4d5c2198037038a1802003c29505ba0b8c5da83310dd21c1c003868700a200cc04080350bf623f2019c707176a0a54003816b0dd20b8c507858d09021224337818d11124e84234815b00a20b7434383c105ce06b419886a9080e0dfc73e88790746093c4f8826303d62e0c33d869d1c42073c03b85ed04860ae42688a6d006605f403581870156040c05889cf1ade2444260827d105e46dc8d991b5226e4fdc590883281634d5c29a837f070e054447588e711ba239447685d5056901ae9ab85351cfa265c3ee85d50bee218c3fd84f702d100ce03b8e21031a05fc01988ed02ae1f0c4cb806b11b900ce03b81870156040c3529101216647140198510815702ac05b80b11fa102ae80680ab2171040e0818185201a00ac85c4187830e12744334187a3a212948eb41858206216485c417f939e35bc7d489111c9e127c05b89ee82d7014437482dd0d0e0b8c063935726da00dc0e185fb166625a42cb40c780a2031c1f8415b800e1ba414a82e3117e12445074007852a0b8c374818d000e056c45f848d141d056e0c68007272a151c5d2400794da001a0acca410e922852003cbb502b24d5c0038b110a8d055e3e189970c4e23b2003c29502b227c4173843d02ae2e7c5da829505ce05642638e7d0e0e1ba416e819702b61c8c00341638e922af2003c4c726da2ffc3138b6902c6001c51a41638e922552003c3c9000e1b020adce7d06fe4db41c3815b000e058c33c81690792265a0b4c3df12ad058e4aa874912f1056e47388eb11d223940ee88e282b30a54173868d107212e446f874911d1055e33681c90bfa0de46be41558d8e1f320a8c94b01eb1d244a640af8006164407a80af07ce215a0a6c95d128a0c940ed89a513421cf44d58151124a354c0ed860703e20004199836b0c4e175c3388df30cf601ac309822310d221ac14486b910ea1f1c10f925b029a192a0a8c627051e06d410e414f8e7a08c20a4c7451305050e26993450bae1fec1e14127824e0de20a0c74911fd03760c687c300f7037403d41358652080a033c0d100cd04be2f381e882571c244c3412186da101208ac36f153d042e38f8b76820f1b945a140f78dce2f7a074c3051485039e0e4877881cb037c26a811b0bf20dcc3aa40e38e1a176c372867507f2015425e82bf059103863b7880d01020fa2063c3311cd60202062caf917ad030e12887a280c30e5c353806081831bac5fc40bb874615a400d83f926ae1b8c46a85dd10de25a4219874304a23712056c7db0ad101fe1ea8ec480fb112c08d93c10fce1f8c3f487d526b21fbc3d393030ad634ac0a486c509b2136c113822900fe01f432584af0eb1029e7368e490685028e3638b98813f16445b0409d93e21a9a04dc66d1e7d025e3a385f280f7474c8e5840f201d01e62ab833b07a501d69ae81ed03e20c244ed86670d4101ce1c882bf14c901ae3f287bd1f2101a603484a7095e4b8a034d2df09524bba033c307022501860e986be80ab2cb42ff404ba3aa0e74960403f857e2f2200ec70d0095003e19a800e800700fc337858d0e16012c00181cd046e007409a859c803b000c01f870b0b1a19bc02583bf039a2d1c030801d00a2072ca3f81cd0dca019c2bd805480cf1c2c99440618b1a1c2c001803f0cde012c1df81cd168e08dc9b9881d267a01560be819c803b4f4424c4003800608dc001801d00061634337870b00961674357817d1fc1010e412833c803b04dc36440038b1a19bc00e806100aa1c2c025808908b220740218721007e0a84684801d00c21c2c02a858d0cde012c0448459103a010c0be89f707760d8c41082c50dba00fc0a982a102e205ec19f847f066629d4001806900ce26e48be920523e247dc5cd90be80cf185c03388f1063d01a68df9199235e44e48dc90b105fa07d413b4055803a163409a805502fa1612033c9d103060b42030c135068d015609a84751651010e38c86d32665010619e8312803b1634337801d08b6010c020404b8dd23dd2021c70b06a615f439086e90111010601f801d08b61634337845900820eec11d81a90e162ddc38c8e3e80831c2c02f80890da23dd200ec03f0cde16343858041050a1c841a783530b0a395c61c84df09d6010c85d8499098e05c439583f5003a08ec2db80830a82156466e85b08087163401f866f00820a14385872106a6161472b8c3909be500c0488495003a012c263823b01061c3a020c58d0da22ca201fc03f06ce19bc2c6870b0e420d9c3698b76801f003c000403f807e163438583670cde34942c0403f84b20e2c044403b956a0f9c074403780a20fcc2ab81de806b25d430f4031a6ae27542ad402f8d962242014c6cb03e1003e0078b8c802b22e441040139a9608ba008c5e103d900365c683270019003e6148b54801b304c94c400582ee0de40134001800a46a40b6923b000a46a48a380010a3e12da000c00d000648f491d80010f1e27fc228800f248615948c08005025500068a38001160e4462007c00502b500360009119228e0304001923d2476129400291a908d2003491f800f247211bc86280111d5601a425b40118002) (q (ReplayFast.packedGroup 6 0x48a034c01f004a4bfc121855100d249b4465832f07ae132a019c02500163e4c12180330a4e01a493688cb047608e443b832f069e10cc2658489089901a600f8f930486091c12290d7242e248c092889a8067007c0128179257205cc0b681132312473c179830d249e07fc3be80a9225e49b407d9179047100ae09e804b0056529c18b84af09564a340bc85990e6a12bc25580690486081455585a1006501a610c92f08057046409e802b0486166425784ab00d2078486f9275048e0682015c599095e12ac034829d048600ac61f8461184a131c042402b8b3212ac0348243187e00ac2674085a67a06ea015c4af0956078486f802b0142101c4e2925725e2081c0318763281e1184234808502da475409f8173231d04f625584af22ce16644bb81190956090c0d881e322a1046602584ab0942458425584a125ca090c00584ab094212bc0508599253e4ba457d8f97023205cc8c5808d036a149c43b80d102da05e48e892bb038649bc1a081c914a606bc898813d149e17a20d7c2df0df6351c0d741c986764a7a0e1c6591cc906d67cb800b02290466186830b023205cc046861a835f4364124921882334aec92882f3036a49bc0b9918b0152081c973404b823206bc25584af048605b40bc804b034106fe2aa833a83774b4c90f92f10c0a39120d7c119095612bc8b3411989561664a5381af023245444bb81b1848606c48a78659102a07848a0824b213906c61218247048a42740d39140823306bca5384a70956046493c816d02f206c48e041a78092025208cc1af294e04640cec4ab094e090c96e9289033a436c125824724362054938419d848602540f080490cb2486c1229270823306bca53819d094e12ac2cc816d0232069c12188cb2362473c8dd82471e0e11fc85b41a7834e06a60b9808c834f4a140bc81b0823306fc005817902da129c25585991d26473c8dd8293034e046443b830706761ccc2aa86a70996196423f91b1048e42da08cc16d02f212ac8e184a7239e090c2cc8173035245d4179830d036a46ac8d88247023242dc09d81ba834f002c0e1816d1d26002c43b83070676155426591d308f2069c8e441c383520c3430d41b1873a06c495c41bf82f2129c25581bf250a0e7495c41bf82f212ac0d883a124fd06d632c81238e661a9a08cc34102321dec2d281230f7106c61ce82430362435404a81e100921964907824524d106c6121824b048e483c40a9268835f529c25584a122c24a1c0bc92bb073a05b48e841a9910e04520d3cbcd084e1da441a87930d5210a20cec4a709561284121828f033a069c0d481e3253e458490c92e7040e2a4c92841a9a2a206a493d9201251e081c54992328353002c02d927923f63cbc94288150352149c01e83808353498c0b9817900ce46141b1927f068205420d3c4ab095e0686150928c833b12ac25084af042606741509290833b084c0ce8213251506760f192e683330f140c34129971a04a4060859b0325065663282d883272fa45c8810315a5063e958860d2545062e0038a7483130b6c19941878c4e1fda037c0f9031a23cc03741858b1603e20c1c25b1f0a2e320bfccc3199e339c1878cd682d7229c3a488a2812b11fc04a41678c1a4a820b1c73b11e9056ea44827282af1c6c5e5414d9cd62ed2087ca4d169101be14190fe804701bc011801b00421b942fd866880df043c297806f0aaa2ed2037c02300de1f2457b4127932e18cc457406f803601bc27482c30fda1b9409384e10dae31346a54127821e049c490852e824f043c2978331184104962ef832e8243176c1ab41159952019c370410383b60c84000406d80da29ea075cacf0645039e1b38124818f1d144c540b7855208ba03bd357176901ae0af817714d1001e00384308067231c53040078d962ed414a833103e200cc9ca806b000e06fa019c365176a0a5419881f1006606340358e7d00ee001c11e82a117fe02c403c8211016e2582058c0b1018e469c10691ac818f07ec0fa91bc8163465c8ca8201234101ae5da8e7d26ae00cc00386e90e0e0dac3388a0906ca01ac13893d9162a13fc3a6406b80662ed43838a09000e39f414a833100ee1b2c0588939272a2cac10d802917fe01ac25685b9087a0a7a05bc627132d02c6338836b0d8609cc135889f167d01de03b836b000e19b43838a090d5e178430288d5006624e41b293d880ef0a8403b40ab9ce607ec0fc903e80f3236448f8183124901de5da82950662001c336860526ae1b0c21980810d5e1b6c01ac9f10b7214ca019c00707c600d41b680070e3601dc4c780330d4636641b6829505be059a03bc00700660a846048bb5052a0cc40144035976a0a541988029000e4d5c01a807704421b0a03bc033054100d61b68bb5109e39f438386a30dd21c842c9807680670db43518007052a2ed437487070ce2282473a884f07c600cc16f815d1676048408a821b27ca001c5da86e91cfa0d9442a8b15004a4c941bf8ba480672ed4003836d0ce20f8c3838295066200a436586a31cea069c1778e7d055a0aec44e93d904d64e5410d8035006501de07581630e922ed44c18ad515b20cdc56d403586fe2ffc0f2806a80672ed414a8b2b0662001c73e80810b722ffc256806a800f001c3518035099600d43468033174900d600386a3052a0b9c1718b2b006a1c6c3388740806b) (ReplayFast.packedGroup 6 0x15045c6800102ce4aba022c3670cea01542ff80c312dd00fe00d80150cea003c02a85ff02221a9c01f894700c100fe0aa84cb1409006e0078d110222006c1db8a330e49006e15f867500aa17fc38686e5033e006c1b080d71171006e33a80c30bfd005e1fc81ed07f207ac33a85ff00aa344438683f90dca1fb415f8649189a2afc129863d01ae023c00b8455015d005633a800f00aa34442ff83670e1a0fe41ea801b002a2e9c4b78569128e035c6268e46802b07b49bd84550029006e007861b001e34441ea867500aa17fc0888367003615a44a3812d01864cca00dc00f10ba14e433a8055011204441fc801b158e03a40a1401b9a220f5433a805506ce1c343728ba70ad2251c06b86e0801f044433a86dd0bb6003c4db80c3001e054c38686e50bb61b6c36e801b1a96192479e8569026e00fc06480cf02220f843ba80e9049a096c19a8ba903fa0e24893401b8dba003c2ed85df0db6044438686e50036352c324804504de3482022c3f90cea01140e3860507820fb43a4859e808b2e34126836719c608cc18d825b066a025437687288037177c2ed81530dba003c1b386db02221c341fc86e51a96006c671831b0c9234845c68cd715be34cc3ec8bf8803719d40e386050c9201141f6801b26ae2e3466b854115be18bc195401b8cea071c30283ed1306006c0f98045078224bc496826f018a048c2698116818b14d4496816b01be272c15780c5022a18bc1d2416b943626fc51b87d913e5054e36e800f1e7a04440968569160620aa0a4d36d0746165a0a1c6a7071e19240f78182801f176c08886a70cea201c1c7864914ea3484007411182221b745ba811386ce2dda088c3930e660d9c33a80551a2217fc0bb8ba706be05541ea8251130103060348649049a0cd45c681110002044c060814302063a0208ccb8d049a4b3419a811882872d8c0ed8a768077297401d413f8d5a03e4734413d96221982094ca5d00562092092c6750bba3bec11a8a03123236fa091cc830e9234ba074c3670e1a165c77f4031927a00be017814918ed00be448802f00d2346a017ca9901d231c4448802f020a00ac0188d1a81d322440038b6b036e1fb40178c7301d2189c54c40e981d22f040178c730ba622442fa800710ca36f45b540e99a361fb44c1802f18e6315c54c8b6b030e21943f58ebd1816048c3788367057e00bc1808391161203a4516412398ae2dac3f6802f18e6048c54c818710ca1fac75e8c0b02a603bc16c412382463b6c63c8a9918ae2dac0178c730fda066460541239306274c37840fb820a1924003833326ba03ec3658b8d14ea046600080c10232076c74041198c9239fa04ac3350129045e5fa8619147d04560a08a808223001c29a9357066a250c088800082272e345698a8315962bd40a18a7682232e3406081db17762fa2082c66d000e03ec5718b2681f719b44ed8bc480df093419e806e815f4d74037403b976a19b49b6803b0542260201dce7d0cda001c3838a57007602bc1b840d38252063a068c0070e0e2c2a03ec16b00f901360b5804c817f05ac44c40bd82d638d2054c16b022d02860b5880280ff05ac9fe4015a6ba00543168656802b1fb495284070c0e005458c8649014222ac9558d2910264cb41f283d50bb604bc7ad86e51d6601fc45c40a18bb61fb46888f9d054a4d7449d927c802b0054979407f8fda0bcc05f80d3020a456200ac7ed0bb6186c9d0904b025e3d6c58c84070dca199c437805500fe16cc00a8eb312d2035c18a80cb08be25fc8c3834b05da44a40769481048629bc86940118e3a17fc4da8010813b0714302409583262e32048c5c306a9023614e864e810b381c517824080d3001c6904067836e0d1202dc93312b5012e0908007005634845da40338cda06aa015c3f903da02b2001c2430096046409e802b03c6129c25582430b320674019800300b63c447978069048a069c75f405b89561664253819d0066019c0468307061a002c042865502f2016c43b873309560e0455585a7153502362558599094e00cc033800b0486000c0428655011a044c29388870dc2062432988870e420cec2aa8988811b090c00d80d101a6025403486e0810b12ac2cc84a70066090c033800303c201a4005808502e60c3404681150a4e00f2042c0850c360272042c5990956129c0d4803280d3379c78882471e5d000e4658659017a08ec4e2802508ce2c6c001861b0eb9019e121927900ce196440a81e117aa481a033d2790486499c7b58245034e481a019d29d250a00cc00d80bf01a2034c06791891f26002c12186e1119649b412390d7124602440bc92cb02764ae452a92e10f3a509c5e6403380164a147c9824302f24ae40198069010a05cc033816d022646248e782f3061a493c0ff877d015244bc93686fb1196485c370824b264a435c44f8584810b002c9428f930486149c042926d048e091486b921700924da2042c52702f2002c9428f93119605b469b8e3f06b2473c8bc823b022246240df84cb1f264b843cc821901f21a0c897406980163e4c12180690a4e294c042926d119634dc514833a810b3e4c1218247048a435c90b892316fe212c82e406982f24ae47c9800b02e6019c0b681132312473c179830d249e07fc3be80a9225e49b42818b4c806705e40058f93004a007c01992ff00d2019c0898b6f0946)))) (q (q (ReplayFast.packedGroup 6 0x2c4c0048022805700549ab86750036181421b86d507f2176c0f685dd001621841b7800510aa124c011c4ad0281006e00a81c70bf62e5c00a801b0bba071450285db0d4e005436a8a1d0bba00149ab86db0e6605e452f401b802a17ec36a800d1b8a09745a3814900e22e92006c0150daa19d42ee86db0dca19cc00d8b4702c2385401a8023038a00140068133004d008e1fc86750c0a022c0ab401b802a1b542ee86dd0db61b9438f808706d600242c0819700820e8c4124015803619d42ff80151a22021c38981c50046348402a86e5104a1b845d1899080472cc4412401b8cea17fc00a825d0d86216c68840158cea01541fc86e50056006c385816100464d5c00a855b0dca1e1c4b440238cea17fc0e28d20803719d42ff81c51a4200ac00d867500aa34442ff93a1004620941d18149112e3c8404980a48047006c01586750bfe344401180a3002900ae00d86750bfe071468886e517462ad45988e150056225c200935726ba1b6446984650a160ccc0cf8bd301b100ae688850726ad006e33a801b04f600d200dc675109e17fc9d0801b1cd600ec50e85bb0a7a1d4200dc6750bfe07144278d21011e005433a85ff1a224e840e28a75035a002c372882526ae0f542b48787086614d405d8dc508ca097c05286e10196035c0af8b2b11b6006c23b8890803720f43f58ebd16f1005633a85ff038a01541fc86e506fe36849ae8333002a001410b40158256020c1838fda801719d40058983006a253400a85ff1a2206b40e283c1125a29d475e87e926ae1fec29a934509fa45c44c988e91332021c4274015801600d433a85dd0066011400a836b038a0f8c04e8c371d3500569ae831d26ae14d40058035129a24b4015808706de006c00a402ba6ba002c01a8d210bba0014496831d26ae14d42ed85d1129a260c0138c1b0ab6268c02783c110f606b475e87e300ba00ac084405d8dea1d5a027c94d125a0ac44c18d0b1325009e2ef85dd07f219d40cf802701161812022c00b006a177401986d50746010c0028d21104a306c05140438cea0dac04e8a0909223a6a01ac6750dca29ac01a86db0dba17742ed800f000e07141f18ac1013a042c0278a89001a03a4244864e806b19d42ff8d11038a003c09284810531002e33a86811746002c3868367001e38542e485dd17c1002e33a8ba30d021b94690935d26ae002c2ed8b85208a1ff43f0805501ee1404182830908ca0174370400b9cd6264c34093570fda2534496867500161b542ee8a1d000a010402180db0069010e33a85dd0d02001402080430daa287436e86db26da2e8c02f873314da05e406c8ae7033e21ea005c68113464db433a8d2107f207b45729357174617fc6888055156a1f04283804b008a2004005868f26de25f2025c70916b101163408d210cea4d5c9ae8005008a1c1c399830315dd0116021936d008a30dc025405f808a176c4d1804b186e22fc43d404b831a20e41fd8d6f0b61011646988950272035c6268aea808722044f2817501a9010633a8ba3045617241f3809f1b92164405182651b722e3a01ac535003623a44d288a512f201f44cc8a3d1101006e4c184d31c1e396c9e0401592b21d244c94011800a0e5439940018e4a0014775801b0001003602f8cb50b110006007833500221924126800507f226d47188b8d03de1b6c2ef8001001a1ccc0ba805f01a500361cb800c80230934002800f07f219d40088015072e00d436d84e909ce067c2ff4015866a07bc3248733001900465548005801e0fe433a86e5002a00440bd817d000a16d465e805d008609340208649064e0cd40f58001253201142ed8055097901163538b8d0c164a6a020c6e515c201042ed81ec80874d5c9ae8525066631342b94005801e0fe40bd81770022002400a86750dca16ec38580431666213c0b0856f000a071c0838aeb0ad2061406c40438e4a004609083f903da00545938016800b05ec1fc86751c6218149ec85df011624e40ae80048013003c33a871f010e0dbc0198043136a38c430286db00120044664898d04d1004633a80431c621c7c04389b50c0a1b6c0048a75002200545798d090cf609842db8b27073e06f43248e310ba226d40228d2107c20cd404a89dd02fd011633a8605078226d40604009811a0022021c67504ba1afc02185db0d4e19d402285b71979011633a825d0d86010c2ed803f0bf6099438f8b510995010e38980150dca3444370867504ba021c35f81c70e2600541fc86e50fe2253c31e85bb0d3a07b401f87db0c9201a4030403f87f207b405680690037192408c4015802a16e400a86cb0cea37cc39683f90dba07b402a804b002e264418c8ba30085005e0348bb4802b19d436e8055002a0a54199833d0f0e26445d18824802b1c9433a86dd00aa34441bf935d066626441ec830519ea132c08f400f802a003c36f86dd057e0b1c68883330ad20be42df400f8226003a00ac367001e2ddc00781110b760fe433a86dd057e0b1c2ff8d110c9205f41998cef033e04c45d1935d00dd003e0078367002a38c436d86dd074d00560078111002e038c33a80c3001e071c1b383f90cea1b944cd8015058e05542b48980802f0d9c128899b0dbe14cc0bc817306bd00564cd86dd10bd003e0078015002e1ff40078015002e19d4088801b0c9200fc0228ba31a42018612683350ab2) (q (ReplayFast.packedGroup 6 0x1b2c01481230666040a029c04d000a321c027c74518fd013668f8c8880972db40038b728007000c068404580060212021c0031599004e0018012807b000c01e40418006098a01fc00313f500ee0018b4e806b000c478403380060692016c003117100ae0018d4a804f000c3db40238006099a00fc0030d0d007600193288037163402d401587b60fb44c84011878e20e2001c0032742006c00f8003002a1c5c37287190dc61c543748023087210dc361939504e6126c00882f504ea0072011c043003e000c00a86e50e321b8c38a86e91d960bd49ca8272803701c400140199306383c4964003805a00d436980270e320d740118003003620dc00c401b9c52009c015801b0d9e008c30d80030b321c5c36987190dc61b9c368803b098e00b41ae8b950c9210ec9af8033171a095c33d8587164e016c01f80eb06e900fe01680358dc61b3c011861b0c922e347b28ee50c1a3dda019c02d000600ac00d803b098e10ec2db8462805b05f4001402782ee000a00cc6e30031008e01580150e2a1afc01580030da605f401181a31c8e05dc34c80568047000c0be80150dca1b4c38c86e30e2a1ba401a835b04d6009c316817102ee0bd473c8e591d623ab475b839d12d9006e011801b24c236d200dc01b24c23e6a00dc6e71072106c9298fbe80071b8c37386d1008a000c41c801b0a5615047cd841b1399008e37186e70a91006e93080038096011401d802b0d52005437186e7004610cc0018f371f123f045e682190ed24eb400d922d0ab9006e00a8f3702f23dcc420816d1d3d000e00a84330a6a101c18e86a90dc61b9c2ae8515245a04040bc80031e5a3cbc79483ab09560ff49fb801b016605b4741401b80a6005431f803f1e0a0c34687400380a602d400184ab005a3e347bb8a2504f2006a016c4ab043200b47b08a2517622f32016c4ab016a09e405f4003816a014c7be8f9f1eca2f3413c94270536000c03f402380761b44295802d008a10fc00a86e30dce00cc4a180231d620864768402d808200ec01584c7080e011402986a9002a1b9437386e91f7a3cd47b78f9b016a09e425580a10ec210fc7df844f0432018c05f804d005a147c74e89df02da3802020c6d10a56101c02280150dc601047df8f9f1f823cec0bc816f0a2e02d47288ea3052217043d5915d1a6501062038045002a05e40b780411c9a3ef479a8e9d1f360864027837c80831b442958040809f0a443b0404b808a00ac02585211eaa013c74380151e4a014c3548f591e8e08642558179009a3d02027c16d009748b402086e30dce14845f540458da201140258db50a5a0102025c6e30dce157491680459b6e00546cd803b0dc61b9c0218db50aba14546d580590956158420384331b4e28940bc88171b4609e405480b902da3642021cc9500831b8c373839a807f005405e807f04f23b7201dc02b002a2aba01ac0150dca1c6438a86e9033600d2015c0fd005500d654381cc8067014400a86e50e321b9c38a86e9039a1f345f683f70916056a015c5211b3e3d6400a8f250432083a013c6e50dd23b44561801080471b9437186e70dd201944a187d1036e2a8c69c401f8dc61ba412680fd0c5a3d6200ec6e50dc626c200dc817015100663248326802b006415440118dca1b8c37482f6801f00c4466801126ba4d5c0c687dd000e24d407c8b370a6a0c743718a8b0bde1c1c00a82d921f21fa43e693110ff61b2c27c800f26f213443138be3027d00560db800e8023001c545815901be1f7407c818d2215003e5338ada801b0044082400b8ba6175c6bb4009800203ea002c009000a0a82004d357000a03ec33686c30d7e00242199045001d00263368005001a1b0c07d86bf002a002400d800f08f2002a00dc005044900260028b8b0cda00140048ae301f61afc37286a726de4bcc43784c500962aea00acd21001b19b4361800d002a006c219855b07ce132a00dc66d0c0a17f436a8b4705c64d7200ac66d001a007462b83eb0d862c4400280fb0aaa4d741cb806d168e0db4171818d045e2ac411f87c3200e471c20d91c2801b19b435f8c570d86001407d800d0aaa3cfc336800f09122602006c66d0d7e315c1f586c31622001407d809b001a052c00a8080801b001407d866d0d7e315c04d86c3001a0056219800f90de1a9a006cc570e222c442ad80e11562141c06e400b81da1a9a004c01f26e62e8c3638a94800b002c00780150bb61774004886126ba0ccc002836f004e306c09486a6801700542ed85dd00122184002935d0666003c1b78027183604a400683f903da002c29e8f850c51002600d80150daa4d5c9ae800f0bba00cc36d818d00120e8c02180050ab6085c1994009802a1b549ab801b001a165c0078675112e021c004802304ba181421988248047002c00a9357001e05040048b1107f2176c0f686610016058c00d801526ae1b5433a800d0b2e225c043855b001e0024219887b1626176c01f401b802a003c004936d0bba1a0400280410995003e00a85dd006a1a040074009802a177436a86750066006c30280090056008c0438ab312722d1a015c6750c0a0fe41b7808f143a022c54a4023802a17749ae8009053e001433a8ae500360fe42ed81ed0016063401140098cea006c30280150bba00cc00686d507f2176c0f6935700160e8c9b683e5086e00ac2cb8ef9031a) (ReplayFast.packedGroup 6 0x15c402b80010e0e2ebc00180f9000e009c2664007852a1fb45d78be701b6013c29a80011032088401481ed09a22fcc5ae80070fd21d14666802505b1001e3fd84f91469000e14a87ed009e00bc5958001175e000c18480290e661b6c0038b5702ee057c67684cd2616123c4f593050cc62e7c59b800b16bd001e017804f000600a436d8b2b000e15c402b8001175e00c46888013007605a4496804d041600643a48c1680772ebc0278b2b000e000402c88c880632ebc002822d00f22322009c295175e0c2439980290db634443e69311007e00aa001c0070ae2015c5d782d50062004c02b8221165601ac0008049099a011400140318dbe2c9a017c001013100a614a8707061200f49af40118ae2260a002c0110026090c07c8bff125a06cc147818d005200141518bb321f900a60c68243039a443487c82a300021cf447a4011802600bc46f895d0fda24b45ff81b3032a00a402587ed03660b643f487fb008200444af80051739004e01880970002053a006c03b00260032008c01109f900c6077892c804b1f3c0874013804a008401f80130062125a01dc01b007501664ec801880af00045c34055830207048ff4007800e2ed2002c005176900260048bb4806f00dc5da404f80020aa2026c1270f85012e1bf8bb4808f014400140458e0e009a01dc03b092d010e06b803e801f19d436d800f12323682020c543107100fe2b184ee8077116c02d40318af2016a015c5b700b5004e2b7805a801f13b402d400d80021cba004c00500e9001e588935680031b2c02f87ed1cfa2ed4002800d000e0024000800f135d0006365805f0fda39f45da8005001a001c00480010ce21b0c0209357162206343ee936d107201ec66485070a0201741344007800e2a2c45980130e922a945928cad182a061c73b89e0802700c456d40099cfa015402f80090e0e00fa006c05f176a4d5c00280011cfa1b2c003801300564eec0e693790ce20034361818d132e04f4486402b9656004c5da8005151a00ac021805f176a001400086cb000e08bc723800d007624b2015c043176a4d5c00280010d96001c3838997121a02c401581ed05f62324498936d0a0201ec41c4043976a4d5c0028001000e2c4459586c31a121c6c0218045132e02c44864045a72a01c49b6816480871b2c08e401380be1fb40098007001624b2009c05f001239f402a8707002600fe52e89d5008a0032009c05f176a4d5c00086710d862cac58886cb000e004c9bc8bff0fda19844b0892d0c4e012a009c0010ce21b0c020805f176a4d5c5958b110d7e19ec0028e7d00aa1b2c003870704d609a40438cc917fe004c11084d1007e15c441c805900f5010602f80091cfa0b3c44e8b26801b017c0048bb5000219c40028055000e1c1c1b78a5d13aa0ce40208a86800339f402f8009000e003400082a0807705445ff8927026a257a018c94d1936358c0a28b408017002c4a6803b1249002e0a8803b0e92247a000ce7d00aa017c00487ed0d96001c4ea8031072a2cac399859902ee002c49580008063017c5958671000e013473e805500b61fb43658707008a086c536804f00864e549d08271073e057c0238031000e0544072892c809f017c00483950e66166402a804d0e0e1b2c01f8b2705820ab46f9867b14da27c410d93570ab639f40228b2b0fda0bcc0038057009e04ec4958bff26ae156c203853500b6001c5088151125a01840318031028e26bc4d68acf12f5018e0db83b105990186003892d0e4601843d4803080c30184109820718c644f2030cf0b03f602ac816838d1fed015e3388e7d00be001c12e81d1011610f2027cbff0fda284449687dd12c2019c4cb404d9cfa0a840a6805f0012086c383880d165601543f686cb000e0e54399859900164db441c8071021a1f0c49687dd12c2265c317804b917a0542005c05b00da18dc466800b0096018402780631a2a0ac408d88bd009a015a030c063116a345202ac05f00aa002202fc523002d00260038d2100110176003870700a501660a8892d0562265c3ee896101e617541fd86250dea1842029c01d00a500ee0dc8ebd0fce1f8c3ea87ef0562029a004c007007639f4004403b800e18dc01d86370d9601b402c87e70f96012c6ec4059800e345431b80590fda0d4402e405980b2062c75e405d9d7a0172025c62714a100ee68a81b714a1000609d83230e4a001c64e8a5d0076346c02d84d51cfa2334030804b00be18dc1ca800080bf1c94003832d1a36345403182b10646112402f40618e921c9464e8a5d1a3604ec01d805b09aa001c68a806305620c8c46680690d9601b42eb806f0002018431b88a90dee01944118091156d01be466813b0076016c26a83950095018e07a8062809f1924027404b8c92012a01dc6490075002e324800a80db19245c640698c922832032c6491185018e3248c1880c319245e7405f8c922b7a02ec649177101663248a9080af19245694055872a2b22029ca0b03a1013e4e189e6802b005457740438086312a026c4d7269e1bd49a9404b8e621ccc9af8b8d0b3219ec567403b81fe19c401d404791de23ac472833711c500a63f6804d00a632040278c87153600a45e18c5716da012c0238b651916015464288bd0a46303202ac04f190e2d9473e8c8a8097013c64386cb16e500a60258a9b009e321c5b982cb05e6))) (q (ReplayFast.packedGroup 4 0x120c0f682390c0e002c01c8baf00aa06448fd91fd0ebe405a009cbaf031a03e40094011809e0042009c001175e0164009910b1fba084c87c4011852a015c00185ad000e08bc184802b0e65003e14a80030a02001c2d6805700021c1c006935f007a02da006c29500020c2405b400780061c1c5d780070a02141c00a8052800f001c00180510e0e2ebc2ad843300321b6c1db800f13d619dc98881d1007e04bc00d80230019003e3f680070006156c00c8baf076e039c0d683c10a6a000401b800f125a054475e87e90ff645c40638010803301443838baf003a07442fd83d50059001e0d6800307821c1c5d78047165e134436f85010066156c03987ed175e14d449681511d7a1fa43fd84f7146a0042001c02f0ae2015c003800105460014001843d004a006436e8b268033015c01780030002001c151843d165615c400293950e0e01ac5d78018804b0a5459593950e0e2ebc01483090db61ccc0bb815f00332f9c672803480172ebc0e04005975e063407c800500f208b488590fd0016083487c4007800e00bc001854680174e844644007805e15c45d7800701f2063402b8f490016013c00990fd21f20834885401380022ebc496804d0692265a005cbaf00020162003c003005e15c421e836f00022ebc9ca8b2b02ca4e8410a4003805e) (q (ReplayFast.packedGroup 2 0x16b4003800f0ab6004459580010eea0f54027822f001200a45ee8fbb00863b3c002400180ae000c2d680071656003c2ad843300022ebc009800b19ca033459a80290a1a291a005c29500ae000c2d68007001e00440098b570ab610cc0008707001a0aa4536822f02be2f6c1828029003e00fc1fb80212616) (ReplayFast.packedGroup 0 0x2349c0784001802e01dc4ea80570006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38406 : (runProg 6 (evenMask 217) (s38406,get4 s38406 0) p38406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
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
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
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
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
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
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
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
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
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
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h79 h84 h87 h96 h99 h112 h116 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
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
  have good : Claims4 f s38406 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z6780,(R u1 Z3 1)⟩,⟨Z977,Z4968,Z7518,Z977⟩,⟨Z1789,Z5504,Z1789,Z1789⟩,⟨(R Z2610 u116 116),Z6102,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z267,Z3821,Z6889,Z267⟩,⟨(R u7 Z1145 7),(R (R Z5095 u84 84) u112 112),(R Z7703 u116 116),(R u7 Z1145 7)⟩,⟨Z1955,(R Z5619 u96 96),Z1955,Z1955⟩,⟨Z2828,Z6304,Z2828,Z2828⟩⟩,⟨⟨Z493,(R (R (R Z4756 u12 12) u76 76) u84 84),Z7073,Z493⟩,⟨Z1363,Z5204,Z1363,Z1363⟩,⟨Z2164,Z5741,Z2164,Z2164⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z6446,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z758,(R (R Z4859 u12 12) u76 76),Z7322,Z758⟩,⟨Z1566,Z5361,Z1566,Z1566⟩,⟨Z2342,Z5871,Z2342,Z2342⟩,⟨Z3388,Z6608,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3668,Z6801,(R u65 Z31 65)⟩,⟨Z996,Z5000,Z7554,Z996⟩,⟨Z1831,Z5526,Z1831,Z1831⟩,⟨Z2667,(R Z6144 u99 99),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z3979 u12 12) u76 76) u84 84),Z6919,(R u7 Z306 7)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R Z5121 u84 84) u96 96),(R Z7750 u99 99),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u7 Z1986 7),(R (R Z5637 u96 96) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2874 u87 87) u103 103),Z6340,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4774 u12 12) u76 76),Z7119,(R Z621 u15 15)⟩,⟨Z1396,(R (R Z5240 u96 96) u112 112),Z1396,Z1396⟩,⟨Z2209,Z5788,Z2209,Z2209⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6488 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4883 u12 12) u76 76) u112 112),(R Z7409 u116 116),(R u65 Z847 65)⟩,⟨(R u64 Z1616 64),Z5406,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2409,Z5992,Z2409,Z2409⟩,⟨Z3447,(R (R Z6648 u99 99) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,Z6829,(R u65 Z63 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5038 u112 112),Z7593,(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5571 u112 112),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2690,Z6200,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z389 1),(R Z4393 u112 112),(R Z6957 u116 116),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R Z5145 u84 84),(R Z7781 u99 99),(R u121 Z1276 121)⟩,⟨Z2053,(R Z5656 u112 112),Z2053,Z2053⟩,⟨(R Z2928 u128 128),(R Z6376 u99 99),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z657,(R (R Z4802 u12 12) u76 76),(R Z7208 u99 99),Z657⟩,⟨Z1461,(R Z5294 u112 112),Z1461,Z1461⟩,⟨Z2250,Z5816,Z2250,Z2250⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6534,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z897,(R Z4915 u84 84),(R Z7446 u99 99),Z897⟩,⟨Z1712,(R Z5433 u96 96),Z1712,Z1712⟩,⟨Z2461,Z6030,Z2461,Z2461⟩,⟨Z3506,(R Z6702 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3780,(R Z6863 u99 99),(R Z163 u12 12)⟩,⟨Z1116,(R (R Z5066 u84 84) u112 112),Z7631,Z1116⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5599 u96 96),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2769,Z6252,Z2769,Z2769⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4739 u12 12) u76 76),(R Z7029 u116 116),(R Z461 u12 12)⟩,⟨Z1322,(R (R Z5177 u84 84) u112 112),(R (R Z7821 u99 99) u116 116),Z1322⟩,⟨(R u121 Z2117 121),Z5700,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6410,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨Z700,(R (R (R Z4833 u12 12) u76 76) u96 96),(R Z7273 u99 99),Z700⟩,⟨Z1498,(R Z5320 u112 112),Z1498,Z1498⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z5842 u112 112),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3351,Z6570,Z3351,Z3351⟩⟩,⟨⟨Z940,Z4942,Z7491,Z940⟩,⟨Z1752,(R Z5466 u112 112),Z1752,Z1752⟩,⟨(R u121 Z2542 121),Z6068,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3551,Z6737,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3635,Z6785,(R u1 Z7 1)⟩,⟨Z981,Z4978,Z7525,Z981⟩,⟨Z1819,(R Z5510 u96 96),Z1819,Z1819⟩,⟨Z2619,Z6112,Z2619,Z2619⟩⟩,⟨⟨Z272,Z3830,Z6893,Z272⟩,⟨Z1182,(R Z5107 u84 84),(R Z7714 u99 99),Z1182⟩,⟨Z1961,(R Z5623 u96 96),Z1961,Z1961⟩,⟨Z2836,Z6312,Z2836,Z2836⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R (R Z4760 u12 12) u76 76) u84 84),Z7078,(R (R Z518 u12 12) u15 15)⟩,⟨Z1372,(R Z5215 u112 112),Z1372,Z1372⟩,⟨Z2175,Z5752,Z2175,Z2175⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6454,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z782 u15 15),(R (R Z4864 u12 12) u76 76),(R Z7377 u99 99),(R Z782 u15 15)⟩,⟨(R Z1577 u15 15),(R Z5375 u112 112),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨Z2347,Z5960,Z2347,Z2347⟩,⟨Z3415,Z6618,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3677,Z6807,Z35⟩,⟨Z1041,Z5011,(R Z7564 u116 116),Z1041⟩,⟨Z1835,(R Z5544 u112 112),Z1835,Z1835⟩,⟨Z2672,Z6158,Z2672,Z2672⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4059,(R Z6925 u99 99),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R Z5125 u84 84) u96 96),Z7755,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u7 Z1993 7),(R Z5641 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,Z6350,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z628 79),(R (R Z4781 u12 12) u76 76),(R Z7135 u116 116),(R u79 Z628 79)⟩,⟨Z1405,(R Z5246 u96 96),Z1405,Z1405⟩,⟨Z2222,Z5794,Z2222,Z2222⟩,⟨(R u64 Z3221 64),Z6498,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4887 u12 12) u76 76) u112 112),Z7413,(R u65 Z854 65)⟩,⟨Z1659,Z5417,Z1659,Z1659⟩,⟨Z2422,Z6000,Z2422,Z2422⟩,⟨Z3458,Z6660,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,Z6843,(R u65 Z67 65)⟩,⟨Z1082,Z5043,Z7601,Z1082⟩,⟨Z1877,Z5582,Z1877,Z1877⟩,⟨Z2735,Z6214,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z418 65),(R Z4467 u96 96),Z6976,(R u65 Z418 65)⟩,⟨Z1282,(R Z5152 u84 84),(R Z7796 u116 116),Z1282⟩,⟨(R (R Z2077 u103 103) u112 112),Z5670,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z2947 57),Z6384,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4812 u12 12) u76 76),Z7223,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5300,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2259,(R Z5821 u112 112),Z2259,Z2259⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6544 u99 99),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z910,Z4925,(R Z7461 u99 99),Z910⟩,⟨Z1729,(R Z5437 u96 96),Z1729,Z1729⟩,⟨(R u64 Z2471 64),Z6040,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3517,(R Z6712 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z3786,(R Z6868 u99 99),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1123,(R Z5071 u84 84),(R Z7653 u99 99),Z1123⟩,⟨Z1924,(R Z5604 u96 96),Z1924,Z1924⟩,⟨(R u126 Z2806 126),Z6264,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z473,(R (R (R Z4744 u12 12) u76 76) u112 112),Z7055,Z473⟩,⟨Z1331,(R Z5181 u84 84),(R Z7826 u99 99),Z1331⟩,⟨(R u121 Z2125 121),Z5704,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6418,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z704,(R (R (R Z4837 u12 12) u76 76) u96 96),Z7280,Z704⟩,⟨(R u126 Z1536 126),(R Z5341 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5848 u112 112),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3357,Z6580,Z3357,Z3357⟩⟩,⟨⟨Z958,Z4951,Z7496,Z958⟩,⟨Z1756,Z5479,Z1756,Z1756⟩,⟨(R u121 Z2550 121),(R Z6076 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3569,Z6749,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,Z6792,(R u1 Z14 1)⟩,⟨Z985,(R (R Z4984 u96 96) u112 112),(R Z7537 u116 116),Z985⟩,⟨Z1823,(R (R Z5514 u96 96) u112 112),Z1823,Z1823⟩,⟨Z2634,Z6120,Z2634,Z2634⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3840,Z6897,(R (R Z294 u69 69) u72 72)⟩,⟨Z1195,(R Z5113 u84 84),(R Z7732 u116 116),Z1195⟩,⟨Z1968,(R Z5629 u96 96),Z1968,Z1968⟩,⟨Z2842,Z6320,Z2842,Z2842⟩⟩,⟨⟨(R u79 Z538 79),(R (R (R Z4764 u12 12) u76 76) u84 84),Z7090,(R u79 Z538 79)⟩,⟨Z1384,Z5223,Z1384,Z1384⟩,⟨Z2187,Z5766,Z2187,Z2187⟩,⟨(R u126 Z3198 126),(R Z6466 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4868 u12 12) u76 76),(R Z7390 u116 116),(R u1 Z814 1)⟩,⟨Z1592,Z5388,Z1592,Z1592⟩,⟨(R u126 Z2391 126),Z5970,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3425,Z6628,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3692,Z6812,(R u1 Z39 1)⟩,⟨Z1049,Z5017,(R Z7581 u99 99),Z1049⟩,⟨Z1839,(R Z5559 u112 112),Z1839,Z1839⟩,⟨Z2678,Z6174,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z338 7),(R Z4201 u96 96),Z6936,(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R (R Z5131 u84 84) u112 112),(R Z7766 u116 116),(R u57 Z1242 57)⟩,⟨Z2030,(R Z5645 u96 96),Z2030,Z2030⟩,⟨Z2888,Z6358,Z2888,Z2888⟩⟩,⟨⟨Z635,(R (R Z4793 u12 12) u76 76),(R Z7153 u99 99),Z635⟩,⟨Z1424,Z5267,Z1424,Z1424⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z5798 u112 112),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z6508 u99 99),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z873,(R (R Z4896 u12 12) u76 76),(R Z7427 u99 99),Z873⟩,⟨(R u1 Z1677 1),Z5423,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2427 u15 15),Z6010,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3472,Z6670,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,Z6851,(R u65 Z71 65)⟩,⟨Z1103,Z5053,(R Z7613 u99 99),Z1103⟩,⟨Z1893,(R Z5587 u96 96),Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6226 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4633,(R Z6994 u99 99),(R u65 Z427 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5160 u84 84),(R (R Z7801 u99 99) u116 116),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2083,(R Z5688 u112 112),Z2083,Z2083⟩,⟨(R u121 Z2952 121),(R Z6394 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z683,(R (R Z4825 u12 12) u76 76),(R Z7241 u99 99),Z683⟩,⟨Z1479,Z5304,Z1479,Z1479⟩,⟨Z2270,Z5830,Z2270,Z2270⟩,⟨Z3320,Z6552,Z3320,Z3320⟩⟩,⟨⟨(R Z914 u84 84),Z4931,(R Z7469 u99 99),(R Z914 u84 84)⟩,⟨Z1738,(R Z5442 u96 96),Z1738,Z1738⟩,⟨Z2507,Z6048,Z2507,Z2507⟩,⟨Z3524,Z6716,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z3800,(R Z6876 u116 116),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1127,(R (R Z5081 u84 84) u112 112),(R Z7669 u99 99),Z1127⟩,⟨Z1937,(R Z5611 u96 96),Z1937,Z1937⟩,⟨(R u126 Z2813 126),Z6280,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z485,(R (R Z4748 u12 12) u76 76),(R Z7061 u99 99),Z485⟩,⟨Z1340,(R Z5186 u84 84),(R (R Z7832 u99 99) u116 116),Z1340⟩,⟨Z2136,(R Z5718 u112 112),Z2136,Z2136⟩,⟨(R u57 Z3030 57),Z6426,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R (R Z4842 u12 12) u76 76) u112 112),Z7298,(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1547 u96 96),(R Z5346 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2323,(R Z5852 u112 112),Z2323,Z2323⟩,⟨Z3375,Z6588,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z4956,Z7502,(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1760,Z5487,Z1760,Z1760⟩,⟨Z2576,Z6084,Z2576,Z2576⟩,⟨Z3593,(R Z6762 u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3658,Z6796,(R u1 Z18 1)⟩,⟨Z989,(R Z4990 u96 96),(R Z7547 u99 99),Z989⟩,⟨Z1827,(R Z5519 u96 96),Z1827,Z1827⟩,⟨(R (R Z2661 u116 116) u123 123),Z6130,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R Z298 u69 69),Z3866,Z6901,(R Z298 u69 69)⟩,⟨Z1203,(R (R Z5117 u84 84) u96 96),(R Z7739 u116 116),Z1203⟩,⟨Z1975,(R (R Z5633 u96 96) u112 112),Z1975,Z1975⟩,⟨Z2852,Z6330,Z2852,Z2852⟩⟩,⟨⟨Z606,(R (R Z4768 u12 12) u76 76),Z7097,Z606⟩,⟨(R Z1392 u123 123),(R Z5236 u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2196,(R Z5772 u112 112),Z2196,Z2196⟩,⟨(R u126 Z3206 126),Z6476,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4876 u12 12) u76 76) u112 112),Z7401,(R u1 Z827 1)⟩,⟨Z1611,(R Z5401 u112 112),Z1611,Z1611⟩,⟨Z2401,Z5984,Z2401,Z2401⟩,⟨Z3441,(R Z6636 u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,Z6817,(R u1 Z43 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5031,Z7589,(R (R Z1070 u69 69) u87 87)⟩,⟨Z1862,Z5565,Z1862,Z1862⟩,⟨Z2682,Z6188,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z342 7),Z4299,Z6941,(R u7 Z342 7)⟩,⟨(R u121 Z1268 121),(R Z5135 u84 84),(R Z7776 u99 99),(R u121 Z1268 121)⟩,⟨Z2042,(R Z5649 u96 96),Z2042,Z2042⟩,⟨Z2914,Z6368,Z2914,Z2914⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4797 u12 12) u76 76),Z7192,(R Z650 u69 69)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5278 u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2244,Z5805,Z2244,Z2244⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6524,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z882,(R Z4904 u84 84),Z7434,Z882⟩,⟨(R u65 Z1695 65),Z5429,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u79 Z2446 79),Z6020,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3500,(R Z6684 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R Z6856 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z5061 u84 84),(R Z7621 u116 116),Z1108⟩,⟨Z1902,(R Z5595 u96 96),Z1902,Z1902⟩,⟨Z2761,Z6238,Z2761,Z2761⟩⟩,⟨⟨Z436,(R (R Z4734 u12 12) u76 76),(R Z7017 u99 99),Z436⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5172 u84 84) u112 112),(R Z7813 u116 116),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2100 57),(R Z5692 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2960 121),Z6402,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z693,(R (R (R Z4829 u12 12) u76 76) u96 96),(R Z7255 u116 116),Z693⟩,⟨Z1490,Z5310,Z1490,Z1490⟩,⟨(R Z2289 u112 112),(R Z5838 u112 112),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3324,(R Z6562 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z919,Z4936,(R Z7477 u116 116),Z919⟩,⟨Z1744,Z5454,Z1744,Z1744⟩,⟨(R u57 Z2522 57),Z6056,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3546,(R Z6729 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,Z6885,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5088 u84 84),(R Z7690 u99 99),(R u7 Z1137 7)⟩,⟨Z1951,(R Z5615 u96 96),Z1951,Z1951⟩,⟨Z2821,Z6294,Z2821,Z2821⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4752 u12 12) u76 76) u84 84),Z7068,(R Z489 u76 76)⟩,⟨Z1349,(R Z5190 u84 84),Z1349,Z1349⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5735 u112 112),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z6434,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R (R Z4852 u12 12) u76 76) u112 112),Z7303,(R u79 (R u71 Z748 71) 79)⟩,⟨Z1557,(R Z5351 u96 96),Z1557,Z1557⟩,⟨Z2332,Z5859,Z2332,Z2332⟩,⟨Z3382,(R Z6596 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z973,Z4964,Z7513,Z973⟩,⟨Z1764,(R Z5492 u112 112),Z1764,Z1764⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6094 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3609,(R Z6772 u99 99),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z6781,(R u1 Z4 1)⟩,⟨Z978,Z4971,(R Z7520 u116 116),Z978⟩,⟨Z1790,Z5505,Z1790,Z1790⟩,⟨Z2611,Z6104,Z2611,Z2611⟩⟩,⟨⟨Z268,Z3823,Z6890,Z268⟩,⟨(R u7 Z1146 7),(R Z5100 u84 84),Z7704,(R u7 Z1146 7)⟩,⟨Z1957,(R Z5620 u96 96),Z1957,Z1957⟩,⟨Z2829,Z6306,Z2829,Z2829⟩⟩,⟨⟨Z509,(R (R (R Z4757 u12 12) u76 76) u84 84),Z7074,Z509⟩,⟨Z1368,Z5205,Z1368,Z1368⟩,⟨Z2166,Z5742,Z2166,Z2166⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z6448,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z774,(R (R (R Z4861 u12 12) u76 76) u112 112),(R Z7330 u116 116),Z774⟩,⟨Z1568,(R Z5366 u112 112),Z1568,Z1568⟩,⟨Z2344,Z5872,Z2344,Z2344⟩,⟨Z3390,Z6610,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,Z6803,(R u65 Z32 65)⟩,⟨Z1023,(R Z5005 u112 112),(R Z7555 u116 116),Z1023⟩,⟨Z1832,Z5531,Z1832,Z1832⟩,⟨Z2668,Z6150,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z3999 u12 12) u76 76) u96 96),Z6922,(R u7 Z309 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R Z5122 u84 84) u96 96),(R Z7751 u99 99),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u7 Z1987 7),(R Z5638 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z6342 u116 116),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4776 u12 12) u76 76),Z7124,(R Z623 u15 15)⟩,⟨Z1398,(R Z5241 u96 96),Z1398,Z1398⟩,⟨Z2210,(R Z5789 u112 112),Z2210,Z2210⟩,⟨Z3211,Z6492,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4884 u12 12) u76 76) u112 112),Z7410,(R u65 Z849 65)⟩,⟨Z1623,Z5408,Z1623,Z1623⟩,⟨Z2413,Z5994,Z2413,Z2413⟩,⟨Z3451,(R Z6650 u99 99),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,(R Z6832 u99 99),(R u65 Z64 65)⟩,⟨Z1076,(R Z5039 u112 112),Z7594,Z1076⟩,⟨(R Z1870 u116 116),Z5572,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2691,Z6204,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z392 1),(R Z4395 u112 112),Z6960,(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z5146 u84 84),Z7788,(R u121 Z1277 121)⟩,⟨Z2054,Z5661,Z2054,Z2054⟩,⟨(R (R Z2930 u116 116) u128 128),Z6378,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z663,(R (R Z4803 u12 12) u76 76),(R Z7213 u116 116),Z663⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5296 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2253,(R Z5817 u112 112),Z2253,Z2253⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6536,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z899,(R Z4919 u84 84),(R Z7454 u99 99),Z899⟩,⟨Z1723,(R Z5434 u96 96),Z1723,Z1723⟩,⟨(R u64 Z2462 64),Z6032,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3508,(R Z6704 u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z164,Z3782,(R Z6864 u99 99),Z164⟩,⟨Z1118,(R Z5068 u84 84),(R Z7636 u99 99),Z1118⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z5600 u96 96),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2770,Z6254,Z2770,Z2770⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4740 u12 12) u76 76),Z7030,(R Z462 u12 12)⟩,⟨Z1325,(R Z5178 u84 84),(R Z7822 u99 99),Z1325⟩,⟨(R u121 Z2119 121),Z5701,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6412,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z701,(R (R (R Z4834 u12 12) u76 76) u96 96),(R Z7275 u99 99),Z701⟩,⟨Z1499,Z5325,Z1499,Z1499⟩,⟨Z2295,(R Z5843 u112 112),Z2295,Z2295⟩,⟨Z3352,Z6572,Z3352,Z3352⟩⟩,⟨⟨Z941,(R Z4945 u112 112),Z7492,Z941⟩,⟨Z1753,Z5469,Z1753,Z1753⟩,⟨(R u121 Z2544 121),Z6070,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3563,(R Z6741 u99 99),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R Z6786 u99 99),(R u1 Z11 1)⟩,⟨Z982,(R Z4980 u96 96),(R Z7529 u116 116),Z982⟩,⟨Z1820,(R Z5511 u96 96),Z1820,Z1820⟩,⟨Z2620,Z6114,Z2620,Z2620⟩⟩,⟨⟨Z291,Z3833,(R Z6894 u99 99),Z291⟩,⟨Z1187,(R (R Z5108 u84 84) u112 112),(R (R Z7716 u99 99) u116 116),Z1187⟩,⟨Z1963,(R Z5624 u96 96),Z1963,Z1963⟩,⟨Z2837,Z6314,Z2837,Z2837⟩⟩,⟨⟨(R Z519 u15 15),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112),(R Z7080 u116 116),(R Z519 u15 15)⟩,⟨Z1373,Z5216,Z1373,Z1373⟩,⟨Z2177,(R Z5754 u112 112),Z2177,Z2177⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6456,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R Z4865 u12 12) u76 76),(R Z7378 u99 99),(R (R Z783 u12 12) u15 15)⟩,⟨(R Z1578 u15 15),Z5380,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u126 Z2380 126),Z5962,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3420,Z6620,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3679,Z6808,(R u1 Z36 1)⟩,⟨Z1044,(R Z5014 u112 112),Z7568,Z1044⟩,⟨Z1836,Z5551,Z1836,Z1836⟩,⟨Z2673,Z6160,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z335 7),Z4107,Z6927,(R u7 Z335 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R Z5126 u84 84) u96 96),(R Z7757 u116 116),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u7 Z1995 7),(R Z5642 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2884,Z6352,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z4784 u12 12) u76 76),Z7137,(R u79 Z629 79)⟩,⟨Z1407,(R Z5251 u112 112),Z1407,Z1407⟩,⟨(R (R Z2236 u99 99) u123 123),Z5795,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3231,Z6500,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4888 u12 12) u76 76) u112 112),(R Z7416 u99 99),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),(R Z5418 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2423 u15 15),(R Z6002 u99 99),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3469,Z6664,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R Z6846 u116 116),(R u65 Z68 65)⟩,⟨Z1088,Z5046,Z7602,Z1088⟩,⟨Z1879,Z5583,Z1879,Z1879⟩,⟨(R (R Z2740 u54 54) u61 61),Z6216,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4567,(R Z6980 u116 116),(R u65 Z421 65)⟩,⟨Z1288,(R Z5155 u84 84),(R Z7797 u99 99),Z1288⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z5673 u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6386,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4813 u12 12) u76 76) u96 96),Z7224,(R (R Z678 u30 30) u46 46)⟩,⟨Z1475,Z5301,Z1475,Z1475⟩,⟨(R Z2264 u12 12),(R Z5822 u112 112),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3317,Z6546,Z3317,Z3317⟩⟩,⟨⟨(R Z911 u84 84),Z4926,(R Z7466 u116 116),(R Z911 u84 84)⟩,⟨Z1734,(R Z5438 u96 96),Z1734,Z1734⟩,⟨Z2472,Z6042,Z2472,Z2472⟩,⟨Z3519,Z6713,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z3792,Z6869,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1124,(R Z5072 u84 84),Z7659,Z1124⟩,⟨Z1925,(R Z5606 u96 96),Z1925,Z1925⟩,⟨(R u126 Z2807 126),(R Z6268 u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z476,(R (R Z4745 u12 12) u76 76),Z7058,Z476⟩,⟨Z1336,(R Z5183 u84 84),(R (R Z7828 u99 99) u116 116),Z1336⟩,⟨(R u121 Z2126 121),Z5706,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z6420,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z4838 u12 12) u76 76),(R Z7285 u116 116),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u126 Z1544 126),(R Z5342 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5849 u112 112),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3359,Z6582,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z4952,Z7498,(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1757,Z5480,Z1757,Z1757⟩,⟨(R u121 Z2551 121),Z6078,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3570,Z6751,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,Z6793,(R u1 Z15 1)⟩,⟨Z986,(R Z4985 u96 96),Z7538,Z986⟩,⟨Z1824,(R Z5516 u96 96),Z1824,Z1824⟩,⟨Z2635,Z6124,Z2635,Z2635⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3841,Z6898,(R (R Z295 u69 69) u72 72)⟩,⟨Z1197,(R Z5114 u84 84),(R Z7734 u99 99),Z1197⟩,⟨Z1969,(R Z5630 u96 96),Z1969,Z1969⟩,⟨Z2848,(R Z6322 u99 99),Z2848,Z2848⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R (R Z4765 u12 12) u76 76) u84 84),Z7092,(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1389 u123 123),Z5227,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2188,(R Z5768 u112 112),Z2188,Z2188⟩,⟨(R u126 Z3199 126),(R Z6468 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4869 u12 12) u76 76) u112 112),(R Z7393 u116 116),(R u1 Z817 1)⟩,⟨(R u79 Z1595 79),(R Z5397 u112 112),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u126 Z2393 126),Z5972,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3427,(R Z6630 u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,Z6813,(R u1 Z40 1)⟩,⟨Z1054,Z5019,Z7584,Z1054⟩,⟨Z1855,Z5561,Z1855,Z1855⟩,⟨Z2679,Z6176,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z339 7),Z4259,Z6937,(R u7 Z339 7)⟩,⟨(R u57 Z1244 57),(R Z5132 u84 84),(R Z7768 u116 116),(R u57 Z1244 57)⟩,⟨Z2035,(R Z5646 u96 96),Z2035,Z2035⟩,⟨(R u64 Z2896 64),Z6360,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4794 u12 12) u76 76),Z7158,(R u79 Z638 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5270 u112 112),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z5800 u112 112),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨(R (R Z3260 u123 123) u128 128),Z6512,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z875,(R (R Z4897 u12 12) u76 76),Z7428,Z875⟩,⟨(R u1 Z1678 1),(R Z5424 u112 112),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2439,Z6012,Z2439,Z2439⟩,⟨Z3475,Z6672,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,Z6853,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1104,Z5056,(R Z7615 u99 99),Z1104⟩,⟨Z1894,(R Z5588 u96 96),Z1894,Z1894⟩,⟨Z2748,(R Z6228 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z428 65),(R Z4651 u112 112),(R Z6999 u116 116),(R u65 Z428 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5163 u84 84),(R Z7802 u99 99),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),(R Z5689 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),(R Z6396 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z685,(R (R (R Z4826 u12 12) u76 76) u96 96),(R Z7246 u116 116),Z685⟩,⟨Z1481,Z5306,Z1481,Z1481⟩,⟨Z2271,Z5831,Z2271,Z2271⟩,⟨Z3321,Z6554,Z3321,Z3321⟩⟩,⟨⟨Z915,Z4933,(R (R Z7472 u99 99) u116 116),Z915⟩,⟨Z1740,(R Z5447 u112 112),Z1740,Z1740⟩,⟨(R u57 Z2509 57),Z6050,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3525,Z6718,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3801,(R Z6879 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,(R Z5084 u84 84),(R (R Z7671 u99 99) u116 116),Z1128⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5612 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z6284,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z486,(R (R Z4749 u12 12) u76 76),Z7063,Z486⟩,⟨Z1341,(R Z5187 u84 84),Z7834,Z1341⟩,⟨Z2145,(R Z5725 u112 112),Z2145,Z2145⟩,⟨(R u57 Z3031 57),Z6428,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z4844 u12 12) u76 76),Z7299,(R u79 (R u71 Z742 71) 79)⟩,⟨Z1553,(R Z5348 u96 96),Z1553,Z1553⟩,⟨Z2325,Z5853,Z2325,Z2325⟩,⟨Z3376,Z6590,Z3376,Z3376⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z4959 u112 112),Z7503,(R (R Z969 u67 67) u87 87)⟩,⟨Z1761,(R Z5488 u112 112),Z1761,Z1761⟩,⟨(R (R Z2581 u54 54) u58 58),Z6086,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3594,Z6764,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,Z6797,(R u65 Z21 65)⟩,⟨Z990,(R Z4995 u112 112),(R Z7548 u99 99),Z990⟩,⟨Z1828,(R Z5520 u96 96),Z1828,Z1828⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),Z6134,(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z302 7),Z3868,Z6904,(R u7 Z302 7)⟩,⟨Z1205,(R (R Z5118 u84 84) u96 96),Z7740,Z1205⟩,⟨Z1976,(R (R Z5634 u96 96) u112 112),Z1976,Z1976⟩,⟨Z2853,Z6332,Z2853,Z2853⟩⟩,⟨⟨Z609,(R (R Z4769 u12 12) u76 76),(R Z7105 u116 116),Z609⟩,⟨(R Z1393 u123 123),(R Z5237 u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2198,(R Z5773 u112 112),Z2198,Z2198⟩,⟨(R u126 Z3207 126),Z6480,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4879 u12 12) u76 76),Z7403,(R u65 Z840 65)⟩,⟨Z1612,(R Z5402 u112 112),Z1612,Z1612⟩,⟨Z2402,Z5986,Z2402,Z2402⟩,⟨Z3443,(R Z6638 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R Z6822 u99 99),(R u1 Z44 1)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5035,(R Z7590 u99 99),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5568 u112 112),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2685,Z6192,Z2685,Z2685⟩⟩,⟨⟨(R u7 Z343 7),(R Z4319 u96 96),Z6942,(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),(R Z5140 u84 84),(R Z7777 u99 99),(R u121 Z1270 121)⟩,⟨Z2044,(R Z5650 u96 96),Z2044,Z2044⟩,⟨Z2920,Z6370,Z2920,Z2920⟩⟩,⟨⟨Z652,(R (R Z4798 u12 12) u76 76),(R Z7200 u116 116),Z652⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5284,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2245,Z5806,Z2245,Z2245⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6526 u116 116),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z885,(R Z4905 u84 84),(R Z7437 u99 99),Z885⟩,⟨(R u65 Z1703 65),Z5430,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6022 u116 116),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3501,Z6688,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3775,Z6858,Z141⟩,⟨Z1110,(R Z5063 u84 84),(R Z7625 u116 116),Z1110⟩,⟨Z1905,(R Z5596 u96 96),Z1905,Z1905⟩,⟨Z2764,Z6240,Z2764,Z2764⟩⟩,⟨⟨Z440,(R (R Z4735 u12 12) u76 76),(R Z7018 u99 99),Z440⟩,⟨Z1315,(R (R Z5174 u84 84) u112 112),(R Z7818 u99 99),Z1315⟩,⟨(R u57 Z2102 57),Z5693,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2961 121),Z6404,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z695,(R (R (R Z4830 u12 12) u76 76) u96 96),Z7261,Z695⟩,⟨Z1495,Z5311,Z1495,Z1495⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z5839 u112 112),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3325,(R Z6564 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z926,Z4937,(R Z7481 u116 116),Z926⟩,⟨Z1746,(R Z5457 u112 112),Z1746,Z1746⟩,⟨(R u121 Z2535 121),Z6060,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,Z6732,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z247,Z3808,Z6886,Z247⟩,⟨(R u7 Z1139 7),(R (R Z5089 u84 84) u96 96),Z7693,(R u7 Z1139 7)⟩,⟨Z1952,(R Z5616 u96 96),Z1952,Z1952⟩,⟨Z2825,Z6296,Z2825,Z2825⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4753 u12 12) u76 76) u84 84),Z7069,(R Z490 u76 76)⟩,⟨Z1355,(R Z5191 u84 84),Z1355,Z1355⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5736 u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3071,Z6440,Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z4853 u12 12) u76 76),(R Z7305 u116 116),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1558,(R Z5356 u112 112),Z1558,Z1558⟩,⟨Z2334,Z5861,Z2334,Z2334⟩,⟨Z3384,Z6600,Z3384,Z3384⟩⟩,⟨⟨Z974,Z4965,(R Z7515 u99 99),Z974⟩,⟨Z1773,(R Z5493 u112 112),Z1773,Z1773⟩,⟨Z2596,(R Z6096 u116 116),Z2596,Z2596⟩,⟨Z3610,Z6774,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,Z6782,(R u1 Z5 1)⟩,⟨Z979,(R Z4972 u112 112),Z7522,Z979⟩,⟨Z1791,Z5508,Z1791,Z1791⟩,⟨(R Z2612 u116 116),Z6108,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z269,Z3824,Z6891,Z269⟩,⟨(R u7 Z1148 7),(R Z5101 u84 84),(R Z7712 u99 99),(R u7 Z1148 7)⟩,⟨Z1959,(R Z5621 u96 96),Z1959,Z1959⟩,⟨Z2830,Z6308,Z2830,Z2830⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R (R Z4758 u12 12) u76 76) u84 84),(R Z7075 u99 99),(R (R Z514 u12 12) u15 15)⟩,⟨Z1369,Z5206,Z1369,Z1369⟩,⟨Z2171,Z5749,Z2171,Z2171⟩,⟨(R (R Z3120 u123 123) u128 128),Z6450,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R Z4862 u12 12) u76 76),(R Z7346 u99 99),(R (R Z779 u12 12) u15 15)⟩,⟨Z1571,Z5369,Z1571,Z1571⟩,⟨Z2345,Z5956,Z2345,Z2345⟩,⟨Z3412,Z6612,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3674,(R Z6804 u116 116),(R u65 Z33 65)⟩,⟨Z1032,Z5006,(R Z7559 u116 116),Z1032⟩,⟨Z1833,Z5534,Z1833,Z1833⟩,⟨Z2669,Z6152,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4021 u12 12) u76 76) u112 112),Z6923,(R u7 Z310 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R Z5123 u84 84) u96 96),(R (R Z7752 u99 99) u116 116),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R u7 Z1990 7),(R Z5639 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z6344 u116 116),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩⟩,⟨⟨(R Z625 u15 15),(R (R (R Z4777 u12 12) u76 76) u112 112),(R Z7126 u116 116),(R Z625 u15 15)⟩,⟨Z1399,(R Z5243 u96 96),Z1399,Z1399⟩,⟨Z2216,Z5790,Z2216,Z2216⟩,⟨(R u64 Z3219 64),Z6494,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4885 u12 12) u76 76) u112 112),Z7411,(R u65 Z851 65)⟩,⟨(R u64 Z1626 64),Z5413,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2415,Z5996,Z2415,Z2415⟩,⟨Z3454,(R Z6652 u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3732,(R Z6837 u116 116),(R u65 Z65 65)⟩,⟨Z1077,(R Z5040 u112 112),(R Z7595 u116 116),Z1077⟩,⟨Z1871,Z5577,Z1871,Z1871⟩,⟨Z2692,(R Z6208 u99 99),Z2692,Z2692⟩⟩,⟨⟨(R u1 Z398 1),Z4405,Z6961,(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5148 u84 84),(R Z7789 u116 116),(R u121 Z1279 121)⟩,⟨Z2055,(R Z5665 u112 112),Z2055,Z2055⟩,⟨(R u57 Z2945 57),Z6380,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4806 u12 12) u76 76) u112 112),Z7216,(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5297 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2254,(R Z5819 u112 112),Z2254,Z2254⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6538,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z908,Z4921,Z7456,Z908⟩,⟨Z1724,(R Z5435 u96 96),Z1724,Z1724⟩,⟨Z2463,Z6036,Z2463,Z2463⟩,⟨Z3509,Z6708,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3783,(R Z6865 u99 99),(R Z165 u12 12)⟩,⟨Z1119,(R Z5069 u84 84),(R Z7641 u116 116),Z1119⟩,⟨(R Z1922 u69 69),(R (R Z5601 u96 96) u112 112),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 Z2800 126),Z6256,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4741 u12 12) u76 76),(R Z7032 u116 116),(R Z464 u12 12)⟩,⟨Z1326,(R Z5179 u84 84),(R Z7823 u99 99),Z1326⟩,⟨(R u121 Z2121 121),Z5702,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6414,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z702,(R (R (R Z4835 u12 12) u76 76) u96 96),(R (R Z7276 u99 99) u116 116),Z702⟩,⟨(R u126 Z1533 126),(R Z5327 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2310,(R Z5845 u112 112),Z2310,Z2310⟩,⟨Z3353,(R Z6574 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z942,Z4946,Z7493,Z942⟩,⟨Z1754,Z5471,Z1754,Z1754⟩,⟨(R u121 Z2547 121),Z6072,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,Z6743,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z6788,(R u1 Z12 1)⟩,⟨Z983,(R Z4981 u96 96),Z7531,Z983⟩,⟨Z1821,(R Z5512 u96 96),Z1821,Z1821⟩,⟨Z2623,Z6116,Z2623,Z2623⟩⟩,⟨⟨Z292,Z3835,Z6895,Z292⟩,⟨Z1191,(R Z5110 u84 84),(R Z7717 u99 99),Z1191⟩,⟨Z1965,(R (R Z5625 u96 96) u112 112),Z1965,Z1965⟩,⟨Z2839,Z6316,Z2839,Z2839⟩⟩,⟨⟨(R u79 Z531 79),(R (R (R Z4762 u12 12) u76 76) u84 84),Z7084,(R u79 Z531 79)⟩,⟨Z1375,Z5221,Z1375,Z1375⟩,⟨Z2183,Z5755,Z2183,Z2183⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6460,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R Z4866 u12 12) u76 76),(R (R Z7381 u99 99) u116 116),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R Z1579 u15 15),(R Z5383 u112 112),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u126 Z2382 126),Z5964,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,(R Z6622 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,Z6809,(R u1 Z37 1)⟩,⟨Z1046,Z5015,(R Z7576 u116 116),Z1046⟩,⟨Z1837,(R Z5552 u112 112),Z1837,Z1837⟩,⟨Z2675,Z6168,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z336 7),(R Z4171 u84 84),Z6928,(R u7 Z336 7)⟩,⟨Z1235,(R Z5127 u84 84),(R Z7761 u116 116),Z1235⟩,⟨(R u7 Z1996 7),(R Z5643 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2885,Z6354,Z2885,Z2885⟩⟩,⟨⟨Z631,(R (R (R Z4786 u12 12) u76 76) u96 96),Z7149,Z631⟩,⟨Z1409,Z5258,Z1409,Z1409⟩,⟨(R Z2238 u123 123),(R Z5796 u112 112),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3257,Z6502,Z3257,Z3257⟩⟩,⟨⟨Z864,(R (R Z4889 u12 12) u76 76),(R Z7421 u116 116),Z864⟩,⟨(R u1 Z1666 1),Z5419,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2425 u15 15),(R Z6004 u99 99),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3470,(R Z6666 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,Z6848,(R u65 Z69 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5047,(R Z7603 u116 116),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1885,Z5585,Z1885,Z1885⟩,⟨(R (R Z2741 u54 54) u61 61),Z6218,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4575,(R Z6990 u116 116),(R u65 Z422 65)⟩,⟨Z1296,(R (R Z5158 u84 84) u112 112),(R Z7798 u99 99),Z1296⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z5678,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨(R u121 Z2950 121),Z6390,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z679,(R (R (R Z4819 u12 12) u76 76) u112 112),(R Z7225 u116 116),Z679⟩,⟨Z1476,Z5302,Z1476,Z1476⟩,⟨(R Z2266 u12 12),Z5827,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3318,Z6548,Z3318,Z3318⟩⟩,⟨⟨(R Z912 u84 84),Z4927,Z7467,(R Z912 u84 84)⟩,⟨Z1735,(R Z5439 u96 96),Z1735,Z1735⟩,⟨(R u64 Z2474 64),Z6044,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3521,Z6714,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z3795,(R Z6872 u116 116),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1125,(R (R Z5075 u84 84) u96 96),(R Z7667 u99 99),Z1125⟩,⟨Z1928,(R Z5607 u96 96),Z1928,Z1928⟩,⟨(R u126 Z2809 126),Z6272,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z483,(R (R Z4746 u12 12) u76 76),Z7059,Z483⟩,⟨Z1337,(R Z5184 u84 84),(R (R Z7830 u99 99) u116 116),Z1337⟩,⟨(R u121 Z2128 121),Z5707,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),(R Z6422 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z4839 u12 12) u76 76),Z7294,(R u79 (R u71 Z736 71) 79)⟩,⟨(R u126 Z1545 126),(R Z5343 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5850 u112 112),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,Z6584,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z4953 u96 96),(R Z7499 u116 116),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1758,Z5483,Z1758,Z1758⟩,⟨Z2556,Z6080,Z2556,Z2556⟩,⟨Z3572,(R Z6757 u99 99),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,Z6794,(R u1 Z16 1)⟩,⟨Z987,(R Z4987 u96 96),Z7540,Z987⟩,⟨Z1825,(R Z5517 u96 96),Z1825,Z1825⟩,⟨Z2652,Z6126,Z2652,Z2652⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3854,(R Z6899 u116 116),(R (R Z296 u69 69) u72 72)⟩,⟨Z1199,(R (R Z5115 u84 84) u96 96),Z7737,Z1199⟩,⟨Z1971,(R Z5631 u96 96),Z1971,Z1971⟩,⟨Z2849,(R Z6324 u99 99),Z2849,Z2849⟩⟩,⟨⟨Z599,(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z7093 u116 116),Z599⟩,⟨(R Z1390 u123 123),Z5234,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2189,(R Z5770 u112 112),Z2189,Z2189⟩,⟨(R u126 Z3204 126),Z6472,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4874 u12 12) u76 76),Z7398,(R u1 Z823 1)⟩,⟨(R u79 Z1598 79),(R Z5399 u112 112),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u126 Z2394 126),Z5976,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3428,(R Z6632 u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,Z6815,(R u1 Z41 1)⟩,⟨Z1058,Z5020,(R Z7586 u116 116),Z1058⟩,⟨Z1857,Z5562,Z1857,Z1857⟩,⟨Z2680,Z6180,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z340 7),(R Z4263 u96 96),Z6938,(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5133 u84 84),(R Z7769 u99 99),(R u57 Z1248 57)⟩,⟨Z2038,(R Z5647 u96 96),Z2038,Z2038⟩,⟨Z2897,Z6362,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4795 u12 12) u76 76),(R Z7168 u116 116),(R u79 Z641 79)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5273,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2242,(R Z5801 u112 112),Z2242,Z2242⟩,⟨(R Z3261 u128 128),Z6518,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z877,(R (R Z4899 u12 12) u76 76),Z7431,Z877⟩,⟨(R u65 Z1692 65),Z5426,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2440 79),Z6014,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3488,Z6680,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R Z6854 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z5059 u84 84),(R (R Z7616 u99 99) u116 116),Z1105⟩,⟨Z1895,(R (R Z5591 u96 96) u112 112),Z1895,Z1895⟩,⟨Z2757,Z6232,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z430 65),(R Z4659 u112 112),(R Z7002 u99 99),(R u65 Z430 65)⟩,⟨(R Z1312 u58 58),(R (R Z5165 u84 84) u112 112),Z7808,(R Z1312 u58 58)⟩,⟨(R u57 Z2089 57),(R Z5690 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2958 121),Z6398,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z689,(R (R (R Z4827 u12 12) u76 76) u96 96),Z7253,Z689⟩,⟨Z1484,Z5307,Z1484,Z1484⟩,⟨Z2276,Z5834,Z2276,Z2276⟩,⟨Z3322,Z6558,Z3322,Z3322⟩⟩,⟨⟨(R Z916 u84 84),Z4934,(R Z7473 u99 99),(R Z916 u84 84)⟩,⟨Z1741,Z5449,Z1741,Z1741⟩,⟨(R u57 Z2512 57),Z6052,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z6720,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3803,(R Z6881 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5085 u84 84),(R Z7672 u99 99),(R u7 Z1132 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5613 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),(R Z6288 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4750 u12 12) u76 76),Z7064,(R Z487 u76 76)⟩,⟨Z1346,(R Z5188 u84 84),(R Z7844 u116 116),Z1346⟩,⟨Z2151,(R Z5732 u112 112),Z2151,Z2151⟩,⟨(R u57 Z3032 57),Z6430,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z4846 u12 12) u76 76),(R Z7300 u99 99),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1554,(R Z5349 u96 96),Z1554,Z1554⟩,⟨Z2326,Z5854,Z2326,Z2326⟩,⟨Z3378,Z6592,Z3378,Z3378⟩⟩,⟨⟨Z971,Z4961,(R Z7510 u116 116),Z971⟩,⟨Z1762,(R Z5489 u112 112),Z1762,Z1762⟩,⟨(R (R Z2582 u54 54) u58 58),Z6090,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3595,Z6765,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,Z6798,(R u65 Z22 65)⟩,⟨Z992,Z4996,(R (R Z7550 u99 99) u116 116),Z992⟩,⟨Z1829,Z5523,Z1829,Z1829⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),Z6136,(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z303 7),Z3875,(R Z6910 u99 99),(R u7 Z303 7)⟩,⟨Z1206,(R (R Z5119 u84 84) u96 96),(R Z7748 u99 99),Z1206⟩,⟨(R u7 Z1981 7),(R (R Z5635 u96 96) u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2856,Z6334,Z2856,Z2856⟩⟩,⟨⟨Z618,(R (R Z4770 u12 12) u76 76),Z7114,Z618⟩,⟨Z1394,(R Z5238 u96 96),Z1394,Z1394⟩,⟨Z2204,Z5775,Z2204,Z2204⟩,⟨(R u126 Z3208 126),Z6484,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4880 u12 12) u76 76),(R Z7404 u99 99),(R u65 Z843 65)⟩,⟨Z1614,Z5404,Z1614,Z1614⟩,⟨Z2404,Z5988,Z2404,Z2404⟩,⟨Z3445,(R Z6644 u99 99),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,Z6824,(R u1 Z45 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5036 u112 112),Z7591,(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5569 u112 112),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2687,Z6194,Z2687,Z2687⟩⟩,⟨⟨(R u7 Z344 7),(R Z4371 u96 96),(R Z6944 u116 116),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R (R Z5141 u84 84) u112 112),(R Z7779 u99 99),(R u121 Z1271 121)⟩,⟨Z2047,(R Z5651 u96 96),Z2047,Z2047⟩,⟨(R (R Z2925 u116 116) u128 128),Z6372,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z653,(R (R Z4799 u12 12) u76 76),Z7202,Z653⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5288,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2247,Z5809,Z2247,Z2247⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6528 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z887,(R Z4909 u84 84),(R Z7442 u116 116),Z887⟩,⟨(R u65 Z1704 65),(R Z5431 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2459,(R Z6024 u116 116),Z2459,Z2459⟩,⟨Z3503,Z6690,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z157,Z3776,Z6859,Z157⟩,⟨Z1113,(R Z5064 u84 84),(R Z7628 u116 116),Z1113⟩,⟨Z1914,(R Z5597 u96 96),Z1914,Z1914⟩,⟨Z2766,Z6244,Z2766,Z2766⟩⟩,⟨⟨Z450,(R (R Z4736 u12 12) u76 76),(R (R Z7020 u99 99) u116 116),Z450⟩,⟨Z1316,(R (R Z5175 u84 84) u112 112),(R Z7819 u99 99),Z1316⟩,⟨(R u121 Z2112 121),Z5698,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),Z6406,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z696,(R (R (R (R Z4831 u12 12) u76 76) u96 96) u112 112),Z7262,Z696⟩,⟨Z1496,Z5312,Z1496,Z1496⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z5840 u112 112),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3326,Z6566,Z3326,Z3326⟩⟩,⟨⟨Z928,Z4938,(R Z7488 u116 116),Z928⟩,⟨Z1749,Z5458,Z1749,Z1749⟩,⟨(R u121 Z2538 121),Z6062,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3548,Z6733,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z262,Z3809,Z6887,Z262⟩,⟨(R u7 Z1141 7),(R Z5091 u84 84),(R Z7695 u116 116),(R u7 Z1141 7)⟩,⟨Z1953,(R Z5617 u96 96),Z1953,Z1953⟩,⟨Z2826,Z6298,Z2826,Z2826⟩⟩,⟨⟨Z491,(R (R (R Z4754 u12 12) u76 76) u84 84),Z7071,Z491⟩,⟨Z1358,(R Z5195 u96 96),Z1358,Z1358⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5737 u112 112),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 Z3088 64),(R Z6442 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z4855 u12 12) u76 76),Z7310,(R u79 (R u71 Z751 71) 79)⟩,⟨Z1560,Z5357,Z1560,Z1560⟩,⟨Z2336,Z5863,Z2336,Z2336⟩,⟨Z3385,(R Z6602 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z975,(R Z4966 u96 96),Z7516,Z975⟩,⟨Z1787,Z5494,Z1787,Z1787⟩,⟨(R Z2607 u116 116),Z6098,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3611,(R Z6777 u116 116),Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,Z6784,(R u1 Z6 1)⟩,⟨Z980,Z4975,(R Z7524 u99 99),Z980⟩,⟨Z1818,(R Z5509 u96 96),Z1818,Z1818⟩,⟨Z2613,Z6110,Z2613,Z2613⟩⟩,⟨⟨Z270,Z3825,Z6892,Z270⟩,⟨(R u7 Z1149 7),(R (R Z5102 u84 84) u96 96),(R Z7713 u99 99),(R u7 Z1149 7)⟩,⟨Z1960,(R Z5622 u96 96),Z1960,Z1960⟩,⟨Z2833,Z6310,Z2833,Z2833⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R (R Z4759 u12 12) u76 76) u84 84),Z7077,(R (R Z515 u12 12) u15 15)⟩,⟨Z1370,Z5213,Z1370,Z1370⟩,⟨Z2173,Z5750,Z2173,Z2173⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6452,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R Z4863 u12 12) u76 76),(R Z7360 u116 116),(R (R Z780 u12 12) u15 15)⟩,⟨(R Z1574 u15 15),Z5373,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2346,Z5958,Z2346,Z2346⟩,⟨Z3413,Z6614,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3675,Z6806,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1038,Z5008,(R Z7562 u116 116),Z1038⟩,⟨Z1834,Z5538,Z1834,Z1834⟩,⟨Z2670,Z6154,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4023 u12 12) u76 76) u112 112),Z6924,(R u7 Z316 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R Z5124 u84 84) u96 96),(R Z7753 u99 99),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u7 Z1992 7),(R Z5640 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2877 u87 87) u103 103),Z6348,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩⟩,⟨⟨(R u79 Z626 79),(R (R Z4778 u12 12) u76 76),Z7134,(R u79 Z626 79)⟩,⟨Z1401,(R Z5245 u96 96),Z1401,Z1401⟩,⟨Z2219,Z5792,Z2219,Z2219⟩,⟨(R u64 Z3220 64),Z6496,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4886 u12 12) u76 76) u112 112),Z7412,(R u65 Z853 65)⟩,⟨(R Z1627 u30 30),Z5414,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2418,Z5998,Z2418,Z2418⟩,⟨Z3456,Z6656,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R Z6841 u99 99),(R u65 Z66 65)⟩,⟨Z1079,(R Z5041 u112 112),Z7596,Z1079⟩,⟨Z1876,Z5580,Z1876,Z1876⟩,⟨Z2719,Z6212,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z415 65),Z4407,(R Z6969 u116 116),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R Z5150 u84 84) u112 112),(R Z7792 u116 116),(R u121 Z1280 121)⟩,⟨Z2068,Z5666,Z2068,Z2068⟩,⟨(R u57 Z2946 57),Z6382,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4811 u12 12) u76 76),Z7217,(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5298,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2256,(R Z5820 u112 112),Z2256,Z2256⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6542 u99 99),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z909,(R Z4924 u96 96),(R Z7459 u116 116),Z909⟩,⟨Z1726,(R (R Z5436 u96 96) u112 112),Z1726,Z1726⟩,⟨(R u64 Z2464 64),Z6038,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3515,(R Z6710 u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3784,(R (R Z6867 u99 99) u116 116),(R Z166 u12 12)⟩,⟨Z1121,(R Z5070 u84 84),(R Z7645 u99 99),Z1121⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5602 u96 96),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u126 Z2803 126),Z6260,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z472,(R (R Z4742 u12 12) u76 76),(R Z7036 u116 116),Z472⟩,⟨Z1328,(R Z5180 u84 84),(R (R Z7825 u99 99) u116 116),Z1328⟩,⟨(R u121 Z2123 121),Z5703,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6416,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z703,(R (R (R Z4836 u12 12) u76 76) u96 96),(R Z7277 u99 99),Z703⟩,⟨(R u126 Z1535 126),(R Z5333 u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5847 u112 112),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3355,(R Z6576 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z943,Z4950,(R Z7494 u99 99),Z943⟩,⟨Z1755,(R Z5474 u112 112),Z1755,Z1755⟩,⟨(R u121 Z2548 121),(R Z6074 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,(R Z6746 u116 116),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R Z6791 u116 116),(R u1 Z13 1)⟩,⟨Z984,(R Z4983 u96 96),(R Z7532 u99 99),Z984⟩,⟨Z1822,(R Z5513 u96 96),Z1822,Z1822⟩,⟨Z2632,Z6118,Z2632,Z2632⟩⟩,⟨⟨Z293,Z3837,Z6896,Z293⟩,⟨Z1193,(R Z5112 u84 84),(R Z7728 u116 116),Z1193⟩,⟨Z1966,(R Z5628 u96 96),Z1966,Z1966⟩,⟨Z2840,Z6318,Z2840,Z2840⟩⟩,⟨⟨Z535,(R (R (R Z4763 u12 12) u76 76) u84 84),Z7086,Z535⟩,⟨Z1381,(R Z5222 u96 96),Z1381,Z1381⟩,⟨Z2185,Z5759,Z2185,Z2185⟩,⟨(R u126 Z3197 126),Z6464,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z811,(R (R Z4867 u12 12) u76 76),(R Z7382 u99 99),Z811⟩,⟨(R u79 Z1591 79),Z5386,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u126 Z2384 126),Z5968,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3424,Z6626,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R Z6811 u99 99),(R u1 Z38 1)⟩,⟨Z1047,Z5016,Z7578,Z1047⟩,⟨Z1838,Z5558,Z1838,Z1838⟩,⟨Z2676,Z6172,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z337 7),(R Z4187 u84 84),Z6933,(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5128 u84 84),(R Z7764 u116 116),(R u57 Z1239 57)⟩,⟨(R u7 Z1997 7),(R Z5644 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 Z2887 64),Z6356,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z632,(R (R (R Z4792 u12 12) u76 76) u112 112),(R Z7152 u99 99),Z632⟩,⟨Z1412,(R Z5261 u112 112),Z1412,Z1412⟩,⟨(R (R Z2239 u99 99) u123 123),(R Z5797 u112 112),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z6506 u99 99),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z868,(R (R Z4890 u12 12) u76 76),Z7424,Z868⟩,⟨(R u1 Z1672 1),Z5422,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2426 u15 15),Z6008,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3471,(R Z6668 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R Z6849 u99 99),(R u65 Z70 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5050,(R Z7612 u99 99),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1888,Z5586,Z1888,Z1888⟩,⟨(R (R Z2743 u54 54) u61 61),Z6224,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4595 u112 112),Z6991,(R u65 Z424 65)⟩,⟨Z1302,(R Z5159 u84 84),(R Z7799 u99 99),Z1302⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z5685,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨(R u121 Z2951 121),Z6392,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z680,(R (R Z4821 u12 12) u76 76),(R Z7231 u99 99),Z680⟩,⟨Z1478,Z5303,Z1478,Z1478⟩,⟨(R Z2267 u12 12),Z5828,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3319,Z6550,Z3319,Z3319⟩⟩,⟨⟨(R Z913 u84 84),(R Z4930 u112 112),(R Z7468 u99 99),(R Z913 u84 84)⟩,⟨Z1736,(R Z5441 u96 96),Z1736,Z1736⟩,⟨(R Z2476 u46 46),Z6046,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3522,Z6715,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3799,Z6874,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1126,(R Z5076 u84 84),(R Z7668 u99 99),Z1126⟩,⟨Z1931,(R (R Z5610 u96 96) u112 112),Z1931,Z1931⟩,⟨(R u126 Z2812 126),Z6276,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z484,(R (R Z4747 u12 12) u76 76),Z7060,Z484⟩,⟨Z1339,(R Z5185 u84 84),(R Z7831 u99 99),Z1339⟩,⟨Z2131,Z5713,Z2131,Z2131⟩,⟨(R u57 Z3029 57),(R Z6424 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z4840 u12 12) u76 76),Z7297,(R u79 (R u71 Z739 71) 79)⟩,⟨(R u126 Z1546 126),(R (R Z5345 u96 96) u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2322,(R Z5851 u112 112),Z2322,Z2322⟩,⟨Z3373,Z6586,Z3373,Z3373⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4955,Z7501,(R (R Z967 u67 67) u84 84)⟩,⟨Z1759,Z5486,Z1759,Z1759⟩,⟨Z2560,Z6082,Z2560,Z2560⟩,⟨Z3589,Z6759,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,Z6795,(R u1 Z17 1)⟩,⟨Z988,(R Z4989 u96 96),(R Z7546 u99 99),Z988⟩,⟨Z1826,(R Z5518 u96 96),Z1826,Z1826⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),Z6128,(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3861,Z6900,(R (R Z297 u69 69) u72 72)⟩,⟨Z1200,(R (R Z5116 u84 84) u96 96),Z7738,Z1200⟩,⟨Z1974,(R (R Z5632 u96 96) u112 112),Z1974,Z1974⟩,⟨Z2850,Z6328,Z2850,Z2850⟩⟩,⟨⟨Z605,(R (R (R Z4767 u12 12) u76 76) u84 84),Z7096,Z605⟩,⟨(R Z1391 u123 123),(R Z5235 u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2194,(R Z5771 u112 112),Z2194,Z2194⟩,⟨(R u126 Z3205 126),Z6474,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4875 u12 12) u76 76),Z7400,(R u1 Z825 1)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5400 u112 112),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R Z2396 u112 112),Z5980,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3430,(R Z6634 u99 99),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z6816 u116 116),(R u1 Z42 1)⟩,⟨Z1067,(R Z5022 u112 112),Z7588,Z1067⟩,⟨Z1859,Z5564,Z1859,Z1859⟩,⟨Z2681,Z6184,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z341 7),Z4291,(R Z6939 u99 99),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),(R Z5134 u84 84),(R Z7774 u116 116),(R u121 Z1265 121)⟩,⟨Z2041,(R Z5648 u96 96),Z2041,Z2041⟩,⟨Z2908,Z6366,Z2908,Z2908⟩⟩,⟨⟨Z644,(R (R Z4796 u12 12) u76 76),Z7190,Z644⟩,⟨(R (R Z1443 u76 76) u96 96),Z5277,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2243,Z5802,Z2243,Z2243⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6522,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z879,(R (R Z4900 u12 12) u76 76),(R Z7432 u116 116),Z879⟩,⟨(R u65 Z1694 65),Z5427,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2443 79),Z6018,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3498,(R Z6682 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,Z6855,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1107,(R (R Z5060 u84 84) u96 96),(R Z7617 u99 99),Z1107⟩,⟨Z1897,(R Z5593 u96 96),Z1897,Z1897⟩,⟨Z2758,Z6236,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z7016 u99 99),(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5170 u84 84),(R Z7810 u116 116),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),(R Z5691 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2959 121),Z6400,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z692,(R (R (R Z4828 u12 12) u76 76) u96 96),Z7254,Z692⟩,⟨Z1485,Z5309,Z1485,Z1485⟩,⟨Z2282,Z5837,Z2282,Z2282⟩,⟨Z3323,Z6560,Z3323,Z3323⟩⟩,⟨⟨Z917,Z4935,Z7474,Z917⟩,⟨Z1743,Z5453,Z1743,Z1743⟩,⟨(R u57 Z2518 57),Z6054,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,(R Z6724 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3805,Z6884,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5086 u84 84),(R Z7683 u116 116),(R u7 Z1135 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5614 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z6292,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z7066 u116 116),(R Z488 u76 76)⟩,⟨Z1347,(R Z5189 u84 84),(R Z7852 u116 116),Z1347⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5734 u112 112),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6432,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z4847 u12 12) u76 76),Z7302,(R u79 (R u71 Z746 71) 79)⟩,⟨Z1555,(R Z5350 u96 96),Z1555,Z1555⟩,⟨Z2330,Z5858,Z2330,Z2330⟩,⟨Z3380,(R Z6594 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z972,Z4962,Z7512,Z972⟩,⟨Z1763,(R Z5490 u112 112),Z1763,Z1763⟩,⟨(R (R Z2585 u54 54) u58 58),Z6092,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3596,Z6766,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R Z6799 u99 99),(R u65 Z23 65)⟩,⟨Z995,Z4997,(R Z7551 u99 99),Z995⟩,⟨Z1830,(R Z5525 u112 112),Z1830,Z1830⟩,⟨(R (R Z2665 u99 99) u123 123),Z6138,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩⟩,⟨⟨(R u7 Z305 7),Z3881,(R Z6915 u116 116),(R u7 Z305 7)⟩,⟨Z1207,(R (R (R Z5120 u84 84) u96 96) u112 112),(R Z7749 u99 99),Z1207⟩,⟨(R u7 Z1984 7),(R (R Z5636 u96 96) u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2873 u87 87),Z6338,(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z4771 u12 12) u76 76) u96 96),(R Z7116 u116 116),(R Z620 u15 15)⟩,⟨Z1395,(R Z5239 u96 96),Z1395,Z1395⟩,⟨Z2207,Z5777,Z2207,Z2207⟩,⟨(R u126 Z3209 126),(R Z6486 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4882 u12 12) u76 76),Z7405,(R u65 Z845 65)⟩,⟨(R u64 Z1615 64),Z5405,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2407,Z5990,Z2407,Z2407⟩,⟨Z3446,(R (R Z6646 u99 99) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R Z6827 u116 116),(R u65 Z62 65)⟩,⟨(R Z1074 u69 69),(R Z5037 u112 112),Z7592,(R Z1074 u69 69)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5570 u112 112),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2689,Z6196,Z2689,Z2689⟩⟩,⟨⟨Z387,Z4383,Z6949,Z387⟩,⟨(R u121 Z1274 121),(R Z5143 u84 84),(R (R Z7780 u99 99) u116 116),(R u121 Z1274 121)⟩,⟨Z2052,(R Z5652 u96 96),Z2052,Z2052⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6374 u99 99),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z654,(R (R (R Z4800 u12 12) u76 76) u96 96),Z7205,Z654⟩,⟨Z1447,(R Z5292 u112 112),Z1447,Z1447⟩,⟨Z2248,Z5815,Z2248,Z2248⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6532,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z895,(R (R Z4914 u84 84) u112 112),Z7444,Z895⟩,⟨(R Z1706 u99 99),(R Z5432 u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u64 Z2460 64),Z6028,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3505,(R Z6694 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3778,(R Z6861 u116 116),(R Z162 u12 12)⟩,⟨Z1114,(R Z5065 u84 84),(R Z7630 u116 116),Z1114⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5598 u96 96),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2767,Z6248,Z2767,Z2767⟩⟩,⟨⟨Z459,(R (R (R Z4738 u12 12) u76 76) u96 96),(R Z7021 u99 99),Z459⟩,⟨Z1317,(R (R Z5176 u84 84) u112 112),(R Z7820 u99 99),Z1317⟩,⟨(R u121 Z2115 121),Z5699,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),Z6408,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z699,(R (R (R Z4832 u12 12) u76 76) u96 96),(R Z7272 u99 99),Z699⟩,⟨Z1497,(R Z5314 u96 96),Z1497,Z1497⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5841 u112 112),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3328,Z6568,Z3328,Z3328⟩⟩,⟨⟨Z938,(R Z4939 u96 96),Z7490,Z938⟩,⟨Z1750,Z5463,Z1750,Z1750⟩,⟨(R u121 Z2541 121),Z6066,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,Z6735,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z265,Z3818,Z6888,Z265⟩,⟨(R u7 Z1143 7),(R Z5094 u84 84),(R Z7698 u99 99),(R u7 Z1143 7)⟩,⟨Z1954,(R (R Z5618 u96 96) u112 112),Z1954,Z1954⟩,⟨Z2827,Z6300,Z2827,Z2827⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R (R Z4755 u12 12) u76 76) u84 84) u96 96),Z7072,(R Z492 u76 76)⟩,⟨Z1361,(R Z5201 u112 112),Z1361,Z1361⟩,⟨Z2163,Z5738,Z2163,Z2163⟩,⟨(R u64 Z3090 64),(R Z6444 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4856 u12 12) u76 76),(R Z7318 u116 116),(R u79 Z754 79)⟩,⟨Z1564,Z5359,Z1564,Z1564⟩,⟨Z2339,Z5867,Z2339,Z2339⟩,⟨Z3386,(R Z6604 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z976,Z4967,Z7517,Z976⟩,⟨Z1788,Z5502,Z1788,Z1788⟩,⟨(R Z2608 u116 116),Z6100,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3613,Z6779,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38406 ok38406)
