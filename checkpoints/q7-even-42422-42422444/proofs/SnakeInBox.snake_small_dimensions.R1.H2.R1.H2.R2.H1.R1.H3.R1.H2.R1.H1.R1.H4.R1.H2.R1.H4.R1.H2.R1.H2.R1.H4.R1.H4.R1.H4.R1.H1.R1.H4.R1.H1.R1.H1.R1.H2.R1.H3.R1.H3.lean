import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s28569 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 1080958476085624876) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 1103466580496564236) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 8781541992974418231352) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552966797) (lf 774702701744422923) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 9150611980239078457396) (lf 26941055082509) (lf 26941055082509)) (node (lf 99739700883462732043010058) (lf 1103490773510832196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175177957)) (node (node (lf 117110136283283) (lf 6641530511643681980440) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 963880277192015936) (lf 12148170915) (lf 12148170915)) (node (lf 1080977173958426768) (lf 8191048000041778364428) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 1117028512710705334)) (node (node (lf 18143888187405) (lf 8412679151501408124952) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614280857) (lf 9150539935839179931724) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426767385) (lf 792721501253402656) (lf 66526426767385) (lf 66526426767385)) (lf 3244315))) (node (node (node (lf 106663500726404) (lf 3490133) (lf 106663500726404) (lf 106663500726404)) (node (lf 12148056197) (lf 8486529189186280128556) (lf 12148056197) (lf 12148056197)) (node (lf 125908377247941) (lf 134700107235348) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 891820484265033796) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 85770362912779) (lf 1695919) (lf 1695919)) (node (lf 130303739076749) (lf 963870381587300406) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980293) (lf 5460866824533992112136) (lf 13758980293) (lf 13758980293)) (lf 132507192058031)) (node (node (lf 12282175635) (lf 6862999526919656341528) (lf 12282175635) (lf 12282175635)) (node (lf 103915996995749) (lf 1080980466318344256) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698602707) (lf 882782498684698636) (lf 14698602707) (lf 14698602707)) (lf 1941693)) (node (node (lf 121506840682637) (lf 1080947481909264408) (lf 121506840682637) (lf 121506840682637)) (node (lf 855786745484361882) (lf 1008922873220038740) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867210) (lf 828752497295687716) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 7822257255745224917044) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821732469624815622) (lf 1103490771363348516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1108012517094375590)) (node (node (lf 11879587985) (lf 1026920777309929483) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 9150548930943806783542) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 7231979435594699227144) (lf 7449731147) (lf 7449731147)) (lf 1666396739890462770)) (node (node (lf 48930482233353) (lf 837753097870065688) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819308727) (lf 1080990361923141696) (lf 12819308727) (lf 12819308727)) (node (lf 1098999269653364884) (lf 828743701202665492) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3187075)) (node (node (lf 18144022470681) (lf 900805692213428252) (lf 18144022470681) (lf 18144022470681)) (node (lf 96111964126363120197550110) (lf 9150593986731289870426) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034775) (lf 8191183122324250886182) (lf 53332690034775) (lf 53332690034775)) (lf 3309873))) (node (node (node (lf 10268844169) (lf 3482023) (lf 10268844169) (lf 10268844169)) (node (lf 101166211170440) (lf 9150485879449511854132) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259987013) (lf 1103483075587145776) (lf 57729259987013) (lf 57729259987013)) (lf 16040960203)) (node (node (lf 29138736029715) (lf 136347495432199) (lf 29138736029715) (lf 29138736029715)) (node (lf 11216124826914795126800) (lf 1026922976333267002) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174932173) (lf 6493920523659648335884) (lf 16174932173) (lf 16174932173)) (lf 8523817079)) (node (node (lf 50031738740763) (lf 8412616101106624823320) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136281) (lf 9150548940839411433544) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106603545) (lf 6789149501329412243482) (lf 48934106603545) (lf 48934106603545)) (lf 3244301)) (node (node (lf 88521156264080) (lf 8265105201110486532124) (lf 88521156264080) (lf 88521156264080)) (node (lf 1597507) (lf 1103458883646619656) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 7305766433879904206896) (lf 1843297) (lf 1843297)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3490121) (lf 286731) (lf 286731)) (node (lf 55528894275619) (lf 8412616112101741101100) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926090784102505085681668) (lf 1103478675124649996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 101162049798200) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918828892453732493) (lf 954846689523597323) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390292645) (lf 9150666023434607001652) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 1103512763743715396) (lf 13893214411) (lf 13893214411)) (lf 15906676909)) (node (node (lf 99516071190661) (lf 7822122132363240767512) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 1080973869248479296) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 7305649320498383061004) (lf 1728595) (lf 1728595)) (lf 8120901689)) (node (node (lf 1279038238836817932) (lf 8486484142194890063896) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576050203) (lf 8855473095452583051340) (lf 34638576050203) (lf 34638576050203)) (node (lf 103972048106303450790821912) (lf 7231979448788838760480) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3490077))) (node (node (node (lf 2483101701) (lf 3211609) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 1116987274044571692) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167502018) (lf 1103478676466827296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 909835982286176326) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731789) (lf 94566456066059) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486540) (lf 1035927976698970166) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849541) (lf 7453178234893030866952) (lf 121509793849541) (lf 121509793849541)) (lf 1974385)) (node (node (lf 12215058578) (lf 7822230218754297856024) (lf 12215058578) (lf 12215058578)) (node (lf 103915996881045) (lf 1080981565829988416) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569875) (lf 999876089399148556) (lf 14698569875) (lf 14698569875)) (lf 69826438225983)) (node (node (lf 8117288054694580748428) (lf 810733699129049116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685058221) (lf 8855473099850629562452) (lf 12685058221) (lf 12685058221)) (node (lf 15101305051) (lf 909817290588504100) (lf 15101305051) (lf 15101305051)) (lf 3162411))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (node (lf 12416508069) (lf 918833285130879028) (lf 12416508069) (lf 12416508069)) (node (lf 127007083520195) (lf 1103486373450989606) (lf 127007083520195) (lf 127007083520195)) (lf 57731273498697)) (node (node (lf 1812111379) (lf 900822184887795723) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 9150611981338590085174) (lf 16040468655) (lf 16040468655)) (node (lf 1695947) (lf 882780299661443080) (lf 1695947) (lf 1695947)) (lf 2007219)) (node (node (lf 10268876937) (lf 918817891968090136) (lf 10268876937) (lf 10268876937)) (node (lf 12282388647) (lf 131949851967552) (lf 12282388647) (lf 12282388647)) (node (lf 1761367) (lf 855765300040679444) (lf 1761367) (lf 1761367)) (lf 3260675)) (node (node (lf 53328528777241) (lf 7822320292945868685340) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015844192430) (lf 9150621011627589025888) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825364451415) (lf 1071947978161979430) (lf 69825364451415) (lf 69825364451415)) (lf 3473717))) (node (node (node (lf 106507) (lf 3506547) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 7896161325630509187124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 134701986414640) (lf 57729259986953) (lf 57729259986953)) (lf 16040878251)) (node (node (lf 29139004497941) (lf 954873077803057159) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686383) (lf 102263037624378) (lf 16174686383) (lf 16174686383)) (node (lf 15101173961) (lf 7305577262904345001996) (lf 15101173961) (lf 15101173961)) (lf 8523800679)) (node (node (lf 102814874558611) (lf 900803496814116888) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524816023577) (lf 981894678385999944) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526426882121) (lf 828746999737548826) (lf 66526426882121) (lf 66526426882121)) (lf 3162383)) (node (node (lf 123156108083344) (lf 9150611967044938924060) (lf 123156108083344) (lf 123156108083344)) (node (lf 13356277955) (lf 1103473177297993736) (lf 13356277955) (lf 13356277955)) (node (lf 15101321437) (lf 909823887658270768) (lf 15101321437) (lf 15101321437)) (lf 3309887)))) (node (node (node (node (lf 548899) (lf 3440973) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 9150503889449974857772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571876035) (lf 134699570495500) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603338648727093284) (lf 7305793463174249873470) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 647185) (lf 83571339624459) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 7822257256844736544822) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 1103512763877933126) (lf 14698537163) (lf 14698537163)) (lf 13503521126143398363182)) (node (node (lf 117108525670533) (lf 7379472332187444281368) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 1080976068271767616) (lf 1482805) (lf 1482805)) (node (lf 5839151171) (lf 765688908372852748) (lf 5839151171) (lf 5839151171)) (lf 136905708437688)) (node (node (lf 103914654638235) (lf 9150593950447406153752) (lf 103914654638235) (lf 103914654638235)) (node (lf 105016045559963) (lf 8265105231896812109908) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558297154224275530) (lf 891800693055733792) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244321))) (node (node (node (lf 4630618117) (lf 3440987) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 7896026217641687826484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 1103492970118201376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 1071967769371279434) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288604689) (lf 900818886352863243) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 7822320307239519846454) (lf 3288719399) (lf 3288719399)) (node (lf 13758931085) (lf 765686709349597192) (lf 13758931085) (lf 13758931085)) (lf 16175177905)) (node (node (lf 14362787986) (lf 8855247886883911794712) (lf 14362787986) (lf 14362787986)) (node (lf 9002857884217955877012) (lf 119855223881792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531272257522516036) (lf 7453178241490100633620) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1040449)) (node (node (lf 8117414157133615890572) (lf 8855247889082935050268) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564735) (lf 1117009264277127252) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 6789194543922755797030) (lf 15101305045) (lf 15101305045)) (lf 3440941))) (node (node (node (lf 581639) (lf 3178857) (lf 581639) (lf 581639)) (node (lf 12416508041) (lf 1008905279020466228) (lf 12416508041) (lf 12416508041)) (node (lf 127008023109831) (lf 134701315325990) (lf 127008023109831) (lf 127008023109831)) (lf 66528037642341)) (node (node (lf 14161191059) (lf 112155286831115) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 1035927978309894198) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 909801897425715208) (lf 13893198023) (lf 13893198023)) (lf 1859795)) (node (node (lf 12416393353) (lf 1026904284635594776) (lf 12416393353) (lf 12416393353)) (node (lf 16577388711) (lf 7896161336625625464904) (lf 16577388711) (lf 16577388711)) (node (lf 14430134471) (lf 909808494495481876) (lf 14430134471) (lf 14430134471)) (lf 3178761)) (node (node (lf 87045020344130017658339344) (lf 900805695837372444) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105015844192430) (lf 9150621013826612281444) (lf 105015844192430) (lf 105015844192430)) (node (lf 105785658223678075989245982) (lf 882798991359115306) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3408183))) (node (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 8855392017465150701620) (lf 11611234467) (lf 11611234467)) (node (lf 57730333745161) (lf 134702523154488) (lf 57730333745161) (lf 57730333745161)) (lf 130857723248810)) (node (node (lf 46732801122309) (lf 117656200593419) (lf 46732801122309) (lf 46732801122309)) (node (lf 16174686353) (lf 954865384040333370) (lf 16174686353) (lf 16174686353)) (node (lf 15101173905) (lf 666609717644263436) (lf 15101173905) (lf 15101173905)) (lf 7986798647)) (node (node (lf 119857237680274) (lf 8043735262827291246616) (lf 119857237680274) (lf 119857237680274)) (node (lf 12416639157) (lf 8855464086054305038408) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769429) (lf 882790195266093082) (lf 66526963769429) (lf 66526963769429)) (lf 3293455)) (node (node (lf 2886000675) (lf 9150395803058917769260) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1103486371437723656) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 7231979461982978293816) (lf 6913040483) (lf 6913040483)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 9150539918246993887276) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747322053) (lf 1103483073708097556) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820260004) (lf 909831584239665214) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 647215) (lf 900805692213133323) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 9150422830154240180278) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 16442523736) (lf 42336231399437) (lf 42336231399437)) (lf 16175194343)) (node (node (lf 7822230220957885309074) (lf 8412490000317058220056) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1387139475112869908) (lf 981901273039798336) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430150867) (lf 7231979437793722482700) (lf 14430150867) (lf 14430150867)) (lf 2007277)) (node (node (lf 88521223348365) (lf 9150611964845915668504) (lf 88521223348365) (lf 88521223348365)) (node (lf 855787295844221098) (lf 981901275455766612) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350219) (lf 1071944679627096096) (lf 122610379350219) (lf 122610379350219)) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3162463) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 8855256909476329340980) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 1103512761327796256) (lf 56630687899719) (lf 56630687899719)) (lf 135805189808295)) (node (node (lf 1187981) (lf 98964502642699) (lf 1187981) (lf 1187981)) (node (lf 4228243499) (lf 9150503894947532996662) (lf 4228243499) (lf 4228243499)) (node (lf 8707854107422429315212) (lf 828737104132898824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974899)) (node (node (lf 31337759285257) (lf 819738699360550936) (lf 31337759285257) (lf 31337759285257)) (node (lf 11437512784544570728498) (lf 1035953265466703936) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 121510330785941) (lf 738671708655091732) (lf 121510330785941) (lf 121510330785941)) (lf 925793)) (node (node (lf 4228112411) (lf 9150404801462079504412) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956063) (lf 9150593984532266614870) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832803997) (lf 7231952430489609371686) (lf 14832803997) (lf 14832803997)) (lf 3178801))) (node (node (node (lf 9740205138888510980100) (lf 3162479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589961) (lf 98964502741044) (lf 12416589961) (lf 12416589961)) (node (lf 1035945575865450695) (lf 1103489672254357546) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 13282160193960349040712)) (node (node (lf 12013756563) (lf 123151745286155) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 900822184887844922) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 5903624713299868942348) (lf 16040714439) (lf 16040714439)) (lf 2040053)) (node (node (lf 1269787) (lf 7527172385566955733016) (lf 1269787) (lf 1269787)) (node (lf 31339772813337) (lf 9150539933640156676168) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951430) (lf 1071938082557460500) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3293449)) (node (node (lf 88521223381137) (lf 8412670146501176623132) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362592305) (lf 1117018060370149476) (lf 4362592305) (lf 4362592305)) (node (lf 123160269373654) (lf 93465468403754) (lf 123160269373654) (lf 123160269373654)) (lf 3359035))) (node (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 9150566944242804670516) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 1103489673596534846) (lf 13490512009) (lf 13490512009)) (lf 1974509)) (node (node (lf 99516071190675) (lf 126452293746699) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959857203) (lf 1026922978078392378) (lf 3959857203) (lf 3959857203)) (node (lf 16174882961) (lf 6493947545257412608012) (lf 16174882961) (lf 16174882961)) (lf 16712130743)) (node (node (lf 1286173) (lf 9150539907251877609496) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 9150666034429723279432) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865689) (lf 738678305724858400) (lf 66526426865689) (lf 66526426865689)) (lf 3227925)) (node (node (lf 15235063971) (lf 9150422824656682041388) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 1103503963624030216) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 882806687940509752) (lf 15369789635) (lf 15369789635)) (lf 3260741))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1116987273641459756) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 1103469879031496716) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859779) (lf 909828285704781880) (lf 1859779) (lf 1859779))) (node (node (lf 774704907479523460) (lf 819738698689216523) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1351106279510458404) (lf 1026919679543509044) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12175202411205714526218) (lf 134703328460868) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16175177933)) (node (node (lf 86321931657349) (lf 6862891440528599253016) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170899) (lf 981894675969933376) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069697327248) (lf 693631315408535564) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 2039929)) (node (node (lf 10477894764999764770828) (lf 9150548914451132366872) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16711622809) (lf 9150593979034708475980) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297584173128) (lf 7305739403486046912544) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3277083))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 9150611975841031946284) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289221) (lf 134700107366420) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 891820485338775620) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 13825851536) (lf 810742494416699403) (lf 13825851536) (lf 13825851536)) (node (lf 6936768500368374268044) (lf 981884780365217846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832738507) (lf 630578720528236552) (lf 14832738507) (lf 14832738507)) (lf 16040911055)) (node (node (lf 14429659283) (lf 810731500105793560) (lf 14429659283) (lf 14429659283)) (node (lf 99517816152213) (lf 1117009263874179136) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 891789697939456012) (lf 14430134467) (lf 14430134467)) (lf 1810621)) (node (node (lf 103914386137229) (lf 1116976278928293912) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107381) (lf 8486529211176512684116) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867162) (lf 828752498369429540) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260711))) (node (node (node (lf 11074117765) (lf 3375461) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 9150422829054728552500) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768226848774) (lf 134701180977188) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1108016365720617126)) (node (node (lf 1319057) (lf 1080963973643681803) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 963870384271835190) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 7305766411889671651336) (lf 6375989319) (lf 6375989319)) (lf 2023669)) (node (node (lf 48932092911641) (lf 7822257240352062128152) (lf 48932092911641) (lf 48932092911641)) (node (lf 12416639143) (lf 1117019159478976576) (lf 12416639143) (lf 12416639143)) (node (lf 1098995421161226388) (lf 828743702276407316) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195139)) (node (node (lf 35736342749213) (lf 954848888547180572) (lf 35736342749213) (lf 35736342749213)) (node (lf 96114251527134608588390430) (lf 1117012562812010586) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701915) (lf 828753597881057318) (lf 69825498701915) (lf 69825498701915)) (lf 3375413))) (node (node (node (lf 13490069641) (lf 3359091) (lf 13490069641) (lf 13490069641)) (node (lf 101166882275464) (lf 900818889976905780) (lf 101166882275464) (lf 101166882275464)) (node (lf 40136939708425) (lf 1103489672657010736) (lf 40136939708425) (lf 40136939708425)) (lf 16040960171)) (node (node (lf 29139004465171) (lf 136347495432203) (lf 29139004465171) (lf 29139004465171)) (node (lf 11216124835161333678096) (lf 1035930175722225722) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101190345) (lf 6789068428839538032652) (lf 15101190345) (lf 15101190345)) (lf 8121147495)) (node (node (lf 85231410240267290920763402) (lf 8486403077401597247512) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35737953542169) (lf 963880279876485192) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348809) (lf 765696604954247194) (lf 53332287348809) (lf 53332287348809)) (lf 3260685)) (node (node (lf 1008894837687255184) (lf 9150548916650155622428) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 4765294659) (lf 1103463281693196296) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 855780692129726512) (lf 53332690018337) (lf 53332690018337)) (lf 3162431)))) (node (node (node (node (lf 548875) (lf 3162443) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 8486403088396713525292) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1103489670241091596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339076) (lf 1071957873766629432) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 918828892453707908) (lf 1008889885857349643) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915728511147) (lf 1080962875072053300) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980291) (lf 134703462678598) (lf 13758980291) (lf 13758980291)) (lf 15906480301)) (node (node (lf 117108257235077) (lf 8412417942723020161048) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824099) (lf 1117002666804314176) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 738667310608580620) (lf 5839167571) (lf 5839167571)) (lf 66527500640313)) (node (node (lf 1279039888305586188) (lf 981868290106933272) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814629418) (lf 9150621000632472748108) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103972048137830297449857048) (lf 7305766425083811184672) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3227993) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 819754092523339828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 1103483074513403936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798918) (lf 108858631192646) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473613) (lf 819754091852234763) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 1080963973643763766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 693629115311538184) (lf 112713566560397) (lf 112713566560397)) (lf 62129856913457)) (node (node (lf 14362542226) (lf 8043591147639215128600) (lf 14362542226) (lf 14362542226)) (node (lf 9002857885867424759972) (lf 1117010363385823296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 76972793987084) (lf 1744981) (lf 1744981)) (lf 1040505)) (node (node (lf 8117414157133615939732) (lf 7379508363183486566428) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685058205) (lf 9150621005030519259220) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 999889283538681892) (lf 14832853205) (lf 14832853205)) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3506533) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 954862082686713908) (lf 11208532105) (lf 11208532105)) (node (lf 118211393167559) (lf 1103490771497566246) (lf 118211393167559) (lf 118211393167559)) (lf 66528037642343)) (node (node (lf 1220755) (lf 954865381221548043) (lf 1220755) (lf 1220755)) (node (lf 11745452199) (lf 1026920779055136822) (lf 11745452199) (lf 11745452199)) (node (lf 1695943) (lf 882780300735184904) (lf 1695943) (lf 1695943)) (lf 2023651)) (node (node (lf 12416393365) (lf 954846689523925016) (lf 12416393365) (lf 12416393365)) (node (lf 12819292327) (lf 136347898544192) (lf 12819292327) (lf 12819292327)) (node (lf 52232775721031) (lf 882786896731209748) (lf 52232775721031) (lf 52232775721031)) (lf 3293443)) (node (node (lf 53328528777233) (lf 8043681221830785957916) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819316918) (lf 9150666047623862812768) (lf 12819316918) (lf 12819316918)) (node (lf 69825364451407) (lf 792726998811541546) (lf 69825364451407) (lf 69825364451407)) (lf 3506485))) (node (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 10994466657705893576714) (lf 8043735278220454035508) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57730333745221) (lf 1103486374658949176) (lf 57730333745221) (lf 57730333745221)) (lf 16040681643)) (node (node (lf 46731190542357) (lf 1080976068271767563) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 7822338323837052616762) (lf 11879686289) (lf 11879686289)) (node (lf 16174915785) (lf 7453151215494289850380) (lf 16174915785) (lf 16174915785)) (lf 8523800663)) (node (node (lf 120407060603027) (lf 7822338305145354944536) (lf 120407060603027) (lf 120407060603027)) (node (lf 11511056563710617616408) (lf 9150593976835685220424) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 48934106505241) (lf 828747000811290650) (lf 48934106505241) (lf 48934106505241)) (lf 3211535)) (node (node (lf 1335331) (lf 9150620974244193681436) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1103475376321282056) (lf 13624713411) (lf 13624713411)) (node (lf 15101321377) (lf 999895880608448560) (lf 15101321377) (lf 15101321377)) (lf 3326271)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 918828890439909420) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289283) (lf 1103469879568367636) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 882809986475393086) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253963) (lf 774704900767711243) (lf 253963) (lf 253963)) (node (lf 103915460059277) (lf 7896044233139708969014) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504387) (lf 134703731114058) (lf 14698504387) (lf 14698504387)) (lf 13503584177088541343790)) (node (node (lf 117110136283269) (lf 7822194189957278826520) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638579237) (lf 1117004865827602496) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839151123) (lf 792710506137124876) (lf 5839151123) (lf 5839151123)) (lf 136905708437688)) (node (node (lf 86322065875085) (lf 1008889887871205400) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276715) (lf 8412679184486756958292) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224275482) (lf 891800694129475616) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277089))) (node (node (node (lf 2483200005) (lf 3473755) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 8043600170231632674868) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412670172896167501956) (lf 134700912541728) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805726941383) (lf 130849266532440) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731940489) (lf 918833285130780683) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 8265042165009354391606) (lf 4228259887) (lf 4228259887)) (node (lf 14832738445) (lf 792708307113869320) (lf 14832738445) (lf 14832738445)) (lf 132507124990128)) (node (node (lf 1253401) (lf 9150395792063801491480) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 1080987063388209216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1531272257522515988) (lf 693635712381304852) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 991345)) (node (node (lf 2214846491) (lf 9150395794262824747036) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244535) (lf 8486484176279750525014) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 792724799788285990) (lf 15101305037) (lf 15101305037)) (lf 3457325))) (node (node (node (lf 1122313) (lf 3228009) (lf 1122313) (lf 1122313)) (node (lf 12416589989) (lf 1035926877187342388) (lf 12416589989) (lf 12416589989)) (node (lf 963883583378350274) (lf 1103512761730449446) (lf 963883583378350274) (lf 963883583378350274)) (lf 62129454227529)) (node (node (lf 1269907) (lf 116553870213131) (lf 1269907) (lf 1269907)) (node (lf 16040452263) (lf 9150666024534118629430) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 999873890375893000) (lf 14966972619) (lf 14966972619)) (lf 1859763)) (node (node (lf 88520954912905) (lf 1035911484024553496) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 8265096218100487585864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038151) (lf 999880487445659668) (lf 14967038151) (lf 14967038151)) (lf 3211529)) (node (node (lf 87046200935750735069642768) (lf 7896161312436369653788) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356228145) (lf 1035953267077333092) (lf 35738356228145) (lf 35738356228145)) (node (lf 123710025195735) (lf 891806190613872682) (lf 123710025195735) (lf 123710025195735)) (lf 3424567))) (node (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550774955) (lf 9150539922645040398388) (lf 12550774955) (lf 12550774955)) (node (lf 12101532535098123534404) (lf 1103503966845255736) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 130857723052202)) (node (node (lf 83417800140907063963435012) (lf 119855223881739) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026328720) (lf 9150548933142830039098) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174915729) (lf 8781316788803793485836) (lf 16174915729) (lf 16174915729)) (lf 7986667575)) (node (node (lf 119859250954395) (lf 8265096191712208519192) (lf 119859250954395) (lf 119859250954395)) (node (lf 101717107974297) (lf 9150611991234194735176) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332377) (lf 891797394520850458) (lf 53332287332377) (lf 53332287332377)) (lf 3326223)) (node (node (lf 11208532131) (lf 810742499382820908) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1103489669972656136) (lf 14161600707) (lf 14161600707)) (node (lf 6778806339) (lf 7305766438277950718008) (lf 6778806339) (lf 6778806339)) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 954857687458938924) (lf 12148121765) (lf 12148121765)) (node (lf 125908377215173) (lf 1103486372243030036) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099004218327990436) (lf 999903577189843006) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81605370723245044590002182) (lf 1008892084880637963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 900819985864589366) (lf 103915728511117) (lf 103915728511117)) (node (lf 182524098199620) (lf 134706147213400) (lf 182524098199620) (lf 182524098199620)) (lf 16175194319)) (node (node (lf 7822230218758660702340) (lf 9150359763266782461976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387137825643986964) (lf 1008922871206674496) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698586323) (lf 855760900920426508) (lf 14698586323) (lf 14698586323)) (lf 2007261)) (node (node (lf 103914654638229) (lf 8855473066865280729112) (lf 103914654638229) (lf 103914654638229)) (node (lf 855787295844221082) (lf 8412724220483030745172) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733373595) (lf 6789149506826970382372) (lf 121510733373595) (lf 121510733373595)) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3211615) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 9150404814656219037748) (lf 12282355879) (lf 12282355879)) (node (lf 56630687948871) (lf 1103475378200330276) (lf 56630687948871) (lf 56630687948871)) (lf 1108016365720846534)) (node (node (lf 10805715081) (lf 100059853537291) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 8265096208204882935862) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 8191183105831576469512) (lf 1695823) (lf 1695823)) (lf 811091)) (node (node (lf 48929945329673) (lf 8412535036313332006936) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512781245968695334) (lf 1080989262411497536) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 117112149942421) (lf 6789149498030877360148) (lf 117112149942421) (lf 117112149942421)) (lf 925761)) (node (node (lf 6375596059) (lf 819740902544556060) (lf 6375596059) (lf 6375596059)) (node (lf 34638576148527) (lf 9150611998930776129622) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832738461) (lf 7305739406784581795878) (lf 14832738461) (lf 14832738461)) (lf 3211569))) (node (node (node (lf 9740205143286557491204) (lf 3285391) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099600830600) (lf 7822320306140008218676) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035945575865442498) (lf 1103490771766001706) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13282196222757368004680)) (node (node (lf 14161240211) (lf 125351036977163) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 954865381221597242) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 6051198665889813790732) (lf 16040845519) (lf 16040845519)) (lf 2007269)) (node (node (lf 32437673631771) (lf 7822320290746845429784) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524279136309) (lf 954873080621727816) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348821) (lf 7453205266386399789082) (lf 53332287348821) (lf 53332287348821)) (lf 3326217)) (node (node (lf 123705863938201) (lf 8855392004271011168284) (lf 123705863938201) (lf 123705863938201)) (node (lf 35737953509409) (lf 9150666050922397696102) (lf 35737953509409) (lf 35737953509409)) (node (lf 123160269373646) (lf 1071950177185234986) (lf 123160269373646) (lf 123160269373646)) (lf 3440955))) (node (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131685) (lf 981883683269722164) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490495625) (lf 1103490773108179006) (lf 13490495625) (lf 13490495625)) (lf 1941733)) (node (node (lf 117108257235091) (lf 131949851967499) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959873587) (lf 1035930177333149754) (lf 3959873587) (lf 3959873587)) (node (lf 16175079569) (lf 7010456379322219577356) (lf 16175079569) (lf 16175079569)) (lf 16577781975)) (node (node (lf 18143888236565) (lf 954846692342661144) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614297241) (lf 1080973870188331080) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526963769417) (lf 6789149504627947126816) (lf 66526963769417) (lf 66526963769417)) (lf 3277077)) (node (node (lf 11476983971) (lf 900814488306450476) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 134699302060040) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 8781532985775163473976) (lf 15369789603) (lf 15369789603)) (lf 3342661))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 94566456229932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 1103472078054785036) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859747) (lf 909828286778523704) (lf 1859747) (lf 1859747))) (node (node (lf 918820095555379332) (lf 837753097467133963) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1351106279510458380) (lf 9150620987438333214772) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12175256455500821782538) (lf 1103503967650562116) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16175177901)) (node (node (lf 99516339658901) (lf 702645109048705048) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550856883) (lf 1008916274136809536) (lf 12550856883) (lf 12550856883)) (node (lf 1080987069697294480) (lf 8781343810401557757964) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 8121032793)) (node (node (lf 1279039888305635348) (lf 963853891597418520) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1116994424628740248) (lf 8486529206778466173004) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 103971162662587912732344344) (lf 828750298272432160) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3375389))) (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 9150620983040286703660) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311429) (lf 1103469879971020826) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 107759119564868) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187857) (lf 819749693805658123) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 1008906378532094006) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906480331) (lf 666607517547266056) (lf 15906480331) (lf 15906480331)) (lf 16040911023)) (node (node (lf 14429905049) (lf 7379508360984463310872) (lf 14429905049) (lf 14429905049)) (node (lf 103916265447573) (lf 116556688949312) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 891789699013197836) (lf 14430134419) (lf 14430134419)) (lf 134156258083004)) (node (node (lf 121506572181645) (lf 7379472334386467536924) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107373) (lf 8855464092651374805076) (lf 12685107373) (lf 12685107373)) (node (lf 990912328639266970) (lf 855774095059959844) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652258) (lf 837768495193604148) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217821735768159698950) (lf 134701181108260) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129454243941)) (node (node (lf 1450129) (lf 100064014286859) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 9150566945342316298294) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 855758701897170952) (lf 7449731143) (lf 7449731143)) (lf 2007267)) (node (node (lf 48932092846089) (lf 837753102030815256) (lf 48932092846089) (lf 48932092846089)) (node (lf 16577405111) (lf 126452293746752) (lf 16577405111) (lf 16577405111)) (node (lf 9003002017000365523092) (lf 7231979442191768993812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227907)) (node (node (lf 18143888220177) (lf 1116978477548437532) (lf 18143888220177) (lf 18143888220177)) (node (lf 96114251522628260181950494) (lf 8486529217773582450784) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701911) (lf 8781478932684030279718) (lf 69825498701911) (lf 69825498701911)) (lf 3391797))) (node (node (node (lf 13490135177) (lf 3391859) (lf 13490135177) (lf 13490135177)) (node (lf 101166882259080) (lf 9150503893848021368884) (lf 101166882259080) (lf 101166882259080)) (node (lf 57730333745223) (lf 134701986283568) (lf 57730333745223) (lf 57730333745223)) (lf 15906463915)) (node (node (lf 46731190509587) (lf 8456241159) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702701) (lf 1080966172667019322) (lf 11879702701) (lf 11879702701)) (node (lf 16174932169) (lf 7010429357724455305228) (lf 16174932169) (lf 16174932169)) (lf 8121147479)) (node (node (lf 85232590831888008332066826) (lf 8855337958876459368472) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524816023605) (lf 8265123239698251857992) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769431) (lf 792718202718519322) (lf 66526963769431) (lf 66526963769431)) (lf 3293453)) (node (node (lf 123156108116120) (lf 8486484144393913319452) (lf 123156108116120) (lf 123156108116120)) (node (lf 5033730115) (lf 1103469878763061256) (lf 5033730115) (lf 5033730115)) (node (lf 6510338081) (lf 882802289893998640) (lf 6510338081) (lf 6510338081)) (lf 3244351)))) (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (node (lf 55528894275589) (lf 9150485875051465343020) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681115941660810297348) (lf 1103490769752735756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603338648727339044) (lf 999900279326097464) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 253969) (lf 1026904284635267083) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 1116991672091082804) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698520779) (lf 1103503967784779846) (lf 14698520779) (lf 14698520779)) (lf 1957999)) (node (node (lf 117110136316053) (lf 9150287705672744402968) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824083) (lf 109959619084352) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 6789149493632830849036) (lf 6107603027) (lf 6107603027)) (lf 13872496543862660726840)) (node (node (lf 88521223397525) (lf 8412724187497681911832) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414164371814629402) (lf 9150666036628746534988) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 855771896036704288) (lf 1794139) (lf 1794139)) (lf 3178785))) (node (node (node (lf 1409392645) (lf 3277145) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 7527091336166825705524) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 1103486373048336416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 1071965570348023878) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731785) (lf 837768490630152203) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 1116992771199598646) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 720650713075810312) (lf 14832738501) (lf 14832738501)) (lf 7584161841)) (node (node (lf 117659959230610) (lf 8264952076524132401176) (lf 117659959230610) (lf 117659959230610)) (node (lf 9002857885867424759956) (lf 117656200593472) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369429) (lf 1071933684510818316) (lf 48933972369429) (lf 48933972369429)) (lf 1040497)) (node (node (lf 8117414157133615939724) (lf 8043591149838238384156) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 9150666041026793046100) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 1071946878650351652) (lf 14832853197) (lf 14832853197)) (lf 3244331))) (node (node (node (lf 73735) (lf 3539301) (lf 73735) (lf 73735)) (node (lf 12416589991) (lf 963869282075672628) (lf 12416589991) (lf 12416589991)) (node (lf 127008023060679) (lf 134701315194918) (lf 127008023060679) (lf 127008023060679)) (lf 62129454243913)) (node (node (lf 10403094675) (lf 963872580610506763) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 8855473083357955145782) (lf 12819226795) (lf 12819226795)) (node (lf 1827023) (lf 891787498916200456) (lf 1827023) (lf 1827023)) (lf 2023635)) (node (node (lf 10805780617) (lf 963853888912883736) (lf 10805780617) (lf 10805780617)) (node (lf 135802505322663) (lf 8486421118188385828936) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 882786897804951572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3318163)) (node (node (lf 53330676293661) (lf 8265042150715703230492) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819316910) (lf 1117015861346893920) (lf 12819316910) (lf 12819316910)) (node (lf 105784551419033653416149022) (lf 828755795830571050) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522869))) (node (node (node (lf 352267) (lf 3375481) (lf 352267) (lf 352267)) (node (lf 10994520702000933650442) (lf 8265096207105371308084) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933166948361) (lf 1103489673193881656) (lf 48933166948361) (lf 48933166948361)) (lf 15235375275)) (node (node (lf 46732801155093) (lf 963886874261880843) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 9150503897146556252218) (lf 16174686381) (lf 16174686381)) (node (lf 13758963857) (lf 666609716570521612) (lf 13758963857) (lf 13758963857)) (lf 8523800631)) (node (node (lf 120409073885339) (lf 9150503878454858579992) (lf 120409073885339) (lf 120409073885339)) (node (lf 11511308765289750364184) (lf 1008916276150272072) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 66526426882073) (lf 7231979445490303877146) (lf 66526426882073) (lf 66526426882073)) (lf 3244303)) (node (node (lf 2617548835) (lf 9150666010240467468316) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1103478674856214536) (lf 14161584323) (lf 14161584323)) (node (lf 15101304993) (lf 96764003287088) (lf 15101304993) (lf 15101304993)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 7896161321232462676012) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311491) (lf 1103472078591655956) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 882809987549134910) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385055) (lf 810733698323546123) (lf 385055) (lf 385055)) (node (lf 130303739125901) (lf 8412553067204515938358) (lf 130303739125901) (lf 130303739125901)) (node (lf 981897982156300482) (lf 1103503968053215306) (lf 981897982156300482) (lf 981897982156300482)) (lf 110621361578709332299202606)) (node (node (lf 6641530511650192507012) (lf 7895981166252251250712) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 112158642372672) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586627) (lf 828739303156154380) (lf 6107586627) (lf 6107586627)) (lf 136905708437688)) (node (node (lf 103914386186389) (lf 8486529178191163850776) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911211163) (lf 9150548947436481200212) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 909815091565248544) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293473))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 8264961099116549947444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 1103503965234642976) (lf 1630279) (lf 1630279)) (lf 135805726941351)) (node (node (lf 10805715085) (lf 1026919677798285323) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 9150485880549023481910) (lf 7449485359) (lf 7449485359)) (node (lf 15906480269) (lf 7305739390291907379208) (lf 15906480269) (lf 15906480269)) (lf 974947)) (node (node (lf 18143619751945) (lf 810731504266543128) (lf 18143619751945) (lf 18143619751945)) (node (lf 1499191) (lf 1117015860944044096) (lf 1499191) (lf 1499191)) (node (lf 1531270608053633044) (lf 7010483405318030360596) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 991329)) (node (node (lf 4228128799) (lf 810733703289798684) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956091) (lf 9150566962934502342742) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101304989) (lf 8781442903887011250214) (lf 15101304989) (lf 15101304989)) (lf 3506477))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 1080962874132135988) (lf 11879620745) (lf 11879620745)) (node (lf 1035941177416278210) (lf 1103478677137915946) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 66527500738633)) (node (node (lf 1466515) (lf 117653516058635) (lf 1466515) (lf 1466515)) (node (lf 16040583343) (lf 1080963974583681078) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 74773770731528) (lf 16040714443) (lf 16040714443)) (lf 1728691)) (node (node (lf 101715631349897) (lf 1116976278525181976) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515577) (lf 8412670170690432434248) (lf 1515577) (lf 1515577)) (node (lf 16577716439) (lf 81370840498196) (lf 16577716439) (lf 16577716439)) (lf 3227913)) (node (node (lf 87046201075363972919820304) (lf 8043735265026314502172) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356228129) (lf 9150666049822886068324) (lf 35738356228129) (lf 35738356228129)) (node (lf 123710025162959) (lf 909820589123387434) (lf 123710025162959) (lf 123710025162959)) (lf 3522871))) (node (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550791339) (lf 954862085505450036) (lf 12550791339) (lf 12550791339)) (node (lf 13490512069) (lf 134702523285560) (lf 13490512069) (lf 13490512069)) (lf 129757540335786)) (node (node (lf 83418980732527781374738436) (lf 123153758814219) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 963872583295090746) (lf 1466419) (lf 1466419)) (node (lf 16175079625) (lf 6125012663782550487052) (lf 16175079625) (lf 16175079625)) (lf 16712130791)) (node (node (lf 981886983818403986) (lf 8412670144302153367576) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136901614297269) (lf 8855473093253559795784) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426865737) (lf 909811793030365210) (lf 66526426865737) (lf 66526426865737)) (lf 3178773)) (node (node (lf 11476967587) (lf 9150404810258172526636) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 1103490769484300296) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 855785090176237624) (lf 15504023779) (lf 15504023779)) (lf 3195205)))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 9150548925446248644652) (lf 11611185285) (lf 11611185285)) (node (lf 117111478853765) (lf 1103489670777962516) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074083391570215076) (lf 104460584681534) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1433745) (lf 1026906483658555403) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 918834384642506806) (lf 130304007577741) (lf 130304007577741)) (node (lf 182524098199564) (lf 134705073422430) (lf 182524098199564) (lf 182524098199564)) (lf 16175194287)) (node (node (lf 7822230220957683957892) (lf 774702707247513624) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112755220) (lf 1026937269984591936) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14295916739) (lf 855760901994168332) (lf 14295916739) (lf 14295916739)) (lf 2007229)) (node (node (lf 121506840682645) (lf 9150620972045170425880) (lf 121506840682645) (lf 121506840682645)) (node (lf 855787295844155546) (lf 8486511196778003169364) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066907) (lf 765702102512386084) (lf 122610245066907) (lf 122610245066907)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3277151) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 819754096684089396) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 1103478676735262756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1108016365720846502)) (node (node (lf 11879456905) (lf 954863182198259723) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 9150539923744552026166) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 828737105206640648) (lf 5302214727) (lf 5302214727)) (lf 811059)) (node (node (lf 48932092846101) (lf 9150404799263056248856) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416639155) (lf 1117018059967332416) (lf 12416639155) (lf 12416639155)) (node (lf 121510330671253) (lf 765693306419363860) (lf 121510330671253) (lf 121510330671253)) (lf 794689)) (node (node (lf 6375858207) (lf 7822257242551085383708) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705591) (lf 1117010363788755030) (lf 69823216705591) (lf 69823216705591)) (node (lf 8265136760400524181660) (lf 7453313359374526644262) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244337))) (node (node (node (lf 9740205143287027277830) (lf 3309935) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101166882275492) (lf 7896107282434980642868) (lf 101166882275492) (lf 101166882275492)) (node (lf 1646665) (lf 134701583630378) (lf 1646665) (lf 1646665)) (lf 13282196226605860044872)) (node (node (lf 1220629) (lf 126450682822667) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681342992) (lf 963872580610555962) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893214409) (lf 6124985642184786214924) (lf 13893214409) (lf 13893214409)) (lf 2007253)) (node (node (lf 32437539397651) (lf 7896107267041817853976) (lf 32437539397651) (lf 32437539397651)) (node (lf 35737953558553) (lf 8043744296414825070664) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603593) (lf 720660608680460314) (lf 48934106603593) (lf 48934106603593)) (lf 3178765)) (node (node (lf 123705863938193) (lf 9150539909450900865052) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362543137) (lf 1117019159881777254) (lf 4362543137) (lf 4362543137)) (node (lf 123160269340878) (lf 7305739412282139934768) (lf 123160269340878) (lf 123160269340878)) (lf 3473723))) (node (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 9150593965840568942644) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514207752328) (lf 134702925807678) (lf 110514207752328) (lf 110514207752328)) (lf 1941709)) (node (node (lf 99516339626131) (lf 136347898544135) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 1116994970625966138) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069697327304) (lf 7453178237092054122508) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 16577781943)) (node (node (lf 18143888236557) (lf 8043744270026546003992) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 1117002667207360584) (lf 12416622745) (lf 12416622745)) (node (lf 53332287234073) (lf 765699903489130528) (lf 53332287234073) (lf 53332287234073)) (lf 3162395)) (node (node (lf 12013854883) (lf 918828887084367916) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1103512759717183496) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 891813887195267128) (lf 1892579) (lf 1892579)) (lf 3162439))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 7822320301741961707564) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1103475376589717516) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 999900278654959672) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401540) (lf 83567178874891) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1351104630041640972) (lf 1035926878798266420) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12175256455500754599946) (lf 134703328591940) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 15906676941)) (node (node (lf 117108525703317) (lf 7379400274593406222360) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388643) (lf 1035937872303685696) (lf 12282388643) (lf 12282388643)) (node (lf 1080987069563076752) (lf 720652912099065868) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 8121032761)) (node (node (lf 1279039888305635340) (lf 8265123213309972791320) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1531963) (lf 9150611993433217990732) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584173080) (lf 828750299346173984) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3440925))) (node (node (node (lf 1409359877) (lf 3178841) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 9150666019036560490540) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 1103489671180615706) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 1071964470836396100) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140957193) (lf 1080958476085461003) (lf 1140957193) (lf 1140957193)) (node (lf 8707655931444491223180) (lf 1026920777310011446) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980237) (lf 6789095448238279049224) (lf 13758980237) (lf 13758980237)) (lf 1080995317645164718)) (node (node (lf 14429905043) (lf 7527082313574408159256) (lf 14429905043) (lf 14429905043)) (node (lf 101716973625493) (lf 1008923970718318656) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 909804096448970764) (lf 14698569923) (lf 14698569923)) (lf 8523735103)) (node (node (lf 6936696433977169445004) (lf 6715425576528734748700) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 9150611997831264501844) (lf 12685107357) (lf 12685107357)) (node (lf 999919527894007962) (lf 891802892078989348) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3424613) (lf 11074183301) (lf 11074183301)) (node (lf 11879637157) (lf 900818886352961588) (lf 11879637157) (lf 11879637157)) (node (lf 118210990497987) (lf 1103483074916057126) (lf 118210990497987) (lf 118210990497987)) (lf 66527500755045)) (node (node (lf 1204243) (lf 102258876825611) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 9150593966940080570422) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 7305793433487435923464) (lf 7449862223) (lf 7449862223)) (lf 2007251)) (node (node (lf 10805780629) (lf 900803493190172696) (lf 10805780629) (lf 10805780629)) (node (lf 12819292339) (lf 1117024657037197376) (lf 12819292339) (lf 12819292339)) (node (lf 1098999269653250196) (lf 855765298966937620) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3252619)) (node (node (lf 35736342732825) (lf 85770363207708) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015911309487) (lf 9150612004428334268512) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701903) (lf 91266445148198) (lf 69825498701903) (lf 69825498701903)) (lf 3424565))) (node (node (node (lf 900803498022609028) (lf 3424627) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1400875) (lf 918833288486420532) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 1103503966308384816) (lf 48933166964745) (lf 48933166964745)) (lf 16040878283)) (node (node (lf 46732801122323) (lf 8456241163) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 1116994970222854202) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079631) (lf 7231790286609372577804) (lf 16175079631) (lf 16175079631)) (lf 8121147447)) (node (node (lf 85232590957989897410068490) (lf 9150485864056349065240) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 66524279119897) (lf 8486484168583169130568) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332287348761) (lf 7305739400187512029210) (lf 53332287348761) (lf 53332287348761)) (lf 3326221)) (node (node (lf 123156108116112) (lf 9150593952646429409308) (lf 123156108116112) (lf 123156108116112)) (node (lf 5033746499) (lf 1103472077786349576) (lf 5033746499) (lf 5033746499)) (node (lf 6510288929) (lf 891809489148756016) (lf 6510288929) (lf 6510288929)) (lf 3277119)))) (node (node (node (node (lf 548883) (lf 3342667) (lf 548883) (lf 548883)) (node (lf 10773132750418740527108) (lf 900814491930394668) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853827) (lf 134699570364428) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603336999258325028) (lf 1071957873766760504) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385041) (lf 1080947480969019403) (lf 385041) (lf 385041)) (node (lf 103915460059301) (lf 837769590544482358) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198019) (lf 134703462809670) (lf 13893198019) (lf 13893198019)) (lf 13503584177088541540398)) (node (node (lf 99516339626117) (lf 702645113209454616) (lf 99516339626117) (lf 99516339626117)) (node (lf 6863008549520194945170) (lf 954875276826345536) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 747674509863337996) (lf 6107619411) (lf 6107619411)) (lf 16712122612)) (node (node (lf 88521223397517) (lf 8486511163792654336024) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414162721943142426) (lf 1117004866230616140) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 882793493800976416) (lf 52232909840411) (lf 52232909840411)) (lf 3211553))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 7822239241346715402292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670170696942895236) (lf 1103489671583268896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 999910174259609674) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473609) (lf 98960341893131) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 100064014368822) (lf 3288719403) (lf 3288719403)) (node (lf 15906480325) (lf 6789149491433807593480) (lf 15906480325) (lf 15906480325)) (lf 16175194289)) (node (node (lf 14362787992) (lf 8412526029114077249560) (lf 14362787992) (lf 14362787992)) (node (lf 9002839869819446395028) (lf 1117012562409111616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 7010456383720266088468) (lf 48933972254741) (lf 48933972254741)) (lf 1040481)) (node (node (lf 8117414155484147122316) (lf 8412526031313100505116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 851282596235411612) (lf 1080980467258097748) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832853149) (lf 6789167522324991524902) (lf 14832853149) (lf 14832853149)) (lf 3309867))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (node (lf 11879637129) (lf 981883680853590068) (lf 11879637129) (lf 11879637129)) (node (lf 127008023044291) (lf 1103503965637296166) (lf 127008023044291) (lf 127008023044291)) (lf 66527500755017)) (node (node (lf 12013707411) (lf 102263037575179) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 9150620988537844842550) (lf 16040452267) (lf 16040452267)) (node (lf 1958095) (lf 891787499989942280) (lf 1958095) (lf 1958095)) (lf 2023603)) (node (node (lf 12416458905) (lf 981868287690801176) (lf 12416458905) (lf 12416458905)) (node (lf 16577454263) (lf 9150503904843137646664) (lf 16577454263) (lf 16577454263)) (node (lf 14967038163) (lf 891794095985967124) (lf 14967038163) (lf 14967038163)) (lf 3547567)) (node (node (lf 53330676293657) (lf 8412616103305648078876) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819284142) (lf 8855473108646722584676) (lf 12819284142) (lf 12819284142)) (node (lf 105785658228184424664121374) (lf 855777393594843178) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3359031))) (node (node (node (lf 614411) (lf 3408249) (lf 614411) (lf 614411)) (node (lf 11745468587) (lf 8412670159695316156468) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 1103490772705525816) (lf 57729259970569) (lf 57729259970569)) (lf 130857723248842)) (node (node (lf 46732801187861) (lf 116556688949259) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 9150539925943575281722) (lf 132503030833297) (lf 132503030833297)) (node (lf 16175079629) (lf 8191020978444014092300) (lf 16175079629) (lf 16175079629)) (lf 7986798679)) (node (node (lf 102265051635858) (lf 7896161310237346398232) (lf 102265051635858) (lf 102265051635858)) (node (lf 11511308769138242404376) (lf 8486529204579442917448) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 53332287332425) (lf 855768597501820954) (lf 53332287332425) (lf 53332287332425)) (lf 3260687)) (node (node (lf 2885984291) (lf 1116978477951549468) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 1103483072902791176) (lf 15235326147) (lf 15235326147)) (node (lf 123709958095008) (lf 1071953475720118320) (lf 123709958095008) (lf 123709958095008)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3539277) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 8265096202707324796972) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182403) (lf 1103478675661520916) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820260036) (lf 891817185730150462) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 647199) (lf 85766202163211) (lf 647199) (lf 647199)) (node (lf 103915728511141) (lf 8486340043499488362550) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 134705073340504) (lf 1679437) (lf 1679437)) (lf 13503584176538181550126)) (node (node (lf 7822122132367603810436) (lf 8264916047727113371672) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387139475112869924) (lf 963886874261880896) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6107586579) (lf 828739304229896204) (lf 6107586579) (lf 6107586579)) (lf 16712106168)) (node (node (lf 103914386186381) (lf 8855464059666025971736) (lf 103914386186381) (lf 103914386186381)) (node (lf 102816351084699) (lf 963886876946251860) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765570287405265141786) (lf 87967910264864) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3539291) (lf 4630814725) (lf 4630814725)) (node (lf 12282290339) (lf 8486322028001467220020) (lf 12282290339) (lf 12282290339)) (node (lf 56630151028807) (lf 134700912672800) (lf 56630151028807) (lf 56630151028807)) (lf 131407143297191)) (node (node (lf 11879456909) (lf 1080962874132037643) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 7822338321638029361206) (lf 3154468903) (lf 3154468903)) (node (lf 121509793800333) (lf 7453313342881852227592) (lf 121509793800333) (lf 121509793800333)) (lf 974931)) (node (node (lf 48930482233365) (lf 6863008534118911098904) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638441930791) (lf 123153758814272) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531272257522401300) (lf 720657310145576980) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 991297)) (node (node (lf 6375612447) (lf 819740898383806492) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956087) (lf 981902374967394390) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 7010591501604692099110) (lf 14832804045) (lf 14832804045)) (lf 3522861))) (node (node (node (lf 79791760533807327459983364) (lf 3342697) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416491657) (lf 1116991671687970868) (lf 12416491657) (lf 12416491657)) (node (lf 1035945575462789314) (lf 1103486373719425066) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 66528037642313)) (node (node (lf 1728659) (lf 119852807749643) (lf 1728659) (lf 1728659)) (node (lf 8781505959783715651750) (lf 1116992771602710582) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972615) (lf 5682263784414951669772) (lf 14966972615) (lf 14966972615)) (lf 1108019663920054450)) (node (node (lf 828750302635262088) (lf 83571339952152) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35737953558581) (lf 8855392028460266979400) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577650887) (lf 1071938082557329428) (lf 16577650887) (lf 16577650887)) (lf 3260681)) (node (node (lf 87046201075363972919787536) (lf 8265096193911231774748) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356162593) (lf 1080989263351119972) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708973774) (lf 999892582073565226) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3277113))) (node (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837765199746654370) (lf 9150548929844295155764) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 110514274869385) (lf 1103512762938409016) (lf 110514274869385) (lf 110514274869385)) (lf 130857051963562)) (node (node (lf 86321931657363) (lf 1080989262411497483) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691421747) (lf 9150611983537613340730) (lf 3691421747) (lf 3691421747)) (node (lf 15101141137) (lf 6272586616372495335436) (lf 15101141137) (lf 15101141137)) (lf 16712130775)) (node (node (lf 119859250946194) (lf 8486457120597125791768) (lf 119859250946194) (lf 119859250946194)) (node (lf 12416639129) (lf 9150620998433449492552) (lf 12416639129) (lf 12416639129)) (node (lf 48933972287513) (lf 1071941381092212762) (lf 48933972287513) (lf 48933972287513)) (lf 3195157)) (node (node (lf 12013838499) (lf 7379535393577343860780) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 134699301928968) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 855785091249979448) (lf 1876195) (lf 1876195)) (lf 3227973)))) (node (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 9150593961442522431532) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 1103490770289606676) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820014244) (lf 1071961172301512766) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1695889) (lf 1080949679992307723) (lf 1695889) (lf 1695889)) (node (lf 103915460010125) (lf 954863182198341686) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495237412451287052) (lf 134706147213416) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 132507192058063)) (node (node (lf 7822230220957885309060) (lf 6715425574329711493144) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973740197) (lf 1035944469373550656) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 7305793435686459179020) (lf 14295916691) (lf 14295916691)) (lf 1941725)) (node (node (lf 103914654638221) (lf 9150666008041444212760) (lf 103914654638221) (lf 103914654638221)) (node (lf 846779546229620890) (lf 9150593983432754987092) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245001371) (lf 792723700276658212) (lf 122610245001371) (lf 122610245001371)) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 837768491032854580) (lf 15503646887) (lf 15503646887)) (node (lf 98531217785703672605851654) (lf 1103489671851704356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1071983720075411622)) (node (node (lf 1187977) (lf 1008906378532012043) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 954863185017077814) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 8781478916191355863048) (lf 6375989323) (lf 6375989323)) (lf 679987)) (node (node (lf 31338296188937) (lf 819738703521300504) (lf 31338296188937) (lf 31338296188937)) (node (lf 105015777091751) (lf 125352782102592) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364932) (lf 792714904183635988) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3162371)) (node (node (lf 1318945) (lf 8043618171436002656284) (lf 1318945) (lf 1318945)) (node (lf 69823216705567) (lf 8486511200076538052698) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826911) (lf 828753596807315494) (lf 1826911) (lf 1826911)) (lf 3260721))) (node (node (node (lf 10268778629) (lf 3342703) (lf 10268778629) (lf 10268778629)) (node (lf 96768164659336) (lf 8265042163909842763828) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933166964805) (lf 134701583761450) (lf 48933166964805) (lf 48933166964805)) (lf 13282196226605860028488)) (node (node (lf 15944596496403) (lf 131948912050187) (lf 15944596496403) (lf 15944596496403)) (node (lf 11216124835161333678124) (lf 1008908577555349562) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101190349) (lf 6272559594774731063308) (lf 15101190349) (lf 15101190349)) (lf 2007221)) (node (node (lf 50031738724379) (lf 8265042148516679974936) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023607) (lf 8265105225299742343240) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882133) (lf 738675007189975066) (lf 66526426882133) (lf 66526426882133)) (lf 3195149)) (node (node (lf 123705863905425) (lf 954848891365916700) (lf 123705863905425) (lf 123705863905425)) (node (lf 11806208975238511067168) (lf 1117024657439916144) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 122610177982670) (lf 828759094365454384) (lf 122610177982670) (lf 122610177982670)) (lf 3506491))) (node (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 1008905281033994292) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1103503967247908926) (lf 1663051) (lf 1663051)) (lf 1941677)) (node (node (lf 117108525670547) (lf 136347898544139) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 954873077803057216) (lf 12550840499) (lf 12550840499)) (node (lf 1008919579920498832) (lf 693631314334793740) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 16577650871)) (node (node (lf 15944730714125) (lf 8265105198911463276568) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 8486457149184428113996) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769369) (lf 7305703374689027883040) (lf 66526963769369) (lf 66526963769369)) (lf 3195163)) (node (node (lf 15235080355) (lf 954857684640202796) (lf 15235080355) (lf 15235080355)) (node (lf 55530236715075) (lf 1103463281961631756) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007363) (lf 891813888269008952) (lf 15504007363) (lf 15504007363)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p28569 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x204e430881290932184424474b90fe1d2a427c87f109d1fb63f6885e90af1fb442b47fb8fda1fea41fc83f10b9215641f8854907b216c41e482d90b620b23ebc85b0fad1e4e42d87928e8721ec3a147f590f61fd23ccc87b0f311b0643486c08e97218c36040138e96004a3a4c74900251d163a280128e871d0c009473f8e7e004a782c0ad009a3c127b2c38903720ae41e04f63809a06cc0578135004e05ec7824f33809e3cca7abc1b31ead1c4e37b87128e2b1b6438a46198db61862197c6df065d0cc636f83308a831b742a046178db6185a30fc6db0c3d186e36d861a8c3b1b6c30e45478dba151a2a1c6dd0a8514fe36e853e8a8b1b742a2432d8dbe0cb2199c6df06650cae36f832a9e0f052c78346f58dea39fa734c6df1cd139961f88e649ec30a7c3924f5f85aa3bba3d4c7a904d53d760a081d29eb7053c0944f059e0a01527acc1471d453d5e03580c902f6058a7aac60300413c4e3e487b390c21eca77ac4b51ca506a60a68128834f06a439181a68e1f1bdc3874ec7856602c41eb82dc9d3305e473047ab9d8e1eaa72ec5eb1cb91fa62f086a90a091f9641f87e88f430af402781b91dea3c4a1e2c2bd03720e2474c83c50f4221ac3f2480f8fda203a3bec8790ef93d4e1698eee9ea300742184f4f803a005423d842e9e9b03340104f4b868604a2772c01f08613916772826c8edf00fc7224231809e08c204dc76f01353d260628f478996028a7a2c0c51e8713340514f4185d2028a77acef50fc91dee42d877a9e7f013475f41d187ae074279ec0b903610bae17580a29e773acc3a84f3986ee0d4a79bc0b901113cd61f384869d873b0c04d4f33856e3a62798c0c51e593cbe3ff880d90f62032796c2c3014539c606080a28ed3013404d876910f21d4402c800310f90bbe17780a28ba31ca42e84801813e07a23b6c09b0ed21db443c886b0ea2200402b800508791ff673887fc9e570b140514f29809a001402c4f2787ae2702792c13302513c8e099812e9e43009403c4f1f82660cd40944f15815e12f478a4f1d8a9204cc0954f1b89e6028a3b9c77301353c6639483c49e2f026c3b488790ea2016278ac4690e8f01343a34e9b8ed2026a43ece9b0461219643e88650d813c360268f0c9e270e241e04f118eaa1ef202ece9500b93c3e026805c9e1b00a402a4f0b809a00ac23780569e130f5c1714ec39d8608ca3f3c85b0fcd3ab6009809b1d5a1d0a3d7c83f0f5d1fde43587f69e0f032c77448078fda201a3b5c76b01353abe1c4809b1d5e058a782cedd03a13c0e02680a700ea015c780c7550ec109a61c482689dff01b41344efd8f5e20fc3b2487190e621c23b8c7710135206e43e881a9df70be418c4ef985f20e3277bc0b901451ea63d48e7105b93bd643587a11d313bce17c83169de30bec1de838c8eef1ddc43d87529ddf133c0514eed85b2098a775c4db0bb51d36059874c9dd30d040944ee781760782772c09b1d5a1eaa771c8790f513b8639b8a049dbf21ac3d04edd8f221d5643587548fb321fc3ec4edb8f563b1c1704e6b807639aa3afc87b0ebd3b6630683158d820c544214ed790f61eaa761cec30f413b360278ecc9d8302e425887a5808a021a3cec0ab05020b823a6c03901051d063ce87a50e821d343a888051d813b563b6809a8e8f026c3b4876d0e821d1c3a888011d833b0402c4ed3813610fc3b68ed190d62002767c7a5107e2012766c1f104613b2e0cc81e09d931d7c763c87b0f753b1626480a29d8721ac3b647c18e9a1f02760c005087d3afe02a8e9581363a543a8478390b61e0a75ec47508593aee759878c9d730b341e64ea19d421e7275bc3db05b93ad643c879c8eff21ec3bf4eb390f21ff2758c09b1d5f1dfc756c87b0ed53aae16383cc9d531e340e94ea7809e0f6c11781d10f3a21e43c64ea58292019a751c0cb02513a8643c87509d3f21ec3bb431590fe218a107c3150066083a74ec74d0f493a6e3d2809b0e9a1dc274cc1f1045d3a5e06981769d2b21e43b44e938082020a3eac6dd083216dc29f474f8e9e1f52744ce890fb11c4e36e871283ff07f40ff86d69d23057c0c247c590fa1f12747c6df05fa0cb2746ce6700411f3e43f87ce9d171b7428c85b9020e1502744c87f0f85219e43386c09d0f1e1c40ec873103920be417887f0f091c4636c87109d0b164c1c68e83906a21043ef4e8190fe20ba73fc6d90e1d39f63c387c790e61f1a283c2cd04ed13f627e809f0a0d39ee2ae8e798a1614c273bc015003a10aa72ac3f11ca939d60a38b8d819604525c4cb890c8a19445c54b89971a191c5c44e7385c21e74738c8790f7139be26b85530bad1f8e43c87e29cdb115437d84529cd702ec0a980669cd30e8c17f832a9ccf07dc0fc86d69ccb13442294e638e1e1bd437b845a9cc302ec0a681e09cbf136c0514e5d899a175a38ac6f50e29396e05d814d03c520e643c88389cb3032c08b4e5794060e9457347178db21c5a72ac4d10929394e2f687249ca317a43924e4f8dbe088c30f4e4387d6390a726c4cb08ea392e1f484549c9313342ed4e47899611e422a4e45817e11ec0334e438942390626484948453132c23c8452843308a410c80209c7f07ec13b4e3d90de211643e88449c7716cc39244f789c613dc0514e3981b605c271bc51d0a3e008271ac1fb05960912239c43908e5) (q (ReplayFast.packedGroup 6 0xa261618289215b07d413b50a3807a019a843c70f03c20f2c1c2908707560f3c16690a2a1571cac39b8b4496eb19543288b7496e3192c327864716e142a65a490a90e5a1cc45a350a997be1cec5a550a78e5625ea5a4c7330e561cdc5a450a596b61cac5ac50a3873e05a47ad4447888e0082566cacd0e762aa2850d0070879427e33b867d092942762c784809dfb09f477e509b808e046a77ec0751dfa3bfa84cc6370489425e78080749f0700d47c15095859a028a849c67d0ce142460578054a11f14bc2c2477788da14bc02b877701e9423625a80870d0a140a845c3e50e861d4a844c04b0041421e17f83caa10b1c3c1c250838bfe1bf436b5081855e0b743d58efea0ff0abc0f7827b04d541f62628623087d41ee76482e0a0f3034c098505d89a2417283bc2fd07560cb283ac3950a0d0dd637c83750e210a7614e9073816e021a040c5bb010206c2838c381065941be2f8860c909f213c4214ed98be23b62836c5b10e4941ae2d8853ea0d31be438850678a42168a08fc0cd02dd046608f80150231419616683cea0c7146c29f50618cf21c9282fc0b90a0541761f8845488671f1c77d442988520064219505b8172021a82cc3eb0855415e3e68316a0ab20cc409849ea0a716ac28d8540a0a312347fd46bb9036211430586bb0a61413e203849e8b2f17242cb504d8836412e28c8542a0931b4430c861700960fb421550478a321502822c2fd065d410e7448efaa08320743ed503f8bee19ba81ec5fb004140ee2fd85f900410bbe17382eea0730e9439241dd83ba028a81bc1070a810a1616d8284a06b03bc0c44817902e1edc14350338fb21e12818c2730ce140be2fb8618a05b09cc1cc502b902620ca1c7c2f9071d40a626688f989f6028a46ec8dd0e6223e2813c50d0b290f46166839507a1409602788051da23a7476a9023801208c2810c06f0982210280fc0b5014516b62d685a4a03b01140424fc181863f0280dc75f0ffd40661f38469202f10fc79d8058a02b030c7a15013830201d2808c2b307ae0f02807c02b015e11bc02c500d8bfa19ba805c5b5036140260158463087e401e79d8056a00b00e4042500381a606a2800c0d302dd38e62ce8e389f5701d47d581d29fff0f5c0da8f049ffb0ddc0984ffb8a4216a42e985a09ff3055c0944ff7819a06340b74ff587d23e762a98f9c9f4719ec7d14ff384f607bc76d4ff1805201627aac6051ea918b631686330dad3fbe13c82f29fdb16e439243f587ea0fcc36b4eaf80da0ae47574feb87560caa722c06d05720e247224fe988d2189c02d8fe79d4208c27f2cecf08553f8e26584549fc3146429f4f71853a3dc27efc2fd06553d9e15b8f669fbb015c7edcf0100ed3f6602380cb064e3f5e0a581149fab053c0f04fd38cfa19d27e8c5f70c2d3ef61e683cf074e3ef2765c1471d953f3e19b87a09f9b1abc1794fcb8d621c927e4c5f10c1d3f1e0538fc5804a01527e1c2bb1da93f062f581e69f7f0e2415c877d1dc6058c006826c82c70e240dc81629f7b0c141cf4fbb858e3d127dcc6a70bfa19d23eac5190fa93ede1f1843c9f6b1a6c0514fb3819604c27d8c12507953ebe095801d08a53eb60e980771f571d7c3c74fa9866a08ca7d3c2b10c4a1aac3484e5f85aa397a7d2c4d70aa611627d1c5f70ce93e863bc87609f3f19e433a4f9d89ae114a7cdce31098e38ba7ccc77d02c93e5e17c838a9f2b16dc2a04f938996114a7c8c4cb09fd3e3e0d187249f1b02741e741a58172069425980849f170fa42154f89803e10b27c3c6d90e4939ce15886250d5639cc1184ea990823aa2108c60904213e1600d822a9f0714bc07a4f818cea17dc302822a9eff0fa422d4f6783e23ad4771822f1ece09b27bec5b70e493dee733822a9ef301647508f329eef1b7c36c83849eeb394c0f44f738996116a7b8c4b5010d3dbe266845a9edb0b54153c4d901450a8e153872105453b6e1578edb04d53dae02180b5053e067c0414f6985aa0f3a7b3c3351ec30e1c1e44f4b836605ec0138f049e6b0fa42164f2187d210ba78ac67f05511ea6036827b03de1ea2784c335079d3c0e0cf81a10e493b3e1f783ed0dad3b0e1508f609d4f1f3c3e14e9b818613fa43fc87f02553a662f581e89cc702ac158802f03da0a04117879f0ebe3a6403a487f8dfe0d4a43ececf087d21ee385836e90f302c475347a9855e1ea2439c04f10f921ae0278ec290d301bc78a474180a21d021e2c04f078909a6036826890cf0acc784486380de3cd22e8c4c70ba121860348f0290bf1b64731485d80d23c8202cc04d00b10156026805480b7013402d4057809a015a0b1c06b02c508be027822e80f301a403c407b80d201ea135c06d04d50596035816482cf01ac0b3444180a2110221fc051087d01d60348074890701bc241443d80a210f2222c0510889110e0288442846b013c11a4233809e08ca240c06f09011216037848480ef01a403b426d80da09b2243c06f090d1c3e36c870e90b7053c7a5485990e6219a3e9c8730fa5211e43988468e8b21ac3a2485390d6214a415c86b10551e6e435879a8ef321ac3bc484190f23a6a39fc8790e7d202e43c88588fe321e440547ef8fe21fba3f0c7f10fc11f363f887cc8f6f1fc43db478b8fe21e2a41ac841106920864208820902b210440a4809908220223c4c8410f11) (ReplayFast.packedGroup 6 0x241607780ed1209474e36c90a8a3a31cc439b8afca39f473c592872d1641473e398873b175d472e8e591cd8e621cf45d051cb96361cbc59251b5876a2bda53fd1b514fe1cc452851c9903a14d273dc4051cf5471e1aa8710a38b0d5c86c443386aa10ca8e1c7c706312a2e395873315154706546872d151146fe2b7857116e5388e7118536a37b1cf48ddcb2523731cac59151b78e562cfa8dac73d0e5e29628d9c2cf0d6546c6066811ca35f15bc2b8855b16c125762b7855b12b946b62b2896ea3572e7c3958ba0a3531cac53f51a78ade15c453051a594ae468e3958a58a2d715c42b989329f5702a47d54eaf83723aba722c1b91c89455e05891569dfb02ac77e50eb880643aa85bc04f216d3d760568f5ca2a313342ee4eb781623ada8a2c67f22d543e606081e8a1ef03248a84079805e01e2710d1451c4143be0dd90f8a17b1b7487b508d817242326c4c4c51b112dd63238b749ce30b1c7385013805a404a2cbc50f0b2d3d2e09a8f4a84d30ae413448678162219a84cc4c1090d40fe25e88628ba306f42e84861804a2182817c2d321313dc605c90bc9c7f1a0481748f781723dc242ec0a710b923ae33d903e820b041487741a580820692453c2cb1c7d127633c91930cf623dc85088eb00d201bc036867f093a229a8d0c6290e8117963ab87930bca074a24ec20b050e1ed440a849ca33f01ac036838ea33b136c8cdc2cf014546661058286a3271cb439d88e691d7464c33e867911d5464e39d9192a32f0c141a95195a23e22028c9c67d11a1428633c90a1116d4646423860ca31f107c7ac518d8d9a39fa850c72d11711db63b68001001642828c5c6d30c8146262fb867b0c31427e84f86709fff04d40138ffea30f0f8c2205185825e3ecc0ab501784f63b1a3a0d0170e8108d60f88234a307011c08e50c9a19235ba8c0c0ef124a15d449951619212241c2ba890ca18b45848628d5ca12f16c42a046578dde1b943758bdc8c9b194c326865717a12dde5bb8a4706ce251a5bbc36506d224925b8c6450ca619445bb4b6f96e62dc45b7459d804a425a06dc0db0b3940160599004a2ff00ec0658149022d45f628d85a2a2f71b5c76791798c0200828bbc3e91f2545d615e833710d5425e053909700a90f461a083d09d9702d4765517389a6167c2ed517181a63ba28b7c67d0c06122c337513f8b6a0eb489f5091804e4242537c01907d629bc17e9108a2db07cc122516b84e60a923ccc20f0f320b728b4c5610ace15b45cf510b8c52442a8b3c5bb0361455e0c09156a2cb063c0b845318a1a14c28b1ce9d046142fe2cf81708f5f3bfc3d790bea2c306040bd8cfea2bf129c042515d9f96098a8adc4a11c864566829842aa2af0a0403a515588de32028a9c52b01e94546016817f01e9453e3bc87809f4300b40548fa0a29b1d4402a4079850201e28a5c33510d545260f6822e9c570e9c0b84e2390461f3418e4cc788ca11ac6634e219c5638842388e229c5711b42378e2aa28f4514645846d19014516231846908ce38928a1c1f110e54506105831d1d9b43743084ccf856e3b323ccc7990f75332e667845f199544fe3428724a27b3334664846119a944ee5fb846517e944e61928724a26f414c2ef46438bea186231fc6430d9618fa75fc0251d7d3e860c08fa08a9b1afc35c854ca26b07b4888513387ce1202898c20b0c213e8603b8fa101e9405e0088003202d446e1d3911aa25f1a0430b512d8056015c205912b8fea1d4a894c5f10c15449e41080ed0a6d449637c837b0e2140261f19008a247415c83751219e220b8288fc3830e2d4476357826281030eb4040511b8b5e05b40d550d38b5e1c923e5c0ed1df61f2c41090d2a23300ac2318860a22f17d43205115887a001402b51138cd619b431d5011836a4042888c2b110e51d063a08230a21f0f8c22f843ca21b07b4885c2bf0461442608d81150b7214fa883c0390166019a882c019003e38dc2a1510389b21152880c90d120a0d9448050ff895643f61f58494a1f703240bf81648b3b16740bb50f98b1e059a78cc1bd05823c6277ec2af1df929be29183f987f21b5a4ecc147025526be2cf8e54846b0adc11a492f81ae1544098490b925e26bc48580ed13b126be07480ef12e924be49789af01d629ba417c4ef0859061e4178186831701cc0c550f78a3243d637f86d6a1e73dcc23e50f18a3a10b2868c6f906f21c4235bc6b70d724342877c37320ed43b62fa8616a1d719242f8860b093643a640a884aa0b3186430b804b20b1107e37f85588823104420f80208317062c74385349ea300547a85057a0ae21327f3cfe700b1439e1f38eac8d831b044108530a1cb1a0439250e38d321aca870c6790ce5437e30690dd90921f2286dc2f701d20c6286cc2f70631435e2d89046a1ab130434a883f0ee11bce3798338a1a7142c2b08532a1a314cc18c87cd1045433e28d85a4a19b0e0c86150cb9092182a80cc4bd203143266a3817f1a351d3e3a78876a18f009402b8f0110b943160bf8d06a1871bdc38850c19a8235a40bf8d148403080410186d6a17f01b41578770a17b416c1d680849e5f3cbc24350bb818a140a85cc4c107ce18a42224d898c52110a6b6cd8902fa35b285bc2bd037a3b521c9c2cd07260d1c1e450b582120cca859c55107e6116a858c0b7051a021a857c4d908b1))) (q (q (ReplayFast.packedGroup 6 0x25742b15307931617044c2476d80a21db2982c0490856046c17e8ece95b72b6c1de8a9ea6070edc1da8a98a60316d47c340cf819e034436b52ff8cfe1c9297ec30906a54bee0ec80a2a5f316bc2d04e4583e2391297bc5290b454bd633f83ad25e716d439252f19dc61e32977d2f125de15dc2ae8984a5e32e5c4bd856b16b54bbe5b1856112d14bb65868569165949b686890a8942b2c341b28a62940f49b4381835b145d244650385750af22442503ca070b02244a48aca150abe15e448a4a15942a15b44894b1795fe15a458b52eb894a1c92974c9a30aee2df2973c6fb0c794b962ef85eea5c7286450e856112353b367668316945729641b48934923f1c0c48f836906c228aa970c3c725ad4b7e2f792dd89ce177a8c6d18d212d4b6e3988a8ca5b30fa422b52d789ce23e2969c93d25a54b5613190a304b94b4e48f8a5706ba28ea968c64917b54b3e437870c96f74acc1954a018e6e1ccc5004b218e661cdc59044f1880e13c2584cb7b0e622c22966c70f23554b2e5be872d16f14b26501873114514b1e5be92c58e622c2a1bcc37921854b0e69682811b594b0627790a8969f027c2ef44f1880a2d3a26fc4f109be028a95fc57f12e94af6227863aa5771b4495cc51d24cd4ade37d86d722f317fc8bc46bf8d7e164a95acb4b06c6268a952c8470f8e0c7418b80dd0d7a4a942a24ac5965e0d5c56252b3842a088401052b18a46420a957d1e10a614ab63f8875c8f5f0abc3d752ab8af2157c4bf528fa51e1f0a954c09b107a17327c2c0471f094a9e2dc8fe0a54b0ff4307497d8b8617144be428784160a1c789831ca547082c89882870f6e2132276c4dd09d94a86324906ea19f16e40b690cea53f082c911529d87ea116a94dc4070a624a668f08610a52f010408d52958dde2d4628586c08ac7158c5a8856712b54a369468b5f0ac2257a2bec57d16b14a4e29186d6a5233a7c3ff528f9d02164a946c55d0aee25fa2b1c5630afa25ba40ec81d0a614a2e1c18710a5131b3c3885065873e41941cd527f8df649fa943c5f50c354a1617b8338a5071a0432152818d02187a93fc44d0c81126e24d8813103d1d263c18748a4fb06ac0d780b5010d49ee00b801f085549e601f825ea4ef089430f526d86ca2a7a5b5cb6b23b129462b885750af2257a51aca5106be28d25b5c5730aee2daa5d0cba10af62d6a934cba10afe25ea8d3cac70ade2ad2536d2691635297e52f8a6114fa15bc5394a5f94be469c2bd8a5a94bf297c2ba8a6ca4d315ec57f4abb957615d45594b7796ee29844b38363161547664c889670ade25e248fc93d123e248c1af8932945f29cc525835f145d2a965529268a35f49b48d791d924ed49b693d926d24f149ee5c88b9f0ad22d4a936c55f0aea2d7a935c4530c7d24f6935893d24d949e65b5855d177149de5ca856316b149d637086e70dc62b42939c39b06170c2c1868020a4e335e41eb8d9e8dcb1b9c3728aa0927b0d941ab8363127949b69368aaca4df06ac0d780b503d149b61ac8954a4d70d6c1b38365127149a656383571669439636d90e4a4c716e49314aa586b60d9455252678c8218f4932c4d908a516462878590a4c7041c2a352618d0a40e2831c5ab20c5497e210853ea4bb1bf430086d6a4b717242e18bb8a3eb16e48fa52598da60e6271ece3d0e19495e2d5851b0a7e414c92ac3eb24a7012421652518bf6085c30c50ed8d0243b2927cb1500e628124fac35713e9493637d86d6a4970c141e38398a493037482952478dfa45ea922c04b008e1512921c2ed05554906286850b176948fe077818aa47b0d8c48d4b278e6a1cdc2af8b26a477489c9005239907e201290bd217136948de5be872f16d548d65ec8731167948ce025842e8d77101c35d5197847e465a918c0eb126948be36186c50c7548b639b89ff163a2c7c54f820b0c8e0bdc1ad9122a4570d5438b522990aa2012913c737162914de29b884a94cf299c3958a64a44b1924542503d8c3e1864212903ca4470bdc18b490781da241a910c2f11e81487e17b8357062d487617b835704160c5a82bc20b0be20bdc1ab90570c1d43a624f90e90c1d486e021808aa4331c0c8d552178e5626ca90ac5a91f0d0fe61fb83f89dc31cac770521380e6127a908c20b00e60a1a907c7cd0635483626a80a2a32f1bf48cb520b80860212901d20323ab1cdc8ea5207909621343e68821240e0c6a904c2ed0549481e35f85348a6f208429b52058dca2cb2901c9ef0e622712900cb130e622e3a8ffc265200a0aaa8fec3eb004147ee37d863aa3f30c1484149e18abe27828fbc73d0e5e239a8face370a7e15041f591f381fe00822c8c5c90b213d3629f854107d63d328f8cff70bdd47be27791eaa37b46f4398872b165d46f6598873717852ebe5d7872d0e562eb25d7cbaf0e662ec28d5d1ab0e6246e28d5cb250e6e2ec2599d1bd23551ce639c873b0e6e1cf45e547398e721cd43998b328e732d1c39c8b34a3d747ac8f6c7350e6e1cac59b51eba3d61cc439e8bcca3d72d2c3978b34a3cf479c8f4c7372345479e546873114ad46a68f387352351479e53e873d14ad479600e8019023513b627680a2a3c716cc7c351e19042212a8efc0d302e1477643787c510360c6435f8532a3b703bc076890e92bb15cc4ae51d98aca15ec5a851d78a4a1b5a8eac72b138d) (ReplayFast.packedGroup 6 0x11629eac5b70a8d3566201860a984b030c2f74c038c4e18a46ac4c01980630940c08c00980705fc0bd8c02a7a733b4699817d1a6d429622f90a490fb07c4262887ca7a300a402b53cf83aa4f363c987be886f014421b8840a797009403a49a18e6626829e4c4d321f94f1e2d885eea78b16340b853c383fe399c12d53c180aa3c4678882dca77f189c3a053bd88ea45da7ebc0cb1fad4eee1f384bd087d4ee60128056a76300549d8438d85f60e329dbc7c110cd4ed63099394a10307bc13d9080a767338466d87a919bd4ec600e842ca75f007c00e830f1d9d4eb615782e293a312c480247678ff61d9a4e6c3ad0cfe4c024e5c9d1139a170c4e553ab81a604aa9d4c03b17194e9e01d811a97a302ec0f44bc5978a2e8c2b88bd0a74b13441f8845aa747189488687a710ae19629d0d025087e4e7e005939d802221ca91cd2390d214dc633d9370a737131c34b45ad891a16b29ccc14b2243032c0964a2da2422a741b28a2ca2430d7c1ad8a48942702bc89080589423284c5084ee580963b94115539789f2028a9cac04b04554b8e1be92e2a7270c0401080f90659113e2ff844f0c814b8e340822324a2393c30c832f07de012407c802094271cac5094a1789a6125248bca17122e15c44894a1f9432287c2b9891a942f15fc2bc8a16922b245497153378dbe4cda9c8c5cd02ca1dfc41d538f8bfa18f29c6ce370a7d4e2e3918540a713012c8fe505f894e417a741ce830b252b3e5678b4306ae2a129c3d0150996156278bc04d1e2d4d2e01380c902f602b40b2934b00ad4e16261910ea70702fc7a153818596028a9bfc4bd07ce10f29bec4751fe94dee06481b302c93f7623684991fb9080e13b82030cdd4de62f181b71eb94dde06990be83c7053c0f14777804e1dda9bac3e308be14bc2045373817213242538085003212529b8c5f70ce145f62d5917ca6df02bc02c474384121d0a9b6c4c503da21f29b5c41b225d4da617c874aa6cf16ac2d0502d874a40b29b2d03104e64962818c67f2061455e0169156a65319e499450378b7240da8a2c3a5228901e60558078a02702a480953338b524cca0b5c5af02d54c8e1d1932293b3032c4ec4a6f87ee29ba86ac06f21a921e61588878a30303ac8c0487d8c5221f48855363807a3a329b0c0491cee045a9afc03b00cd4d760778efaa6b70ea4392531b809210aa181c303065949de0618eee9d0f143407585331d0e3a4271fd1ef1c7d44f6710913c9fcb0b543594aa3a6224c6a51eca3d155e0d6c52c4a339466293c1ad8aa294670d941af8a32884b1a0421292769c7f1a0492886db1c7e0eb410f82ed0c3e186415586d30d9617e40228df51fc94d6637e823f24cd4d5e56b8b4b06ae2a32059c0b3010d4d562fc84170c2d4d4e34f93518d4223e28f9d1f323cd25fe4bf8de307b636329a2c2f105d24d12969c72b145547ce395873706b62aba51acaa514692ac652f8a6d06ae2ac249ec61f0c3217e4215491fa5a624f448f4a3d86be0d9451e4a07940e28ba71fce3f267e16e4340925126a2185c36885f923e615129a8ce3f082e4cfc34092511be94cfe340842724ed38fe99f8e3ea6971dfc3a952efa6964bba9a7c5750abe2d8a31ac6350dad4d362868534a6971cac9a4c73126734ce48d55347a05217ba49bc3b5126d4d1627380a29c7f1a042fb90591c7d3e2e34086430bea08fc9a082251f154d0e3988ba0a6831bf4320533f8db61a0498651a780c2098a558cab1234d4cf604e81e8a4b7012408d4bc1861205da5b5d25b16d62f02942d285169505a6010816924e54a4e37f9292a677041c0ed85ef034e036c2a0533996161574595533785fa420a99ac5d3266606442f74b17962e157c2ba8b00a667174c83353318e561cdc4ab532f874e4bca996c10720a54cae21c8bbc90ef1f3443b870ca6531a6433851d78df6475a753c8a725cd38fe7538e3e9b9b1a0430c4d9d9b9a377c13e8d149a17342c6e58d1304fe367a685cd0b04f60a046884d0b9a1609f46ce52f7a62243d2973c63f25ce39920b5c16b25ed43d629090f4a4d74b9c935532785860b243385325858609da991c2ff06593d8e06981289ae30fac72047eb8d261fb43f54cc99b1e33246f28d4b1ec635c255dc3f709292ac655d857b15614c866b283d71ab94a1657e83b315ad3a9e2fb868111d619d40fa9316956b0bf487a4ab3a43e3a9c9424ab195622acc2b88ab4a61b0e9c98653038dfa4c4436b4eb9a6063ae26d2cde31b4a09ec6e7531f96460ed4577531d81ae1b5a6d0cddf1b4209ec6e6531b8dfe475a98cc6190da60caa98bc6750d3a09da07ec0fd00410c06180830300414c461839310a62b283450f856f14314c4e29092f8a6230c24010530f899a13fa984d30912b615fc5a953098af215c44af51d989fe133c3594eb995ce0ef45564bb59d720d4a5b5c5c5176915f65b591d90afa2e7a292c6ff0a4a0c2436b4df58b7238dc01080ff0a812e869848df517414c3639285b523d54c2e20f86ff256b1b541a94a2ba61628ac95a8a8ca617255c5a5836714b128ae1b28a2a95270ed41db8a92a34f469c55e5285876e0d5c9424a6d94da2c2c591856f166929b653685750ae22c12984cb7d176215bc5e64df58aea15c45b649879bea377c1eb8d8492ff0f4c1ea8d8092fb0ecc4a2495d92fa261c2e4897e8ac7)) (q (ReplayFast.packedGroup 6 0x1c641e7896585d23f92296c6c30d8e4e1c051444b8e320ba435982d3029e098a0ecc4fb09f2076219cc6df0db21b7452f86db262a082c5d391bf178d076619c80dd0dbe1b6436e8a5f08962e7c07781d913cd112e36c844a86731b6436e873714d9018ea0080630e0a0ce436d86d90dba1c64296846508e211ac4b3857d09ce13ec277842919022fcc03380191fc625949fc89950145259e4b3898f132e017c4cd899f0db21b7436f812502a22ac4636499f8db61b74790499b8db21b7436f812502a22ac463749978e322fcc5fa84cb1c9a028c350899585d21aca4c7c6db0dba01845f984f30851259e36d86dd09de10a45f9814d12cb1c6c38c85ef20520ba42b7c69d0d6514b636c92c683b31c6c38e81d91e79112e36e872f17410ce638283390db24b2a19cc705089614bc19c86db0db211942b7852d15ee2f52296c44b01ba1c6c38e86d90dbe194c5448bcb01de27b40ed85ef2016175405c85010962154c640444b8db61b6436e852c86731b6c19c844b0aea15e44b2865112c1112e36d86dd0896160432a897488971b6c36e8b550ca22d5a19cc6db0db21b7419c844b0a5b2e9c5d6865316b1112e07680e686731b6c36c8999133e194c4b340e78db21b7c499857714c1018ea0086db0db21b7c0738063045a0ce4296844b27f514b636d86d90dba14b219cc339055a018c11686c90e3a1b6436e871909ea0ba435982cf05aa0b4c1cc898f132a265c4cd931f1761266e36c86df0ae603b453e49978db2264439789a2932b312462b81f118f211d43b78c7b17e204ec0138fe8931f1b6436e852f166508b636d898f0af2266c27a822d132a192c4cb499b8af215c43a586471319263e36d86dd174a13d44bb8647257e2e6a4bbcb9d0afe25da225c44b15021914544490b8db21b7436f8a7312f203a44ee48658db247aa3a5c5710af2263a378c9dd01da26ca116cba50ca2191c116452d974e2eb43228baa88971b6c36c93fb01da267c32289988673018c06e86db0db21b7436f844b01464e5c27b80c31dee242c19c940b121a27742b989e68673191c5d28ba9045b15e44cd40f18252006c12240638db61b1436186dd0d8e113431d86410ab208fc16984db0252005400e80a300c611f4276843081cf500436286c313d2039c226823d0c81039e36c80e70e0a2d0c39d8bdb09ea1cf45e440e7a80204944f4806508ba1b6438280f10c8a08b40738ad309ea2b1c39e8aac845b027403286c90e3a1c640bc940b09ea0ba427586b3059e0b54169839904be079c800920b1801039e22e806513d203c432286d90dbe039c54484f52351039e03286f108ba27a4a00812501e219142f886c90e3a1b6436e82f7045a0d5443280e717d218945fe82cf05aa2f141cc8bf10f861d2c2968b2307662bba073c13308ba009c02d8757105a162429680e70671219636c871905a60b1435990a8845b1bc436c871904590ce6378845d00ca27a407886450db21c6419c822d845a219416982c50d6609945ef8b47040e2aca432c6d904c6311c1748864845b1b64116862504c60b241748c7710cb0d5c5a3433988ba01944f480f10be20d5419c835505ee1bc422e806513d2500409280f10c8a17c43a588650f861f44564833a987311d45f94ac987620d540328133045a189c312814f15922f145fe8c91015a1ddc23a8c88978b1b2438e86d90dbe0b3c1648399201a081c779921f15cd2b26156845d0db21b7c61c8be50592016c8068c290eb2081c05787c1243e0b8a19cc2f70de221943e8833881e3500436d86d90dba1b7c5d38a8101e22b2457bc73b16792b2609986db0d921c7436c871917aa197c17488570d661d6c16782d500b604941cc8bd917e22b241de8af693d35004225870513d12ea636d86d90dba192c3288bc4974b1b6c36e8ba50c9619445d14ba58db61b745d286471751112e36186c7089647ee266855893d3037436d86d90dba1b7c8fd8ba7150203bca0189e8a3f75004a0391fb08961134a0651fb81ba1b1436186d90d8e1564266940323f64e5ca04540da81a4e5ca05540d81ba1c6c38e86d9281a191405180c3017213e40d889eca81b037438d871d0db227ac05192fb1e795026a04940b8db21b7436f940b0c8a2eb40778a88a8171b6436e86df175603bc542540993d619144f654078db2133c9cb84f70e7150164e280ef14ad500e97d8ef78e361c7477b81b0a8031b643828b2b0db24ffe3988bbca7fb0ba411d8262930315e44c053fb8db21b7c4ce80ed15094fe63509276a6eb1a843595307806a4dd24aec95d260e264a9fbc0cd217d3fb636e83ad1fd94fd636e931d217a04aa7c4c0171f111a26020808a8c33087c3448618a4bf16dc92f4aa395460082806c25d04be01941c24abb89b6134c80645218a422aea6dac2bb056e0abc6da53f3809a02bc157809a9e233c4478653f18dba16ac39253ef8b5216d40b8538d8b724e32059c03901654fb6021905a9faf1464823853f00923f5a9f5d0d70b624fa6024853ea7cf0ef417d838aa65317f499453e5894e010482d53e3819a03442d153e18b7215127efc3711fbd4f7e34c900ca7bb0cdc19153db859e49da9ecc71d0e3606aa884c72b12ad0c8e15e8232807b00f40a480cb0ede092c12b812910fe4ad41919108a56b1b3495a4ae3968a2b8c1de8aa8a34313148d053d78996) (ReplayFast.packedGroup 6 0xb3c75a8cdd1e66337a114c323236a33b4650809102660cd411a8cf3098208a467542358c424f6c31b8cdf19ba33c411a8471237d08a60298335026604941148cef097640348da42298122026426384c319e633a41f893a51cca08a4310863708ea328466e8cf119ce3c2c7508232856f0ac415b8ce11e62337a191c12517fe05341918ce5068e0d3c90f8ce9098a450c16a8cf2a43f0fd411451db818602fc8dac15706823394191c12502420c8c05f8baa864704940998335012212ec6768bff236a32840ab8343068a0cf466e91c119d24a741fa86211f2611d46738cf11e161d4475a8322a383024404c84bb08ce131467980a3059e337c0f8822f237f3a8478751b599b204940908133066a025c25d8ced02a2338c1ea91b319d212f426184c519d633bc67980a305a60b3c1648cdd19be33840f888790f4205e485f8cd6a36711e4114917727ae441458b87152671462e1f88228a1133b3c844518197fe3c3402a8cdb004607cc01580211d9e339a8b6c14519d945ae1ed81d6a2cf189c678514d805240628a1c4c3270633ba88ad0a719dd439e16980a2a18f0f4c9d650c58c46339c599846120fa48a432c50a78a9633b2439c04f0ee621cc4078011090d40f60369142a05301b40378cdf19d6132484a4001846621ac75a800122993f9e6788fe719e21aac31484c504ae33b4671870b0cba21447598eb5087e00448854fe788ca33b2784c0bf1cbd1a3e355862505621a3c81481f119be0b347f38f09046540a63558625056208c43d38edf10ae1ef432e873705c53f9e3d388570e561972004c6ab0c4a0ac47f3800904621e9c3f686909fcf0ac40278771107e1a423b4c6250ed200040048fe6a01b17ac2ee5007874e459a794c8050eb23ca483e4ffd99da11946784fe982a232847b4c46719d90f461e88cd91eb6053c069812f19ae06e4672887d9f1a421a1e8c1b3036e06d466b8cef19ca3d8c83c813302a215242a98ca119da33a423383d11da21d5488a43d187a2337c3d6887d19ba0b44124824d19b633841e481ef04f60e1c77f487da0f2154c1e88cdf19d23d8c0a88ca119da119c2a4813310fa3da4679487d90fa362400290069fcb442c6744f3d8d5633841638f489e773b1c1eb81b5279d3c0614c8ec094a30bc405f82648afb15f49848a510b0215ec4b94927924e3c041b3836316253c06524836914c93bde5928ae916623a1c4e34b9b8af215fc5cd4ab38d0a0bb45594af987ae35f2570d1b516792b465718afb07662b42553cacb167e0ecc57c4a95952a2a9c1de8ae0952b0edc1da8a94952f2b8c1db83b5152d25f649b897d12ad24fe8b68264926f24dc49f4e859d724a1250fd4051645245e48b8a1e930f26d44bd497fa16625b62ab86d6929325fc4c3492792da249c1b289489cc713d48f54c9187c641f2644c04b086131ee05390c698ef010408e4c57809204723b4c2bf0ed1314e36c86dd09ca139c8d74c4b989618943138c909897314c3118c4a98930aec34949398d324e3a49bc937127126d68ed92311369300605c84b3261d2fc605f935e96ab082c5024af58a5e117c4ad4af18c122d5255fcabf15e20ecc5924ac395ea2b0c1d98b2c979739fc5e586cb17b740a42b7c679264e15ba5e5c6f722a12f260af8e84978b4acc1974599a0b210a2254c4a90b324f225d7c01f085d2eb628c924c97573ff40ab4ba9847e098a299c50d01d614ca5d2d0c527a52e861119282973b0dfc38a415d897a439a0adc15b02ba3ab25abc6cf23152cce66d860919cd2c9e2ee8af78b521692577c17d03a52b26343903c958f1a1c30b4abd85da1a148714ab38752086c1524a81851a1d3242ecf0110b9297e0318c98945f1cac59649a1964e2ee2498c6bd062d0766759882681cf48e4221406380c6076407380ed12621cac03181d901ce03b449885710aea264c4b484f5134127b602d89e99e764dfa498c6d9125b268c485c73112a9240625380b909921402073c6d90dbe45ac48080e714fa13d48e049018dbe1b648b585750af224b449240638dba018c36c8b3280c7076436e890b00c625ec36c86dd0e5625e2031c90103b2018c06e86c90e3a1b6436e813d026e04ec4988bb113da441c5f78be513d2063c1a0839b263e2fc24f6c71b0e3a06bc4f683351ec524c636e893093db1c6c38e81b118ea2fec12c825704a231a46228c111cc631424f4c6d90dbe0e145f749318b021cac5ad490b89ea1b6436e8bae9203076436c86dd120227a448585810afe24c407489c913ae13d45d749318dbe1b648f3490183b21b7436f86d9120228bc494916b13d924b6498892c945f076448086dd01de429c48549018dba1b7c36c8909121a240439591da940f0c5430549ed925a4604498c6df0db224cc27a8733126127a636c86df0af203b407589b2933f12c4214499b9e76016a4cbc5e10a0525962c287350b11112e258901c83b3474c43284f510ca076438d84e7014625942f7814d0895259e5038a2f157a0d5c591496592ce21944b280dd0db2265c90186d90dba1b7c8f380ef2355265e2e981db1d2e4f624cac7190d6525964b3896510ca0764364871d0e320e644ca85d501463cb48d949958e3617bc13a852c931f1cdc58b496792ce1cac36c86dd2691259e36c86dd177a4d3c5cb496592ce1c644c789650799263e970886492cf)))) (q (q (q (ReplayFast.packedGroup 6 0x3dfc3948635273518c602e8cdd01a6335c03581b90c5e00747b78ce90c5218c48ba8ce28c63017466e8629009e034c66b806b0c6a06e476a87551da218c4097813302a23fa495f8ca08c63017466e862901a6335c03586350372452a317c4c7098a13046778ce919d6154c9d245cf99e6017466e804f01a600742e786cb0df61bf4097862f0976131c2628cef19d2177427b8f928c5f18846798cd703720ec40358635003a005400d8771013620fc3c187930d2e1ca4677862f09a62aec33b87210cfe49cc13b462f826606e406380a30bbe17742c685e103be059c66c83b503ad173e06b80d517fe10ee2fe86d680bb18bc11f863119d218bc1a58ce5024e034c66b80d700ba029405184c9099e133467585a719e633bc2c78729214e2eda02ec0d319ae18bc19a834b19ca0d0c671863119d2173c679805103720484093806b0c6a49dc2678cd901460f5405f8ca1027e254c4a6843b087201722e7c051037201ac31a801b098a1dc404d87e50f8220f42e780a30186031466c8ce11d6e0f5480882791eca0e1c13b8cde8b9f13140dc8635099213346758cef0b1e1ca41e1873d0b9d18c631780d501ae2ffc1a886d7024e00743188f728c5f035c06a801b17fe09143178ce90c7318c431c86d68c5f2ffc06b80d5003609143178cf30c42034c66b86350e8e21f45058ca0a22b06ec797c4cd19dd282e26284c9099a33ac6778cf107ce163c2348f2f087d21f667984c500a210d403582691416094466c8ce119c633c40d983db01621dc43e08b608e8f028c8da80a3014a2ffc06b80d5003609143178cf3098a18840698cd700d618d443e8f690e8d21f6051868f836642da31ac01b17fe0ab443e868f19e618d412280d501ae18ba31ac87d0c6a338415991be925f3da4787468f8582339415683cf058233941a5887c8c6b1a3c678462f8c5e18d243eccdd056f0afc67984cf056d0f460998ced028a05046718cd9068221f40974095812a06f41e8834119c909063468601125e1bf4120863c925f1804346801b17fe04c449786fb03fe18f2885ccdd03da33a488587a7100e4b2c88a81330fd14b2e26286291ffa110a8d9c2c91ddd3c26056814100ad300e34684350c7d2c1e3d38eb5100e1d4421f800500b5282e127863e92c70aec13547e999da02fc2668f9d19d209a466c8cf108ca028c5838ce10162258c78482d3059e339466e8cdf036a0f5c3138ccf0f463b7c3c987bd03ae1fa49d6496399e233a4679862319c202fc05189632702092c11e8cdf0546336c13d8a0a92c733c46748cf30c46338466e863f1fce258c0a8825c960f133405f80a319d209a466c8f2b1f760b2466e8ce5180618fc12c8b0707aa338a7cecf9d07e6006400e826919b22ffc05f806719da3e942a981510262338c8d9908307aa0d1c67252bf80ae001421f52858d5e1412914c2bf0ed1476e2fe866b0c7945360a18ceca18b02c40578cd904d232825b0c2b516c140560578f0ca00702bc1e982b31e220f0413c827b19be0e1c4534fa7907a200a7b6c47119d92d8635582e28fdb028c84a82ad05a20b1c66f8cdd19c207c47b682310f4e1fb47d3499b8c4611a44cd8442966718dc3d5c4d908b51a3e04782ad018a3cac7a484cf099233a46798ceb0c46093c6508247229a336a241c3e509050b7e67383e3218909a6347824b04d20944671814d025204bc06a832f2186247a134c26919d233c4347825119c608ec80a8cef05be1dbc23d8ced21a20494232870b0a962d8216fc68f047609a46748cf10496093c6708ce707c64a12134c68f04d2093c6704269817633c43478b3319e648a467286ab0996094413483d319c509a6347824b19b648a467282b30176028c9c0823b19be400c13d81ef19ae0b7c3d5826896670b4c153468f99da1a3c05d84cf1666466c66f4b3399ba33c45998ce90c4e2144673846b0176053466787a7100e461c2a58e9919dd2cce23c868f09b202ec5ff814d01463ebc85180670592154400a801904ba06a4881833d0c591a3e3478851829a1dba347ccf119ba33cc3128ce7166633b4235924d04aa095c6708ce30e1619744288eb510164f748ed868f19c92cce6738cf119ba18943558ce104b209546718cdb166644343d3885719da11ac385865aa49b336c59993a2a453094467182d10176093c6708cf1249a028c67484cf19e6188c3559015099233bc6768ceb0e1611942a5937f24521972942d27719e61aac862524d81760b447a3523188ba11bc22a83e919cd3db6313862519d23db467951db811e029466782330462337c0f68cdb04ae338c19b8ce5212a3d7c2658cf31fce33a28e0c1b5237f0d2c6724f619ec246d605f8ca09ec318dc6748cf1014a00a423480590ea23b8c062907f19c13bfe157827b1ec23bfa8a1c471015e1d447878141216d439e22e80a5018602fc66c8ca119da050478750b7818633627bfc62519e13cc612b8ce29e1702f40514ea1824a04840298baa801733bc8538cef001608d67f4823519c5002e75982290266029421e823500160014671805706860d043aa8cdd216e339211ac0c304690c8e0da82b3108108d6029835502ad08a6099833509760c8c6508ced23b608a467484c5238233cc8738cdc8453049419191db1942024425d8133066a08a49d28f7f19d6339c67884c11e16028c679875105a6) (ReplayFast.packedGroup 6 0x337419b90c519c2024405291b319e618949ee87a30f4e3ad43eb880710ae1d4427682e519da0514385847100b60db432d8b07004600ac188860719d2339c11582411c9913b605290c519c246cc6798f49014633a426483d107ce33aa243d0c519c202941628247049e3cac8d98f4919b632842648cf319d200a4675846907ce0f44403875b22da016a242c3d316c111160bb8cd687a311a483e43b9a702337c3ac87c10ea2202c02680a31e560b4c1688ce119e6339486286ab098240845b083b9189108ce2f183d703ad072e06291b282c3459c812939f088901769b78003045d002631a80c7003a2ffc06980d501ae335c035805d02c2002467982c905aa0b3c1698ce119ca337c66e90c50712013c0e5823319d218c467787bf19d643bc25f8eb0846701740048cf305a6337411982cf19be07c431a9167046108ce02e800919e60b4c66e80d319ae0b5467282cf19be0e240f8863510f9072e02e800919e60b4c66e82cf19be0b5467280d319ae18844a9400980ba002467082c3058a337c66e81cb0f3e08cc3108cce8467072c3cf805d001233841628cdd0586337c0f88fe500ba002467082c519ba034c66b82c719ca0b0c66f838901aa0e84050801d08b6154c6778cf10e52189457d41cb81a6335c02e800919c20b1c67282c319be0e241628cdd03e218d43f24009846633a40048cdd0396328402680d319ae01741688ce50596337c8628161014202740358635018e007411e862f08b6115476a8eaf024611743aa817919da3c3c0a081e119b108ce0048cdd0396328402680d319ae01741688ce50596337c8628161013a01ac31a80c7098a1dc475787c102f208cc1eb83d319b23f546714233a18a2d8467841cb81a6335c02e800919ba0b4467282cb19be0e24672826919b20f5c86290810496336a004d0c502c201740698cd700d618d40048cef098e072c6508f7f218a44d481e8cdb19be0b3467291751e61072e0b081cb1eda33c20e5d22919e100268628635003a005400d8009098a13043178ced19d233ac31085531f264df48c5845d19ce328467886ab201e49343a887591d6a1f0442a823305c2197432c833504f21c2c303812f19c60df4115400982c200220e2c6ab19e10026862800919e1058602e80a1013a034c66b8097037606e46778ce51cbe33cc04dc7ed19e101760e280a3216e072c674816119e6007402e84c719de154c7c984f722a101760698cd70366017466e816119e63dfc02e8cdd009e034c66b806b0c6a071405180a50ee220fc0e58ce902c233cc04d8ce50d223cf467841cb82c233cc0e280a3014a017466e80d319ae18d431484c5090905860e280a3014a026c672805d19ba013c0698cd700d6035c06a8635003a2ffc2768ceb090e072c34b86d70cd20f3c66f8335024e07c4799879f1dbe3b5c4068ed504da05841e841cb8136072c672448797fe035406b809b19ca13b467586210c5a121c67444ed8cce072c36b4487838a028c052805d19ba034c66b8635097a12163478ffd27410f462fe84870f560f9c67441cb869e0f3a0e2c3d100ba33740698cd701ae173c67984cb099a13246748cef0b4e33ac314858f038a328405780ad19c23364676854b08ce300c5d98b670246138c87c41c599ae132467584cd19de163c2658cf304d2069c31f826919b202c46708cdd099633a431489e50396071412a8bbf1312336c271910a87a3034c66b91150992034c66b806b0c6a12ec02e8cdd009e1dcc40784ed0136339467584bb00d618d40278773101e3b543aa88eb07a2163c79743d18976007400a8487090a0f9c1f2849719d2339c216845d08ee32841e88f0e89db12ec26c84db09aa33a4677878319d5026e02e8cdd009e034c66b806b0c6a06e427685cf013612ec26c84db09aa1dcc6748cef19d6203c3c1c58f10c5026e27685cf01a6335c0dc805d19ba01ac06b80d50c6a2ffc04d86210c5a33a44a98cdf0f0619ac6778ceb0986163c43949538c6a07c41c48ccf10fb1e7c3f2ced704d91e0e334866b0dae1bec59387828137028c27685cf01a6335c02e8cdd01ae035400e8697013621f4675409b803a13b404d863119d2173c0698cd700d618d40dc805d19ba013c06a80d701461a5c3b9880f07ce013c5ff84870b1a1e0c36b86690fc91e0e2aa85de813713b42e780d319ae01ac31a81b900ba3374027801d01aa035c05186970ee6203c04d8783018e2ffc677895319d6163c877838919be19a436b848707ce33a42ab87aa92a7335c43ec04f0cd61f967228cde8d2f2ffc34b8cef098612fc6748ceb0f7f1eac333896c8d2f2ffc3188ce90d2e12f467546978d4e13ec33386d70aaa1772318c5530f55026e00e80d501ae13b43ab80d319ae06e4035863500ba337402785cf013612ec051869719de1efc3d180c31e8a336467083d705c61aa43188ce9097a33ac3538621199e1d1e3358cde8c632ffc318469797fe130c67486318c5a439c88145cf814a3bba276c0d319ae017466e8cf309da029405184cb099a13246748cef19d6163c85390b91f4e1742276ccf301a6335c0dc805d19ba013c03586350b9e18bc04d8ed5107a3b44318854909da33a4314939d088913b62a480d319ae00742a98cef0ba216342c78ceb1fc613b472a463181a6335c03586350372017466e804f0c5e1dc441f863119de)) (q (ReplayFast.packedGroup 6 0xb4c67981c5055a0b4c67982cb19be0b4467280a1218a002412082690f72431c4338ce310b63362134c06d218a013c650804d1dc61fc4405884106461a4c0de81b919b20efc6778cd70bd6176c13691730b1a004484c8cea84830b4c67982cb19be0b44672804f1942431422e824119b61314674847519e2339c80787590f82431c1248ce2848300a402c87511dc641fa117c0950596337c1698cf30006431467886ab045e3fcc66d422f80060254678822f009e32841688ce505a633cc862823d049241746718ce9090a11a43e08f28845f07cc001804f1942025416582d3055a02840048ceb0772403c673804b00420fbc33b40959d8a33ac7a38ce9012a3d0c6774095809e32847b48cf107ce12f400190c5009e328405184cf19e6188c35582b51e520f4443487c110aa201c04a8b610cba1d6c67183691e1d000e0018ce083ab128428040f19ed21d02001ccf1000603c466e85d1099633a4311822e81e3000c312862719e633a416482a68007072c679804f1942000c0788cdd0c7e075479680a319be0f141638ccf19ca1e8c75a87e7107a1d4416f804f1eda3282078c003039633cc0278ca100123cac0788ce908d2132467583e707a2201c3ad823f048e336c0148f2500b503c61628f48800709a466e85d1058a091c66d8003057e0ada001c04f194200240568cd90006216c0998ce301e20d2c1208ce4857f013c6508029203213246754269839633cc0278ca1057e075479680a319be0f141638ccf19ca1e8c75a87e7107a1d441b68ce9098a09a21b6c04f194248c40278ca105bf3c3c099836c83ab0afc0278ca1014212ec0ea8269056f3d24674426988d21d020eac04f194200242768003100a04cc74e8fa90251013e678826919b20754670825504b2093c66d8ce319ba013c047808d039633cc312910d0f461f9c15b8f4908f20b1c672833707aa0f0c3948630856f0754670825519b6093c66e8cf1009e072c6798625221a1e8c3f3808d011e096467180bd04d2336400482b71e5a3c2c66f82c719ca0cdc1ea87a107820f0c66b83870e5205bc0bb8cef0b5e06c42cf87210ce50ade67481d519c2095466d824f19ba33c402781cb19e6189488687a7100e024400484c919d60f9c85c843f0a921174885812a809f0754670824f19ba0adc0ea8ce1009e08be0e58cf2809f33c40ea8ce1045e3c2c25d824f19ba013c12a8cdb04d23364312910d1dbe0b7c76a81b71e5d0b7e6788cdd0c4a1a3403788dd19d6134431f422f83aa33841278cdd04b2338c678826919b20ab416482c7058633cc6728cdf0c4a06d481e84c5098e33a46778ced08f2050c3f441d599e209a466c90c5017e0754265847901460ab41178cf305be092c12b8cdd19c6013c31283db0c6a3e745b08cef0f7a1f042638edf20461dc216fccf1045e33cc35580bf03aa132c05190c519b60b7c66e93811fe6337a16fccf10d560ab4862826919b218940f682311ce63b7c13d87bd19be219c1668ce4845f02fc0ea84cb0146431416c826919b20b3c16a8ce507ae4ecc1348cd9017e075426580a305aa33940da83d705a633741678cdf03e20ab423c800904ae428c6718133066e3f3c117887919ae1e8c0bc87e70b9e05ba0eac0bf218a09a466c800919d21a442b382df19e6133c05182d3059e0b5466e8cdf19ca01b40f88ccf07ae06d488887a31dbe12f426187930f7a33ac67781d5202e05e466d90bf04ae335c7e78ce285bf159c6748cf104d2336435582b50d1e336c16f876f08f604cc88587e904a233bc67181b70cb64f3432c468f84963f9c66e456799d21a448628cf104d233642f0868f0266073c3b78ce708c20f8c2b38cf316c21ff483e456799e204cc3b78ce708c21a4405f84cf01460b4c1678cdd19be333c3d38807230e159c6764691817e33c4313862319ba3d4c679468f99d202fc348868f00da01bc46e8cdf19d613240519381059e18fa348c0bf001212ec26184c5014633bc67982d3059e1fa466e8cdf08ba019423d8ccf0256339c3d38549100e461a347c26919b21a3c67281b507ae0acc02880bf218a33c419187b90cb62d843548cf3099e028c28282d308ba4e8466e468f80a202fc8628cf104d233648148f5f19e61aac15a84c50cb61eec3dc880d108206dc0d98cef19ae39248b9858d207e33aa32dd0c504d2336400482e310ce0f6c6728ce302a23ba232cd0c522d518d61348cd9036e18c6677914d0fd118be2438cf08ba3031479545cf870e40422d3c64b19e1121e2438ce10b4e338c19fc24919b61d643e087511dc60cfc67283431c6a337c061901719b10cfe04e824919b60cfc1228e3503d63bfc66f45a799c2121c3ab87d700a602741aa8145127e0cd443d83db216d121e052844519b6092467181451e1d111601480a500b107f60fe83490489017615890c500121d5476f8f0f1e3e0172001c053218a3384048808f014a0f148d98f491e8a13b46798ce919de20143118e9d214e266c00180290462336c1238cdc878b32848628ce10122002416482c5058633cc66e8cdf0c4a333c3d38807078a33a42348d891e3a2c1a1e2cca1218a33841628cdd059233cc31282c319be333c3d1883d0fce0b1c67280ad19b20db40a7824119c50db6004812b025215242a9833519de1ca478c85d1078a0e1c2c68444848332841aa848704c2) (ReplayFast.packedGroup 6 0x4a2084c37327260424747482b964a03bc4e3480f81aa0c3a402c3d31e211ff65cb857913091fb633a866f0fd30b3c35345638ac64a345a989730ad62e423f3c5b70a7d1f967ac85ee86370be418d47bf9b5e0e246db47bb85a209123d3c15f038e0ecc748903307191e8e944832a8a731b64366853922721c423cfc67b0c3d1d9e01884090ece01da3c1c20b108a1f14498860c8b5b026c36885ac86f70dec861405d80ba18f23bbcf551f3d1dce09b8f828ed304d49a5474b81d203b44e1474985f23b32223c6472245107e20f8127088d1d1e26084828e830fd4229470b802e006c08b4697813a078234ac01b003e49ec564842e8d230c9c84d468f816a0222341c0ef1c45196e2c2882710563acc3c8843d012e02440e946598986178c2a5843d03b21612326c7ff0ea610f404880568c6b4214096463187660ef4586462f81620f5c2edc3892101174603581ef0e92058a2e7c60900b644ac20645a7897e178c2e6457f88da4de476e8f088acf03243bb454f897e4272276d05d0aa210ea243c047008606ba0aec06f02b912166f385531bd511162a084418daa147428f8bc4887f02d41e7c04101090f161fa845687872a4c55043c1946a0f021dfcb6b1799002e005864d077e19543278bce877f19341df8bd487832a9453e43bf8c0e193496843b9803e09dc167916e86df1a0c71d436d8d0a0874921434b8a3214749ac43498cf24f7c9948e5522250cfe34e8fb4866f101c305433185fa0dcc084832e85c70eb40d542df8bfe4af2165c3a904363f7a15fce2b07310ade00e801902290a9e15380eb01da26c2153c9db01d229c2134c26913aa03a4535426981d603b44d6422fa2d208bc2bc857f17210906169920c846b1d2c4bb423389a6028a117d169177245a42b98b94845303340b841ff83fe26444bc855b1305089e1828bc083ff07fc955897283ff15c48d641c58d0a1a2c28041618dbe4d6a078c159071d029633f82730ce9026e2468fd2812b089c089833080bb1b4c3658352809f24dc4be83b7077a2502008c2c91f99002e5b78b7516e22de2004c6a709aa19d2001c4a70111000600180c519da013c650800108e233c2000c04f194233840058cdd00ba1e44000800919d2154c6778ced19c2013c6508003014a030c66c8141036e178c32c81d719c60f5c67283411f190026670800b19ba0ac4000854900121d447598eb51ffa459c1188011088100260278ca1000602940048095025204cc4974095809e3284670800b19ba00042a48003014a00245ff86ff012a33bc2a78ced08ce111402c8f0f19b600ac0e28e672112339a04ac2b10006130c04a81b7216d025600180a502c1002e04a8ce9009e3284005800319e211a404d848719d9026e004823f025102560278ca10012002c094834900021bfc001809f17fe15441fa8ced0c72115422e862e801733840008003013a013c6508bff024a002c67485510aae154c67681ff19de0914817862119e633c426382b522861aac40586950e520f3c672400b8266000c052804f1942002c3a8892e801700040998ce10a92000c052804f19423acc0058fe904924dfc66d8ceb1e1a0cfc3108443098a33cc7b08746801700040928003009e00240618ff88003000c052804f194200245ff813102560cd40998229000233a404a8ce1013633741a5834306a20d246728ce305660f4c8c087510eae1d643f1800b0fae1f041b782e301e2336c0f9908919ce169c80440f182660cd4001809f009e328480191c119b2077c2ee409b800233a48b3809519c20ac40278ca1000233a40048131025608a400180a5046a1d02000c009026204ac1148133066a000c052809f009e32845ff80c3018a33640ab8ce106860d041a2833d19ba339494e82b1036a18840004095809e3284004812b0262000c0608ea0800b0fa4229400381e200146748003012a3374158804f1942431402684cb013633c405182cf19be01b41178ed5207a1d54310900f1c9a339a117c09b000a33a426580a305aa08ba04dccf1013633ac0378cf3000a33a426580f10006025466e82b1009e3284862804d0d5618943f68ce5045e4354810886b076e1ee45b0422f99ca132c0de81b519de33642a9900c813733cc078800519d2000c04a8cdd0562013c65090c50136339411793a520ba117467887690aa606f4677422f812a00146748ec500060b64679809b05ae0024117844d02621bf48ed422f812a0014674800319e6026c67280f119ba0ac40278ca1218a39942a98ced19de06f467884710ed107160278ca1001204cc0a28129067a338a04dc00519d2132c04d80f1800a33a40278ca10006025466e800917fe03c4094812b066a15442a98ced19de131c25f8cf319d633c41f88ec508e20b3c66f8f331d6a1d449b7900f0046339c98892471c9903c604b800519d2013c6508003012a33748628009026608a4098855319da33bc26384bf19e633ac6788ec508e23c3c7af82cf00ba1d446728cdf0f223ad4799833719c6053c1198cd8800b00240788097000a15240958229026103c604a8cdd22ce000c158804f194243140784005838a12f40028cea838b000c04a8cdd056243140b04005809e32847628f690006025466e82b1009e328486291a119e633c4167862719be333c3d38eb5100e1d44220800526dd025604a8003045e))) (q (q (ReplayFast.packedGroup 6 0xa2c0628d111d56346c1ea8fcf01c9083e060815b0bd6038c0ae8163036617542df81330bc20eb41d483a504f20a4c14f829b089602e405182ad024631dc09283cb1292070c69f84851bc6372c6cf8de5019200cc0bd805107c617420e1c0b105ba4f340eb416395720eb41d482791a0e4dcc149829f089636546be8d791b1e07bc01b83e502c62d9c6c2806b1a6e154c064820f1b221e5c028873e82c7055c0918c7682bb038c2f585d500d6056c06081330bc22ae41d683a902ba01340b181c31a0e34dc9b98293053e0a6c63b844b1b2a35f46bc8d81018e363c0f78029211640520e1c5e1018217542f580e302ba058c1d2812502960f2c0008d4705260a7c14d862e82c704cc55c83ad074a032401381250aa60f2c0e1817b015a058c3c8878f0eaa1dfc02b8f5701be346c70b844b08c6384a06fc36901be271a0e1c06b1b2236340dc8d07009a0eb49b98293053e0a6c22580b901460ab46ca8d7d1af236046c783e5097a07bc0578eac82c706cc0bd80ad03a505760ae80c10bd6038c0e180c9074a1e3c3bf826902f604940a883cb194633141498163196105762f080c10bd6038c0e1813304d206cc0bd81d3016205440ae426982a232b20aecca3053632ca071c5eb02b6030409985e104f2038c0ae817d03663eac01680250387052c0a88ca482bb17ac0ae41c19cee315a0aec07102b204cc0a8814b195a2e942ce40e38752430c1d28133075a09e409281230796057443481c101c636320e0c17d240505766c2817d03663eac011802d023a35020adc0c1075a0ea41d2871d0a32435c4be8a7b01f6112c0928555275e042c535820105460b947a240e59e56343a071c72b1d71037e1de89b681830eb41d480c115a62e3486b40c181822ee455c83ad07520e9413c8119175e17540b9855301be34cc6a7806b00a217ac5d28d3726e60a4c14f829b089606cc6a88d3d1a7234fc6a584bd07ce0abc0f780370162056c3d740df874a0eb40b983a902320f64134815f1ae6037c0df8697203e1afc1e690c881bf01441d283a9075a0f64134815f02e604645d2937305260a7c14d80b901460ab46ae8d751aca358c6af80b1006607bc07181c101be0572071c05101c6248c49481c301ca0572071c05101de038c4a581c302b909a6134897101de24aa35fc3d9076a1afc07489428d7f293c4918e8714950f661ec8903124118be69c8d3d0c5e34fa1ecc0e901d62902060ca4517722ae41d683a9074a05cc06086bf07b21e144c5815f128a29ec08c89bb1a6529ee28c906a928b112c5d2804917191e160e380e91662057c699811915a62e321ecc6bf0e4603041d28ab9075a05cc5228bb9075235740af8b3107b2262a35fc72301820e941d68a4517720ea45748945038e0f6607483631b0a34dc7eb811881832ee455c83a507520eb452281e1016a03041ec8ae90e6e1c3c57e4185830a1e1c3c287c71d021afc18c43d98d2e0f340df817307b22cc44ab815f01d23bdc6998ad31ce90f6653d8119137643241ec8d3e94f706fc53d8d6f02be1cdc3878bc294f7435c06e8a7b0e1e46f253dc2f902be3a446b2878707a6470a522cbb915720eb41d483a5175e05cc52c8a7b126a29140e3815f0bd635725dcc3ad176f1c3c9014bb38e6e1bc25d7c3ad0e4624ce61281e10bdd1bc649986f101d603a4539493392f22434077893295730e944de83ad20024cca532c4f5215128b65d790d6937b1c3c8f549bb81d2261a4d9ca1f1df6295a4d4c3b307190da61da83b313750d9e880836713660da44d44367a2020d9c1b189c4928703bc4a54903928626f40768902928703bc0748942857b28b45328b1306ae2ae215cc2bd057236ba553d00120cd2a5654a8aa6975f4ccc2e991f0975b03540984b9782de16925cacb6b1785042e07d810b004129560d98a5492fb16c44be476983661da22bfc02b0afd2e4636e8bac96f301b49f94b75815e3c3a5b8c5b526692dbe25e9132878b1b141e2483f818a20fa16fc6fb05bd2da62f48c00812b0ea404a4011818a00425b3c14927512d960fc93b496c3029c9dc4b5d829a2f42227c6fb089d2c9e264905e960f152c9c24afb82f64dea21fc199087d19ee33d8fd095df19e49ef4ad38a324faa225c0b908952b262d88546958b39dc9824a6f8dfe29ba0b4c3a702d12aee184931c956b19e498b4aa58b6a4cea544c6df15690c1e183925c8b8b2d745b485c516c929f6337867509b2466a53cc4751f2128ce5198ac514f129c628c8e8b26ce05c2535c0471d1929560548aee947b09f49e54a39874e0eb499249d1808e008408a909b0456105c9c641d5899207521f6c03f08f61dbc4e884b11d82087c216842907da40da51ac0ab20f601d2505c46119210f1636586d30789279608880ff22f121fe2f886470abe21fa4edc3e91d790e461c88eaa86bb0d741d989d490ff21fc73c49d585f61bca4e1c12b224a04c24d8c87f1cf526b6083815693131bec28c8558930b1a2c81c497d824a25de3f290d692a73e2c876493785a6098a498c6dd20d924be2148e2690ff432c40f418b880e142c075818a90fb309428047bb8f7638d41cc487b975e08aa43cc0ef030921ce5e1815f13dd21ae4358a5515120d7c51c486b90d62aac1b28ad290d70d5c1ad8b4690d328f49ab486380d201340538ebe907f133c942437390fe) (ReplayFast.packedGroup 6 0x1c3c01791ea8483471474489a8838721dc77d407980f23b243ce40e58fb6101440e40c1a622008430290bc805f0eb41d4802f0e1e030439b80e482bb135424a40e581ba435c8f38731176203bc4f740c1818200bc07283b305f61c3c55c83ad0752070c96d835706321f0c3ec815d0719070e39b802e82e7087c8c440c1805e030438787310e6e2b5a060c2410e4603041d483ad024a049c0e190d7126603940178ab905161c3c0b9428b87520eb409281270386435c14542939f8224ca145c70f0525061638790a882e716fc5158173121e277c2bc89ee82e705cc4c5897b051624d20b9c1c7030a15e45e181731519061653a818517310a5e4da898713be03a453a4293805e0eb41d48bb281cb1c3c07242418e6200ba0e1c11915a604520b1c01d00320472072c3a523a200ba06fc3ad1dcd00be1d683a9074a1c7413c80e515a6435c387824102c600bc14980de805f058c12081c30e3a1c8c1d283a9075a2ae406080e50e1e435c06e8ad30a5617842a48297138a2cbc47188e11696057c149891f0fca2ab475c8619026616fc778820f167a161c3ed87df0a2e145441487c70f120c6c0c4802f0e850a5e0b187090181058e1d280e50386090414f871d07520eb455c870f21ae037453d8ad30e4209e418c87c30fb2058c15189c5052e2cba151c3190f861f6439589c71662057c1c782671c8619d214fc2f505ee0be485e8a8e852f2d2c0af8ef91d720a4e2928125022909a61d692028483039438790a914f6435c56983ef019613d481d882e83870ea438791a482871c7494185f5082e033c53540e58e1e46ac0728723075a24cc866814282e7057c9ae8e7d10f1050e1d283a9075a2ae406080e502861c8c2f7827914ca09a40b981bf024a3d647d881c30aea2b645238a9b0c62057c0778d2e8387070c5a541438e1e2cbc2ba8a65160503960608ab9075a0ea41d282790b7e03940a1894f163215e43878b2e82874b345db8241028625042bc870f1cad050e286815f0b2620c441b87c70f161c3c39586f112aa26cc0a18e90848314344ab89b515d229642bc815f1696164c86184331061039606080e506f609045928b4b0aea2994586424181ca0dec55c91bd01ca0dec120850d23550906072837b23560904072837b0b7e0eb41d492030e5642a40af8a1f09ea13bc2c98b0b162620c420091c884d327142ba89c0848303941bd826881cb2ae41d285bf075a0ea412090cd01c90a2e0af850d251e3bea072c3ad04d2480c8dc80e5237909a613c872b1cad0396286815f0b2620dc3f08ef101c9090655789c715d229645988b25105614340af859310621f1c86c8355218621a2107ce830719070e72b89c514ae2cbc5918aad02be21e48198ef0830b057c0c241639cae1cac574415d8e6221ca072c72b1559038e4d383651371037e5478a3f06b6395a060c0e30182430c17690a8818303041bb83a515720eb4060817301be038c14d8cff052e357c01781330bc209e41e58d6f01ca35740da8fab02962e92072c14f0181038e060812501820e9455c83ad02e6037c6b285e1079635bc0718d6901ca053c99040e584f20acc09980e5029e3572071c3a515720eb40b98d651ade0acc099835502ba038c6b78133075a09e40728e611ab903960da81c281c70e9455c83ad02e635a46b287230e3a09e465580af01c60ab40728ec319fe3f143ac87c105ba05761e983cb1add03961568d65195602bc6b4825b1abe0b4478883d31add038e1d283ad02e6359465580af1ad209e407183c9053e35bc6af82b31009038e0b983c91aca35a467f8cab1ade02ac01282b307a64f0206fc0c102662ae41d683a90e46038c61285ef01be0394092814f029a430c107815d1bd6378c6f48ddf196606f49b98ec5146621a468982ad02c5083e060872301c617bc0a790c3024a037c55c83a902ba37ac1078dde82bb030439180e30bde053c8618c2505ca028c27390a881cb03041d28fb081bf03041d28fb101821c8c07185ef0bc22ae42a483ad075209e406f937305260a7c0728549024a3d640a7814d218605747018cd11baa36a41e980af0bb5057615981b904820134057815b1c0e354c6eb8dab07a607bc3cc415b80d6163c25f92a881cb386c70c8dcf0376163c25f85cd107a2de47308cc481bf030439180e30bde056413c80df1a3604cc0928f59029a43242ce8cc481bf030439180e30bde30940ac813315720eb41d483a504f203940ad90c3024a05747ac814d048209a470390c10b1e037c4df42699466163c2ce817f1aa509066698cb9041f163c519415d8182056c86180ab056606e416c872301c617bc612806b02b204cc55c854907520e9413c8f59024605341078e4302ba3b1413486fb04820f8414583d310d228cc57182dd0f7a1ee476887551f8a334c66685cb086e10f2145ccb91bf2430488c8dfc84d31564291824184de0a8c109821d00410576060872301c617bc0a6812315721c742ab855102ba1b4c72a84e909d9083e7018e2f19a221a451981638b96218a0aec3a9074a1c7436b93c3061d056e060872301c6053c2f740e5829e34a486181251a2a21a451983d30e52163c6968d2727b609046888fcf1a1d038e0ad80c1026617841d282790baa17ac071815d02c606cc1078d1501ca344c1ed80b103ae1e543e0812507963b1c68d40e5874a)) (q (ReplayFast.packedGroup 6 0x43c42ce4905969225ec49046b9862e1ae4386474b920a1d2c4a548e1822203fc81d45d58b52175243bc72b16290b1643b88e113550916162824496bf1a0472749b98dbe26e25a6c4f516912d0634283a912612c660509386959f029c56747e585fe1f9202ec2c500b925661b88958945b16a45164a3d814e28f21acc35921b520761d2881c9623030c74c44158bf210522aac06b0aa90d1e1a38bac94df007453745cf8052173a4cdc4c513352b3e0188fdc93af06ec9c849d388d24efa34ac0170d29169e0db85a68acf04ec2b3432381620c8a4c6c0b11e7514b6061852c8be7263456745718e6e1ccc59d878314010ffe1ff85f30c1515964eb85710aca274a4a3cb110af215d44a34b119296160457f494d8b022532586c68512612c2e202840312d50d861b0892095d710142018aea86c31c0c39b872b235629d45478957162a15d437383610d7525362b4894c960b0d8471e4b0385fa1b7c09392b125652be671b909685330a648394ad1825a448428f90968fcb0df41d187e5264526b64d6864717ad17d638185f521512aa620d9280952f191c49f4a538dbe4c3251bc3ad00fe0db249fca9715a1104649f8262866710448974235846a191c199498d931a0d6c1af8a52931b2aa41b28a3686672e6c4c6410f955e2cb44ea8ae881fb043c110821501f90c0600e8128821f0eac7f58333021e0c0207ec3ab01fa0c0419645f592f617d256cc737145d2a3e39b872b155d1c1e039870693672a3c15243d988020f622fac9210bea193c8554683948a414a2fac9210bea2d22175c6dd05d517d63418ad923da1a0487692830bea4d4c57c45f5a1da1a049aa92830bea1bec2c990d692a30d7c1b089508e0f03ac000468396921c0c8d589b317421c1438189b31c7e4a0c10390ed07fa1c1c8f3868324052be63598247277a18fa572c73116752b8e04e823d25a92b6632a8a74958f45e431e4abb803a43ca55cc0b303612a9639b8ae4882b10545634aa38bea445c1f492669537373c57c8dca8c3741ac30d851d0a3e0892541d2f9200125161118fde8487090c5a44225844a085c01046438c864944112802091f338dc47c461b8c36187c3688944848747b427a824293730eac97949538e6e493c8ea48f98216425a121c9b904861a049aa933f24a238dc54186db0bea4c0a121d1ed1372090c541445185e20cfa121c6fd21da17d411f8953082a499c2fa82430dfe114447c49e19afa341c13e8d8084871bf435082430c79275e4f089d6951f482c1544a838e561cdc5a2864f161926062d886dd020e076c317859d074e498476081b092fb25f44c08b9294eb1cdc8db4a57a442097a0b3c0c902cd293e1769144931b26342b88974948f16a43924a458a3616ac520cb97019a1692228c69f08a218ea51fc4e5272d28ce39086b2944f010415549f786a627961e380a2930f273c7a646018226261a2ffc6010bfd277e2dc86d113ca15022ffc6d10bfe042c2a049cfa7d215024e0c71f0d6526fe569842d14f526ee0259278937326dc4d9c7370e5626ca4dbcb4912f713d48f647fd8ffa157c2b6897a936b4bf409549b3961a195459f49b180be09824d6c7371681269e0ed89ac93173aac1314907920e3bea4c3c101004125f62b6855f12e9017637e82c7059201724bbca8306ca2cfa4b8cabb0255256611b821504c1253e110833092930e949b249458e3e14fa291c523256d250e49092c6928316c44bb43498df60d223a7c74f0e1924ae249866e8b8717142e185c916bd24863958920924b1a141d6920892431cdc586468b8b661a2a351c6a30d4a028a487c2f7088d061e0c38594920f057c94742eb8a324ada172c2e505d506be0bb81ae9207098412e803f017a019a1a5c6d1069518be2dc8aa5206e041c0ed859d0bde011425880db0c5d238643b8906816f02dc04445d18dbe174243cc5b5074e418243bc0ef01d62492439c40712b11a2e345816090c71b7c1d59060907b0d0409746bb8d764b3a418d2370e6e1cd4582453382be14cc820838c905f1cec57f4829891a19e427984e1067e09d4339481d84e6496405244f196b213c45b948099356082c4e748059eaa1b5a3f2c0f916f51f0e10a92b30c0613523dec10d20a51ebe1d383ad13ed1e760c681e08f33104c3f340fd821e03f23cbc0cb02551e561f184088f0b10142f889b08e871b5484b473f8b52418235fc58d09291a5e2c681648c63088c8c4462f83563dc40d345db8d160aaa2eac68502c117461d1836e8b97143c5e444e189c23c6a2cec5b90a8d164e36e80cf0a7629aa2c3c4d10a4239922aac06900de33f229bc227057f0afc0bb4529874a0e62292ce370a8908be9498aa283ff08bc0ff451780a2131476945158a5e1962276c10b0a851036297803508190fde1fb810889ab1b5c25bc529096d0b8e0ed85b505c512de293802087ef0fdc99b44858e6e1ccc58844738e56287a21ec4b7203910de05284d5206110ce33f860504e219c21d0c3a504e63c5215fc2bf07410f665a68b7f080a2e121e4c5c30b822d8a1c7c6dd1ef90dee0008d3d04fa34fa1b4cbdd17be19145ec4337976215cc5e6431b944a289c3228a22862b009c056813500a90c3e062850485eb082c22342dd880e14dc19b42d985a217c418a42d18c9217c46ac42a38c920a7e425880908e50a2e88f894a805f) (ReplayFast.packedGroup 6 0x1f6c1c6815902be46f49998b2d021e15b43a7484f8c8e2abc373895710e2211c3e9870d2252043c2bc83fd0e0329ec8d546c189ea250a341d2570d05073e5b589a28393072436081cf13cd1b064aa81c913891a9e3b7825e8cef16c483589cf1e69111617f83a301160df4222460181160dfc8f5454181160dfc85444459ec64192208c0c51585103e20786008317268c4f78a291696071c0c543b7878a19da0e6c1cd12190bc62a090470d9a4aea045caeb011504f617884e50d4d022e09e874316e62b74045872307460eac1d48743027a11146488717076e0f2c39084ef0822018427386a7067e1aca353c2e91e5a1abc7628672882310a44a187210d4e104426584fb1e810f0e73584ef0c1610a408f8d191c2635b44f1855d13b90ede4a183b71d0a2a4454a872b080a2a3c39b89510dce2ba449f83c305f617c4360850d15b646f229cc6492251111609e810d01161c8c222445584aa26b2190d22104b504f638b874323de1d0c427813d170e1dbc190842924f6088c12243218e2e04f404587210e862e1c22a876f1f12091436f93b10642422429c91eb21ae1c0222ac223267e294209ec717027910463598937082104f63a18e630e862d7c38b813c827304e41ecc95b10e6258209ecb050a722e1c3a1808b07460ea41d591eb09de250c4cc83cb08aa1d344b589eb07b237c46a28e13027a24ea4b5c74d12860f2c70e8e151a9237dc68e891117be14bc09e807312d511564a1899907961a9c82e84cb08aa193e00f8a9287b3182c4c8864f07b126664cc83b7152a10140274b058a72022c39185468a731d0c29c884f8e2e398a29cc71701160eac29c87210e862e1c194804914a22e54427808b0e421d0c5c383290a72012452891eb09de3e24122404f927e3a140278a95225249d42c08b05151d29469288a5100ce09125cacbaf178114e63a18c9109ea022c19487430a7200ec52880668a73022c19483ab0a721c2c5c382448a73022c1948743170e044c64884f50a7229ec4a18a5100ce091400f845717312e1e3a18add09ea2e7256ec08b07460ea44a8874295874c9c17946a795861a9c5ca4ac39c2233042338e1287872a5449f8999076e1e141e145398e4214e4835484f821a2fc22a2c4410a891a9e236845f198518ae6c58de107b637ca050c42d276247f430180a081171b7c0458c910b6a41843a1452782da16bc29384930b49122e2f8862b109e183207ec3f101f90ee61dc848a81431fb40508008813f027404f86a69527180c55a47bb89fe3a6c030815687872b0c1e183bd15262b72181c01104c5022e651830301161f9400e82ff0dbe1eec1f883f50e2e1d0c5c38aef0e012e2e6568d20970f0bfc7fd8bc297032d0c3988bdc9323193c32a8ba28f770c0c04593230292022c18187e5003e0bfc3a18ca313221eec273922104c5264673486990c7e1e8e12386790d650fee39592c48437124c1fd408b8116086c3d1808b23d61a2c045821b132242a2305cb81170e2e9a045c7430e2e022c1118bc481171d0c64884ef19221d0c27a808b065b29d491a408b92860c0c648832d08521d0c36f90610b5232c4652808b0796182c4f591ab080a38524f5c6550c922e0468c8b8b144a01cc4f5460b928624fc54b83b71522182c20292af237932c66488ae50e8532b69018731140601cc5894ae589ea254256dc5d3154d2afe3968ae495233a142ba83b7957e2b6c1da83b7152132ae38a90a8865b04341964ca5844242d2122c265048a0982651c303223e47aa5c3c401080a2e1a5c0c403080a2e024d6c06123b10da64d68368973b2e748f541c98392071c59a4aeb99221c5c5324a97952a2a5c742499185da1a148ff41cd932207344aa4ab7867e2f223a1c71721510c0e75183028c1717c430582d1080a2bac55b83b3161d0cb63a1832c994341848544a45a4ae2912648c71723d5266649f86491529254699485fd15de1a64753493b9332254449d4ab58cf22ad43374bd389262e5a5e1c17120c92e5666284631c2d26b64d6864b0ca22f4a004c27700112dae5e18ad716d62ec20a2c141028a361a0c5cbbd171e2f645d8818b13dd2dae4f7853315f9122e2458fd293271cd42bc89928b8319941cf4337866e268a1dfcb6b077e2e542e08bbc989329ec76789be98074ca482e4303860604a2600c4cd0a012ffe0628a78973344f47108cc717312f7e8b085770b022772291c5fd23ae148c0104911922228642bb891a97af00742174bd58a7e1c7c30e413f99aa04fc4ec8d968b7716e42dd842897a340ec6e646779cca19da5e7c5b709712f365e686250c4e38025e6cdbb0c46371233bd0af0ced0026004867097933d543384bc58d024c625e0c049085d2efe31b90ae977335546ec8d9719aa34ac6e38ded03e206045d68efc976f366c686827f1b5d2ece9eb913c975f007400c811696db1bf479c45c599aa3f1c69545c389960c3a1e4c5c30b8a0f245b64bad804e00940004ba1815a075a5ccce2119952e4e21084fc971b0094782432b86560cb40238e58970b101494c8e7a8c37106c30d4081820e02025bfd17926052a861b28aa096f747b42778b4894d313d471f4a5d805e4fc22afc55f0aea15a4534455f94ba157c52d4b73a5c6088c3698dcc935708a41cf494b8e0647ca317c3a70c5d02060ed85b5075a06c403f8081206e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22050c0eb01160b2c3188e8f208a1c8439182150442151409e80a0845f251439086df158a393a10dc955140627145898707164507c65d38573178d00f601e82cb009d04060658020807b00f402789450e42393c01e810116e62d22080c03d0446013c1b8904500920bf47f58e59007a088c0278371208a0124080903b0e063734854413f92662d3c600403d81d62d2401e808b02731bf411f8938822f11041924105824e045a01ecb7b020a0c8402780eb01fa00f43cb9322807b0c8410a8221007a013c0758b490cf226dc09e838b065224c48f6403d81d6013c19080fd020a0bf401e83a306561c0c027832101fa00f45a4867914a503f6110821505fa1b7c1178603024e4aca01ecb490642085411084d5027e041402782430d5203ac3818139043600f4977826325aa02cc04e836a807b085435484f501fa07fc05981f10a0e00f210dc2550436095423e844521e504e65a48321042a088426a813f020a013c12180eb0e0641dc747921b02720e6c13180bf25a90e6e35484f5146607fc34e836b84ee07c209cc25506d64bbc5d98d5519aa382409c8e2486d70a2412a867900222aec5e4413f864204fc02780eb020a0bf45a487030dbe0dac37f897b189247aa1c5ce8f0e4614921b5c221042a38dc1928303820204aa09fc3210496091c0278105044208545a4867904860bf407587030dbe0c4418183a3264604fc1178f55019a0e7c33483b8827f04fc214821a827f0cd427a81ff09f238246f68087027e17143ab87d706d60f4c1ed8e1d1b2e20044f243038dbe0c84110804f05fa0854181822f024e3d52181cb490642085411084d50496091c082804f048603ac38183031d1e28cc22a847d0a810c0e07e821ba5de2ecc7048e25027e0f6207ed0f308fa2a4c07e8bae820b0414027832116921c0c10d85d123d5086e110821502420e2a082c04f024a0c84110821501d604140868e37064904f621693b123fa2a4a082c32104422d24075813d01f2086c08287e507361a6c181833e87373d5433c8bc90cde09d424780a3060748848d3410581d62d2410d8321042a0c0c299869d04ee013c082921b04861aa4008898f03e10c0e0278105027a03e41908221169219e40758bc9215a45fc9fe421b827a0c84194804f044208545a4823b060615b434d80f91eaa1f9408282fd0dbe418451f90af0852086c2de84fb23be27941cd421b896e086a2b6c7a316910c0e190824b027a03e4194804f020a088410a8b490cf21b7c26a88a717921154181854197322482181c4f5060511563d58445a74a2a4a181d06106c216f209ec04f020a0c845a4867901d64c8c7478723027a1a6c22285330a820c0c22a8e6125c907c66e38d2b1bb237b405581f104fa3b6a2a0c105040b088409082048a67019418144d59ea210c49c48a92888b03ac1908b49027a1a7434d824b136e055c3dd81df014504f65a4804f0642088407593231d1e04f43918105040e090c0908205131e1cac3818a750e6e46f48d5929b162904f633c813d0d650ee612386b286432dec190438d97e20df2190c04f01d6411417e838d06420dfe08981011eaa42f2190c04f071a0c8417e80eb1fd639a48228b490e162ebc0ac83b906fe0f2e33c8e410ce50bee17e8feb05f50ee63819001266647aa1c6c04f01d641141c68101064204aa1c6c321071a0054095438d809e03ac82282fd1fd63964190cb490e0647bc190438b9eaa0ee4010432181d639a436f8b49009e0bf48228feb1fbe1c8c4a7810d01f2073c33c838b003e08dc3028e41064219ba1c5c0eb1cd22d2402782fd208a3fac4a7810d01f219e40ac8bc906ff45fc1bec01104c90c86008825c82b3229c9928158839f3d540e786cd1482124c2488021046e45fc19043618042124c3bb43539eaa24ac0104325a7163a3a17dc2fd06a641147348eab02b1096e11d932704b9081610a84b717a64aca0e7c4d5046e2ed41024159a2fe096a087c733154903ae1b8804e81cb1c0c32a86c0809f18c402780e5088a1504300808b06fe3a1454a837d168213d434589430caa0d82027c0e5088a022c1bf8e850e6e022c22280e506fe3a1454a85410c022b9454b872b06fa03ac58a84f51286100c02740eb8a8213bc30040e58c0211142a0808b06fa0dfc072810f01d617545a084f505f61cc40e792e9176103ae08780e50a8218040ac82fb01160df41bf89a313de071c5148ad7088a2bf42a083cb06aa1b7c33c84ef171e01cc1c591bd148e0c941c680eb20a646aa1c6cd350d1e00021c5c7a701ba1e9c0af80eb071a46ac3ed90d70fa627545de42fb8b6a218a0acc73101c9043e39b80e58c0211142a0808b06fa0dfc0878955167a2ab457382fb02b22acc2ea8b4109ea099c5978b2312860e2c2bb80e482b318042a086791372043c045837f138a2cf42228ae716962ab41be89550a8218041aa867915ca2d0c2f88533237a15b43ed87df0fa61e244ea8b2b145a4ccc8288b2302b232b407581888adb2b9c5a58aad167a4f9c1c6826702b24ccc2d68b2b162627543e8884505a21b02299c2fb16961bb41aa815f071a1f6c3e9885913aa143459591ab12620c9486b410f8c0211142a0808b06fa0dfc1aa867913721cac4ab8b3f15d22abc4e3810f0baa2d0427a8b31164a251c299410f955e1b9c4e38ae912ae2b945a28647109e) (ReplayFast.packedGroup 6 0x2c3a16ec7030e561cdc16e8b14865716c436e90611c6e0a3c84b853f01f635c43bb4329845607d47c042f5932649a20b6d05302da149c867811106161702173c703001221a214fcb490e0647ac2778009053d05662028158853f1cdc4a5872b234603941038703151e47ac85482f7088e2d1419284f515de1a642fe824725cd043e7c4939481cb462453a82f523da1cac08780e506560ca438481250e0642a427a918905ce1cdc2d8824312420a7c37e823f0bfe19041a58676853f2cb45a2829f05a10cae39b872b021e0394381870906561bf411f832f927242a2195c00901ca090c38182dda3562d142f8825b05b90ca6395810f0e060024515410f821e0bd2175c0610145043e004810e840b49240c4410f81ca043c12187030e56081436e91e90e6e42a48f591d50b624984502895305ce450489892a301ba212c1338815212e484c368847f1f3d0b9e3818403027a2482102c0e504861cac39b8204821f1cdc087867f05ce1cac38190a923d624c427a802f157a24849768b2d168a100c15182d085cf0394121872b040b1c0c59290a923d6081427a85751241043e39583af05ce043c3818a5905f20bac8548ae523d5043e39a810f15be19e449842e781ca090c3958a59140a2c9412d8407228103968f680e516910b6616c835b15410b66526835f14610396381800923e6039417382d885eb1cac91342e7949e1cac17384f50bfa2bbc34c92e7064a3cdc12689531a2d0b9e3958a4f00120b9a175cb4505ea2812173c7030e6e2a3c8f38b4505d6281216cc72b244e0b9c17684f512420b64192c67921c50b6600491e924ea0ca439b82f9168a0b4416c884d0a121f3477d80dd212e20aa173c67900120ebc498832506520b9c39b8b5486531c0c8e88ae8864b00248f4432180ca02fc28043038a3a1e620a1c14321d90bfe0048f7a82b706ec0ad42fd88de173a17dc519231d0bae105890e85cf1d2427a82e6814b029421b849485cf101c2018b5a8597101c30842a98e661cdc5908e7916510a6628c84ec84ef049410a425b90562962117c70325a5081638191e7235608148ea4223a68a0992110cb1706ca157a10dc6d111c24f820d7c5b9002a04440d74215a1ae2b4c107c1270229081607786b723ba1c320e7c85d1f8d062e0ef833e82b315d4298413f8b52168a090c3bd02be083a08bc48724f9044e0218298813b1a1404e82e7059a26cc25982a8820b40ec19940f993ce27742ad89e2809f13a47204009801203e41d1804f06e23a3c7ef80cb042a2c0c09583f715de32aa07ecb9f080e2e0a07cc04f01fa03e400482fd0df60dc411f812716060bec08982ea81fb002407c804f06e22c0c82240f9801203e402782fd0dfa08fc5b6894f02420f348bc82d50c7903e6004804f0dfa1b7c2fe89708013013c868800881d747bc8544009a15247bc004408ba6562df2004c0eb001200f4045400980120eac07586df0b6a4184050808a807b43448f5400981d6022c19090d10dbe00241d1803d0e7e47aa050d069215100f6075803d001203ac17f9323074626ac13a80a101f216f496b90a881f302842d891ea81431b7c00483a3194100260758009007b43440454009827a03ac04590d101d6002401e80a123d6047c99940a18116411411086ff05fa1b7c09387c2807b00f407e80f901d6022c1658009129e028410a90a90cf20d4c34e90ad06c1028601e80fd01f203ac04580090142253c17e86df1fbe1c8c0e790a881fb03ac004803d011641147478723040902863de8008807b00f4075808b0596028497780fd085204240c581050d122e2a082c0a101d6022c165803d01fa062c084842925de411490d8b8a81fb0284075808b05fa088c4a2832f0e424d8430e86cb045d028600481170c622912004c0eb0116002407e90d1014103f6092808a814303ac04580090dfe028407e813f0476041427b91ea827f022c17e82fb06520caa082c00901d6430c05080fd01d6022c0048125027e0884082413f81d6022c1658009014203f48548125175e1c2c0ac838d079503f6075808b208a03f400440a181d6022c004851901420c94089813f1fc229ec3918fdf042a392420f413f81161464192840f08f62562050c0eb0116002417e837f014104f673190a88213182c278400981d6022c86890a91cc603ac04590d101d6022c01e82cb0c620c0c00490a9042a086c194813d02122a4c23f80dd258e182c8d592012482126c29a413d81160ca417e832a801303ac04582cb04360c0c7ef8009002e0064198803b02b20dd409f837d07950026075808b06ea03ac0458fdf0e420b2c318830304361a2417e803d0dbe002472c80f91eaa096c0ac8021156a2f241fc847f258e47ac13b834d06fa0f0c09e8b8121d6480213bc6af04b9096e045917f12b10026075808b1fbe1c8410d82cb027e03e47aa800904b6098412e806105e504fe391813f0e71086e01e80eb01160b2c822822121a20c0c318921b043609dc0908f5484ef0c84075808b208a085417e82cb0dbe2ad413b83f91c8109de075808b0596411401e86310606486c868821b024203ac04582cb208a0854190803d0c620c0c747822121a21c841a8921b043615bc13b8bc9223a018455b421b84361cc40c5432181d61d0a181c303022f03ac08b808a86070434181413d95c22f62004c2370476)) (q (ReplayFast.packedGroup 6 0x2408d43d9827636fa1e6cdb11af63c9c6db43c583020f12182cdbf026604ec7b18d3b060a3fda1e2c3c51a7508a60be858d045235821e5c54b1b7d0f1e6df84711b850f160bc817d27ee358205fc0bf018a098a1e1c1411b7d0e561ca8dae877b308c39243b98416183486e8ef281e3099c07842c5858a256c4e480e914b50eae0da88408143028471f439f8b2646221cdc0ad1d510e365bd8e84871700f44b342d9807a0b6453b8ac106ae2caa1bfc0450ede11ec258844b1d8203dc0838429207618621bec59f142d0dd61f284990a9e0dc6956807686d700248f343678e06090c1c2436580da3f0a1b1c43506c6093c12a8bcd1b46370c9b68e0e86c732fc3118cbc86c33edc2218dfb0c5236e21afc0c90b1e275a1adc2c1098e3c6439487ea86a72d8c3988b00866f1cc455540f98aca03e217ac2f5066d0d4609592f7025106c60fb880e835b06b40d8434d975a01520d8c6810cf613242fb918921fa166428d81b122fa16ac10b8986845f130c11740d98dae399c06c9388836317dc5ed8bcb23d506b62fb856f147d02d605a920a819b06c40d680cd274d07ee2fe869915de4ca44bd92e703f60d344a88a3723e90d3633c86dd0e064c32195ccbb0b1e329a189c03d123d0c3e01e85f285d707d4004822a8563082c7e442a3820e18bc0ed900a854300bc1558fcb061d09de0218f7127da0a84728422f815e0ac44e9421b8aa641e208bcec3022d06be25192ea82e700545eb41538d9a054a060cdbb0986370201ec0090079028620d821b0c2d00f601e8173035e0304868872b014106be01e817321a2030405bcb3d0e6202864bb8bd8807b02dc092803d035e13d401e81af01421c0c11782a314d24f5c2778f3704861cac1a687371242254c59684391a4908be05080c114e907062d888f91c6e105c29f41af9692028205bc22f014300f405084f506a202840d7803d21a238fc13b84ef024a02da0d7c0a10272028401e84f506a20284175803d21a213bc8f3832f0d0206bc71f91ab1e6e4b2418992c707ba48049018b81143e0702189d2c9258e142c9009203080248fa05bc92706560d541b381190de202da175c351007a0d5430d906901420a8c340933f24a206bc9aa88f90626186c277868124a24cfc9aa88f916ee0bac21c832b1456242c5bb856b124e38fc1b38f3700e6348a050c355014108de317823686a303048689234816f01cc000874d016e486c13241c1887201cc20080010382347a199c68124a2109420a802085bb049c11242a38dfa43b411f8aa2842b1cac4bb41af878a4b6430b41538da225c2060c0c10df2471a060d1eb035e054c06090a9027213d400482eb14560b745bb8649080a479c398912912aa212c2bb9126818347ac1518ad321ae16c436e8153001242a4830802f042a049c1d380c114de193a151c333035e054c8f582a302a60c1437e93f50f2e1b4484b4333a3d6054c0d7833305470024189800914560bac85482a309de249a151c00909ea2ddc16884030e620a8c2b5895486670d540a991eb215208fc37e89b5079a0b1c27a8ae28657280c91e89f0862729dc4c1836316550bae4ce8b4306c62a1216ec97916460d8c53942a99f2a10b42a14153807a449453282eb007a054c16e830509ce13ec4f2902c82a70c4c8928153001206bc09291ab06560aa49128a60855346ac19582a9141a1924512432ba3ce0cac154c20b05510cae5068a1d0f0a2892189c2eb06aa465c1e3803d25ae0b72175c03d05d6449453242eb824a06bc89292c7035e054c1758333224a00242028b8123ce0cbc15485f10626157494a42eb86560d5416e868505da1acc5d4869f0d420baa195d1250012479c0d78153007a0b74572912506664b24105812505532e04197832b05520fea199d12523550cbe9ff8b2a86572df45de8bdd055319245c24223941e082c53142139cca45dc25c415385520b74277835505520b7427a89810b621b74303812502a6498434184e7042608ec199421385da084c131805f065e2be20a9c2a905ba16c41aa8125065608ec0a9851b09ce0cca0a9c35505520b74195823b0c0e16c4004909720d6043c1118153268d0cce2ef8c2501450cae303812500120cac197833320d6043c13043338b62146c0a392de865f26040048b668657181c00485b1212e151c28e810f136210b216ed1252151022e0458bdc855344948f541af801208bc09281ae84431b8490241af96f606ba10ec6a3212506be004822123da06bc1218709043a13d45908485080e0aa210ec22112420b7439b83310e561c0c10e91ab10fe2cb216ec6fd047e0b72154ca8b14020aa48f0913085bb1c0c1974221801247b40d7860706aa088411b80e5169a08dc2d8810f20d6151c83186d50a3a042c0f981f5256a26ac5b3898a846f16c40ed81071572269a110d1ed169a06bc8f6862f01ca16c4303810f0a8e418c0a385ef25ba2d220d7c009035d084e11b821304b906be38192d3035e2d2434282ed047e0d5413191ed0d661a8427382ea835f04940d7421d8e560d320d7d1ed1692090c30382ed09ea13bc0d781db130244fc2148c37190e31a41ed8331066506be8f68b4909de13d412181af04420b720d7d1ed169213bc072821d042613d430386dd0b624984341832a80ff01fc0d7434d950e0d945a243338e562852198c4050806) (ReplayFast.packedGroup 6 0x4341ee8065019d0a9e065810d054e00248c142a780a6098209bc1371a1a0434153810d007603e4067847d099604dc68681a5808242340d28c471f1d0a9e065800918ed04de6e1810d007603e4067847d195e36e46de83e508ba01745b080a709321d4463d912d0fe209e430386091b36011c1758daf04fa1d1c6d88dc505923d2208dc2ad0145045e657805d00b503e6024810d017e03e425083eb0992140c0d6843081f30434067811b1af611d46dd847b195e36fc22e805d1b7a03e408b8179032604dc6868dc107b20a9a08bc05d089634341ba82a681f336f408680cf023635ec23a8dbb08f632bc6df845d00ba35841fd844b1a1a0a9c0be8549022e03e21fdc0bf021a033c08d8d7b1ac206cc23a8dbb1b7a12f423d8caf015a36fc22e805d02f204dc6e084cd01460ab41fd876c826f152c09b93788237032c024814702350fee2a485dc8077032c01d8149023506be1e78d0c819f06bc06783f99b7e0c0e6dc82fb88d6370a0d7c831218636fc08681ae819f04340678dbf235e06be88f8562822f41a48c240cf8a92033c6dd8dbf022e32bc0d7805d0962128468683051b7906be0678dbb08ce043402e80bf26360fac6de830526fe3434401843f203a1e4c6bd817926f24c3c6e04117809202fc08b8066826f3aec9bf4117821a36fc88f934314d9033e08680cf019603de0048c56819f04340248f2107d2311c08b80f70c26033c2658e6c81ef02fc07b935f04c1045e08680491e420fa421586870c863f8a086c0bf022e06bc6dc81371b7a0f940868f91261e37046dd852b00ba36fc22f854b0cb20d4c17d8d7a821b06bc6dc81371b7a0f9408b852b00ba02fc22e8303021a041c1e78d0d0062126420487fb0eb62d845b38cae860706bc09b8dbd07f2418c18143f988ba36e41f2852b00ba15247f081a51a1a00c424c84090fe61fec759875b26fe2d846dd838f88f232ba09bc1371b7d0c0e02e85d912ba370209bc117017e132427f845d0a0606bc2959063092a395400e83e11b760c0c2a4813702550c0e22e84c901ce370a0d7c117017e29e46df8dbb035e11746e183030992140c1ba80e78d5236ec05f80a3067e0ab46e28bcd098a039a1bac5490a960dd2181c1af08f632bc22e8117017e29e46dd8dbf0a7a01242958dbd060637042668503071e0f662a49150871f0174623937f060a201c686875b1ee22dd47e58db086070f9c02e854b0cb20c146bd843f1a1907660ec8588835f045c05f8a7909fe133c6e187170c7e2f342fa8b80822f311c18181171b76132c0d78419009214ec25784211c9a4ef4736838f005e0bfc130876f01f6097441f8ac6835f1f9c83186cd0a321c447378dc116f60efa08bc3031b7e14ac02e81af1af60f646dc87e720c6117c1f185190cb2045c6e084dd0bad0f660d78d7b1b7e14ac02e84b1094234346de83e706e632bc23383050cb215241bad1511b810dce0a4876e860b119c15342c588ca370a0d7c147035d0a9e4f48b60835f02fc0f4413780ba051c6bd86590bae370208bcf931b76117c1a9854b0bb2370202ec0bf026604dc6bd81e9001204dc6bd805d195e36fc09d8d3b13b23d6437f82a7017e04cc06581e10336311c72982c502f21e7499985eb1b82358408b8d0d004a029c8f2925b1b720dd46de81af1c810b162f685eb14f614642578b190ab221f48728676854f04dc6bd805d195e36fc09d8d3b1eb2032c05f830509c60b14153818d13ca05ba153c2a71b6204dc6bd805d195e0c1427180bf058a42546d782af0bd637042f08dbf027634ec4ec85491eb2045c68680a7009a04cc6238d612666056c6de8a6f009d0b1609b8d7b060a17ac6e084e90bc20a9c6d8805d195e36fc09d8d3b13b215247ac80cb022e3434053804d026636dc1b992b526160acc1624305817e04cc09b81e91af50a9e09b8d7b017e0a9c27484e31e5a39c409b8d7b0bd637042f0805d195e36fc09d8d3b13b215247ac80cb022e3434053804d026636dc1b992b526160ae4162c305027e39546b0815b1b790a9e09b8d7b026643e202ec1330ede04dc6bd83d90bda01741538547007600241fd42a780ba04dc6bd83d90bd637046df81330ede36e4162845d08f213d438b8dc31b760f8c58387ff0fea002409981191a760a9c20686510de10b1602e8dbf026602fc5f880671a76005400482c50b0204ac86186f080bb04dc6bd83d902661dbc6dc80bf07f234ec564840100ce005400c812b0252430c20a8e470996077402e92d4882b36fc29790a51b7510066df81330ede36e41fc8d3b0a5e0f6409b8d7b0bd637042f0845d08f2370c6dd854b160e200c41687050b050fe60bc81371af60f642f58dc10bda36fc099876f1b722fc40c6847909d200246b08dbb03762c1c20087ff274e47943bf80c727c639041fc8164881f032c9d34401826e35ec95389d887f7046408a80d10a7d0f6609b8b5d1af50a760898260822f045c09b8d7b07b2063c0cc819f034204cc9374117826e35ec1ec81991a76067c0d0818f188e3bd47298dbf022e04ec6578039053a09721ecc1371af60f6409b8d7b0266441c80284e91cb50fe62c78dbc87b30f647658d3a87ef39c413143d987b232ba1e1c0bf03c104de1e18d3b026e36fa1e1c133078632bc3b780cb02660f0c657803b001204549d392a70f2d0f7600481188237))) (q (q (ReplayFast.packedGroup 6 0x370475985d71cde15246dd84c5221d058e02e82c905aa36c408f8db682b70fac01f847b22b5054e0188d3b015a4de42b38dc11b724df47218dbb0b1a119c3b441438b1a390a08fc0b103a104360188d3b0192130c02e854b13ae16347218db902072c1c9488f8281ef4ccc09f845b0d9a18f2067cd610192163c0b24037a4160392018c0311b7603dc6dc80cf188e132c08180370b6229ec29f86cd0daa487c3a08caf08ba00ac08b4037819603dc6dc8dbf006e45fc657846d0219040e0188dbb0996032c07b8037019e311c08f810308a639b453d855122fe050a081c0311b7603dc01b80cf07e641ac081411f8ea61fd40188dbb01ee36e401b80cf017e117423c84e909ea32bc1e78dc30e2e00ac686811f07c20fc42248dbd09322e24205411f806236ec23c80cb188e047c36a86cf028729ac130411f806236ec05f8037019e13a41e78d0d0eae1e4c26585e100ba047c6bd8a551ac240040a1855304363dbc37e89f68287033c06593ef006e17bc08fc1470bd617b4499411d85f636fa086c037019e017405f8b611a1a3a4c08e83ce81a300ac7844031819e00c42d880f70a7e03448318a7b0a5636e46df845f006e178402e80bf13b2477c6bd8d6102560524657802b015a015c3a987570fea1e4c3ca8a55092e06ba018c037019e02fc08680311a1a3a4c065811d8d1631da018c10d019e03dc03885b3006219f425c410d9b7e03dc6dc845f006e017405f83cf1a1a04346de849922fe32bc5678b61060a1d442a487f113b22dbc1148d7a821b02fc01b83cf1a1a00c66df80f71b72117c01b80cf00ba45fc6578b610ea23acc5838dc10bd64ddc6bd83c5006103de06780f70b5204746dd811f0219047606780f70b6614f4391871f009200dc1f480cb0862315c08e9318823f03dc29e81a5006e02fc07b843d1a1a36fc067805d060a152c2f48dc081ef36fc01b80cf0bc2017405f80f71b7601442258d0d00d2050c6de84bd02a60dcc6578b61014e0c143a887570a92152c3c98dc1099a17ac6bd918514aa358408f80a313ca0ab41d58db682a703dc6dd82c51b7d050e07b8dbb1b7e054c657846702a632bc1f584a1006e112c68680f71b76012402e8b610eae1e4c41681430a5610c48c480cb023b086408e41439b7e00dc06785e100ba16142a4854b019627646e090bf0285054e1f584a11c8611ec3b7931b24ae03ec11291888287358452a8d7a820700240b140f781ee32bc23b8049017e3a9207bc1031a1a032c024803700ba311c02993bd1c9a1bec07b853b0286125c92f81cf04f20bfc1304143819600dc23a80f70a7639349de86fb0996012405f89db0a02050c8724103806e112a06dc44b1a1900de0818db901b634340cc8d7b032635840d980cf02f2178402e8037195e00ac05681d30f221d5402b80f988da36fa01bc0db1a1a010405f803708f23a9201bc0db1a1a010406780bf1b7600dc2748ea4806f040c6dc83e31b7e117c06d8d0d033235ec0c98d610366068c0208179019e017405f8c47010e00dc47b8e511b8203e432c403784f2178402e8c471b6202c40e987911da21e6c5838dc104ee39446cd8295006e36bc6e181ef0421040e06d8d0d033235ec0c98d61036601040bc80cf017e12c40cd810306fe32ba081cdbb0bc2017405681d30f221e4c3aa81031b364f4409bc4671b7d040e76084b1188e3c0414882771b6236bc0608b7881b7054c6b08195026e35ec0818caf01b636e402480cf1b7e029c0bc85e100ba02fc0ad819b1b76119c5b087530eae1d7c3c981d326f206d46e08db7099a42547dd82a79b5e28f46d8419b88ea4ef426590c313b638fc280415b804a029c6238497095e01dc72887631b821e4c9bc4153826e35ec0818caf019e178402e8a550f221d541e38b60826f040c65780db1b72033c0c68d6113b2152499980a7009a178402e85eb1c8637046df8dbd060a056c6dd82ad09960772086ce431b79040e06d83731b71036e03880cf00ba02fc06d80a7015602a46578db11af6076c735825509c6370c6cd8f2d0c122edc17291891231036e6df83fd019e16d40bc8c4701b600c4657803b029229ec56881530a7d00c66b08031019e178402e846d033a2b3c5b084971b7a1d5c264879314aa35ec2f58f5913b21bfc29093331caa156206dc0cb07fa05e406785e100ba02fc623818d032a35ec06d8dbb08be0f8c08184991b7a3b140868caf0afe2d846e087510eae39442cf8eb30f2605dc0e982750cc2025c92583610a923eca086c03b029229ec9d54103806201740ce8767195e03e6295803a81b706346bd80cb006205e406785e100ba02fc62380f9092e01dc3b1879303a606dc0da8dc11b6e154c26b821b0f2e0d1c1a789e502064a741fa80db16fd03e60c68d7b006205e406785e100ba03e403b875d0ec61fc43c981d3012e06dc6e089af090636f207cc4991b7a39542658179019e02fc62389af031a06546e08d7b0e7e15fc1c78500819f017408680cf08ba03e46dc8137054e05e40cd8497094e3434018819d034b00ec657419d96c2029c7ed419b826e0a9c08681a51af606740cd803b099202fc2818c4722b9069607c8db9021a033c09b82a7034a0f6401d847c87b334340bc845d00ba11e46df8caf16c215fc3ab8dc10f2626bc6b085e714a90696153813709920692153c2a7195e) (ReplayFast.packedGroup 6 0x36ec1f08d7b0a5e117c32c40c1894e167c1be9373003a0064301819702ee021c33f90311ca23baa053c03100e2029c6bd80c11b82037c6b0859f26ee3a5c1d3900b22e5037e0538d7b006234ec0c08dbf019206cc06c87790ee6054c6dc878f1c861dfc34b40d98f22064a053cdbf006234ec02e80df195e029c06c8dbb08ce2d840738d6102fe159c0cd81431b71039e06f8caf00ba36fc06c8dbb08ce2d843ab882d08fe039c6e080311a76167c7218e5d1b721524297896481b311fc06f80e71b8232bc6df80d91ac217ac8b940d987e2029c0188d3b02fe159c0d280d91b71037e079847901bd03ce6dd80f31b7e00c469d805d017e05340338015007e04ac6dc904b15e903ce6dd8dbf006234ec02e845d02b636e46e1852f029a03cc6e0854b160e1ffc4018e9f105a43dc2c48d6104863d8a079c14d1621037e0a68dbf006234ec02e80bf188e399482e80672146154401f8d9b00124a1c38a85431b7215f4297895b125225d4585820b094a244c06f8e52818311fc07380311a7600b46df805d017e311c05481b70302178c7d681d3092e056c3c88db91da22c1c6dd84790181039e65780a700a903061f884d11cda41747328e550a0213fc2c385fd0cf2300c52393330ba616a436b839716e22a9a055c0ab1af602fc62384a7018211e465780af053a36c2060c4a71caa1344732890109fe19e45238f03005e3cda055c3f109a202b40548caf1a1a11e472389011cda24e202acdbd1b7e00c469d8caf004e017405f84c900aa02ac27f850308ba015c3a88eb31016030453c8dbb1b86152c07340c1899202fc2818dbf006234ec02e8db90a5e2c1c6dd8e5520a603046bd81570bc625ca060c6a9017e028c156869d1b8a131c349872907ee36da055c0311a76009c02e80bf092e129c2508d0d1b7211b40ce81790302079c6bd40559b7e00c469d8caf00aa13a425093d509de36e4236852f105e2c2202ac5e1099216fc6df80311a7632bc013805d017e01543a887571d6620e441680ab1b7211b42978b070b0a162c6dd85491caa0fc49d28dc30bfa090c83c86a301ed02ae2f08dbf195e00c47219053015613d433c85990bee10a2055ce430b1a16fc0188d3b004e017405f81d51b8611d46dd80c10a96266c2e68dc5037a3d7c6db407b806234ec013805d0992132c6de8dbb08ce152c4f4805680eb01ec03a8dc280f7366c1408db100e22edc05f81c100f61ac427780f304c2240c4c0803f127a10a203dc2c31fdd01d60188d3b005a003c6cd8dc500ea36c4038807b0156070623d826081572edc1618279017e0bcc16182791b36311c05580f380124624404407b806234ec016800f1b36371403a8db101e601744308caf08f600c469d802d001e366c6e280751b6202fc2e184fd03aa36ec5e684971b7a4eec80d807a81e701744308caf001211ec6cd8c4705da0ba44d280ab231227ec6238a090b76088c7e587af076a36dc1c88fbc81571ac48c485bb1f960e9c51c820309423e2203ac281056a1aac51a400f806234ec016804b001e32bc23d82551b6201d46e282b50d5628d4584827904fa28cc4e08daf21ca0baa03ac00f195e09546d880ab006234ec01680bf099e03cc3ae807504fa466c6d740f3899e003c65782550ede11ec05f80f30382087c0e7850509fe034c19941cf899e36c405f80a30bc20b3c16a8daf1b6e09f44d2898d03b635ea0e0c4cf08f602fc0e881cf085212bc0e041cf817e11ec0e88031039d074625684ff0b6210a20e0c47b0062311c39281c1039f411c9de83531b760f2c89b8dc08383002423d804b08523d3c217801f272a26141d6816e81e7003c65782551b6202ac23d80311a7600b402e8c471ac203cc13c821f00ea1d843b281cf0ef21f0435490f705c214ac15784291b5e12b414792fe81e700c469d8d611d66003c65782551b6202ac004847b009600b4038805d01e6125c03b87610ef2214c87b852b039e070443d41cf8d5a2c220e0c6070d5217d432f40f380122d9426782550ede11ec0258031017e0c8408784ff0d02085c0e09049085616641f48dbd15ee36ec9bf85490796370472e8e5f034e0f32007c0311a7600b402e8053033a2d8443084970ea21d4c13c87e31d663a7c7768db1001e358406490f701e614ac1888b651dca072c30a80bf26e20b0c762866e801f36c402580311a7601740e781d11b8a4dc44ed8dbb07a20f8400791531911074605f91b2839f36c413c804b040e00c469d805d04ce0bac14481f520ea0b0c30a8613070e36dc7a28dc1039e03cc14187b10f8e488c78c81cb1b89073e06391fd0373072c33741af87d6456472a41a5806234ec016805d16c2067424b8e5506fa16340cd8d6081b3069422e83eb09a239b482e8e65006202fc62384a10b0e17f406c81d509fe4a0c86b8428834b069422e84a120ba39942fe8e5522fa419c214871f20b1069622e8e65017e390c250859f26664c3a0cdc0311a7605fc06487510ea61df43af8165006234ec0bf80bf037606e46e08db709a6425473882a68333477c8038e9682a700c469d817b019201746df81531f0632bc0cac15b1b71064e05f8ec5099200c469d87811eae064c6d88f2d058e1efa0c9c0311a7603240d9878102ca163405f8ec502c6371402e80b103a636fc2f08e431b7200c469d80c9099201747c185e30eea)) (q (ReplayFast.packedGroup 6 0xb6056804d00aa36f400384bf036e01bc02e80bf0bc601ec08d839a801f003402a8dbd000e12fc0188d3b1b7e178c016800f06be3582007c76f007e003c22e80070b7e015462380d300ea36ec26583e9277a39b40108a710aa24d8c34a40759b7e0b14007402d8a92152c9de8dba801f36fc0068007036e00c469d805d0bc60144657803f08f61dbc00781d3015202c46868db1089612c41f68ec105da00b427e80d305c5003e0068007036e01546de80311a761e3c3bf80cf0f1e1d7c00784b1006234ec00381b7001a178c0288caf007e0fb4069802d84ba072c47b90b11791003e0068d0d001e00c469d9013001a366c03a9157005901460138f091dba3d72006c0311a7605e40c080da800f01546de8dc1000e12f46dd800d26fa36e2006cdc100aa36f400384bd1b7613046e2800d1b7e00c469d8051195e009c78487570f261d4c3fa87511dc6025c25d80bf0a5e0f942048497093234348ce80a3039636bc0b18db102f241fc9058d9a80a3370402a8dbd000e12f46dd800d1b7e00c469d84791fea36e429785531f4a3e4c38a801d220a370c5ac8243026100366df845d1fea0c0a003cdbf000e370400680d91b7100366df82fb000f001c6e2808d1b6e06d46df8dc100aa36f403780311a7602fc0068caf004e02b406080e6801b001c6e2808d1b6e370405f808300a20034060d19d057101466e080511b76154c6df80311a764df423c8f931b72441429788e8810702c4016c1cb1b6100366e080071b8a136c0468db7036a36fc02a8dbd00de02fc3b5877110821d7c3e0878d001a343401c802d02f2020c13c80a305923b1c6d8402d836a01546de806f0ed61d7c420878d001a343476a87f700ba3aa408f85e11b6220fc23d8dc3018236e2006c1b5006234ec02e81812026047c13c80111b61001e0468db7036a36fc6e080551b7a01bc0188d3b00ba1a3416080071b720034686802d0152060407980e726fa36ec02883e70a2e40841b1878d023e36c2073c04d01cd03ce0038db91b7e370406cd37d058a36ea006c0071b72370405f8c4701b211742668ec1089612c400640d9811a36dc16081b51b7e01546de806f006234ec06c8caf009a009c05680e79d2a3c2206cc0071b72370405f8c47099a3b0422584b108f600361d681c51ca213fa003c08d1b6e0b040da8dbf00aa36f403780311a7601741fe852f014e32bc006800700a236ec06c8d0d023a039c24b90050b3a11e447440e780aa36f41f280311a7600d402e84090fe61fe43f8877b090203d42c6817902f6477c6b040d989323e82006cdbf05f601546de806f1b7e02346db81b50582029c65780311a7614bc1fe8dc1001a02a40588d0d1b6200e447b8dc301821fcc7598a0b1b7611e412a8b691b36187c2a38af0818301546de83e5006234ec2978035081a102430484970226366a006c0551b7a01bc0da82c1014e32bc1f280311a7614bc01a805d1daa1dac81087790fee3b5c3c68409092e12646868039200a02cc0bc8279023e3e0c6d8800d2162258c6d740a7809a11b40568e9501a102366df8dc1037e01546de8031017e133484a8daf011a36e41f280a7195e055c026846d015a03443a887550fe2397c6e28365213206cc2c68d611d2e034c4f28128814f370405f80a71cbe3712055c0c91ac1029e0468dc1017e133484a8fbb1b6236bc15d80550d1a36fc6dc8dc308d61aac0538dbb08f2438458440a79416188c91c408d9b8202fc26690951b5e36fc02a8dbd26fa36ec1f38dc308ca397c7dd8dc51b6a2f346d8907d0d5648e2007c00f1b85022643383230f71021e802913f0165015601880a71a1a015401c8089010e36e42558477035d021e046817901120fc426880c11ac2021c6e081bb006234ec06480a71a1a36fc02e8f830eea1df40b2858d094e1252046c0a71a1a015401c80bf22bd02260538d0d00aa00e405f915f010e37046df8dbb00aa00c469d80c11ac2032402e81790206065202ac0871b8203046b080a71a1a36fc23f80bf188e32bc02a80af015a36c46bd84c9094e02ac0898dbb08ce02240bc81a1033e04347e589968113152c0188d3b00ba112c0728db90a5e07645834087810e029c2538d0c810f134c0188d3b0182358406480a71a1a36fc02e80bf01ce36e406c8089010e02cc0bc8019195e3e0c2b384950eea02342c68f9881b300c469d80e71b7200d40608d61019201ac0538d0d1b7e017405f827901b200e40218caf1b3601342368233055a09bc6d781ef04d61eb43aa874500ae0f8c0558dba81b3039c6dc80a71a1a02fc042817901b235ec0d080f281b300c469d8dbf01823584064805d1f061de406c40f3875a311c97f40e7814e343405f8c470f4a12a480e80df875a4bfa060c0a71a1a11fc05f8c47094e03046e080df02f2401479b8caf00aa02bc0568db11af619fc14d8e5303cd037e06f859b0062414c05f80a71a1a129c6df8d3b1d8a039c0428f370896482c00a8db901ca05bc29789dd074a19fc7c340e781be311c05f80a71a1a03046e084a71b7e11fc0c7816b1af606dc07380f3195e02b402a40f3855a00e4059802104f209bc0f584331b5e09ac978816281cf178c0188d3b00ba0f841f583f11b7236ec297845f0a96196a06fcc47017e029c68680c11b82129c2648dbf006234ec02e937321fe395424a818f1b72) (ReplayFast.packedGroup 6 0x222447688cb233e1f6c3e9835d21a222f20a9c49d26010296821919e80ff1b4428f851b0a3a007c052807f0041053638180090e6a02aa0a1c243007a1c3435c86b521bd04de36e857d18e104be1f49252816f085405b411d823a435c4de411d9d16010475141158e1e011601789bd161a42a200fc01f0cfe18141388136808304940208045061219fc004811d1fda0452020c11d0cfe1b74024804700822b4c09787d50b6e2f3c24482a0825f047402280470cfe1b4c020812f005e0aac00c8e41037104de338815d0ce904be33f8a5c823f19fc7f6411d808a0cf438990d723d5046e18b8a7e808b046c86b90bd0c061814017851920963e540938021083a01141b684fc82371bfc00490bd0c0a180c093811b05da0de4854411b805e146436e810b100a044433f82b714d6289c08a411783920732089cddd1be60f5c6c1410d885210bc02285da8207133c3f440f980f642a207bc7211fda0794391829281eb2b642b4890481e719445c040e79df205ec77d40e38682421c41e40db80120e1206cc03d01c501fe1d6807e81a300f415e40cf807a21a2001c0b9000503363818054818f11b406840858dc60212060c03d05cd02fe01e8ab0816b2e6c0f840b188ba2442050c681014102ae01e83c0814f35546f68cd51a5638746cb81811ffd023e5fd8c8f08c6321a046c91b13e203b450c40879cfe1c3c37c911f025d021637486ef1779020e2fc861c80f713bc03d86810d6613ec19f407b835a1144475407593f228a41da8a0280bb1c94364839880b704cc02bd22b00ab00241894037a20e033201ac03d10d500c64918731126900b600f80190455003e8e68b1a801b052c3484007801a003c00384751b71001e006845d006234ec0168caf004e0174003875300b5001e0188d3b1b7e14bc02e802d195e01546de83e5001a009c22e8dc305fa366c0038d7b017e1fd474f8409092e1264686920b02f2063c0558f82801b00b465780351b7203e400680351b72003c0038d7b00aa36f40188d3b00ba02fc6df904b0a5e256c2ab8037092e12646868f91092e1c440ed8b59016a039201bc00d00ba00c401a904b1a7636e46df852f12b600b409180551b7a00dc6e084bf07ca32bc01380071af610243f987fb0fe21d6c240854f16c216346b091651a1900de0068553001d00360038d7b006e00346e085eb22a100de01a83f8801b00c469d802d195e009c08b835300aa36f425f800d001e00dc229801d006a36e41f280071af601743a887f10902153c2c685c91ac205c41e481db12d10036007803708a6006401a8db900aa36f405f8c47092e12640068d0c806f132c0074035801e393426583e9006234ec0168caf004e01546de806f00ba02fc7fa80a31b820ab425f80351b6e06f401b81cb1b6202bc79f40378bfa49aa01ac00f099600b400383f71af500b60038d7b10a236fc00784790996001c6bd8055006234ec02e8db90a5e00b40a68e5b1f5e441c5648ffb1a1a24248ef817f1ac100b60038d7b029a00c42ce8d3b1b7e36e4297800f08f2017417d895a801f001c6bd80551b7a00c469d805d1b7612f4007802d02f200d40a6876f1b7236fc2ce852f221e25bc3ff8dc321863a7c4bc8f830486031c0d440359b7632bc09b80311a76009c00780551b7a36ec02e89ec805b003c6dd80071af601546de80311a76017401a85e11b7e00b40a68caf060a119c686937f0896200c6dc882d211d00d600780071af601546de8dbb07ce00c469d805d017e396c65780271b7e0c142338d0d26fe193422588030fea36e441693070a5e125c01b8588805b001c1e18d7a801f36ec6df854b1b82003c6dd83751b7d003e00385eb1af50036265800d1f2202147b892f2801b12d40e2905a800f01546de800d1b72001c0188d3b1b7e14bc01a8d61005a163400780d323be167417d80071b7e178c2df81bf16a64fbc2f7400f80aa36f4037800d1b72001c25f81b7001e029c65780311a7614bc1f2805d08ba11e432c8dba805b01546de806f001a36e400384bf036e003c6df80a7195e00c469d852f0bc6017403a882700ae1174016858480af36fc03a8827006234ec02a8dbd000e00346dc80351ac201bc25f81b7001e029c657852f0bc60f9402e80bf188e01ec2d385851076117c4068dbb0902132c24b849900ad01ee2df8055188e15242a590791b76132c7c9845907e6420c8fc8a83044d01d602a8dbd00de00346dc8007097e06dc00780a7195e0f9405f8c471d661fc441c8b070902169c6dd8497093200b426580579f2214040438d0c806b03240bd858f0ee6453c57d402d88f200d2007c00f055a001c0168035879636ea016c0bf1e8d003e047800d001e32bc0168caf1b72001c0df80311a7601746df81570bc614bc236895f1592256a016c0311a7600346dc8035000e017422e80570eae20b46df85e3211d003e02a8dbd001a36e41f28007006234ec02e800f08ba11e46dd85151b7d003e0168db1055a00346dc80070b7e01540188d3b001e03246b080751e923a5c8008dbb26260d4c22f8dbe801f02fc03d8daf05720aec007407b805a36c4156800d1b72001c0188d3b00ba3d246dd807b020636fa03dc0311a7605e40c08a811a1900b605f82b3056a003e6db8f5f1b890036006800f195e00b46df4075817e0ab405184cf1b8a0b0415d83951b6d)))) (q (q (q (ReplayFast.packedGroup 6 0x389c01580590ea23ad471984bf1c62382c04c84bb049a37240f6914904620cd43108731274a155c03b806b24421e7c1b440779cfe036a00bc0a9097e005c13c8e030cd636746d0806f8086056a00bc0a9097e12ec00b8de900de375416780a3018602e46ca8d2707ae04d470c8f071aa101be649827904fa09ec6938da901724fb47af84b51c320f5c6ca814f1ed63dd200bc4c3097e0574048809904f2026c6f6807701723b040ad84a727da3d7c6f280170cd6367c6d2846f1b963fc40f7875102f601bc6d940778136319426184bf02ba12ec13c85bf1a26009433586671b96342c0b8817900ee34fc09a8d8101860454351817fa16625b49d2407798ca024404c80cb1e0e052c19389d10d22378c0f581f31b6605ec3ae8077092e3954049917c82f73b8c75a826d07663cca0b8cfd91a7e058c6c08135826a02920b1c0c31fa9026e26184bf02ba16fc0b183f10cd6024425d866702e2129c04d8d111a1606040c38d1b07ae341c06181e9043a013c82e41718cce09e41f8866b0122025c25d8e5502f609ec0b88d0b181e05fc0c081871a360f5c68380c303c205ac1a841878682060e42f80da830304cc0a7814b069a341c3a883d71a360b541248f671a1d05fe6958017002a012c0238d210002403c3a8877d02ce053c1bb8d07205e0f5c6878d1b05aa3d9a0b3cc0f0b1a024c7748cff1a360e240b3417184f202e40ad93ed1ebe00546218da502e249c20bdcc5d1a2202e40ad8f5f002a2a6c0b8c14f022a3d6c87a812a82c7130c25f815d07e219ac0488097097601c413e8d0b1bb2199c33081611caa003423a804b0b3239b42c981ae801b01c4685827d1ba2418c80787510efa058c1bd80cb0019058e2c68c5d21f6358c0498133029e02946be416180e2342c13e8025092e128404d8dd1201e1d4c3af807702f2477c7ec8d6302fe0dea0aece291bce0574691827d0cd6374a0aec27902b6010c3358da704f6374a0a9c1790005045619e80d51eb502ce35486210bea1972054c279002102960548181036e179418a40939ec64eac19e90f480df0d0c817406d8da23e7a035c38300ca1c3c38a813100360912034c0b7080a0e2a028c97d177500c6018873700621cac4734031806201b44438009115e014404980690f0e1f1c1ac90d1117501a6018806d110e0024457806900a203a4035818880db447c049403180de00c40368009114501b6018806f01264654018806f00a2024c0358069038e03a40c187870f8e0d6486888a48063024c88f803102c600c40048a7f00a2071c018809300d601a407481830f0e1f1c1ac873d21a222fa018c0930062029439d80b300da447c0ae406d80d201b48cc8f13243902ce868911f110502960188051012601ac034806d038e016c074873b050e060c3c387c706b20294868807b1181029686888c28063024c86880090126447c018870f1e45014602880a500122252052c0b300a2225c052806f00a2224c049806900da01ec27a86f5113a226446e9199041619242f891910f6102ce028818e814b1cec44f406f814a024c028806b00de01a405988f31142239c08a88ef204e143441b81870f16071c81a8189112222e406e83a907024a248384115a3ee02cc47a805111420294479806b00de01a408a88f10a1e16540c38837037e1e2c0c480dd02e102ce8fb80b30e622362059c0b300f61cc48c988de8167029405991f702f60644398806b00de01a446d815302c1064604986d900d601bc03485971066204c0c892ff0b621cc446d904f11a50646035806f0b2e20dc3f083a9074a1cc4457919f118d05ee33f809300d601bc39888d123c60e94017817b11aa1f7c41a859682c3234c08a88d481671cc446b40a582c202cc0b080a5117217548c988fa814b058405980a502c2233c1d283110126127490a418f9136014439e8896814b058402888a102c2063c04986d9032216ac82980dd014a22e41d492fe814b01ac0528241007a23120c8c16100d601a447781930fbe1e2481a8190832705848cf8191801222e20c7c05100d601a444b8009031d05868fb867f01261b64028806b00d21cc444b88d90b5240e40b088c7031f22bc8cf87df0f1240d410288d282f7231c46888d9233e1a2c45741718b622b2484b844b1c8617bc71c855480a30144049c8e30e6223fa028c0510125058e39e888a82b7129c82d4093a3ee024a0a9d027080e4152059d1f711e9024e46c873111e901464e68009093a056c0a9930102c601441d380d31d2e2dc44e14051874e1bd422e85e102f205c40d180b320b6005400c805113862dc47204051812601ac0378d751a62356c0288ca882e32374035806900da33dc2aa88a70cd633d468286251a05058e27184f526021b64035806900da17ac781819103ba340467b8555059a0b0c3358cfb19f2341439488a911f60b6c473415b89d2054e0a988af214222c498083a7115a058c45984ef02b5058e0358163116a1bd446e82d110861f6486889a91155058e03d815b8e7622da0a9c153223e0e9c0b8870f074e058c02d815b02f6063c466856b1191063e0bd86f5074e2324466806b00d223749eb84391a46065c6b9417b814a03748c6417182e222bc39888b882e3058c02d80ed014a231c39888ce82c701a40368887110222148cf87dd0f664664142815d911a01ec447415b91a6) (ReplayFast.packedGroup 6 0x1b7438c80d70852084c071811308d204241278641013f002c2fa809f170104265f5827f17cd035e03880c90126029438d871901ae0424109810d01c5042606486db0db21b7408485f50227311413f8c5e821b117c62e827f1885038e620827f18b5035e61f827f18b1035639580c0819b1b7c1b340c990ca13d48e940c58db247b41df40b980b61b64066892c81531b6436f89f1014f27d450140a58db242a436186c705d248847a491fa813f0bb40088c4a813713d4432409980923c8204bcbe917ea18a45fe409589ea024e043894280b315d402c4091a4660432044c62b02260f4c1ea8d7e80ef1c3c868939880df473c8e591ab0db201dc03d8b1d00de2c7c00484f509de44fc5258aff08520cc488f81190e9619246a6407780f601dc591808900b60a2a044c07b163a27fc0048a4b041601dc591806f163e434454f929f0f92212495084f515fd01de0048b1d00de2c7c323870313fe292c1c58783245a21bc020406f8dea46ea035c571151501662bd800e80831cac39b8735166e090c01e80410e6e01aa020cb490e6e1cac02c8041164a15d4482404180f62cfc121803d0082435c53d8a0501ba0ff48a0800914b101665a4807b048600f43958737167e1c343718b4500b214640208ad3140a049c03791791512296202cc737048600f4395870d0e060164592406f8416050a035c22101ea1c3202cc00923ce0164092895680b303b435b403180620222029c0311e2d004e0188012809f00c43a2400d801a31c2021c33715a9008e04a8e368037006c13f828118a9006e61d827d1879005e1f8847509420164024812f20760e7a006c0631831000e00b801b015212fc261815d0006380c6f48279001a008c69382811b5207d49ed8d95001204d46a880cb02962742011c6630cd202e453e400d84f23e8c6ea827d04f6349c6d4804327da19f400483288007024413c800318ca19ac62e87a904fa310c0378c0e800712ec26184bf02ba0fc404b82790cd6199c0018133001a008c2a8804f1b3a053c0a58377175a41e45d28f0513c1013e029804e8047008c35284c3097e05741f884bb0cce0034001866b0c5a01ac03b80b91d8901de06a8d9d067a04c2035c62d01aa1a94319866b26520fc40298125089a49dc4808d9d1a16052c733831f03620dec9c48299070e4a2c5dc806b1c82066426f81a7174a332423789ca80d7446c014c47304b5008e25d84c3097e05741f88667001a000c099866b00a6024413c8e4d274a417433d855708ba3c3c3ab879300460b5434e8029009f01bc12f40298266024404b8d9d029e052c053928b06d2171c0eb89e0804741747628a3f013d00361698637166607f44bf40038cc2199c33584c3097e057402984bb0b7e000c6ce802907e212ec00680228053199c33580c300521a8c19f8e552166140c049813e8047372c6898d0b1b3a360409a837b01963c1c0238de3004207cc0fb8db30046024c15f40239aca1e8419a81828007199c33583f104f2000c253806f1caa368404985af20ce2ccc12f400d812e12ec2df8d9d001a34ac01184a1091a348480787510052341c0278cff01a645c429b8f62809f34446858f4b06f63c1c7ec8d1b02f23efa014c0c3022a08740bf40239a2234ac68582791caa16340498cff22fa008c690867b201e01ac3a8837b0efa3d2c064816502ce341c0bc80d7018604fc0f1400d8122025c2df827d1bb2058472a8093001a45f4011c4750b31006e00b84bf0986131c04884bb04f216fc7cd8c9b005238b46f7801b098e382c2df84bf1f36025c099814f029636646ab80a5004e34b40a98f048037382c03b8d99018604540b180a301c64cf470f801b1eb6216c0958335068a37242a8802280370fc400d801502d605a4720804f10be0e340938e6480ef01dc06980cb1aee3d2c6ab407780ee0cd41a1833d068a372401186d10c7a42ca011c6d7100a17f4336802320ba376c22e8f7880ef0fc413c8f6301b604b46bb86f70aa23d2c6ab93e514d64b0a014c4c7098638b426385bf097e3e6c64d8017012212ec705807704a636b401483f1018a09348c48dc901321c7c33e866510be140485d8ddb08ba17bc7bc814f066a036a04cce3304f2104436986cb0bfa19b494e8e4d1bb6389c13f86091a5a2ce459d8003094e2c9c3258e5516e2485459e407789764882035c691064e3e1202cc4a12635005e00b84bf0986131c04c84bb04f2326c7188e0b1c5a0fc402c905d1cca39b42a8806b1aae01dc0378d2d026a366408a843a80ef0fc482e8e6d1cca15440358d57193636b404d820100ee005406a85228137376c13f8d2d2652240203bc551193601dc31c885b049a0e4c6cc8def07ae387a03bcdad0c42014c6e481ed04623ad43a883151b32030c796825e80d7326c13c80cb27ca29ac6968dad050209fc6f78ddb018a0b0c126893905e5016626184c71c5a382c25f8e310122026425d827908ba11d4713802b00b21d4475a806b0196052c9f28d2d00ee36b41408def001209346e49149066a18d203bc3f1064e426c4e8906303ea07e484f406b898e130c71684bf1c620fc470584bb04f2355c035806f1a5a04d46cc80c3029e07a427a885f215101ae263809108ba130c71684751c4e00ac02c875910aa38cc6d6860900d637bc16d87370cbd01ae2638dad012211742618e2d08ea)) (q (ReplayFast.packedGroup 6 0x1b1c05580030126003c0088559228e10a425084ef0b420312008c003012602ac8e986db0dba0044277842902290046001809301560454008800f000602ac8e986a900161b6c38e86dd085212c41f493bd092e2f049198091006201646078c2100f204d4156852d186500c662180271829004600180930156002c632847118d1003e64b8003012602ac2388c9c8007474c36386c30006156401880e309ea1b6400784eb08ba0044055800b0e361c7438c847d06ee47b40268d71077e319c6468c9d18fe325405782b31d0a12f44e9809f00ba313c0598e34809b00448e986c70d86000c2ac803101c60ddc38d90790b4500c6007800323a613ac00880ab009a1aa400586db0dba325c6328c7d1916130c23e8c991ea208bc0188c4d10b630ca015c00b132a474a007d1d300161c6435982d5147d000e8e9800b0e321acc23a84f509f2004405586a91ebe000c6338c85193a31fc80787590f82219c0568c348007474c35480ab002213e427a800b0e321acc0078003015a30b2001d1d30d5202ac00884f909ea002c38c86b3001e11741aa81bd018600ac0638c65015e0acc509800300a5031e8e984f509f2004406380ad186d031e05591d3001613ac27a84f908ba004406380ad1851031e01581bd0d5202bc159900f00a61d6425f88550166031c0a780d71862018c2a493a4818f1b6c36c86dd05ea08d42e380fd0cbd030e23a8c2f015b053c0f4400f88ea117400580ad001e318c64181411ebe3c3c63c93b70eb1003e005800f18ca32648078f5f0eb24edc63e400f80161b7436f85e30282031c2bf800f14fe1d5c0bc80ef0f26032404c8c1707ae3d7c60d40998dba1b7c0a58118802302ac8e986a900161c640088c6118e6030c615809909f213d463885e301e611d463686b3018e1d647af87c110ce31aa079c6dd001e31c463986c30db21b1c63785590a96268204cc09301860044055871b0db61b6436e8c710bde11b4233813718da31bc04c81568187474c055801118e2030c049846708e2001463740c381861b14272856f0145009e36c86dd235e15240314011a3a6002c38c80110d66098c1698a3e80231b6436f86dd0716474c00880b90db6024c013842901e6051c084cc83183a157403140f38e361b6436e86df0bde02fc6414027a3a6002c36c86dd0dbe13bc05f8c650dba1b6436f91d309de02fc27980ab002202e402d802701e6032c6418c97186612c462b81b707b6303c0bc8b8c81e702ac36f805b0172474c00884f309de1b7436c80bf02ae009e0578497028e320c61081e70962009c84881791fb6303a008c01100d213ac04940698db61b6436e86df00d102ae0558bf70163002c5f691d30e3a1b6436e87190dbe038c2a4806317c6032c94b909b17c20aac5f38281122e02c404a40e38db21b740ff84f525dd02ae0558bf90e361b6436e814f02962fdc5f285ef17c6178c031800f0a92152c29791af18722fd2055cbf90e361b6436f8bef01722fdc071854900c62f8c0a38be50bde178c05540e397de00f45fc80e31f662f8a071d1d317ee314c5f7803d0172002c38c80dd00c6055c098854b018600745fa80a326ea116a06bc14b029e304a064c1b7174102f6998892c814b002c6348c4504f6317a04fc8570eb62dd409980da812f1914079401b8016006c6048c0504f6301a02cc0930dba016419c400589961c6c38e87190126049c00280710a92012403183bc811f189c5c040718db61b7423a8f2080231b6c36c86dd0dbe02dc1c5840701a1002e06480a500e2004404980970016023c26c8005027e2fca008c0a5011e032400592650032136473282c90e361c6405e806700221abc1908213051a3ee2005c09f012e023c06486db0d8a1b0c36c86410d5e002a04fc097011e01c40648093014a2efc127913a812f025c038824f17f5025e04780710192029404b90af17f6323c12c8c750192024c05286d90dbe038c16c4097811e0b2403886c50d8619045fd84d91e15023e06b80710192024c36e808f048e093c126809f17f62fbc086803d0d2a0912047c0d7019202949eb80d7011e032404986db0db2025c0058c4b05da2e0432a8a20812f025c12c80d70db21b7c6478c9f18a231d4314830e812f025c03885f517f5025e06b80710192029436c8b8127ae025a06bd22f013f1c6436280a5019239943374071813e01c426582e480e3027c06480a50e321c6c06b821300e204ba06bc6db0dba0324214812a813f0324049809f191e119c64c409f8192024c23884691915023e0648093014a1b6c36286c30dba1b7c13c809f005a0954919824724ce115c047409f84f2029406b809f02124ef40978bf30192024c5fd813f88d62fda097c0c9014a04249de812b8126045608a812788e211b464341159906044e2378c988213027c064809302123b04047c08f021b04348aa8bf4821b11842348bf282133044606846917c1027e1278011013d00e601c815a813f1b0c362864101921b6c36c809f0192024c6088c8f1d820432008c24f0192029436286c327ae004431e40e388720c3a06bc0d70212045406480930226038c640846b191504560848c8f02270b0c7a441098192024c08480e3021b321c22f8c9882130324049846508c2320c071c0c90db61b1436e8719085212840dc40d780e2032404980a50e361b6c36286c30db2) (ReplayFast.packedGroup 6 0x184430683fd0d7a007c0118e37008e0c5c56491a880cf00cc01c8b7b00fe0032032c03300722dec006807f053d007e831801e807300cc5bd806501ca16e401c800c80cb0034019811f040e00cc14f8243008221bc422861107fa41ac14f8243008221bc422860d0d7a1f14004811a8067003401991ed00c7000414f403396921c0c8d58243008221bc4228033040e0b2c39b8b7b10ed00ce020886f103625ec049803300c6001a019c00d16f603941d6803280c7056490c40618b42001a006cb491dc20024030800d007a090c3c191e8801b181c00640618c0e21bc020800d92f6003202fc5b5002642a2029c55d01250136026802d805a42a2026c31100aa00f491a8053074e033c02c820b00be2b9c55682f90dda42a427a8093009a2544187404d8c5e0e2c2f886491db2013428682d916e2001a02fc31100bb1cc40674059807a029a029c5b5004a42a2019c68500650146105831c809b10142ae8b508077021c5178b2a8003000497a40398002037a01bc001148d00ce00090d28063000443c402d800244fa015c0010e81009e000836e804b0004830401b80024cba009c00124c100460008306801f00048bd400d8e6e29d48f680930caa0a7c381800d00360094996805516f6009c004800f0e561c3400888e5155e2c544ab8ae914b221bc4368b2d05ee100c0e18749108a1f3c37983ff225200cc070820907760cec8b1801280234cb40084027874e05b49f8402581aa024c53a806f0aea006c32a8b7b0d7621da00dc6e10dce2aba006c09314ea1954003800d00de15d40ac882110ea1cac0608aaf0dce1c32006ca7523da0a7c006810716f64484008c301137d003e2c09108801b29d48f6829f001e0024006400f8546498c0408ec0801b00040498a7523da0a7c97a865523da435c372870300aa2534386886f0f8a21145bd829f001a0b4403581fb2155003654e8a49253e27f2005c001248a0bfa003c0872379001620180948007101404940018056000c0028257000e0014001800d0002094400540018002003c001806500c6152436c80e3215100360078479000500060078007000a000c000825108f2002e6268c990d8a1b0c36c8c8b0c82023a000c0110002000c36f86dd081d000638c800b0e3a00341558011001e001c00280030e361b6c36286d90dba0ef40008917122a094427a927f0635003636c8007002224b400780050006002c36d86c50e3a1b7438c8251004a133c00d800d004e30543048ba7016a158427a805124fe040c3f682a50071009e00186dd00750036001871b0e3a1b7438c800c804b1dbc001401b80061b7401d8c1c801f000c0028151001d00060058c15182e0a04000400f8036001c002800300161c6c38e86d90dba1b7c12b9107006e1bc404c82510d4e003a00dc007000a000c005871d0db21b7438c86df0176055412b8e6b00ce441c01f82ab001e02349ed801a801f1c64005871d05561c6c36d86d9077a305460b8c1d000218241408a22800f0014001800b0e361c7436e87190dbe001c0aa82570e5603340128e6b220e0aac6088c69188a0ef4140800e804b000c002800702aa1cac01286dd00061b0c3638479193215643fe40258e56002c38e8719000a000c00382570176467415281550dba1b7c0128367014a24742bc8a1a804b0014001800702aa1b7c1b38c98801f247450d80ed13e5001e36e871b0e3a1b7c00780dd004e1cac003829703564eac2a48a5e800f001c0124027804a0014001824300ca3dda012c5f5001e024c64c856900c5004600281510005003e002800302a2000c002871b0e3a1b7438c8f770486003601d83bc800b001406a80050172000c0a4800f000a02e400681db0e361c740d5800300c200f438c85ef1cbe41e4069919d0ba601740bb400d801a001400886d92582003a008c0030dbe1b6436e838b012601a436d8429200a302c0088c2f1cd60422008c00b18c6000c05c86df0db2017c36e83db143e271460e817d2362309a007c00d000a1b6436e86df017e47b4002800d001e024c36d86dd00d2267c641400f8016001405c8003001a017c04986db0d8a1b0c38e86d90dba1c6436f8c0f001e0aac1258c9900d202dc64186491e4219045c0400f80163194002803d001e310c14080a8801f003404980050db61b7436f802d085e01a4641400d800a001c05c4005800a003c001806518e2000c36c86dd0dbe07fc2a4840f0019001e0328002800b001400186c50d861b64267800f08f213a463a8c7118de004400386410c4e2e04190822c8023003c16984f6801f000c0498c75001e31b401f807118de1194638400f98ea024c2358c70800b1b6c36c86dd09ea13bc0498c75085231b42fa860a8007474c04d8005000600448e984ef004900160078093000a0042001c00f0006024c0088467004d00162388004804f009c36e86d90afa46bc36f8553183e052c05f8c6e8023003c8e986d90dba1b7c058801109de009c5f1814b017e2fba008c00f0126000c36d86d90dba10a45f9845f0c162fd42a980f4801f2fdc001800f00223fd464140118226024a007c0930db61b740078010804b024c36d86dd002310a48a3400f8126451c64586db0dba05cc24b800323a6002c38d86c718ca13bc25084b1015e324c60780251c9216344148b9716de05e41b84003a3a61c6c36d86c30dba))) (q (q (ReplayFast.packedGroup 6 0x205c9094007a15203ac1968001001602b48f580ab240602740548005000e009c0588aef08fe16448159212800f47ac003847f15de02c4013c4f50181001e00091eb000a1cc49098811000e00248d2401584160052008c00900c646941da808c801f143c031808d242e02042e48120800f029c00f92a48007029c0034001a152003c001800923ce47ac8d58731004e01ec067881910460cb43ec87cd00024744009801d015a00440284001a3d601ec196800101561f2c9ae8efb1de602f490180dd040e082c056892501e20b8a007c003001201bc03891a5001e026400080ab23d6142c375807b065a009c40c8e810fb24da42f880b10d322bbc27a932908fe02bc13385911f2e02e4393892e804f47ac00080ab006e39e2007c06f0026003c01d850b00fe00248d2800323d601ec196801d041600a490380270a69000e8d591eb00f60cb427a8002806f13d4029402184de0b5a003c16f000d00661ab8064802742a4009801912921a6c19f82ef074209cc294830d074a0e7440e807d278a02dc18540158012018a007d0a90003000400a91ea80171c3c01b870f001e012c007904b00be003c86b868126aa109c01f870f00160084091868126aa0892010cdcd0bf6048c010400b9c7e036c005400f80be1c3c28c804700ee020c0078e3f00f614fc7ec800b817a016c0f280b30016361a007c0610e1e020c02f803f001e010a041c0471fc2105c07d822500ef06140658061084e2f42030cfe1008f00fc28c871f0a7a011c5ea80830bf6042c7514047819614f438f80472076185a02fc18500be41349b58aa90bf6011c065810480bf1c3c01b404ba1ae1ce201fd0d1007e012607c91ea807f0de401b403180820d5c06c4023816211fc577401da3d600c4854401980be47aa00ac07b0659004603180ef0071003e06d8010801742a4005800f002a04c400784230032008c00e80610a32029c4e7401d899a132c4c4400fa3d601ec0118e6323de3e249d891fd15dd002e0058e630012008c1a5801d001e1084209803f024a0124154403f8046398c1a5801d001e08fc9de863f0d421382007c23f0dfa00fc9de8aa316ae4ec4007403f847e113c21682dd2505007611f834b0846109c4dd804b0cee2ffa005ce630046002c211801d069608fc03b89bb277a2b4c5ff401d8016008c00e93bd007e012e31f86af137500fe005803f004600749de804b0222005411e80970d9a1b4431d84cf0d5e099406d92fb1755007600a8e8b0251002e011800b047e08e471b80930df637d400e8097a06e04b2049c023001608f40508e630126025c270842c812f1a6416f40938046002c11c93bd1bea1a641f7863a8017398c011800b0d9a1b4428c92b8801702842dc8e6300ee132c1f493bd1cda0474745876f0016295a03bce6300462d5c2dc89df05e240dc9a08b9101fe04b2030c6bf15dd008e043802323d5010e20d8b928047008c20d804309ea0184387918d066a4e6438b4061865a025c048873106d1015e02890dd0561010e01184f5083649b427a8acd00862afc56540438c8a010a011c0230e2e01dc8c6402381f2005e05880230659004602b876f0126004465c80c91bfa132c1f493bd1c9603342a993c68023015c3b780930b6203140638cb509960fa49de8e4b1cda435c56985190aa6032c08080170022018465b8f630655033628c8ad321ae17ac4a080110201024e38b80bd0b62015c3b78cbd1c12024c0a2813b1bfe17ac6a184cb07d24ef473689411c1a14ec06580090092005c0c68e0500c2163c6b5409388ce024a064c4690125031e2328092818b11c404940c38ad6024a060c439012502fe3298092817716340ba40078b4a001a05cc48d000d02de2498006814f16ac00340498092083a050c0870141019e1aa823700a901660338a67142217c41dc403380b200ca022c403012500de000832c805f0be417b8064803709a45864001a152006c8f5813d000241440548ffb08fe19e401b85d309224ccc2d48093184a2dc4051900121d609d499480b0803747ac09e809307fa10143804001800247ac09e8093005e46ac00d84ef014d006e8f5884d0f6e13bc8f58045015a19e44988ad314f604f430380a91c8626fc9d8864f0eee0e8c00d826723ce4844901402f800e19e400091eb027a024c303800923ce00bc0779203001a13bc00d80a7109a1f3477980b5a3a20262053d2a1069202c2017d207269a009e30788230d7a483a000d1eb027a024c30390a90cf20274056802f008a000401b80272356480c00380a706d6027405680ef269a0bb4192881f0162212429c409d84160daa009d1eb0d0a006c1d28013013a4b5a026c0710e5e0252006c00d0099016600680588167003408b4075801a01d2058c00d1701022e006808a815f003499c40ad801a4b22055c00d065d02a60069200814f003430540a5801a3a1204fc00d11f9026e0068af2813300345734095801a2cd2048c00d168d023e0068b12811b00345214081801a28ea03fc00d140501e60068a2880e300345a5406b801a2ef2034c00d15ad019e0068aec80cb003454c4063801a2a32020c00d138900e600689ee806700344f840238c92024a006d1ed169201ec006401f8a36001a006ca75001a007c01e80630299007e006870316f600cc01c86d500ca090c020886f108a1f1403380e5040e) (ReplayFast.packedGroup 5 0xc5c1ad854c801b00248f390a9001e0034000898100aa001400180eb065a02a43988045002600543a48ae5002d004e016800e801b0014006400f800a002400191e723a20024001805d000a002485480010b62003c1d78024801f000c8548731013e0cb407580a9008a480c000800b01560be417683250162005c32b85f10e9244a45038209041a210c42685130a221f643f787cd009e039c7cb87ad20fe0f7a006d1d10005001600491e70006017419680050416007407590a90006003405480450e6200e40349057005202c2006c32d000a082c000801d01d616c490180a900e60114019826724224a8c3d8801706964a92002c0130159000e8548009001e0014196807101d6023c0068013027a1cbc04a8045008202648d282f909ce000c05e80e906321f244248abd005d000e006804100e2001400980eb01320be4000800b007604f439780950b62007c84b853f01ba495407d80030a1e1724483401f827a00340208005002602640388001001600ec00386cd0daa007c28f802b0b92057c05d85cb1ace0ddc052400f800a00340098009001d0036002802d009900168f58005003a03ac047832d0002019c00491a514ca0114006400580120cb4075808f23d601fc0208073234a42a4002803504ce48443d887b5108e20541588023093d00d6075832d011e47ac03f91a50002010403990a9000a3cdc105800700164ca427a83b71a12043c68f4033865a42a4000800504164ca405885f100ae43a406e847f00da425a00cc001001601ac1da809a801f003c00c4031800e0cb4000800b0162005c042848a805f02c400b9128804f00bc196400d81320be403f820b062e1f2442482b1004e02c2003c007001a047c000400d800e007405a813d21520004005800d0116001c00e8950801b1cc4006402f8162005c837400d815a04f41b5832d04160034003801d0002002c01d80c10162009c02290a923de023a013c749017e2544048400d86d6001c00691ea800f00248f390a923d613bc000800b000e00240078019002600cc16c80312152009c0684019807a023400c8098801f0004005800905b2033c01e8387014a00d400785c9006200bc2e54035870e47ac000801f00aa41ac84b80fb0006029c4e791fd0012033c01a8a651f1100d639684ef0069001e00390a90d0a0004005803f007647ac17684f509ce030401b80b0807f001c85486850002002c8f5873105da13d4273808b006f4d44359400781d642a40038036802b01e400a832c806f00e403c923b065a00048f58005013a002c01484f5011500a60398028804f0cb48f58005013a01cc01380b100532bbc994847f04ce)) (q (ReplayFast.packedGroup 2 0x94002800d014a0ec4001800700160bb409c84e7002e116400780bd06ee02240ef82ed0316028c11d8020801f04cc0e380f71b250026002800d014a00f419a80110006006400490a90d5200042d880eb000e0cb403a820b004a0ebc4c080bd018625440588017004e00c402c8783109a011441287cd0e92) (ReplayFast.packedGroup 0 0x43804923d642a427a91eb000242a4004801b0b62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28569 : (runProg 6 (evenMask 217) (s28569,get4 s28569 0) p28569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h75 h79 h84 h96 h104 h108 h116 h117 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28569 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z5244 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,Z6038,Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z7753,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z293,Z3983,Z293,Z293⟩,⟨Z1088,Z5406,Z1088,Z1088⟩,⟨Z1893,Z6602,Z1893,Z1893⟩,(R u126 Z2809 126)⟩,⟨⟨Z476,Z4735,Z476,Z476⟩,⟨(R u121 Z1270 121),(R Z5589 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2079 104),Z6929,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R Z3069 u127 127)⟩,⟨⟨Z663,Z4870,Z663,Z663⟩,⟨Z1436,Z5715,Z1436,Z1436⟩,⟨Z2262,(R Z7440 u108 108),Z2262,Z2262⟩,Z3445⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3713,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z904 84),Z5298,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1755,(R Z6154 u108 108),Z1755,Z1755⟩,⟨Z2613,(R Z7799 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),(R Z4119 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1121,(R Z5434 u96 96),Z1121,Z1121⟩,⟨(R u104 Z1951 104),Z6713,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2858⟩,⟨⟨(R u75 Z522 75),Z4785,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1319,(R Z5614 u96 96),Z1319,Z1319⟩,⟨(R u121 Z2121 121),(R Z7012 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3208 126)⟩,⟨⟨Z693,(R Z4902 u127 127),Z693,Z693⟩,⟨(R Z1499 u125 125),(R Z5773 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2342 u125 125),(R Z7527 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,Z5330,Z958,Z958⟩,⟨Z1789,Z6374,Z1789,Z1789⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z368 71),Z4347,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z5479,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),Z6848,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z564,(R Z4813 u96 96),Z564,Z564⟩,⟨(R u75 Z1373 75),(R Z5644 u96 96),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R Z2185 u108 108),(R Z7133 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3318⟩,⟨⟨Z759,(R Z4979 u96 96),Z759,Z759⟩,⟨Z1574,Z5821,Z1574,Z1574⟩,⟨Z2402,Z7594,Z2402,Z2402⟩,Z3550⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3830,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5361,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1821,Z6494,Z1821,Z1821⟩,(R u117 Z2748 117)⟩,⟨⟨Z443,(R Z4461 u96 96),Z443,Z443⟩,⟨(R Z1205 u20 20),(R Z5515 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2059 104),Z6890,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u57 Z3019 57)⟩,⟨⟨Z615,Z4843,Z615,Z615⟩,⟨Z1404,Z5678,Z1404,Z1404⟩,⟨Z2246,Z7322,Z2246,Z2246⟩,Z3375⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5022,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1659,Z5954,Z1659,Z1659⟩,⟨Z2454,Z7698,Z2454,Z2454⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3658,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z873,Z5252,Z873,Z873⟩,⟨Z1734,Z6058,Z1734,Z1734⟩,⟨Z2576,(R (R Z7764 u108 108) u116 116),Z2576,Z2576⟩⟩,⟨⟨(R Z297 u69 69),Z4011,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1103,Z5415,Z1103,Z1103⟩,⟨(R u117 Z1900 117),Z6626,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 Z2816 126)⟩,⟨⟨Z480,Z4741,Z480,Z480⟩,⟨(R u121 Z1277 121),(R Z5595 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z6952,Z2083,Z2083⟩,(R u64 Z3090 64)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4878,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1461,Z5744,Z1461,Z1461⟩,⟨Z2266,Z7453,Z2266,Z2266⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3726,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,(R Z5312 u127 127),Z910,Z910⟩,⟨Z1759,Z6306,Z1759,Z1759⟩,⟨Z2632,(R Z7819 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z336 7),(R Z4251 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1126,(R Z5438 u96 96),Z1126,Z1126⟩,⟨Z1955,Z6773,Z1955,Z1955⟩,Z2878⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u79 79),Z4789,(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R u75 (R Z540 u67 67) 75) u79 79)⟩,⟨Z1331,(R Z5622 u96 96),Z1331,Z1331⟩,⟨(R u121 Z2128 121),(R Z7031 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3231⟩,⟨⟨Z700,(R Z4939 u96 96),Z700,Z700⟩,⟨(R u126 Z1544 126),Z5780,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2377 126),(R Z7553 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z998 84),(R Z5341 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1794,Z6414,Z1794,Z1794⟩,Z2669⟩,⟨⟨(R u1 Z392 1),Z4375,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),Z5497,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6859 u108 108),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u75 Z574 75),(R Z4827 u96 96),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u75 Z1381 75),(R (R Z5651 u96 96) u127 127),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2189,(R Z7143 u116 116),Z2189,Z2189⟩,Z3323⟩,⟨⟨Z771,Z4992,Z771,Z771⟩,⟨(R (R Z1600 u79 79) u96 96),Z5845,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2413,(R Z7629 u108 108),Z2413,Z2413⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z5373,Z1044,Z1044⟩,⟨Z1828,(R Z6526 u116 116),Z1828,Z1828⟩,(R u117 Z2758 117)⟩,⟨⟨Z452,Z4473,Z452,Z452⟩,⟨(R u84 Z1215 84),(R (R Z5520 u96 96) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2067 104),Z6894,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u57 Z3029 57)⟩,⟨⟨Z631,(R Z4848 u127 127),Z631,Z631⟩,⟨Z1413,(R Z5686 u127 127),Z1413,Z1413⟩,⟨Z2250,(R Z7358 u108 108),Z2250,Z2250⟩,Z3382⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5045,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1689 65),Z5978,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2482 104),(R Z7719 u108 108),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3674,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),Z5266,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1741,(R Z6094 u116 116),Z1741,Z1741⟩,⟨(R (R Z2586 u54 54) u58 58),Z7769,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4047 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,Z5421,Z1108,Z1108⟩,⟨(R u117 Z1911 117),Z6650,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R Z2848 u53 53)⟩,⟨⟨Z484,Z4772,Z484,Z484⟩,⟨Z1288,(R Z5605 u96 96),Z1288,Z1288⟩,⟨(R u57 Z2097 57),(R Z6978 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z681,Z4887,Z681,Z681⟩,⟨Z1476,Z5754,Z1476,Z1476⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7470 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),Z5318,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1763,Z6326,Z1763,Z1763⟩,⟨Z2655,(R Z7839 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z342 7),Z4267,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z5444,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1963 104),(R Z6825 u108 108),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u104 Z2920 104)⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),Z4796,(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,⟨Z1339,(R (R Z5631 u96 96) u127 127),Z1339,Z1339⟩,⟨(R (R Z2157 u46 46) u58 58),Z7062,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z704,Z4949,Z704,Z704⟩,⟨Z1553,(R Z5788 u127 127),Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z7578,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3530⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3793,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5345 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1808,(R Z6442 u116 116),Z1808,Z1808⟩,Z2677⟩,⟨⟨(R u65 Z422 65),(R Z4427 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),(R Z5502 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),(R Z6870 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u75 Z580 75),(R Z4832 u96 96),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R u75 Z1387 75),Z5663,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u75 Z2230 75),(R Z7159 u108 108),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3351⟩,⟨⟨Z779,(R Z5001 u127 127),Z779,Z779⟩,⟨(R (R Z1605 u79 79) u127 127),Z5855,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2427,(R Z7663 u108 108),Z2427,Z2427⟩,Z3574⟩⟩,⟨⟨⟨Z247,Z3860,Z247,Z247⟩,⟨(R u117 Z1056 117),Z5379,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1838,(R Z6554 u108 108),Z1838,Z1838⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨Z460,(R Z4619 u127 127),Z460,Z460⟩,⟨(R u84 Z1227 84),(R Z5550 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z2071 104),(R Z6899 u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4860,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u84 Z1422 84),Z5695,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2254,(R Z7373 u108 108),Z2254,Z2254⟩,Z3388⟩,⟨⟨(R u1 Z823 1),Z5206,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5994,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z7733,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,Z5275,Z899,Z899⟩,⟨Z1749,Z6130,Z1749,Z1749⟩,⟨(R Z2608 u116 116),(R Z7783 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4075,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,Z5429,Z1114,Z1114⟩,⟨Z1931,(R (R Z6694 u108 108) u116 116),Z1931,Z1931⟩,(R u117 Z2852 117)⟩,⟨⟨Z489,Z4778,Z489,Z489⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5609 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z7001,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3204 126)⟩,⟨⟨Z689,Z4892,Z689,Z689⟩,⟨(R Z1495 u125 125),(R Z5767 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2323,(R Z7485 u108 108),Z2323,Z2323⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3750,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),Z5324,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1773,Z6346,Z1773,Z1773⟩,Z2659⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4311 u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1143 7),Z5462,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1975,(R Z6844 u108 108),Z1975,Z1975⟩,(R u57 Z2941 57)⟩,⟨⟨Z560,(R Z4800 u96 96),Z560,Z560⟩,⟨(R Z1364 u11 11),(R Z5638 u96 96),(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨Z2169,(R Z7091 u108 108),Z2169,Z2169⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u7 Z719 7),Z4964,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1563,Z5800,Z1563,Z1563⟩,⟨(R u126 Z2393 126),Z7589,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3545⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3818,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1013 84),(R (R Z5351 u96 96) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1816 u67 67),Z6462,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R Z2689 u20 20)⟩,⟨⟨(R u65 Z430 65),(R Z4443 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R Z5509 u96 96),Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z6886,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z599,Z4838,Z599,Z599⟩,⟨Z1397,Z5670,Z1397,Z1397⟩,⟨(R Z2236 u108 108),(R Z7172 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3357⟩,⟨⟨Z795,Z5015,Z795,Z795⟩,⟨(R u64 Z1615 64),(R Z5862 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z7683 u108 108) u116 116),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3589⟩⟩,⟨⟨⟨Z270,Z3866,Z270,Z270⟩,⟨Z1076,Z5395,Z1076,Z1076⟩,⟨(R u104 Z1851 104),Z6570,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨Z469,(R Z4707 u127 127),Z469,Z469⟩,⟨(R u57 Z1242 57),(R Z5576 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2075 104),Z6921,(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u121 Z3048 121)⟩,⟨⟨Z652,Z4866,Z652,Z652⟩,⟨(R u84 Z1429 84),Z5705,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2258,(R Z7407 u108 108),Z2258,Z2258⟩,Z3415⟩,⟨⟨(R u65 Z847 65),Z5233,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z6018,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R Z7744 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z5245 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,Z6042,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7755 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3991,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5407 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1894 u53 53),(R Z6614 u108 108),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u126 Z2812 126)⟩,⟨⟨Z477,Z4737,Z477,Z477⟩,⟨(R u121 Z1271 121),(R Z5590 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2080 104),(R Z6930 u116 116),(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3071⟩,⟨⟨(R Z673 u30 30),Z4874,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u84 Z1440 84),Z5736,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2263,Z7446,Z2263,Z2263⟩,Z3446⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨(R u84 Z905 84),Z5301,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1756,(R Z6162 u116 116),Z1756,Z1756⟩,⟨Z2619,(R Z7801 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4191,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z1123,(R Z5435 u96 96),Z1123,Z1123⟩,⟨(R u104 Z1952 104),(R Z6727 u108 108),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u75 Z523 75),(R Z4786 u96 96),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1322,(R Z5615 u96 96),Z1322,Z1322⟩,⟨(R u121 Z2123 121),(R Z7018 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3209 126)⟩,⟨⟨Z695,(R Z4903 u127 127),Z695,Z695⟩,⟨(R u126 Z1533 126),Z5774,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2344 u125 125),(R Z7529 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,Z5338,Z961,Z961⟩,⟨Z1790,(R Z6386 u108 108),Z1790,Z1790⟩,(R Z2664 u116 116)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4359,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1158 71),(R Z5480 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),Z6849,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2949 121)⟩,⟨⟨Z565,Z4816,Z565,Z565⟩,⟨(R u75 Z1375 75),(R Z5645 u96 96),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R Z2186 u108 108),(R Z7135 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3319⟩,⟨⟨Z761,(R Z4981 u96 96),Z761,Z761⟩,⟨Z1578,(R Z5837 u127 127),Z1578,Z1578⟩,⟨Z2404,(R Z7595 u116 116),Z2404,Z2404⟩,Z3563⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3833,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5362 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1822,Z6502,Z1822,Z1822⟩,(R u117 Z2749 117)⟩,⟨⟨Z446,(R Z4463 u96 96),Z446,Z446⟩,⟨(R Z1207 u20 20),(R Z5516 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 Z2061 104),Z6891,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u57 Z3020 57)⟩,⟨⟨Z620,Z4844,Z620,Z620⟩,⟨Z1406,(R Z5679 u127 127),Z1406,Z1406⟩,⟨Z2247,(R Z7339 u108 108),Z2247,Z2247⟩,Z3376⟩,⟨⟨(R Z806 u79 79),Z5027,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u1 Z1663 1),Z5958,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,(R Z7701 u108 108),Z2461,Z2461⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,Z5253,Z882,Z882⟩,⟨Z1735,Z6070,Z1735,Z1735⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7765 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z298 u69 69),Z4023,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1104,(R Z5416 u127 127),Z1104,Z1104⟩,⟨(R u117 Z1903 117),(R Z6638 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 Z2818 126)⟩,⟨⟨Z481,Z4745,Z481,Z481⟩,⟨(R u121 Z1279 121),(R Z5596 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),(R Z6955 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3091⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4882 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5745,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2268,Z7454,Z2268,Z2268⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3727,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,(R Z5314 u96 96),Z915,Z915⟩,⟨Z1760,Z6310,Z1760,Z1760⟩,⟨Z2634,(R (R Z7828 u108 108) u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z337 7),Z4255,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1128,(R Z5440 u96 96),Z1128,Z1128⟩,⟨Z1957,(R Z6775 u108 108),Z1957,Z1957⟩,Z2885⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u79 79),Z4791,(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R u75 (R Z541 u67 67) 75) u79 79)⟩,⟨Z1336,(R Z5623 u96 96),Z1336,Z1336⟩,⟨Z2136,(R (R Z7032 u108 108) u116 116),Z2136,Z2136⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z701,Z4940,Z701,Z701⟩,⟨(R u126 Z1545 126),Z5781,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2380 126),(R Z7561 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),(R Z5342 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1796,Z6422,Z1796,Z1796⟩,Z2671⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4383,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u71 Z1167 71),(R Z5498 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6861 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u75 Z575 75),(R Z4828 u96 96),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R u75 Z1384 75),(R (R Z5652 u96 96) u127 127),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2194,(R Z7148 u108 108),Z2194,Z2194⟩,Z3325⟩,⟨⟨Z773,Z4994,Z773,Z773⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5850,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2415,(R Z7639 u108 108),Z2415,Z2415⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u53 53),Z5374,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1832,Z6534,Z1832,Z1832⟩,(R u117 Z2761 117)⟩,⟨⟨Z453,Z4543,Z453,Z453⟩,⟨(R u84 Z1220 84),Z5532,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2068 104),Z6895,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u57 Z3030 57)⟩,⟨⟨Z632,Z4849,Z632,Z632⟩,⟨(R Z1415 u20 20),Z5691,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2251,(R Z7360 u116 116),Z2251,Z2251⟩,Z3384⟩,⟨⟨Z811,Z5049,Z811,Z811⟩,⟨(R u65 Z1692 65),Z5982,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u104 Z2489 104),(R Z7727 u108 108),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),(R Z5267 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1743,Z6110,Z1743,Z1743⟩,⟨Z2596,(R Z7772 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z308 7),Z4055,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1110,Z5422,Z1110,Z1110⟩,⟨(R u117 Z1914 117),(R Z6658 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2849 u53 53)⟩,⟨⟨Z486,Z4774,Z486,Z486⟩,⟨Z1290,(R Z5606 u96 96),Z1290,Z1290⟩,⟨(R u57 Z2099 57),(R Z6988 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨Z683,(R Z4888 u127 127),Z683,Z683⟩,⟨Z1484,Z5755,Z1484,Z1484⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7472 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),Z5319,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1764,(R Z6334 u108 108),Z1764,Z1764⟩,⟨Z2656,(R (R Z7851 u108 108) u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z361 71),Z4271,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),Z5447,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1965 104),(R Z6835 u108 108),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z546,Z4797,Z546,Z546⟩,⟨Z1340,(R Z5635 u96 96),Z1340,Z1340⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7064 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z707 7),Z4950,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1554,Z5791,Z1554,Z1554⟩,⟨(R u126 Z2388 126),(R Z7584 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3531⟩⟩,⟨⟨⟨Z141,Z3795,Z141,Z141⟩,⟨(R u84 Z1007 84),(R Z5347 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1813 u67 67),Z6446,(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2678⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4431 u96 96),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u71 Z1174 71),Z5506,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),(R Z6878 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z583,(R Z4833 u96 96),Z583,Z583⟩,⟨Z1389,Z5665,Z1389,Z1389⟩,⟨(R u75 Z2233 75),(R Z7167 u108 108),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3352⟩,⟨⟨Z780,Z5012,Z780,Z780⟩,⟨Z1611,(R Z5856 u127 127),Z1611,Z1611⟩,⟨Z2428,(R Z7669 u108 108),Z2428,Z2428⟩,Z3575⟩⟩,⟨⟨⟨Z267,Z3861,Z267,Z267⟩,⟨(R u117 Z1058 117),Z5380,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1839 u40 40),Z6558,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨Z461,(R Z4647 u127 127),Z461,Z461⟩,⟨(R Z1232 u96 96),Z5557,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u104 Z2072 104),Z6900,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4861,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1423,Z5696,Z1423,Z1423⟩,⟨Z2255,(R Z7379 u108 108),Z2255,Z2255⟩,Z3390⟩,⟨⟨(R u65 Z840 65),(R Z5207 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5998,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2515 57),Z7734,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R Z5276 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1752,Z6134,Z1752,Z1752⟩,⟨(R Z2610 u116 116),(R Z7791 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4095,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,(R Z5431 u96 96),Z1116,Z1116⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6698 u108 108),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u117 Z2854 117)⟩,⟨⟨Z490,Z4782,Z490,Z490⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5610 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2115 121),(R Z7005 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3205 126)⟩,⟨⟨Z690,Z4895,Z690,Z690⟩,⟨(R Z1496 u125 125),Z5768,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2330,Z7491,Z2330,Z2330⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3752,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),Z5325,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1782,Z6354,Z1782,Z1782⟩,(R Z2660 u116 116)⟩,⟨⟨(R u71 Z365 71),(R Z4319 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),Z5466,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,Z6845,Z1977,Z1977⟩,(R u57 Z2945 57)⟩,⟨⟨Z561,Z4807,Z561,Z561⟩,⟨(R Z1365 u11 11),(R Z5640 u96 96),(R Z1365 u11 11),(R Z1365 u11 11)⟩,⟨Z2171,Z7097,Z2171,Z2171⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u7 Z720 7),(R Z4965 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1564,Z5805,Z1564,Z1564⟩,⟨(R u126 Z2394 126),Z7590,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3546⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3823,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),Z5353,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1817 u67 67),Z6466,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z2690 u20 20)⟩,⟨⟨(R u65 Z431 65),(R Z4447 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,(R Z5511 u96 96),Z1197,Z1197⟩,⟨(R u71 Z2023 71),Z6887,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z602,Z4839,Z602,Z602⟩,⟨Z1398,(R Z5671 u127 127),Z1398,Z1398⟩,⟨Z2243,Z7301,Z2243,Z2243⟩,Z3359⟩,⟨⟨Z797,Z5018,Z797,Z797⟩,⟨Z1623,Z5866,Z1623,Z1623⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z7684 u108 108),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3593⟩⟩,⟨⟨⟨Z272,Z3868,Z272,Z272⟩,⟨Z1077,(R Z5396 u127 127),Z1077,Z1077⟩,⟨(R u104 Z1857 104),Z6574,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨Z470,(R Z4727 u127 127),Z470,Z470⟩,⟨(R u57 Z1248 57),(R Z5580 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2076 104),Z6923,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u121 Z3058 121)⟩,⟨⟨Z653,(R Z4867 u127 127),Z653,Z653⟩,⟨Z1430,(R Z5706 u127 127),Z1430,Z1430⟩,⟨Z2259,Z7413,Z2259,Z2259⟩,Z3417⟩,⟨⟨(R u65 Z849 65),(R Z5235 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R Z6022 u116 116),Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z7747,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R (R Z5246 u96 96) u127 127),Z859,Z859⟩,⟨Z1726,Z6046,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7757 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3995,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5410,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1895 u53 53),Z6618,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u126 Z2813 126)⟩,⟨⟨Z478,(R Z4738 u96 96),Z478,Z478⟩,⟨(R u121 Z1274 121),(R Z5591 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2081 104),Z6931,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u64 Z3088 64)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4875 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1443 u96 96),Z5738,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2264,(R Z7449 u108 108),Z2264,Z2264⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z5305,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1757,Z6234,Z1757,Z1757⟩,⟨Z2620,(R (R Z7813 u108 108) u116 116),Z2620,Z2620⟩⟩,⟨⟨Z334,Z4195,Z334,Z334⟩,⟨Z1124,(R Z5436 u96 96),Z1124,Z1124⟩,⟨(R u104 Z1953 104),(R Z6744 u108 108),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u75 Z529 75),Z4787,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1326,(R (R Z5616 u96 96) u127 127),Z1326,Z1326⟩,⟨(R u121 Z2125 121),(R Z7020 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z696,Z4925,Z696,Z696⟩,⟨(R u126 Z1535 126),Z5776,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2346 u125 125),(R Z7535 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u67 67),(R Z5339 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1791,(R Z6394 u116 116),Z1791,Z1791⟩,Z2667⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4367 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1161 71),Z5486,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),(R Z6852 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2951 121)⟩,⟨⟨Z566,(R Z4825 u127 127),Z566,Z566⟩,⟨(R u75 Z1377 75),(R (R Z5646 u96 96) u127 127),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2187,Z7137,Z2187,Z2187⟩,Z3321⟩,⟨⟨Z769,(R Z4989 u96 96),Z769,Z769⟩,⟨Z1579,Z5838,Z1579,Z1579⟩,⟨Z2407,Z7596,Z2407,Z2407⟩,Z3564⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3835,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5371,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1826,(R Z6518 u108 108),Z1826,Z1826⟩,(R u117 Z2755 117)⟩,⟨⟨Z447,(R (R Z4465 u96 96) u127 127),Z447,Z447⟩,⟨(R u84 Z1209 84),(R Z5518 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2062 104),Z6892,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u57 Z3021 57)⟩,⟨⟨Z621,Z4846,Z621,Z621⟩,⟨Z1407,Z5680,Z1407,Z1407⟩,⟨Z2248,(R Z7349 u108 108),Z2248,Z2248⟩,Z3378⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5031,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u1 Z1666 1),Z5970,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 Z2464 64),(R Z7708 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z5256,Z884,Z884⟩,⟨Z1736,Z6074,Z1736,Z1736⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7766 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z4027,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R Z5417 u127 127),Z1105,Z1105⟩,⟨(R u117 Z1905 117),Z6642,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2825⟩,⟨⟨Z482,Z4749,Z482,Z482⟩,⟨(R u121 Z1280 121),(R (R Z5597 u96 96) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z6961,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3095 u58 58)⟩,⟨⟨Z679,Z4883,Z679,Z679⟩,⟨(R (R Z1470 u30 30) u61 61),Z5750,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,(R Z7457 u108 108),Z2295,Z2295⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,Z5316,Z917,Z917⟩,⟨Z1761,Z6314,Z1761,Z1761⟩,⟨Z2651,(R Z7829 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z339 7),Z4259,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R Z5441 u96 96),Z1129,Z1129⟩,⟨(R u104 Z1961 104),(R Z6789 u108 108),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u64 Z2896 64)⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z4792,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨Z1337,(R (R Z5624 u96 96) u127 127),Z1337,Z1337⟩,⟨Z2140,(R Z7033 u108 108),Z2140,Z2140⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z702,Z4944,Z702,Z702⟩,⟨(R u126 Z1546 126),Z5786,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2382 126),(R Z7563 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5343 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1799,(R Z6434 u108 108),Z1799,Z1799⟩,Z2672⟩,⟨⟨(R u65 Z418 65),Z4387,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),Z5500,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6865 u108 108),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u75 Z577 75),(R Z4829 u96 96),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1385,Z5658,Z1385,Z1385⟩,⟨Z2210,(R Z7150 u116 116),Z2210,Z2210⟩,Z3326⟩,⟨⟨Z774,Z4995,Z774,Z774⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5852 u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2423,(R Z7648 u108 108),Z2423,Z2423⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),Z5375,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1833,Z6538,Z1833,Z1833⟩,(R u117 Z2764 117)⟩,⟨⟨Z456,Z4555,Z456,Z456⟩,⟨(R u84 Z1221 84),Z5540,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2069 104),(R Z6897 u108 108),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u57 Z3031 57)⟩,⟨⟨Z635,Z4857,Z635,Z635⟩,⟨(R Z1418 u20 20),(R Z5692 u127 127),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2252,Z7362,Z2252,Z2252⟩,Z3385⟩,⟨⟨(R u1 Z814 1),Z5054,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5986,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2495 104),(R (R Z7728 u108 108) u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),Z5268,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1744,Z6114,Z1744,Z1744⟩,⟨Z2605,(R Z7774 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z314 7),Z4059,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1112,Z5425,Z1112,Z1112⟩,⟨(R Z1919 u69 69),Z6662,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2850⟩,⟨⟨Z487,Z4775,Z487,Z487⟩,⟨Z1302,(R (R Z5607 u96 96) u127 127),Z1302,Z1302⟩,⟨(R u57 Z2100 57),(R Z6997 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨Z684,Z4889,Z684,Z684⟩,⟨Z1487,Z5759,Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7475 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,Z5320,Z943,Z943⟩,⟨Z1765,Z6338,Z1765,Z1765⟩,Z2657⟩,⟨⟨(R u71 Z362 71),Z4291,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z5452,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1966 104),Z6841,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u57 Z2939 57)⟩,⟨⟨Z557,(R Z4798 u127 127),Z557,Z557⟩,⟨Z1341,(R Z5636 u96 96),Z1341,Z1341⟩,⟨(R (R Z2161 u46 46) u58 58),Z7073,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z713 7),(R Z4951 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1557,Z5794,Z1557,Z1557⟩,⟨(R u126 Z2390 126),Z7587,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3533⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3799,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),(R Z5349 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1814 u67 67),Z6450,(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2680⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4435 u96 96),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u71 Z1175 71),(R Z5507 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),(R (R Z6879 u108 108) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z589,(R Z4836 u96 96),Z589,Z589⟩,⟨Z1394,Z5666,Z1394,Z1394⟩,⟨(R u75 Z2234 75),(R (R Z7168 u108 108) u116 116),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3353⟩,⟨⟨Z782,Z5013,Z782,Z782⟩,⟨Z1612,Z5860,Z1612,Z1612⟩,⟨Z2432,(R Z7674 u108 108),Z2432,Z2432⟩,Z3579⟩⟩,⟨⟨⟨Z268,Z3863,Z268,Z268⟩,⟨(R u117 Z1064 117),(R Z5381 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z1845 104),(R Z6562 u116 116),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨Z462,(R Z4671 u127 127),Z462,Z462⟩,⟨Z1235,(R Z5558 u127 127),Z1235,Z1235⟩,⟨(R u104 Z2073 104),Z6919,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z650 u69 69),Z4862,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1424,Z5699,Z1424,Z1424⟩,⟨Z2256,(R Z7384 u108 108),Z2256,Z2256⟩,Z3412⟩,⟨⟨(R u65 Z843 65),Z5220,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z6002,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),(R Z7737 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z5283,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1753,Z6138,Z1753,Z1753⟩,⟨Z2611,(R (R Z7792 u108 108) u116 116),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z321 71),Z4099,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,(R Z5432 u96 96),Z1118,Z1118⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6702 u116 116),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u117 Z2855 117)⟩,⟨⟨Z491,(R Z4783 u127 127),Z491,Z491⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5611 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),(R Z7007 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3206 126)⟩,⟨⟨Z691,Z4896,Z691,Z691⟩,⟨(R Z1497 u125 125),Z5769,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2334,(R Z7508 u108 108),Z2334,Z2334⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),(R Z5326 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1787,Z6358,Z1787,Z1787⟩,(R Z2661 u116 116)⟩,⟨⟨(R u71 Z366 71),Z4331,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),Z5471,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R Z6846 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z562,Z4811,Z562,Z562⟩,⟨(R u75 Z1370 75),(R Z5641 u96 96),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2180,(R Z7114 u108 108),Z2180,Z2180⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u7 Z725 7),Z4969,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1566,(R Z5816 u127 127),Z1566,Z1566⟩,⟨Z2396,Z7591,Z2396,Z2396⟩,Z3547⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3824,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5354,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1818,(R Z6478 u108 108),Z1818,Z1818⟩,(R Z2691 u20 20)⟩,⟨⟨Z440,(R Z4451 u96 96),Z440,Z440⟩,⟨(R Z1203 u20 20),(R Z5512 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2057 104),Z6888,(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z605,Z4840,Z605,Z605⟩,⟨Z1400,Z5672,Z1400,Z1400⟩,⟨Z2244,(R Z7303 u108 108),Z2244,Z2244⟩,Z3372⟩,⟨⟨Z799,Z5019,Z799,Z799⟩,⟨(R u64 Z1625 64),(R Z5868 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7690,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3594⟩⟩,⟨⟨⟨Z285,Z3875,Z285,Z285⟩,⟨Z1079,Z5401,Z1079,Z1079⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6586 u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨Z472,(R Z4729 u127 127),Z472,Z472⟩,⟨(R u121 Z1265 121),(R Z5586 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2077 104),Z6926,(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u121 Z3059 121)⟩,⟨⟨Z654,Z4868,Z654,Z654⟩,⟨(R u84 Z1434 84),(R Z5707 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2260,(R Z7430 u108 108),Z2260,Z2260⟩,Z3441⟩,⟨⟨(R u65 Z851 65),(R Z5236 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z6026,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7750 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z864,Z5248,Z864,Z864⟩,⟨Z1729,Z6054,Z1729,Z1729⟩,⟨Z2560,(R Z7763 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R Z296 u69 69),(R Z3999 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5411 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1897 u53 53),(R Z6622 u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 Z2815 126)⟩,⟨⟨Z479,Z4739,Z479,Z479⟩,⟨(R u121 Z1276 121),(R Z5593 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2082 104),(R Z6942 u108 108),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u64 Z3089 64)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4876,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨Z2265,(R Z7451 u116 116),Z2265,Z2265⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,Z5310,Z907,Z907⟩,⟨Z1758,Z6262,Z1758,Z1758⟩,⟨Z2623,(R Z7814 u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z335 7),Z4243,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1125,(R Z5437 u96 96),Z1125,Z1125⟩,⟨(R u104 Z1954 104),Z6769,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u75 Z535 75),Z4788,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1328,(R Z5618 u96 96),Z1328,Z1328⟩,⟨(R u121 Z2126 121),(R Z7023 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 Z3220 64)⟩,⟨⟨Z699,Z4937,Z699,Z699⟩,⟨(R u126 Z1536 126),Z5777,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2347 u125 125),(R Z7548 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),(R Z5340 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1793,Z6410,Z1793,Z1793⟩,Z2668⟩,⟨⟨Z387,(R Z4371 u96 96),Z387,Z387⟩,⟨(R u71 Z1163 71),Z5492,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),Z6856,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u75 Z573 75),(R Z4826 u96 96),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u75 Z1379 75),(R Z5650 u96 96),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R Z2188 u108 108),(R Z7141 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3322⟩,⟨⟨Z770,(R (R Z4990 u96 96) u127 127),Z770,Z770⟩,⟨Z1590,Z5841,Z1590,Z1590⟩,⟨Z2409,(R (R Z7628 u108 108) u116 116),Z2409,Z2409⟩,Z3566⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3837,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1023,(R Z5372 u127 127),Z1023,Z1023⟩,⟨Z1827,Z6522,Z1827,Z1827⟩,(R u117 Z2757 117)⟩,⟨⟨Z450,(R (R Z4467 u96 96) u127 127),Z450,Z450⟩,⟨Z1212,(R Z5519 u96 96),Z1212,Z1212⟩,⟨(R u104 Z2064 104),Z6893,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u57 Z3022 57)⟩,⟨⟨Z625,Z4847,Z625,Z625⟩,⟨Z1410,Z5682,Z1410,Z1410⟩,⟨Z2249,Z7355,Z2249,Z2249⟩,Z3380⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5040,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u1 Z1672 1),Z5974,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u64 Z2473 64),(R Z7714 u108 108),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R Z5257 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1740,(R Z6086 u108 108),Z1740,Z1740⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7768 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z4039,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1107,(R Z5418 u96 96),Z1107,Z1107⟩,⟨(R u117 Z1909 117),(R Z6646 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R Z2847 u53 53)⟩,⟨⟨Z483,(R Z4750 u127 127),Z483,Z483⟩,⟨Z1282,(R Z5598 u96 96),Z1282,Z1282⟩,⟨(R u57 Z2095 57),(R Z6967 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩,⟨⟨Z680,Z4884,Z680,Z680⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5752 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,(R Z7464 u108 108),Z2310,Z2310⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),Z5317,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1762,Z6318,Z1762,Z1762⟩,⟨Z2652,(R Z7837 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z340 7),(R Z4263 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R (R Z5442 u96 96) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1962 104),Z6808,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u104 Z2914 104)⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u79 79),Z4793,(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R u75 (R Z544 u67 67) 75) u79 79)⟩,⟨Z1338,(R Z5630 u96 96),Z1338,Z1338⟩,⟨Z2151,Z7059,Z2151,Z2151⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z703,Z4946,Z703,Z703⟩,⟨(R Z1547 u96 96),(R Z5787 u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2384 126),Z7568,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5344 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1805,Z6438,Z1805,Z1805⟩,Z2674⟩,⟨⟨(R u65 Z421 65),(R Z4419 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),Z5501,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6867 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u75 Z578 75),(R Z4830 u96 96),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R u75 Z1386 75),Z5661,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u75 Z2228 75),(R Z7154 u108 108),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3339⟩,⟨⟨Z777,Z4996,Z777,Z777⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5854,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2425,(R Z7656 u108 108),Z2425,Z2425⟩,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1053 117),Z5376,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1834,Z6542,Z1834,Z1834⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨Z459,(R Z4587 u127 127),Z459,Z459⟩,⟨Z1224,Z5549,Z1224,Z1224⟩,⟨(R u104 Z2070 104),Z6898,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4859,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1419 u20 20),Z5693,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2253,(R Z7366 u108 108),Z2253,Z2253⟩,Z3386⟩,⟨⟨(R u1 Z817 1),(R Z5056 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5990,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7729 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3679,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),Z5270,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1746,Z6126,Z1746,Z1746⟩,⟨(R Z2607 u116 116),(R Z7778 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4071 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1113,Z5426,Z1113,Z1113⟩,⟨Z1924,(R Z6690 u108 108),Z1924,Z1924⟩,(R Z2851 u53 53)⟩,⟨⟨Z488,Z4777,Z488,Z488⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5608 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2102 57),(R Z6999 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R (R Z3123 u108 108) u116 116) u128 128)⟩,⟨⟨Z686,Z4891,Z686,Z686⟩,⟨Z1490,(R Z5760 u127 127),Z1490,Z1490⟩,⟨(R Z2321 u61 61),(R (R Z7484 u108 108) u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),Z5322,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1771,(R Z6342 u116 116),Z1771,Z1771⟩,Z2658⟩,⟨⟨(R u71 Z363 71),Z4303,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5454,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1968,Z6842,Z1968,Z1968⟩,(R u57 Z2940 57)⟩,⟨⟨Z559,Z4799,Z559,Z559⟩,⟨Z1346,(R (R Z5637 u96 96) u127 127),Z1346,Z1346⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7078 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u7 Z714 7),(R Z4953 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1560,(R Z5795 u127 127),Z1560,Z1560⟩,⟨(R u126 Z2391 126),Z7588,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3534⟩⟩,⟨⟨⟨Z163,Z3800,Z163,Z163⟩,⟨(R u84 Z1010 84),(R Z5350 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1815 u67 67),Z6458,(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2683⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4439 u96 96),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1177,(R Z5508 u127 127),Z1177,Z1177⟩,⟨(R u71 Z2021 71),Z6885,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R Z598 u108 108),(R (R Z4837 u96 96) u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1395,Z5669,Z1395,Z1395⟩,⟨(R u75 Z2235 75),(R Z7169 u108 108),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3355⟩,⟨⟨Z783,Z5014,Z783,Z783⟩,⟨Z1614,(R Z5861 u127 127),Z1614,Z1614⟩,⟨(R Z2449 u79 79),(R Z7682 u108 108),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3585⟩⟩,⟨⟨⟨Z269,Z3864,Z269,Z269⟩,⟨(R Z1070 u69 69),Z5388,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1848,Z6566,Z1848,Z1848⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨Z467,Z4683,Z467,Z467⟩,⟨(R u57 Z1239 57),Z5575,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2074 104),Z6920,(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4863,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u84 Z1428 84),Z5700,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2257,(R Z7394 u108 108),Z2257,Z2257⟩,Z3413⟩,⟨⟨(R u65 Z845 65),Z5223,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z6014 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7739 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),Z5296,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1754,Z6142,Z1754,Z1754⟩,⟨(R Z2612 u116 116),(R Z7793 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4111,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1119,(R Z5433 u96 96),Z1119,Z1119⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6710 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2857⟩,⟨⟨Z492,Z4784,Z492,Z492⟩,⟨Z1316,(R Z5612 u96 96),Z1316,Z1316⟩,⟨(R u121 Z2119 121),Z7009,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3207 126)⟩,⟨⟨Z692,Z4901,Z692,Z692⟩,⟨(R Z1498 u125 125),Z5772,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2336,(R Z7518 u108 108),Z2336,Z2336⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R Z5327 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1788,Z6370,Z1788,Z1788⟩,(R Z2662 u116 116)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4343,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1148 7),(R Z5472 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z6847,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2947 57)⟩,⟨⟨Z563,(R Z4812 u127 127),Z563,Z563⟩,⟨Z1372,(R (R Z5642 u96 96) u127 127),Z1372,Z1372⟩,⟨(R Z2183 u108 108),(R Z7124 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3317⟩,⟨⟨Z758,Z4971,Z758,Z758⟩,⟨Z1569,Z5818,Z1569,Z1569⟩,⟨Z2401,(R Z7593 u108 108),Z2401,Z2401⟩,Z3548⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3825,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5356,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1820,(R Z6486 u116 116),Z1820,Z1820⟩,(R Z2692 u20 20)⟩,⟨⟨Z441,(R Z4459 u96 96),Z441,Z441⟩,⟨(R Z1204 u20 20),(R Z5514 u96 96),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u104 Z2058 104),Z6889,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z609,Z4842,Z609,Z609⟩,⟨Z1401,Z5673,Z1401,Z1401⟩,⟨Z2245,(R Z7316 u108 108),Z2245,Z2245⟩,Z3373⟩,⟨⟨Z802,(R Z5020 u127 127),Z802,Z802⟩,⟨(R Z1627 u30 30),(R Z5872 u127 127),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z7693 u108 108),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3595⟩⟩,⟨⟨⟨Z290,Z3881,Z290,Z290⟩,⟨Z1082,(R Z5402 u127 127),Z1082,Z1082⟩,⟨Z1871,Z6590,Z1871,Z1871⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨Z473,(R Z4731 u127 127),Z473,Z473⟩,⟨(R u121 Z1268 121),(R Z5588 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2078 104),(R Z6928 u108 108),(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u121 Z3060 121)⟩,⟨⟨Z657,Z4869,Z657,Z657⟩,⟨(R u84 Z1435 84),Z5712,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2261,Z7437,Z2261,Z2261⟩,Z3443⟩,⟨⟨(R u65 Z853 65),(R Z5237 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1715,Z6030,Z1715,Z1715⟩,⟨(R u121 Z2547 121),(R Z7752 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28569 ok28569)
