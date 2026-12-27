import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s23046 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 918820093407363100) (lf 286739) (lf 286739)) (node (lf 12953460911) (lf 1053958868554301524) (lf 12953460911) (lf 12953460911)) (node (lf 186922681647172) (lf 8191147084731138834454) (lf 186922681647172) (lf 186922681647172)) (lf 3326231)) (node (node (lf 270349) (lf 918833285130944564) (lf 270349) (lf 270349)) (node (lf 32439015923739) (lf 134703730999352) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338129) (lf 1044943972181000224) (lf 6510338129) (lf 6510338129)) (lf 3490133)) (node (node (lf 120409073868947) (lf 918836583665827898) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 7674638242969750470664) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 1044943972181000248) (lf 66527500755017) (lf 66527500755017)) (lf 954863185889493046)) (node (node (lf 161635054829607) (lf 981896874993221704) (lf 161635054829607) (lf 161635054829607)) (node (lf 1679437) (lf 747674507715854348) (lf 1679437) (lf 1679437)) (lf 1859763) (lf 1053958870097805396))) (node (node (node (lf 1597587) (lf 1035913683719208988) (lf 1597587) (lf 1597587)) (node (lf 6863008549520194945170) (lf 1035947767908532314) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14967038163) (lf 882790193923620890) (lf 14967038163) (lf 14967038163)) (lf 3244331)) (node (node (lf 10403111059) (lf 1053941275965521972) (lf 10403111059) (lf 10403111059)) (node (lf 12685107357) (lf 6051162634893771505672) (lf 12685107357) (lf 12685107357)) (node (lf 15504007331) (lf 7453277330577507614758) (lf 15504007331) (lf 15504007331)) (lf 3424613)) (node (node (lf 103914386137229) (lf 1026922976333529146) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276495052932) (lf 8560172030501967134728) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407546245323) (lf 8560226103384309628990) (lf 131407546245323) (lf 131407546245323)) (lf 102263910301754)) (node (node (lf 96768164659336) (lf 117654187327560) (lf 96768164659336) (lf 96768164659336)) (node (lf 121510062301325) (lf 1044912086343680012) (lf 121510062301325) (lf 121510062301325)) (lf 16712130743) (lf 119856096477274))) (node (node (node (lf 1122439) (lf 94564443029548) (lf 1122439) (lf 1122439)) (node (lf 31339772796951) (lf 136347495825504) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 999883785980280858) (lf 1794139) (lf 1794139)) (lf 3309881)) (node (node (lf 14295474325) (lf 918834384642572342) (lf 14295474325) (lf 14295474325)) (node (lf 12953575599) (lf 675614714654539784) (lf 12953575599) (lf 12953575599)) (node (lf 9003056068993060733092) (lf 8191291208715307974694) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359091)) (node (node (lf 2617548835) (lf 7822338327135587500096) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 7010429357724455305228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906676941) (lf 1116998269764829248)) (node (node (lf 8633913991695749628042) (lf 1117018059967332424) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 891794094777696276) (lf 16040714443) (lf 16040714443)) (lf 1941725) (lf 1117018061242564708))) (node (node (node (lf 774704907278172292) (lf 94565516967980) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 855784546461073558) (lf 134700241190934) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853197) (lf 891809487940616224) (lf 14832853197) (lf 14832853197)) (lf 3342663)) (node (node (lf 14429905047) (lf 1026920777310273590) (lf 14429905047) (lf 14429905047)) (node (lf 106115624304816) (lf 74770549047304) (lf 106115624304816) (lf 106115624304816)) (node (lf 131407277777095) (lf 936845484885475376) (lf 131407277777095) (lf 131407277777095)) (lf 864776899690758172)) (node (node (lf 12148056227) (lf 981890278326222912) (lf 12148056227) (lf 12148056227)) (node (lf 58829979623499) (lf 6493947545257412608012) (lf 58829979623499) (lf 58829979623499)) (lf 7584210993) (lf 954875280517398604)) (node (node (lf 8707709976289488486540) (lf 1117004865827766348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712332) (lf 6493947550754970746902) (lf 1712332) (lf 1712332)) (lf 925761) (lf 837755300114546716)))) (node (node (node (node (lf 1138821) (lf 9150539909450900865052) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 1026938369496318038) (lf 3691421747) (lf 3691421747)) (node (lf 186922681532436) (lf 7674701301061115166742) (lf 186922681532436) (lf 186922681532436)) (lf 3440925)) (node (node (lf 401417) (lf 1026919677798449204) (lf 401417) (lf 401417)) (node (lf 105016045559979) (lf 1103503967650562116) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585320401457250336) (lf 1044949469739221024) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424599)) (node (node (lf 8043618171440365453450) (lf 1026922976333332538) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042086981) (lf 936823494652919816) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 1044946171204288568) (lf 66528037642313) (lf 66528037642313)) (lf 100064887046198)) (node (node (lf 15503646887) (lf 1053954470104891464) (lf 15503646887) (lf 15503646887)) (node (lf 44535388872717) (lf 765688906225369100) (lf 44535388872717) (lf 44535388872717)) (lf 2007269) (lf 1117009265149542484))) (node (node (node (lf 1409392645) (lf 819749696624312364) (lf 1409392645) (lf 1409392645)) (node (lf 1387139475112869908) (lf 9150612001129799385178) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16577650887) (lf 7453223280784909303834) (lf 16577650887) (lf 16577650887)) (lf 3457325)) (node (node (lf 14161240211) (lf 1035926877858742324) (lf 14161240211) (lf 14161240211)) (node (lf 12685058221) (lf 7305541231908302716936) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 909818389160460326) (lf 1876069) (lf 1876069)) (lf 3359079)) (node (node (lf 990895282651873428) (lf 1026922977138868282) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 56630687899719) (lf 8560181037701221892104) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962059) (lf 8560199085085080240196) (lf 131407411962059) (lf 131407411962059)) (lf 1116994971229945914)) (node (node (lf 127555161325704) (lf 1026940568519524424) (lf 127555161325704) (lf 127555161325704)) (node (lf 8707854109071898132676) (lf 7674737324360576057356) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577781975) (lf 126452897726560))) (node (node (node (lf 145140366778372) (lf 954857685445673004) (lf 145140366778372) (lf 145140366778372)) (node (lf 31339772698647) (lf 9150639028225121796196) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558295504352788506) (lf 8560172040397571784730) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473723)) (node (node (lf 99516339626117) (lf 1116992771199664182) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819292335) (lf 7674521149379438624776) (lf 12819292335) (lf 12819292335)) (node (lf 61029942616135) (lf 909820588183715882) (lf 61029942616135) (lf 61029942616135)) (lf 3506547)) (node (node (lf 11476967587) (lf 9150503900445091135552) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 8191020978444014092300) (lf 57729796874311) (lf 57729796874311)) (lf 1957999) (lf 116557561364552)) (node (node (lf 24741897609229) (lf 128650377510984) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 747678905762365460) (lf 1712209) (lf 1712209)) (lf 16577847519) (lf 1117019160754192486))) (node (node (node (lf 7527046286980775231620) (lf 1116987273641852972) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107989974220062870) (lf 16442130464) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832738461) (lf 108856349229088) (lf 14832738461) (lf 14832738461)) (lf 3490121)) (node (node (lf 10134659209) (lf 1116992771199860790) (lf 10134659209) (lf 10134659209)) (node (lf 4765294659) (lf 936823494652723208) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 7674728336952530599984) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 837764098019508268)) (node (node (lf 12148121765) (lf 1026926274868412480) (lf 12148121765) (lf 12148121765)) (node (lf 129206509478091) (lf 7305604284502109274124) (lf 129206509478091) (lf 129206509478091)) (lf 811091) (lf 1026932874555457612)) (node (node (lf 11879702695) (lf 963886874932985940) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 909809593067241494) (lf 6107619411) (lf 6107619411)) (lf 3227907) (lf 864776896805077020)))) (node (node (node (node (lf 1138823) (lf 981870488190664732) (lf 1138823) (lf 1138823)) (node (lf 12550840499) (lf 1117010363385905238) (lf 12550840499) (lf 12550840499)) (node (lf 9003002017000365523092) (lf 7453376400973216923670) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162407)) (node (node (lf 663601) (lf 954862084565925940) (lf 663601) (lf 663601)) (node (lf 855787295844221098) (lf 1103509465611436106) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 7181492323) (lf 909817289648832548) (lf 7181492323) (lf 7181492323)) (lf 3440987)) (node (node (lf 18143888236557) (lf 1116994970222919738) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 7231979435594699227144) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712016101) (lf 1071984262045827128) (lf 16712016101) (lf 16712016101)) (lf 1035927979182309430)) (node (node (lf 15637733541) (lf 981901273039798344) (lf 15637733541) (lf 15637733541)) (node (lf 1495239061920055308) (lf 7453250294686092181516) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 8121147495) (lf 1026938371845161046))) (node (node (node (lf 10000343173) (lf 9150422824656682041388) (lf 10000343173) (lf 10000343173)) (node (lf 103915996995733) (lf 1053967664244621408) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653068487) (lf 7231916395095520575514) (lf 135804653068487) (lf 135804653068487)) (lf 3424565)) (node (node (lf 10182836931262867980292) (lf 9150422830154240180278) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738356244535) (lf 8559919828922833928200) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603338648727093284) (lf 1071947978161717286) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359083)) (node (node (lf 10671579287) (lf 954868679756546112) (lf 10671579287) (lf 10671579287)) (node (lf 118211393151171) (lf 8560226073697495678984) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071986469458690250) (lf 8781695121958818873412) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 963875882433953856)) (node (node (lf 1342130966965354539) (lf 125351037239368) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8707854107422429315212) (lf 7453160227091591118868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147497) (lf 9060614240))) (node (node (node (lf 1400971) (lf 963864885774172204) (lf 1400971) (lf 1400971)) (node (lf 93696104730989123407855654) (lf 1117019159479058534) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245066907) (lf 909817289648668704) (lf 122610245066907) (lf 122610245066907)) (lf 3244351)) (node (node (lf 7822230220957683957892) (lf 8486457137089800208438) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738356228129) (lf 693629113164054536) (lf 35738356228129) (lf 35738356228129)) (node (lf 65428391780423) (lf 7674728333653995716650) (lf 65428391780423) (lf 65428391780423)) (lf 3408249)) (node (node (lf 12013854883) (lf 8486457142587358347328) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 6272568601973985820684) (lf 44535120437257) (lf 44535120437257)) (lf 131407411994799) (lf 9328918600)) (node (node (lf 1351106279510409228) (lf 954875278705459276) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192781) (lf 891794094777892884) (lf 62128917192781) (lf 62128917192781)) (lf 16510730462) (lf 136348770959472))) (node (node (node (lf 1302663) (lf 819754095744565300) (lf 1302663) (lf 1302663)) (node (lf 66524816023605) (lf 1103492970789290026) (lf 66524816023605) (lf 66524816023605)) (node (lf 192420978090070) (lf 127550328602656) (lf 192420978090070) (lf 192420978090070)) (lf 3440973)) (node (node (lf 10067542152) (lf 9150620988537844842550) (lf 10067542152) (lf 10067542152)) (node (lf 14161584323) (lf 7231871349203642138632) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266164902) (lf 1044939574134423608) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 94567328907308)) (node (node (lf 15369281669) (lf 1116998268757999680) (lf 15369281669) (lf 15369281669)) (node (lf 120410416439491) (lf 76969572302860) (lf 120410416439491) (lf 120410416439491)) (lf 2023669) (lf 963886877550231636)) (node (node (lf 12819226795) (lf 1026937269984690260) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8191093041535610290198) (lf 14295916739) (lf 14295916739)) (lf 3383707) (lf 918820090991411228)))) (node (node (node (node (lf 1204363) (lf 85769423945756) (lf 1204363) (lf 1204363)) (node (lf 12282388643) (lf 9150621006130030886998) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672326) (lf 8191291199919214952470) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3309863)) (node (node (lf 10134659219) (lf 9150548929844295155764) (lf 10134659219) (lf 10134659219)) (node (lf 855786745484361882) (lf 5460866824533992112136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789635) (lf 7674755351953225105444) (lf 15369789635) (lf 15369789635)) (lf 3375457)) (node (node (lf 1279038238836817932) (lf 954865383100809274) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182341) (lf 7305793433487435923464) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098570) (lf 8560172060188781084734) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 864793392365174842)) (node (node (lf 11879620745) (lf 1053958868151468104) (lf 11879620745) (lf 11879620745)) (node (lf 130305886871693) (lf 891789696731381772) (lf 130305886871693) (lf 130305886871693)) (lf 7986798647) (lf 117657073221718))) (node (node (node (lf 13221601413) (lf 864785693971841068) (lf 13221601413) (lf 13221601413)) (node (lf 1098977826827436180) (lf 126451354222688) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1761493) (lf 882790193923817498) (lf 1761493) (lf 1761493)) (lf 3359031)) (node (node (lf 99516339626131) (lf 8412580088802280210486) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953575611) (lf 7453151213295266594824) (lf 12953575611) (lf 12953575611)) (node (lf 128108474179749) (lf 7674728331454972461094) (lf 128108474179749) (lf 128108474179749)) (lf 3285391)) (node (node (lf 14966579351) (lf 1026926274868215872) (lf 14966579351) (lf 14966579351)) (node (lf 963883583311200390) (lf 6051198665889813790732) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1071985919098699946) (lf 8781587036667273412678) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1035933476472012864)) (node (node (lf 6862972516324592599178) (lf 136347495694408) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 7453178241490100633620) (lf 14966989007) (lf 14966989007)) (lf 136905708437736) (lf 1035953267681312868))) (node (node (node (lf 5167751181) (lf 9150566939844758159404) (lf 5167751181) (lf 5167751181)) (node (lf 105015642841239) (lf 1103509461182251016) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253801626) (lf 999890383049900064) (lf 999920078253801626) (lf 999920078253801626)) (lf 3547567)) (node (node (lf 152837888065559) (lf 8486466144289054965814) (lf 152837888065559) (lf 152837888065559)) (node (lf 4362477601) (lf 7674539163777948139528) (lf 4362477601) (lf 4362477601)) (node (lf 108203214755541699262988326) (lf 8560199070791429079082) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3219847)) (node (node (lf 8338730055520019054755) (lf 8043744292016778559552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101424440460528091144) (lf 8191029985643268849676) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 16040911023) (lf 128651921014856)) (node (node (lf 130304007577741) (lf 9150566957436944203852) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027440332) (lf 8560172037099036901396) (lf 14027440332) (lf 14027440332)) (lf 991345) (lf 8486322014807327686684))) (node (node (node (lf 1695903) (lf 8043645206227906461748) (lf 1695903) (lf 1695903)) (node (lf 1405189058732695604) (lf 1103503966308384816) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 14967070879) (lf 936856480001851424) (lf 14967070879) (lf 14967070879)) (lf 3375445)) (node (node (lf 1270064574820999186) (lf 7822284280641524072506) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 15235342531) (lf 7453250292487068925960) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 999906875724562488) (lf 66527500755045) (lf 66527500755045)) (lf 1116991672963498036)) (node (node (lf 8412526040113556504708) (lf 1053947873438023744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634004080183119200394) (lf 936825693675978764) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023651) (lf 116557561462868)) (node (node (lf 16040583343) (lf 1117009263874277460) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 7674593214670058078230) (lf 14430134419) (lf 14430134419)) (lf 3293461) (lf 85769423749148))))) (node (node (node (node (node (lf 548883) (lf 954848889352650780) (lf 548883) (lf 548883)) (node (lf 12953460909) (lf 1117009263874408532) (lf 12953460909) (lf 12953460909)) (node (lf 186922681647124) (lf 909809593067438102) (lf 186922681647124) (lf 186922681647124)) (lf 3162395)) (node (node (lf 401421) (lf 954862082686779444) (lf 401421) (lf 401421)) (node (lf 1414164371814629418) (lf 134704133701688) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332689952801) (lf 936859778536783904) (lf 53332689952801) (lf 53332689952801)) (lf 3539285)) (node (node (lf 6862900449933387776138) (lf 954865381221662778) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 46734412161093) (lf 882780298319167496) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642341) (lf 1071965570347876408) (lf 66528037642341) (lf 66528037642341)) (lf 963870384875814966)) (node (node (lf 12282290339) (lf 112156629106760) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921925) (lf 7305658327697637818380) (lf 44535388921925) (lf 44535388921925)) (lf 1728691) (lf 1053958870366240852))) (node (node (node (lf 1597603) (lf 9150620974244193681436) (lf 1597603) (lf 1597603)) (node (lf 1482805) (lf 119854284406874) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 891797393312579610) (lf 14430134471) (lf 14430134471)) (lf 3260715)) (node (node (lf 12013723795) (lf 98963563479092) (lf 12013723795) (lf 12013723795)) (node (lf 12953559221) (lf 6124949611188743929864) (lf 12953559221) (lf 12953559221)) (node (lf 15772442819) (lf 8191147093527231856678) (lf 15772442819) (lf 15772442819)) (lf 3457381)) (node (node (lf 121506572181645) (lf 1035930175722487866) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276964839556) (lf 7453376393276635529224) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407546245291) (lf 7674737355146901635140) (lf 131407546245291) (lf 131407546245291)) (lf 1026922978682372154)) (node (node (lf 127555161342116) (lf 117655261069384) (lf 127555161342116) (lf 127555161342116)) (node (lf 130306155323533) (lf 7453340366678639755276) (lf 130306155323533) (lf 130306155323533)) (lf 2023655) (lf 1117012563684425818))) (node (node (node (lf 1237127) (lf 1026915279751938092) (lf 1237127) (lf 1237127)) (node (lf 34638441930791) (lf 1035953266137808996) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232909840411) (lf 1044919782925074458) (lf 52232909840411) (lf 52232909840411)) (lf 3359035)) (node (node (lf 12147925125) (lf 954863182198407222) (lf 12147925125) (lf 12147925125)) (node (lf 12953575583) (lf 7231799291609604079624) (lf 12953575583) (lf 12953575583)) (node (lf 9003074083391570215076) (lf 8560226090190170095654) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391859)) (node (node (lf 2885984291) (lf 8043699256020504772672) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 7305577262904345001996) (lf 44535120453701) (lf 44535120453701)) (lf 15906676909) (lf 1116998270033264704)) (node (node (lf 1417261) (lf 1053968763756265544) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 909808493555613716) (lf 14966972615) (lf 14966972615)) (lf 1941693) (lf 1053968765702455398))) (node (node (node (lf 918820095354028164) (lf 1116987273641721900) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1107989974220161190) (lf 1103492969447112726) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853149) (lf 909823886718533664) (lf 14832853149) (lf 14832853149)) (lf 3408201)) (node (node (lf 118209782145171) (lf 1035927976699232310) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953567408) (lf 882780298318970888) (lf 12953567408) (lf 12953567408)) (node (lf 131407277777063) (lf 999895880608186416) (lf 131407277777063) (lf 131407277777063)) (lf 954848892238331932)) (node (node (lf 15369281699) (lf 8634058116775067467840) (lf 15369281699) (lf 15369281699)) (node (lf 1486246156249423938) (lf 693631312187310092) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 974947) (lf 981896878281670732)) (node (node (lf 8707709974640019669132) (lf 1026932872743518284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 8191048005539336503318) (lf 1728595) (lf 1728595)) (lf 794689) (lf 9150422815860589019164)))) (node (node (node (node (lf 1204357) (lf 963856088607408156) (lf 1204357) (lf 1204357)) (node (lf 3959857203) (lf 1035945568885276758) (lf 3959857203) (lf 3959857203)) (node (lf 14295916741) (lf 7305793441184017317910) (lf 14295916741) (lf 14295916741)) (lf 3490077)) (node (node (lf 663561) (lf 98963563282484) (lf 663561) (lf 663561)) (node (lf 105015911276699) (lf 1103509465208782916) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859683) (lf 7453232293481722200100) (lf 1859683) (lf 1859683)) (lf 3490135)) (node (node (lf 8043618172539877081226) (lf 1035930175722291258) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 97926681079912863791333380) (lf 999873890375630856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835916005) (lf 999913472794427448) (lf 136904835916005) (lf 136904835916005)) (lf 1026920779659116598)) (node (node (lf 8486322024707295297670) (lf 112157702848584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920104516) (lf 7010528436916257636364) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2007253) (lf 981902375571374166))) (node (node (node (lf 2483200005) (lf 819749697698054188) (lf 2483200005) (lf 2483200005)) (node (lf 1387137825643986964) (lf 1035947768579670106) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430036119) (lf 7453232287984164061210) (lf 14430036119) (lf 14430036119)) (lf 3522861)) (node (node (lf 7748434236364146507923) (lf 1116991671688364084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058205) (lf 7453115184498247565320) (lf 12685058205) (lf 12685058205)) (node (lf 1603338648727339076) (lf 936839987327336486) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3408231)) (node (node (lf 990895282651873420) (lf 9150611983537613340730) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1468220762355195970) (lf 7674755336560062316552) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 131407411962027) (lf 8191291225207982391364) (lf 131407411962027) (lf 131407411962027)) (lf 1116994971498381370)) (node (node (lf 1400875) (lf 1035947767908483144) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 8191291194421656813580) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577781943) (lf 126453166162016))) (node (node (node (lf 1122437) (lf 8412670155297269645356) (lf 1122437) (lf 1122437)) (node (lf 65424767508519) (lf 1117018059967430756) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610379350219) (lf 7674737332057157451802) (lf 122610379350219) (lf 122610379350219)) (lf 3506491)) (node (node (lf 117108525670533) (lf 918834387058524214) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819292319) (lf 8191029983444245594120) (lf 12819292319) (lf 12819292319)) (node (lf 61029942616103) (lf 936842186350592042) (lf 61029942616103) (lf 61029942616103)) (lf 3539315)) (node (node (lf 12013838499) (lf 7896161332227578953792) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 8559955859918876213260) (lf 44535120453641) (lf 44535120453641)) (lf 62129856929895) (lf 117656804573256)) (node (node (lf 1351106279510458404) (lf 1117021358502264904) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53331750395977) (lf 7453232284685629177876) (lf 53331750395977) (lf 53331750395977)) (lf 16577847487) (lf 128652189499498))) (node (node (node (lf 1302667) (lf 7822239241346715402292) (lf 1302667) (lf 1302667)) (node (lf 35737953558581) (lf 134703730999328) (lf 35737953558581) (lf 35737953558581)) (node (lf 995415378645057692) (lf 111055640920096) (lf 995415378645057692) (lf 995415378645057692)) (lf 3195211)) (node (node (lf 1237141) (lf 1026920778115612726) (lf 1237141) (lf 1237141)) (node (lf 5033746499) (lf 1044909887320227848) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394278) (lf 7674737344151785357360) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 864785695783780396)) (node (node (lf 15369347237) (lf 1035933474257371200) (lf 15369347237) (lf 15369347237)) (node (lf 120410282221763) (lf 7453178237092054122508) (lf 120410282221763) (lf 120410282221763)) (lf 811059) (lf 1035940073541779532)) (node (node (lf 12819243183) (lf 8412679184486756958292) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 936831191234117654) (lf 6107586627) (lf 6107586627)) (lf 3260675) (lf 8486367050803601473564)))) (node (node (node (node (lf 1204359) (lf 9150566931048665137180) (lf 1204359) (lf 1204359)) (node (lf 12148170915) (lf 1026938370301657174) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 7674737329858134196246) (lf 1761367) (lf 1761367)) (lf 3211559)) (node (node (lf 1543675923) (lf 9150539922645040398388) (lf 1543675923) (lf 1543675923)) (node (lf 855787295844221082) (lf 1103509466014089296) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6913024067) (lf 999889283538419748) (lf 6913024067) (lf 6913024067)) (lf 3490139)) (node (node (lf 15944730714125) (lf 918836586081779770) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 7305766411889671651336) (lf 125908377247941) (lf 125908377247941)) (node (lf 136355080093924) (lf 7305793463174249873470) (lf 136355080093924) (lf 136355080093924)) (lf 100064618741814)) (node (node (lf 11879637129) (lf 116554675683400) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082829) (lf 7674611223571009454092) (lf 114912724082829) (lf 114912724082829)) (lf 8121147479) (lf 1026938372113596502))) (node (node (node (lf 13221568645) (lf 7822284272944942678060) (lf 13221568645) (lf 13221568645)) (node (lf 99517816152213) (lf 125351842578528) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 7305703371390492999706) (lf 122609976533143) (lf 122609976533143)) (lf 3473717)) (node (node (lf 10537312403) (lf 7822284278442500816950) (lf 10537312403) (lf 10537312403)) (node (lf 1432179870104240182) (lf 5682263782215928414216) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 128108474425541) (lf 7453340380972290916390) (lf 128108474425541) (lf 128108474425541)) (lf 3441003)) (node (node (lf 12819095707) (lf 963875879145504832) (lf 12819095707) (lf 12819095707)) (node (lf 127007486173379) (lf 8781587002582412951560) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071986469458690218) (lf 7674755370644922777670) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 981890281211904064)) (node (node (lf 1342130966965346338) (lf 126450683084872) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8707854109071898083468) (lf 693635710233821204) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8121032761) (lf 9329049696))) (node (node (node (lf 1663115) (lf 9150548925446248644652) (lf 1663115) (lf 1663115)) (node (lf 93696104730989123407855638) (lf 1117021358502314090) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610245001371) (lf 91263223513120) (lf 122610245001371) (lf 122610245001371)) (lf 3277119)) (node (node (lf 1237015) (lf 954863184077553718) (lf 1237015) (lf 1237015)) (node (lf 4362592305) (lf 7231817306008113594376) (lf 4362592305) (lf 4362592305)) (node (lf 61029808136231) (lf 8560172049193664806954) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 15235080355) (lf 8634031095177303195712) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 7231799293808627335180) (lf 57729259970569) (lf 57729259970569)) (lf 16040943823) (lf 125353386082376)) (node (node (lf 103915728511147) (lf 9150539935839179931724) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192777) (lf 909808493555810324) (lf 62128917192777) (lf 62128917192777)) (lf 16510730430) (lf 774704904257503260))) (node (node (node (lf 1433735) (lf 837768494254080052) (lf 1433735) (lf 1433735)) (node (lf 1405158271937331252) (lf 1103509463463952426) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 122610245099727) (lf 909831583300042784) (lf 122610245099727) (lf 122610245099727)) (lf 3457357)) (node (node (lf 1269787) (lf 1053942375879884854) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 7305658325498614562824) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 891820483057057848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 94567329038380)) (node (node (lf 125906229502117) (lf 1026926275673751616) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314800843) (lf 882782497342226444) (lf 129207314800843) (lf 129207314800843)) (lf 2007267) (lf 981901276059746388)) (node (node (lf 16040452267) (lf 1035944469373648980) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 747680005273993238) (lf 14295916691) (lf 14295916691)) (lf 3227913) (lf 954848888547246108)))) (node (node (node (node (lf 1335435) (lf 1116978477548699676) (lf 1335435) (lf 1335435)) (node (lf 12282388627) (lf 1053959968065929302) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 8781587010278994346006) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326247)) (node (node (lf 10403094675) (lf 981883682330198068) (lf 10403094675) (lf 10403094675)) (node (lf 12953559227) (lf 5534653800828964536328) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 7453250308979743342630) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 86322065875085) (lf 963872581281824826) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276964839618) (lf 7453367386077380771848) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1630363545429098538) (lf 7453376422963449479230) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 918836587893719098)) (node (node (lf 15637815461) (lf 116555749425224) (lf 15637815461) (lf 15637815461)) (node (lf 121510062301381) (lf 909804095509299212) (lf 121510062301381) (lf 121510062301381)) (lf 7986667575) (lf 119855827910746))) (node (node (node (lf 11074183301) (lf 9150449846254446313516) (lf 11074183301) (lf 11074183301)) (node (lf 9002857884217955877012) (lf 1117019159478976608) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2040023) (lf 891797393312776218) (lf 2040023) (lf 2040023)) (lf 3424567)) (node (node (lf 117110136283283) (lf 8486367065097252634678) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115691372719) (lf 675614713043927048) (lf 106115691372719) (lf 106115691372719)) (node (lf 130307497435301) (lf 8560172046994641551398) (lf 130307497435301) (lf 130307497435301)) (lf 3309935)) (node (node (lf 14966841503) (lf 1035933474257174592) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177349128326) (lf 6124985642184786214924) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906726117) (lf 1053947875249963072)) (node (node (lf 8633859947400709554314) (lf 1035953265466703944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730831) (lf 7674539170375017906196) (lf 16040730831) (lf 16040730831)) (lf 2007277) (lf 1035953267949748324))) (node (node (node (lf 42334217805837) (lf 1026915279752134700) (lf 42334217805837) (lf 42334217805837)) (node (lf 100617327796375) (lf 134699570102284) (lf 100617327796375) (lf 100617327796375)) (node (lf 990912328639266970) (lf 93462246801440) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195205)) (node (node (lf 12282159251) (lf 963870383332311094) (lf 12282159251) (lf 12282159251)) (node (lf 106115691421873) (lf 738665108095631368) (lf 106115691421873) (lf 106115691421873)) (node (lf 108203214782563847118569510) (lf 8560226092389193351210) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3416479)) (node (node (lf 1351717) (lf 963875879816708160) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077006856) (lf 6051225687487578062860) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 1076488969238724782) (lf 9060614216)) (node (node (lf 6936768500368374268044) (lf 1026932871938179148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027440332) (lf 7453376399873705295892) (lf 14027440332) (lf 14027440332)) (lf 991329) (lf 819740901605031964))) (node (node (node (lf 1695919) (lf 864790090944610356) (lf 1695919) (lf 1695919)) (node (lf 1531963) (lf 1103509463866605616) (lf 1531963) (lf 1531963)) (node (lf 14967038159) (lf 1044942872669356064) (lf 14967038159) (lf 14967038159)) (lf 3391829)) (node (node (lf 102814874558611) (lf 864793389479493690) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161633475) (lf 7674611221371986198536) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 909835981346619448) (lf 57731273498697) (lf 57731273498697)) (lf 100064618414134)) (node (node (lf 1368103) (lf 9150639008433912496192) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456714) (lf 7453223273088327909388) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2023635) (lf 1026937272333533268)) (node (node (lf 1450033) (lf 1026937270790029396) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 8560036930209727168534) (lf 14698569923) (lf 14698569923)) (lf 3162391) (lf 1116978477548503068))))) (node (node (node (node (node (lf 1161964990027153412) (lf 8412670146501176623132) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 105564995961004) (lf 981902372954128470) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531270608053633044) (lf 936831191234314262) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277083)) (node (node (lf 663565) (lf 963869282075738164) (lf 663565) (lf 663565)) (node (lf 1414164371814629402) (lf 134705073340472) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338081) (lf 1071967769371164704) (lf 6510338081) (lf 6510338081)) (lf 3359063)) (node (node (lf 8043492070650799079562) (lf 981886979388538938) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55530505183301) (lf 891787497708126216) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227529) (lf 936859778536783928) (lf 62129454227529) (lf 62129454227529)) (lf 963870385144250422)) (node (node (lf 15503515811) (lf 1026932871938015304) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 7453232280287582666764) (lf 44535388921869) (lf 44535388921869)) (lf 1108019663920054450) (lf 116557293158484))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548830748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638464533) (lf 1117012562409160794) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038151) (lf 909811792090497050) (lf 14967038151) (lf 14967038151)) (lf 3375405)) (node (node (lf 14161207443) (lf 1116991671688233012) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 630578718380752904) (lf 12953559213) (lf 12953559213)) (node (lf 15772442787) (lf 882796790993584166) (lf 15772442787) (lf 15772442787)) (lf 3506533)) (node (node (lf 846763051944411276) (lf 102262098362426) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630279) (lf 7674737322161552801800) (lf 1630279) (lf 1630279)) (node (lf 130307900334251) (lf 8191246189211708604484) (lf 130307900334251) (lf 130307900334251)) (lf 1053944576715079738)) (node (node (lf 127554490237064) (lf 1117010363385823304) (lf 127554490237064) (lf 127554490237064)) (node (lf 121509793800333) (lf 7674728317161321299980) (lf 121509793800333) (lf 121509793800333)) (lf 2023639) (lf 125353386082400))) (node (node (node (lf 1368199) (lf 94565516771372) (lf 1368199) (lf 1368199)) (node (lf 34638441930775) (lf 9150621013826612281444) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558297154224275530) (lf 7453340374375221149722) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391803)) (node (node (lf 14295408773) (lf 100062001168438) (lf 14295408773) (lf 14295408773)) (node (lf 12819325111) (lf 7305586267904576503816) (lf 12819325111) (lf 12819325111)) (node (lf 9003074085041038983332) (lf 8781587019075087368230) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424627)) (node (node (lf 2886000675) (lf 8633995066380284166208) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 7453151215494289850380) (lf 57729259987013) (lf 57729259987013)) (lf 15906480301) (lf 112159246352456)) (node (node (lf 26941055131685) (lf 126451354222664) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 936830091722489876) (lf 16040714439) (lf 16040714439)) (lf 1810621) (lf 126452897808486))) (node (node (node (lf 918828891447050372) (lf 9150611975841031946284) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1107989974220161174) (lf 1103492969715548186) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832804045) (lf 999895880608120864) (lf 14832804045) (lf 14832804045)) (lf 3424585)) (node (node (lf 118209782210711) (lf 1053942375477149750) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953551024) (lf 891787497707929608) (lf 12953551024) (lf 12953551024)) (node (lf 135805324288167) (lf 1044931877552980016) (lf 135805324288167) (lf 135805324288167)) (lf 85771235885084)) (node (node (lf 125905692565667) (lf 981890279399964736) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 7010456379322219577356) (lf 113813212455107) (lf 113813212455107)) (lf 974931) (lf 112159514951756)) (node (node (lf 8707709976289488437388) (lf 9150611993433217990732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 792716001010778134) (lf 5839167571) (lf 5839167571)) (lf 3162371) (lf 864776895194464284)))) (node (node (node (node (lf 1335429) (lf 963856089681149980) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 1053959967663194198) (lf 3959873587) (lf 3959873587)) (node (lf 14832804037) (lf 7453367393773962166294) (lf 14832804037) (lf 14832804037)) (lf 3211553)) (node (node (lf 401441) (lf 918833287546896436) (lf 401441) (lf 401441)) (node (lf 105015911211163) (lf 1103503967784779846) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 8191102056431446442020) (lf 6913040483) (lf 6913040483)) (lf 3359067)) (node (node (lf 1286173) (lf 1053944574500208698) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 1044909887320424456) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257893) (lf 1044949469739221048) (lf 15638257893) (lf 15638257893)) (lf 1026920779927552054)) (node (node (lf 11879637157) (lf 1117004865827602504) (lf 11879637157) (lf 11879637157)) (node (lf 1495239061920104460) (lf 7231889365801174908940) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2007221) (lf 117656804655190))) (node (node (node (lf 4630683653) (lf 9150404810258172526636) (lf 4630683653) (lf 4630683653)) (node (lf 1387139475112755220) (lf 1117012562409291866) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16577650839) (lf 8191102050933888303130) (lf 16577650839) (lf 16577650839)) (lf 3375413)) (node (node (lf 1220629) (lf 837769592691966006) (lf 1220629) (lf 1220629)) (node (lf 12684992669) (lf 7674476113383164837896) (lf 12684992669) (lf 12684992669)) (node (lf 1603338648727339044) (lf 999890383050047526) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424615)) (node (node (lf 8117414155484147122316) (lf 1116994970223247418) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1468229558448218178) (lf 8781559980984648679432) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 131407411765419) (lf 8560226106682844512324) (lf 131407411765419) (lf 131407411765419)) (lf 105562176553024)) (node (node (lf 58827831877675) (lf 119854284357704) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707800064226900869260) (lf 8560226075896518934540) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577650871) (lf 128651921014880))) (node (node (node (lf 1155211) (lf 954857686519414828) (lf 1155211) (lf 1155211)) (node (lf 65424767508503) (lf 1053968764158951526) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610379350171) (lf 7674755346455666966554) (lf 122610379350171) (lf 122610379350171)) (lf 3522875)) (node (node (lf 117110136348821) (lf 9150503894947532996662) (lf 117110136348821) (lf 117110136348821)) (node (lf 7084410014100092207262) (lf 693629111553441800) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 57731273252903) (lf 999892582073303082) (lf 57731273252903) (lf 57731273252903)) (lf 3252619)) (node (node (lf 15235063971) (lf 8043735284817523802176) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 8781316788803793485836) (lf 57729259986953) (lf 57729259986953)) (lf 201218077835366) (lf 119855827861576)) (node (node (lf 1351106279510458380) (lf 136347495825480) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843418185) (lf 7453250299084138692628) (lf 62127843418185) (lf 62127843418185)) (lf 16577716415) (lf 1117021359777448042))) (node (node (node (lf 1433739) (lf 819754094670823476) (lf 1433739) (lf 1433739)) (node (lf 66524279136309) (lf 134705744511008) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 114354578456608) (lf 1826911) (lf 1826911)) (lf 3375437)) (node (node (lf 1237129) (lf 9150611981338590085174) (lf 1237129) (lf 1237129)) (node (lf 13356277955) (lf 1071931485487104008) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 909831583300042808) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 954857688331354156)) (node (node (lf 12148056197) (lf 1053947873035288640) (lf 12148056197) (lf 12148056197)) (node (lf 129206375243971) (lf 7674539165976971395084) (lf 129206375243971) (lf 129206375243971)) (lf 679987) (lf 112159515082828)) (node (node (lf 16040468655) (lf 963886876006727764) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 999881586956828694) (lf 14430150867) (lf 14430150867)) (lf 3416479) (lf 864776897878818844)))) (node (node (node (node (lf 1335431) (lf 1026906483659112476) (lf 1335431) (lf 1335431)) (node (lf 12148170899) (lf 9150611998930776129622) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470487) (lf 7674755344256643710998) (lf 52232641470487) (lf 52232641470487)) (lf 3227943)) (node (node (lf 1812111379) (lf 963869282746941492) (lf 1812111379) (lf 1812111379)) (node (lf 855787295844155546) (lf 1103509466953613406) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15504023779) (lf 1044925280483213348) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 18143888187405) (lf 9150503897146556252218) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289221) (lf 7453340364479616499720) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 7453367415764194721854) (lf 1925227) (lf 1925227)) (lf 100064887177270)) (node (node (lf 15637815463) (lf 1026937269984591944) (lf 15637815463) (lf 15637815463)) (node (lf 121509793849541) (lf 7674638245168773726220) (lf 121509793849541) (lf 121509793849541)) (lf 8121147447) (lf 1035945571099918422))) (node (node (node (lf 10000375941) (lf 864785692898099244) (lf 10000375941) (lf 10000375941)) (node (lf 1098981675319574692) (lf 1117018059967332448) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798001593970114710) (lf 7453277323980437848090) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3506485)) (node (node (lf 12147925139) (lf 8043645207327418089526) (lf 12147925139) (lf 12147925139)) (node (lf 174826644299830) (lf 666607513789169672) (lf 174826644299830) (lf 174826644299830)) (node (lf 130307497681061) (lf 7674701309857208188966) (lf 130307497681061) (lf 130307497681061)) (lf 3457387)) (node (node (lf 14966579355) (lf 981890277923422272) (lf 14966579355) (lf 14966579355)) (node (lf 127008023044291) (lf 5534689831825006821388) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071986469458493610) (lf 8191291226307494019142) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 105562176749632)) (node (node (lf 129204227498147) (lf 128649974775880) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 7231817312605183361044) (lf 14027448523) (lf 14027448523)) (lf 1693419988264484920) (lf 136348502524000))) (node (node (node (lf 1155085) (lf 981879283209945132) (lf 1155085) (lf 1155085)) (node (lf 93696104730988573316399126) (lf 134699301666824) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999920078253867210) (lf 909818389160312864) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309887)) (node (node (lf 152835740327954) (lf 9150539923744552026166) (lf 152835740327954) (lf 152835740327954)) (node (lf 4362543153) (lf 7305604282303086018568) (lf 4362543153) (lf 4362543153)) (node (lf 108203214782563847118798918) (lf 7674737340853250474026) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473785)) (node (node (lf 12013887651) (lf 954868681635692608) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 7453160222693544607756) (lf 57729796874249) (lf 57729796874249)) (lf 16040943791) (lf 125353654517832)) (node (node (lf 97318390243469) (lf 963882477960216652) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 936830091722686484) (lf 6510223433) (lf 6510223433)) (lf 16510599358) (lf 774704905331245084))) (node (node (node (lf 1695879) (lf 864790089333997620) (lf 1695879) (lf 1695879)) (node (lf 1405189058262908980) (lf 134701986021424) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 14967070935) (lf 891820483057057824) (lf 14967070935) (lf 14967070935)) (lf 3490125)) (node (node (lf 50031738724379) (lf 1116992771199991862) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 7453232278088559411208) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 909834881834975288) (lf 1908841) (lf 1908841)) (lf 1116987274916986924)) (node (node (lf 125905692565637) (lf 9150611986836148224064) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314768067) (lf 891789696731185164) (lf 129207314768067) (lf 129207314768067)) (lf 2007251) (lf 981901276328181844)) (node (node (lf 12819226791) (lf 1053958868151566420) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 7305658333195195957270) (lf 14698602707) (lf 14698602707)) (lf 3178773) (lf 85768350007324)))) (node (node (node (node (lf 1597579) (lf 1026906484464451612) (lf 1597579) (lf 1597579)) (node (lf 12550824099) (lf 1117010363386036310) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419007622332438) (lf 84666153697306) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162411)) (node (node (lf 12013707411) (lf 1026919677798645812) (lf 12013707411) (lf 12013707411)) (node (lf 12685107381) (lf 5682227753418909384712) (lf 12685107381) (lf 12685107381)) (node (lf 15772475619) (lf 8191120071929467584550) (lf 15772475619) (lf 15772475619)) (lf 3375461)) (node (node (lf 103914386186389) (lf 963872582355566650) (lf 103914386186389) (lf 103914386186389)) (node (lf 954875284410613892) (lf 7674728314962298044424) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630363545428901930) (lf 7674737351848366751806) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 963872584167505978)) (node (node (lf 15637717129) (lf 1117009263874179144) (lf 15637717129) (lf 15637717129)) (node (lf 130306155323589) (lf 936825693676175372) (lf 130306155323589) (lf 130306155323589)) (lf 2040055) (lf 119856096346202))) (node (node (node (lf 13221666949) (lf 918828887084433452) (lf 13221666949) (lf 13221666949)) (node (lf 1098981675319459988) (lf 128650377511008) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2040021) (lf 909811792090693658) (lf 2040021) (lf 2040021)) (lf 3178809)) (node (node (lf 10537312389) (lf 864791191529979958) (lf 10537312389) (lf 10537312389)) (node (lf 106115691372703) (lf 6124994647185017716744) (lf 106115691372703) (lf 106115691372703)) (node (lf 9003074085041039229124) (lf 7674737338654227218470) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342703)) (node (node (lf 53330676293661) (lf 105560633049152) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035945575395639430) (lf 6493920523659648335884) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15906726093) (lf 105562176880704)) (node (node (lf 8633913991695816810634) (lf 1053967664244621384) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13893198023) (lf 81367618813972) (lf 13893198023) (lf 13893198023)) (lf 2007261) (lf 125353386180708))) (node (node (node (lf 95118293049477) (lf 1035922479141093420) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015642742935) (lf 1103503963892465676) (lf 105015642742935) (lf 105015642742935)) (node (lf 999919527894007962) (lf 909820588183601184) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211591)) (node (node (lf 12282224791) (lf 9150548930943806783542) (lf 12282224791) (lf 12282224791)) (node (lf 106115624304816) (lf 747672307484590088) (lf 106115624304816) (lf 106115624304816)) (node (lf 131407277777123) (lf 891809487940681776) (lf 131407277777123) (lf 131407277777123)) (lf 3383707)) (node (node (lf 55528894341157) (lf 963875880890449984) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 6125012663782550487052) (lf 1663051) (lf 1663051)) (lf 7584211049) (lf 9329049672)) (node (node (lf 8707709976289488486564) (lf 1053954470105055308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027440332) (lf 7674755343157132083220) (lf 14027440332) (lf 14027440332)) (lf 991297) (lf 9150404801462079504412))) (node (node (node (lf 927837191354269830) (lf 8633941016587685855284) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 34638576115739) (lf 134703328297016) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967038111) (lf 909835981346619424) (lf 14967038111) (lf 14967038111)) (lf 3424597)) (node (node (lf 120409073885339) (lf 864793390553235514) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 792708304966385672) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642343) (lf 936857579513495608) (lf 66528037642343) (lf 66528037642343)) (lf 918834388870463542)) (node (node (lf 161631833481250) (lf 1116998268758130752) (lf 161631833481250) (lf 161631833481250)) (node (lf 8634058123378647646346) (lf 7674584201973245181964) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2023603) (lf 1026937272601968724)) (node (node (lf 62126769446957) (lf 9150611997831264501844) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 8191120063133374562326) (lf 14698569875) (lf 14698569875)) (lf 3227927) (lf 918820092333621276))))) (node (node (node (node (node (lf 1106053) (lf 954848890426392604) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 981902374027870294) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 7453340372176197894166) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293467)) (node (node (lf 270345) (lf 98962489540660) (lf 270345) (lf 270345)) (node (lf 1414162721943142426) (lf 134705744511032) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510223393) (lf 999913472794427424) (lf 6510223393) (lf 6510223393)) (lf 3408215)) (node (node (lf 8043618172539944263818) (lf 102261024423994) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55531042054213) (lf 909801896486043656) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 999910174259494968) (lf 66527500738633) (lf 66527500738633)) (lf 100064618610742)) (node (node (lf 12282355879) (lf 1035940071326974024) (lf 12282355879) (lf 12282355879)) (node (lf 42336231399437) (lf 8191102043237306908684) (lf 42336231399437) (lf 42336231399437)) (lf 2040053) (lf 116557561593940))) (node (node (node (lf 1409359877) (lf 810742498443296812) (lf 1409359877) (lf 1409359877)) (node (lf 1387139475112869924) (lf 1026940569324912730) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14967038103) (lf 936833390257373210) (lf 14967038103) (lf 14967038103)) (lf 3440941)) (node (node (lf 12013756563) (lf 1026919678603984948) (lf 12013756563) (lf 12013756563)) (node (lf 12953559197) (lf 7231754255613330292744) (lf 12953559197) (lf 12953559197)) (node (lf 8634112179769926238370) (lf 891803990382542886) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3539301)) (node (node (lf 990878240020267148) (lf 1116994970223116346) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56629748359235) (lf 8191246156226359771144) (lf 56629748359235) (lf 56629748359235)) (node (lf 130307900137643) (lf 8560181070686570725444) (lf 130307900137643) (lf 130307900137643)) (lf 102263910432826)) (node (node (lf 127555161342088) (lf 119853210615880) (lf 127555161342088) (lf 127555161342088)) (node (lf 130305886822541) (lf 8560172032700990390284) (lf 130305886822541) (lf 130305886822541)) (lf 2023607) (lf 125353654517856))) (node (node (node (lf 1630343) (lf 918828889500385324) (lf 1630343) (lf 1630343)) (node (lf 65425170178103) (lf 1053967664647323748) (lf 65425170178103) (lf 65425170178103)) (node (lf 1558297154224275482) (lf 7674728324857902694426) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440955)) (node (node (lf 14295670933) (lf 100063074910262) (lf 14295670933) (lf 14295670933)) (node (lf 12819325087) (lf 7453160220494521352200) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 7453277332776530870314) (lf 1892455) (lf 1892455)) (lf 3473779)) (node (node (lf 11208532131) (lf 918839884616663104) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 7674512144379207122956) (lf 40136939708425) (lf 40136939708425)) (lf 1067481769849749676) (lf 116557292929096)) (node (node (lf 26941055131661) (lf 1117019159478976584) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 738671706507608084) (lf 16040845519) (lf 16040845519)) (lf 134156258083004) (lf 126453166243942))) (node (node (node (lf 918828892453707914) (lf 1035922479812231212) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1107986125593821334) (lf 1103509462390210586) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832803997) (lf 107756703383584) (lf 14832803997) (lf 14832803997)) (lf 3457353)) (node (node (lf 7896026205551422750854) (lf 100063075106870) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1597507) (lf 909801896485847048) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 7305793455477668479024) (lf 131407143526599) (lf 131407143526599)) (lf 1116978478823964700)) (node (node (lf 125906229436579) (lf 9150566950839874437184) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410416455883) (lf 7231817308207136849932) (lf 120410416455883) (lf 120410416455883)) (lf 974899) (lf 1026932874287022156)) (node (node (lf 11879702699) (lf 1117004865827897420) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 82467130441750) (lf 6107603027) (lf 6107603027)) (lf 3195139) (lf 7822284264148849655836)))) (node (node (node (node (lf 1597573) (lf 9150548916650155622428) (lf 1597573) (lf 1597573)) (node (lf 12282405043) (lf 117655261151318) (lf 12282405043) (lf 12282405043)) (node (lf 14295802005) (lf 7674728322658879438870) (lf 14295802005) (lf 14295802005)) (lf 3227941)) (node (node (lf 663585) (lf 954862083492184116) (lf 663585) (lf 663585)) (node (lf 102816351084699) (lf 1103509465343000646) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181475939) (lf 7453250307880231714852) (lf 7181475939) (lf 7181475939)) (lf 3391835)) (node (node (lf 18143888236565) (lf 102262098165818) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311491) (lf 1071931485487300616) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712016103) (lf 1071971067906097208) (lf 16712016103) (lf 16712016103)) (lf 1035927978913873974)) (node (node (lf 11208532105) (lf 963886874261880904) (lf 11208532105) (lf 11208532105)) (node (lf 1495237412451287052) (lf 7305676342096147333132) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023543) (lf 117657073090646))) (node (node (node (lf 9463472261) (lf 837764096207568940) (lf 9463472261) (lf 9463472261)) (node (lf 103915996995749) (lf 1035953265466703968) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976631495) (lf 7453250302382673575962) (lf 122609976631495) (lf 122609976631495)) (lf 3391797)) (node (node (lf 46732801187861) (lf 837769593765707830) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 8190984947447971807240) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 1044926379994841126) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457383)) (node (node (lf 990895282651824268) (lf 918839882200711232) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1468229559387742274) (lf 8191291192222633558024) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 129207851638955) (lf 8560289157077627813956) (lf 129207851638955) (lf 129207851638955)) (lf 918839886428602432)) (node (node (lf 1342130966025822242) (lf 1117012562409111624) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 8707854109071898132620) (lf 5682272796012252938260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2039929) (lf 128652189450336))) (node (node (node (lf 1269899) (lf 963864884700430380) (lf 1269899) (lf 1269899)) (node (lf 34638307581975) (lf 9150639029324633423974) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 8560226083593100328986) (lf 122610245066955) (lf 122610245066955)) (lf 3162431)) (node (node (lf 117110136283269) (lf 954863183003811894) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581121) (lf 6272586614173472079880) (lf 1581121) (lf 1581121)) (node (lf 61029808365607) (lf 1044928579018096682) (lf 61029808365607) (lf 61029808365607)) (lf 3375481)) (node (node (lf 11476983971) (lf 954868680561950784) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 5682272791614206427148) (lf 57729796874309) (lf 57729796874309)) (lf 16040943847) (lf 9060483144)) (node (node (lf 1351104630041640972) (lf 954875277631717452) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436448841) (lf 882786895388934164) (lf 5436448841) (lf 5436448841)) (lf 16040845503) (lf 136348502524016))) (node (node (node (lf 1695883) (lf 8486322028001467220020) (lf 1695883) (lf 1695883)) (node (lf 66524816023607) (lf 134701180715044) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332690034775) (lf 122052099375136) (lf 53332690034775) (lf 53332690034775)) (lf 3391821)) (node (node (lf 1220745) (lf 1035927977370370102) (lf 1220745) (lf 1220745)) (node (lf 13624713411) (lf 747672308692598792) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 936853181466918968) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 981879286095626284)) (node (node (lf 15369412773) (lf 105560633245760) (lf 15369412773) (lf 15369412773)) (node (lf 129207314784459) (lf 8559982881516640485388) (lf 129207314784459) (lf 129207314784459)) (lf 1666396739890462770) (lf 1117004867103031372)) (node (node (lf 11745452199) (lf 981901274516242516) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 7453223278585886048278) (lf 14698586323) (lf 14698586323)) (lf 3514795) (lf 9150449837458353291292)))) (node (node (node (node (lf 1597575) (lf 1035913683048071196) (lf 1597575) (lf 1597575)) (node (lf 12550856883) (lf 1035945569556414550) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 8560199059796312801302) (lf 52232641372183) (lf 52232641372183)) (lf 3260711)) (node (node (lf 1812127763) (lf 963869283820683316) (lf 1812127763) (lf 1812127763)) (node (lf 846779546229620890) (lf 1103512766159634536) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15772459235) (lf 7453340379872779288612) (lf 15772459235) (lf 15772459235)) (lf 3342687)) (node (node (lf 1279039888305635348) (lf 954865382027067450) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311429) (lf 7674701293364533772296) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 7674728344649111994430) (lf 61030076604459) (lf 61030076604459)) (lf 1116992772475125814)) (node (node (lf 15637733513) (lf 1035944469373550664) (lf 15637733513) (lf 15637733513)) (node (lf 112713566560397) (lf 882782497342423052) (lf 112713566560397) (lf 112713566560397)) (lf 7986798679) (lf 117656804786262))) (node (node (node (lf 11074117765) (lf 8633941012189639344172) (lf 11074117765) (lf 11074117765)) (node (lf 1098981675319574676) (lf 1053968763756265568) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711868629) (lf 8191147086930162090010) (lf 16711868629) (lf 16711868629)) (lf 3522869)) (node (node (lf 14295408787) (lf 864791190456238134) (lf 14295408787) (lf 14295408787)) (node (lf 106115691405495) (lf 666607515399782408) (lf 106115691405495) (lf 106115691405495)) (node (lf 125909316706469) (lf 7305793449980110340134) (lf 125909316706469) (lf 125909316706469)) (lf 3539307)) (node (node (lf 12819095703) (lf 105559559307328) (lf 12819095703) (lf 12819095703)) (node (lf 127008023109831) (lf 666609712812425228) (lf 127008023109831) (lf 127008023109831)) (node (lf 1062978719843958954) (lf 8560226107782356140102) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 105562445185088)) (node (node (lf 129205167038635) (lf 7516979272) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 7305604288900155785236) (lf 14027448519) (lf 14027448519)) (lf 16712130793) (lf 136348770959456))) (node (node (node (lf 3020136461) (lf 981879284283686956) (lf 3020136461) (lf 3020136461)) (node (lf 105015642841255) (lf 1103492968507588616) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253867162) (lf 936839987327189024) (lf 999920078253867162) (lf 999920078253867162)) (lf 3350935)) (node (node (lf 152837887811602) (lf 963870382258569270) (lf 152837887811602) (lf 152837887811602)) (node (lf 4362543137) (lf 7453178234893030866952) (lf 4362543137) (lf 4362543137)) (node (lf 108203214782563847118798886) (lf 7674755355251759988778) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3187075)) (node (node (lf 15235113123) (lf 9150539929242110165056) (lf 15235113123) (lf 15235113123)) (node (lf 12101532530700077023300) (lf 7674521151578461880332) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16040911055) (lf 126452897726536)) (node (node (lf 103915728511117) (lf 9150548943038434689100) (lf 103915728511117) (lf 103915728511117)) (node (lf 7583965257) (lf 7453340371076686266388) (lf 7583965257) (lf 7583965257)) (lf 15973728446) (lf 819740900531290140))) (node (node (node (lf 1433759) (lf 7822284277342989189172) (lf 1433759) (lf 1433759)) (node (lf 1405189058732695606) (lf 1103496269726875696) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 14967070927) (lf 909834881834975264) (lf 14967070927) (lf 14967070927)) (lf 3539277)) (node (node (lf 1270046982634954770) (lf 864793387868880954) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 14161600707) (lf 7674593206973476683784) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 936856480001851448) (lf 62129454243941) (lf 62129454243941)) (lf 98965375549492)) (node (node (lf 125906229436549) (lf 1035933474928508992) (lf 125906229436549) (lf 125906229436549)) (node (lf 8043708269824413548682) (lf 909804095509102604) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007219) (lf 116557293027412)) (node (node (lf 16040452263) (lf 116555749523540) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 7453232285785140805654) (lf 14430134467) (lf 14430134467)) (lf 3195157) (lf 1026906483658915868)))) (node (node (node (node (lf 1335443) (lf 9150611967044938924060) (lf 1335443) (lf 1335443)) (node (lf 12550824083) (lf 1026940568519573594) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248573974) (lf 855768595756744730) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3195179)) (node (node (lf 14161191059) (lf 1035926877187604532) (lf 14161191059) (lf 14161191059)) (node (lf 12685107373) (lf 630578716770140168) (lf 12685107373) (lf 12685107373)) (node (lf 15504007363) (lf 792724797640802342) (lf 15504007363) (lf 15504007363)) (lf 3391845)) (node (node (lf 121506572230805) (lf 9150548933142830039098) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026932878448541828) (lf 8191237149027105013768) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1630361895557480490) (lf 7674755366246876266558) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 981886982677020730)) (node (node (lf 15637815433) (lf 981902372551442504) (lf 15637815433) (lf 15637815433)) (node (lf 114912724033677) (lf 999876089398886412) (lf 114912724033677) (lf 114912724033677)) (lf 16712130791) (lf 1026940570868416602))) (node (node (node (lf 13221798021) (lf 954857684640268332) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 1117021358502264928) (lf 1499191) (lf 1499191)) (node (lf 16644751572) (lf 936833390257569818) (lf 16644751572) (lf 16644751572)) (lf 3277113)) (node (node (lf 12147990677) (lf 9150449851752004452406) (lf 12147990677) (lf 12147990677)) (node (lf 12953575607) (lf 6272568599774962565128) (lf 12953575607) (lf 12953575607)) (node (lf 9003074085041039229092) (lf 8560181054193896308774) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3482023)) (node (node (lf 1297089473536073756) (lf 1116998268757803072) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 1035945575865442438) (lf 666609714423037964) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 15906726061) (lf 105562445316160)) (node (node (lf 8633913990596238000266) (lf 125351842578504) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972619) (lf 882786895388737556) (lf 14966972619) (lf 14966972619)) (lf 2007229) (lf 125353654616164))) (node (node (node (lf 112710479093893) (lf 1053936877919010860) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802505322647) (lf 134700106973204) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 999892582073188384) (lf 14832853205) (lf 14832853205)) (lf 3293511)) (node (node (lf 14429708439) (lf 981884781841825846) (lf 14429708439) (lf 14429708439)) (node (lf 12953567420) (lf 765686706262507528) (lf 12953567420) (lf 12953567420)) (node (lf 128108608643239) (lf 909823886718599216) (lf 128108608643239) (lf 128108608643239)) (lf 774704907143184412)) (node (node (lf 10773132750418740527108) (lf 9150548936441364922432) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 50032947060803) (lf 6272586616372495335436) (lf 50032947060803) (lf 50032947060803)) (lf 7584211025) (lf 954875280248963148)) (node (node (lf 8707655931444491223180) (lf 112157703012428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712334) (lf 8781559987581718446100) (lf 1712334) (lf 1712334)) (lf 925793) (lf 837755299040804892))) (node (node (node (lf 106505) (lf 864790092018352180) (lf 106505) (lf 106505)) (node (lf 34638576050203) (lf 134703462531128) (lf 34638576050203) (lf 34638576050203)) (node (lf 1004422578034032798) (lf 936857579513495584) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473749)) (node (node (lf 120407194820755) (lf 9150449853951027707962) (lf 120407194820755) (lf 120407194820755)) (node (lf 8338874188302428700867) (lf 7453277314084833198088) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243913) (lf 999907975236206648) (lf 62129454243913) (lf 62129454243913)) (lf 954863185621057590)) (node (node (lf 161635054706722) (lf 954875276826345544) (lf 161635054706722) (lf 161635054706722)) (node (lf 8634058124478159274122) (lf 6272640659568023879692) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1859795) (lf 1035944471588290644)) (node (node (lf 7583703085) (lf 1035944470044786772) (lf 7583703085) (lf 7583703085)) (node (lf 8043744303020015894674) (lf 7453277321781414592534) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3277079) (lf 8412634117704157593628))))))
set_option maxRecDepth 524288 in
private def p23046 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x359270dc4970a6d17fe1248ddd0bfe0602608c08d1822309270cc2ed084a385e1e183389b8f371c6dd4e1584160a0a002c0d71ada0012709c1210b8d0e8609183a100c53846011831e9c1f161c2e34e0d8c9a15ba608c08d1821381670282cc9c1714dc24b84a502f130460448c108c3b0514308861d02fa06cc11f827b0599382623285c69ab70f146ad4e078bd618b2702c1f90ba1380e68484cd19f5380603d82cc9bff0e8c0324dfd95021b6e36b86da95032a042e34dfb9a0a1b5c60a4de38b4a17426e3c6170c7e09ca0efcb9b0dae2d520edc1df0b86076a608cdc715ce31ac36b80ed17d1298e5f486d718d51b760bb8c108db7298c2e346d994c637ec60a46d784921b4e6dd85ff1bb91b3625c83208d171a2c36346cb8bf63772364c39f00c91afe17683208d7b070c0868dc48d770bcc17885848c1f0e9c2e3415f828608940d7815f0c1e188235cc0951bd50986130857d04d1186630c832c8d5b011c6f146a187a20e2a346c6d30d191a6e36986ac8d131b4c34446658da6199231dc6d30c7519be36986a08cb31b6c33745e98d9a17a2307c6cd0c1d179636b85e48c9b196432646378cb218da315c6590c551a4e34d86928d171a6c34546818d361a0233ac69b0ce919a634d86688c171a6c30546b58d7e1ad2357c6bf0d5d19ce35f86728ccf1afc33346a38d7e1a8a2f5c6dd0bd51ac636e86b08d531b7435446578cae1af234bc6570d2d1a5634a86ba8c831a54320463f8d7218fa2f3c6d90bcd196e36c865a8adf1b2c2b746c78d9215ba360c6c70add17ae360856e800b17ac00245e98bd200122f3c5e7000917962f280049b470a746d14d8780a2361a6c0c0511b01360e0288d8286ef014c1bb4069809a01a2032c04d00c912fe2c484be8473163411c423b8b1a08ea1bcc05306f10df6029837c831701140c541c180a207020dcc051037106ee02881ba837b01440de4d4d80a235320dfc051037d0cee023833a81cf010c0734063809a018a030c04d00c1019e0268066897b162425e44c58b121312260c5890981130e2c484c28823162c20842378b1a08da11ec58d047908d62c682348b73161c2dc4d47809e351a082c04f0209040e02781028213013c084433d808e0cf219fc047067d0ce602383389ad716346b54d6785ea359a6a1c0451a8537ee1d185c69bf307e46e64df789320bfa07bc095021e03da6fac4a3004937ce29e85c68c531afc31441278a82171a092c1270b8a04926f8c2a90a8a07726f7cdef0222043c5a24def96ee044c5e14ded98d6043c5e94deb84fe181630280f69bd315141d44dd9811a31726e3c08d18a906c602681b30362050c0e18dc719150d0602383408c2b185431046058366376430246518ca20aca6f3c24f17ee0914654424f849e090c60146038dae180a6f2c0db0155353e0288d4e9bc70edc03e4de1877201f26efc20100f9194630a86508d57135436186aa8cd71b64335437b80a60dea1bfc05306fd1b0e36d86c30add0ace13f82b28ca71ae4329466180f60f7a32ac6570cc1181e15980f70caa1a543034daf9b5e373a6eec09701a9376e1f4846f088d191636d86449bb31ae43114dd7809a07546e3468f8db61a3a33dc6db0cf5375610582289ba7082c14246158d9a18546dd4dd1831a098a6e7c20b044d37361dd807c8c3b1b5c30e4dcb8d9a18522f9c6cd0be5190e36e86429b9312b46dfc56f1b7e1a726e3c03700c1187e0a28dc3035e184c36c861e9b8b013401780608c33186434a865e9b8705140bf45fd8d9a17f22fdc6d70bf5370635c86048c231b5c3084107809e041a2ffc5ff0d72185a2fbc6d90bed36fe36e86c09b7b01440f881bc8217013c0854dbb828a05f2085c0a1021536e60cd82e49b6f05bc6b94db5809e042a6d2c5ad01c2086413241539b4a190a0a8c15102a616126d9c0e104cd36c607a81169b5f1b44317c6db0c5d36ae2c68daa9b5b165c19484189b57083c11b4da9829a00926d3c2a1017e369a31cc6dd0c71369e2c38211046d369636e862c9b47162c10880c7046d1b161f384028d1b1b142b7467d8da619f22f6c59d0ba5106e223868f0bda1a1c20d45f18be21a342224da1888e367e1428d9d8d261a6c3254d9b8dba1a326ccc4471b2f15bc34886d30d89365620c8d938cf21a1636e86849b230a4c14a821d0375363e11485ef8c6a17bc34084029b1b36242c246318da618c26c5c59b0835362600f8021094d361e0ab81f30375354e2b98d529b0b0a9c2e34d8383e206e26c0c1ef037535fe232854106260ea26bec53d08c20dbc1d44d7b87ca10026bcc00b00420c726bbc293052e01440a481f1037535d615c82929abb0bd46ae4d738b1a0a8c11a4d71853e0a5a219c3c3027210cc23f464f8dae193a6b7c2a50b8d35b635c85fe9ad70a7410882349ad301bc03a8024829b052c0a685849acf011c1de83389acb0f1c03e4d63813e0ffa6b0c3b907bd357e2ce85a30a25357602983bd06ed356e02382ed067535661db83de82ef01041db833a82cf0fdc1fc85830aea08d40bb81670049355e23482ad0b8d35562ba8d53854e354623485c69a9f07cc0de4d4d829e06e26a5c3610a391a7e36d869e9a93027c05481289a8f02a40824d4587e20fcc0124d43829e07bc0c54d4188de0fa42224d3f879634ea69ec3cd07a6278269dc32906ad) (ReplayFast.packedGroup 6 0x29c62468dc894d702fc11b4a65818e08da531c3f508ad295e04d81028dbb0bd419d46db89560c8e33786b286370c6c00783228db300e41cb82ef06391b262bc84be8d7318dc11346578b02130a320c211052d188e33d869f095615a4200462187de104230fc313082118760b782388c2b0384306c5ad086918162d682648c070a8c0b7823c8bfb19f420045f98546171a2fbc20f047117d618984c282a7054c6ea45f38b5a038413245e9836e35c22f3c4970a611796230836f08a9131e07e84568927126c01244738cfa100a065c0cb08210fae24d849900490ede1f7845487430a7c2e3432784160a1a174c20305b9093e16083c10ab5092e1f3844883bf11a4153807d009a04aa0ebc46108b5070e045807f01122e520d9c49d0a6106be017806282ef11cc1fa845482bf04c40508102828b11446a341438b4a174a09fc42701cd048e29d8e1a8243040c08380a908a903e62528df481ef119c2e340b1825211a4032409585f20bdc2c24049855608d2013c02700922be40438c5c8093009c0a18aff18ba01240478cd701022e440908a71005e048a024cc5d185e2f340cc8095021e323c0a0802b1992331c2fa86030c22179407b80f907d605040be817f09260834121824b0053383414140278052021c612802900fe021c5bb80290116021c0a18aff009a009c01a804903d629ac64183a103be298c09b8c350d5a32140d78c7c809300a40438143028a31cc13f81b30c42372c6dd824318d5009e014814315fe01240f5804d0116021c0a28bc3190602540138a63026e30d43568c8518fa134c6e1861f0c26070c2f382e918ee00e436440498052022c0438143028a31cc5e18c8304fe025401381b30c4217cc6e585e905ce01246e18327098e31f4018c3b7067500a60a18aff00522b5c0588a65005e00c40908c25011e3134091c3a1027d00c60188c45033230a45dc802b187a057c0e18b84806300c4058cb6b01023092018c0b1184a023c6268615024604845328031027f077c2e340b1977230940cc8c29187a090c16882251b8d00a60a18aff049e00a4058813f01d205da058c02901622c1c52b8035009a07ac36b8ac7026e2b9c0478b2b0742077c61a86ad165a2c8c0d7c4d30c3e070c7098060816303a4090803514c602c40478dfb0742077c36d81ae8243075c0908dc4835f00d41d081df0bee010402686bd03d605146018d07012e1b4c302823f04f60b3403c85f90c4206bc0e18dc502422a022fcc5fd1b96035c6e18413082e131c19f8cfa8bef0b6c6fe41df83b237fa058ca63011e37ec01a83a1028a04345ff80630386075c0d786210bfa02c436b86d8816330446014029816200a409fcaab01022b9a014c1eb1bde2ae40bb8137033200a40408b9b16f6089466385f50bf217dc30e86410c1a0b3c659813e80532ddc635802918a105de0ef808114c502c60f5804d01622b9c0478b2b160e1b5c5638137186a1ab45968657164502c602681eb028a05dc09b80b1011e1ae45a28c350d5a2e140e181af0c3e18843118dcb1b8236ec11f8203059a09ec07b86dc970b00bc0f58b84968b05dc09b802f03d634145ee8199193200ac663815f0bea070c30e8dc500ca0b6c58ac46902511ae609b804d03d62ffc08786b9038630d4356861f0dbb2f7c2698bda816300bc0f58bc318d6066404a8c510056057c0e18dc517fe019405884690bea04a416d861c82ef0514531808f1bf606645f78b15033e05dc6018bb1182e331c04a802b0bea18442f28dc305ce131c26686dc82ef00bc0f58145012e1b5c5e9802b02ee18845fb81ae82ef05146e585e91b860b9c26381771c052c565318be9021e30aa35cc10f011e2f72127c6b9028605141278b1515ce09fc0d986230ca62e8c583424f849e33b436b80e9180d093e0a2827f036618846e58dbb01d2093a35cc143028a2bfc6f386b9168a37ac5eb8c7319da02540478d1f0332325c01781450056057c05881c30bea019430885e5073e370c1738d15098e05dc1748d1a9bd7051413f8deb036602543118bc317a6194c5d1c2d104860aca5a2cab9012a37ac5d1808118e52ae65e1808116891ae658a86b91571379e0a28de704fe06cc3108dcb1b76090c6f64be997d2043c5d84de797ae043c6394de183d608126b2c3c50675337e1078234998f02540584cb38bb609e264dc5df0fa132460f68204991714f429b4c638aa6174262ac49709792fbe5f786d7192130ae36b8bd298233874635810f01de2f4a30ac1451b8a070c61e81af048618525ffc10d1b8a01845738035021e2ae25e5c2430ca12bd624684ae8287050c57a808718a906c609d82cc828731540d88aff1856326c62a8143196632a40778199191600bc0f58bcb0056057c5fbc1c3170b3714032846902520b6c10246bd83d604ec6f04607827635920a1c143036302045c2414399520b4413f81b102862f2c0748bf71bce025c303414382861af20d8cca905a209fc086810f03622f2c31180e90ca6379c159432b85d20caa014c0291c3d1af60cc8c8a8287050c04a802b1bd61af40af4aff98222ffc57f808718c5328604c80e68caf134c6e1861b0cae153261ac137008637e25ffcc11198e337c6508c350dae03b45ff4e1f8392057a058c02b044a02c26ecc6bb064130466088dd89c3b09246ee425f84be09642c24d6583f2)) (q (ReplayFast.packedGroup 6 0x173c1348b830df61c0c37f850f0a221c3c3858321171f0ca45c3c3071a452e0e0228b83048a092465a4b83808a010c5fc824318112d96022804316c23304685824918312d8603a83de96bb011402182bf04c105662bf858302b10a7e14f829296b7118c0974b59828205fa5abcd6906750e5e1cb8b5385de0dda5a7c5a70ba52b5e2288db495970a846a847cb85fa16120bbc46106ce05da3d7c3190076130a3d5c11d14ad1e8e04d8db48f3b0f0429482fd06f11e3e358862c8ef316442c985950b1e176c2ec85dd0f661ec451c88e7141e25bc38f82bf08fa11ec2e9855900f91dd614d8ad68edf083407a8d988ec70a6c2e347618b4617423a8c3070e43123c255456781c216b438445658aca159c6c7471f8b4e0afc2ea470987ea115436e84348de70c1c311438b87161bc633a86a48db7123c36d85188ddf152c24885188ddb00e403446e58bbe1eda371c48f095a1ae635c86a682e70134028854302e6078a361c04d00a2080c0b481da8d0f013402781248bfb045c38f41c7999e2e840e38ce48023004426ec7210bbe1c9a1e7c49d0a9e14e2008cc03002230a202cc2451b41009e15785d2802310ec008802680af118436140278f1e177c3cc40118e1201641e7846d054e104c2fe858700ae01bc036806b0022014c026801d00320024028801b009e049409581df017e0304231822107fe16742e885850b72137407783dd0682156c18e8515004e1b8c36f84170d0e2e3c5c18b990dae1f2a36fc6df16ae0e0c5a946e38eca11bc3b146df870a0e1c6074687882e01fc582824915e50f3e02c84130bfa1c2402b806f00d60134028804f0d0e11fc37683cf024a03bc36f808118be31bc36b8c588dbf2fb40438aca8d0f0a9c026804f08c604aa2fec06d0036062c36f81c98b3e16e202cc59d087a16e436f841300de01ac02c847f0e12015c02781c90dc61de43ba846f01ea0f3e6208be3049230b20e4c0570e12016434385b90dbe104c037806b08fe0834029804d07ca072437886e50f3a03d41e785d50d860abc37785c1050a0eb432383010bf91bc623785df0f411bbe03783de8393015c02680510dda1bc43778c9d038e0724651819b19191bc60288bfd038e0724600819b17e11bbe0288249199a071c0e48ce30336324a376cb9f16b209245c346df80da006c287818a8d0f104c037806b08fe083402786f10dbe1bb437780f507ce11bc620844717c609146cf40598e12014c02781170b3a1e8c22c845b08da0f8c02c86f10bbe1bca02cc5b90d8601bc029804d003a002402883d9063a016437187790ec21d2402d83cb17262e940d683050edd016636186870bbe0162361c06f00a6013400e8009169e01bc029804d0a822ffa343c59b041a014c02886e50ea20f3c5ad87ab1b5a1a1c361848d09221e9c09187ae96b701bc029804d003a00242858b4f87be0c841d543cf8ea201bc026801d00121d941ec831d00b60c0c1e78ba48f47045c384859b041a013400e800900a21704230831d169e1d4437886e50ef21d94181805b07ca1e8c5c681ad0f5d2d3e23081170bbe1bcc3c380598eda01bc026801d00120f6418e875d06060f2c02c8ba48e131c242ef87148f972d8c5a7824916b91e8e0298051024614dc3d3848b06121e2636387838d0210023bec6810d8d1dbe3c181230ef91cae5de8bb302222cfa38bc4ad0df31a8c31946f5841208a2373c15d16b51a4e2ec87ca8c97123c256463b891e06b428d442d86c2111208bc053009e117c08b42538c6a1a0455c41c58c6e1a0a08bc3ef08b5015e61e806b0e562f7c601842d0032039c60b85a508761b9c38b87a3041a03d4142864b0d26015c2b185650b32112422387c908da17442a4854f0f9a30bc1b086f50ede151461a40578e5610b45ef8c0300d600640738c3d08761b9c38b820d16ca305c3d180f5050a192c30586490c52191c31d80d304a6015c08c811703f60b6c0e281d1183d0716056815b044a08f437c4117809e01440268b5f00a600241728b610b860a9415186f5038a06b45ad8e0b0f99015e3958c0300d600640738c3d08761c5c106842d17be1b9c60b87a301ea0a14325860b0102045c02b80af08721e2202bc0ad00d60064073843b0df20a8c11e816900ae1bd260fc2030de92d9600c806b01ce0134027843b0dce31145b28081183d313623685d4988b006403580e701ea305c3d14c3d9806006403580e708762fba603c2a9180d10b6157801900d6039c213842d0ba930d6152804d00a2080c0f04c2f835a0a1c28d8c2b8d6a1922614cc9b0f6d309635184aa88e70f9c2398646982f014c0278c1187ea11d422e4c0782d2078a601c5db0bb21eca2fcc58d0bf12ffe1ef83ae97ef0a9c16f4bef8e862fa62f187b697bf013402780eb02491cae00c806b01ce10ec5ef872a96db04540878b6c97bf176c3904bdd807201925edc5630ad210625ebc15502ae16125e9c0c304792f361e2833e978705240dc4bb98a0e140c4e24bb189fa140427c89be898f0fd42634ba3891e12ba3b3cba30e8a0c1c3b34ba386120c0c3a94b95878a1742273c42505f21744273833a970b07ac1664b7b814e36d25bbc03f00492dae09880a101cd2d162128b2d87860cfa36ec3bd0db92bfe10782ab046d2be61468d8295af0adc10b8290958f12342564ab987ca100a540c6a90d39) (q (ReplayFast.packedGroup 6 0xfdc0124d938d021a926c7c4950a1a13a26c3c2651b0304c405081049aeb1b44317867b045215b42014c8d857232326b8c20302d6079268ac5991a2935a61fc85848647123c3a883230a3d35460578ab89a9b0c1c6bd4d479a8e17842f188a29a8f21ec2ef887e9a730ce42794d1f9a3e178c2f08a3c9a3f25b42ef89788053082c2cb848d005105d60ba84c29a3720940578a029a2b1a343594d0f93f217744a7411d823a10220f7c5e30bb6255a0a7c14f03de0702646c5d70baa168c6464d078b3a1752676c4f70d71139e21484e6827f04e409f4057822e015a63bc3c918ed13c61a684f0977313e45dc4bed826a2fb2532c2a314c929ae1558a6a99cb13dc56344c788c6131a671c29b1ae9179e29d85e695af04d456b4173855205ca57fc0bf15fd051609a814499af14ac6c34ccd83de3532664c37b06f20fbc1778410998f115c2c18296998b0f1c0f9807c998315f41484cb582ba073a659c5110809328e10b8262993b143c0e44c9b8572174a64cc2bf169d325e2c084ee9927125c29d84be991f160c1334c8d878207cc296855a990b11d45314c7d80760342522c50509fe14245224c7786962b02444c889132a02bc3fb4bb189ee141428189c6937727045d889ba95af02a456b4c7587de115a639c13514ad31ae250802498bf13846b24c5d829e360262cc53d09460db42984147828e062a628c03900c105fe269817e986b11a4097478b80861e2c1a3834b181d307e2328410982f15d42b88434980b0f9c2004bf9888211fa5f6c45302092cae21a843e81af105c06b4ac195820d441a98d369583348c1aa8d26953b005c0038461081a0c72009c013015a2fe23d5c4bd08e315fc208401380ea0f7c2388013008e01045828b0306862c223cdcae315d20d0c572478b80860104561869786862b22278c34917d911c603a83df09e20d44238804719f913c62388013008e33ca238c34b002601d402383df182d047634186370459004e5b080470082004c2078ab7183e2f42009c0410026025e3d58b08802713c43c5801300820d2c55b8ae1090601040218ac1082e30d459585c7023a2b4404b80d70c021a5c238478b8082011c58286cd810e31a21cac7790b69004e59584f1008e005c00385c1081a0c741cd8461072a2a74366801319fa33ec61d84430f36120c63446cd8082170400b8007081a0c745958461153a0e541cd8b09160e2b44221879b09062b82009c5c1002e001c206831d1656118454e839508d20e6c2e284f108da011c021801306960d345ea8c051a0a30fc68680d1082e110c36682350f16160c2be8434988b153c2e94b2b802e001c2c5858906411dee595838715591d7e3b3875f060a1dea61ecbdb09a930d600b80070642150418e4c2d98da0d2c6344c2398ea0d2c63c44f189e209a43dac7b50bb21ec260fc34b17a9306e2d184f297db0d1458e44f197da01d41ef84f096cb125425f47bd8b1a2d92278c0410f7a2c22276c4f10af213b260cc5451add305e67e8c09868e33da5f6c7bd16c21eae0438c6c8d9b005c00386cc823b01c40098007023a1eac14e80d096d310342e34ab5956a308c0898b74956b04540878b688c3f119430f4ab386de14c23dec3d304d21ef254ec071002604145658db48f8b1f1455a8a9902222aca3e2c7c5153e044c56647c5822a043c54e47c382ba12c23dec5db0f9d1ee65fe8b048f2f005c0038321008e011402187850f7a1f143cb83070652302c1248cb68f5b2fb4383479187ca1dae246868a84d310f413484058b3a16e2134c5110a1e10ec5fc80ad04d21d4c3dc879118021dea134c4050eb62fe421d80ad080a1ec400b8007064213d43c2826907960c1c204867f0cf21a8c342876b0f2b1234255476b8f2a1dac1f28dad060e09a41e4807500e20104255875117b61f0c1a58d7d08fe2c7a202cbf9015a16dc27a8047008a177c3a787770f4a10ec183878d07ca101433f86790d461a143a884ab1b5a1eb424587a90a9e13ca600c3e51b5a364c55c4bfd86960d446794bf9808601040784bf188c217e25f6c3d30e252f8e3a78bdf8bbe1d6a5dec5431add2ece2a185c68d731ae45634b87891a2b1c2cc8dbe970716842dc4b65855635423c0c4630b8d094e1298dd48eb307146ea472d8bbe1e5a32bc657046909a62ce80470082005c003843d087616e413485d516ca2d845978d3517060afc28883211a560d1c39647318bc61cc239cc49509dd09a603a807108fe167400b80070b7209a439c83df0eb21444190475980822c240238cfd00ea01cc67b83470e8e143c28887570ece134c6be855b1a1d1ce603a804507be32aa134c07507be09a2267c307196d09a62ce85b900ea01c423f8047008a010c00b800704d217b45c38b83057e099c103858109e61d642888321099e1cb63a785e30e59133e3c084cf0f52178c39c47818f2e177c3c644cf808e0ca469c8d23099e1a2c1f287850ef6152c18287811afa1d7a345c5970d1636b23acc0450eb12e1e2ce85b9008a2e1c3acccc5008a010457b8047197a005c003850f0a220c8465c83470eae1d1c3ad87670a9635f43ac4b87808e010c0208017000e09245648c131836134c2888321181e0d1c287875697071bec3818b830652143c3874b838dfe1bec0238017000e14443858321170d09a62ce85b9008e01140218017000e) (ReplayFast.packedGroup 6 0xc1c4c54015802a0a846c880fd1cb9005600a841b1d7625a42f08a3288373aec00a85df0bc625ca08fc3e90835005621d801481971cdc3524015802a161c75d82a10196119c76e40cb823e0054065873510bd1cde3408c048e6b1cdc08f80cb1cae123c39a85e11c0e218239bc587002a3b7a263c309098d1cd641a887b12b6253c45b815d106d131e1838982802b032c68f8e571ce2047c6a384c70bc221840ae8e290c661a8c5d18015086e27dc1838eb0802b047c6a380cb098e1784430815d0f66395c7388d1f091e1cd475b8e07106e00544fb44c78196395c08f8d1f106a25bc39b84c7086e3b1c75983e710f11cde08f8d47019620d40ae87371cae39c439a8d1f12b620dc4a780151db121e676d8936906f082424783e50b361b043518e410c95047e150821110f2032c41b811f1d66178468f89f707ce25b4758487d9b262e8a41bc2110542032c41b894f10f3033411b483781960a8408f8eb312de084468f83e71d85047e15080fd1141032e21e811e802b119c07e83ef002a116c0658eca823f047c7708ea713ba395c21d88368be317c434e48378bc621e441b894510fa258c0ae8e411d8121e6247887907ce390476448798bc6250c45a895910f20c24104859b1d59047e4ee811e9dc327742c38edf9d760a842318edd8a8e171a764c5e31c863af44974ea78bc6369e2ef8954823f3aec08f49dd8bc6177c4aa8da713ba10ec4ae49dd8bbe178c72b88bd1a8e0824764896507ce347c247859b0f120c1c49e496d9c82390a450c2111d4d217e4b6885f1142057472b88e51c5218d434089dd087628346fa89f48efb1df42034e55842e3952763c94f111e233c0ae8ec70a0a264a76dc5051c853b0e49b82370a0a0c1c0568ec29c0f239c51188a3141e057410483e90b36381c7144ed9891e22dc4b0895b12de21ec49b83e90b36057410485051daf17ac34e864a9dab341c744847e9da7017c61a4ed18412166c3464ecf891e146a766c62b0d4d3b2e1b5821c9d93161c5658469054203f400a858303ae0e640954ec79c521be432546e382ba1b8a744c5ed078e341a00ac4691d8e0a847448e4f052e0a4c00a81f1058e01f2763c47706ce1162762c02307fd3b0e2038d930e4135de27d8ac6823f08442c382a1046a08dc2a38d77023e171a760c309180a3afe6c984b09d7b0c247234ebb99663a5275cc5e113ed3ade4ad8eb58bc2283a39ac7b10bc21cd2759c9610bc2288a758c9370bc226da757c5971d5b0f943c44eab8a9211b471545d780f607cc0a1847f0bad0fde1fb8dee9d530fdc2c24ea79aee08d2752cd9b088d3a8e2e081289d4311b421a4e9f8afa16e272bc2c51cad364615c8d909d3b0efc1bc4e9b860635ea74cc50112ed3a0674088a49cff176c73f4e978a92174274ace8f1b813a4e24a84c09d2316947344e8f85722fda746c3e7088d3a2e00680230639131e23a84c6916709c44594e6190f609bc43648d18b2a164446848938936058c2614877809a014c0378bfe90d7224c43b826f10d525c673089709d13013c00d8e4e9d0f0f441e988809cbb167415c8e690bda0f1c23f806b1cb93a161bd8e83877e0f047154e818bbe22aa73fc5d9114539f6248854b0a3539ee4438509114539e62ef89cc843b087410f8024825b013c026812c9cb7119c72d4d91852a0a4c028857d1b2139de15c82de9ceb0abc2ea4deb9bd60ec24b8c8e904d625c272ec1351cb939ce21e8dc09ce3239c2f088b69b230ae46c8829503e6174a737c5930b2a235a736c3c70ba539ae03d847e99af0a4466b85849cd30ae42ea4e678b12087424d85849ccb081c1134e63818204ba6ddc5ab0312125428684ea8adb0f8c2b68dbb082139861368271116d397e27784eb078a0ce272ec0770276364272dc0c1082139662c485411595395e2d08217054239561488c5d1945330610b82c505250df6177837c937b330428185091379330652385071391323614d8c8d1981394e25085849ca300d40304e4f852e0a4c0f881ba8d3718c4337822b0d3612ba726c49b02c612fa725c5a90b091a6e18080ad0821135e12186b30d36135a724c2170531391e3c187209c8b0f94721c3070ea21e0e3c186a49c8313d42024e3f8b32365a71eca350bc625d271dc5db0bba25a234ac18b0341197e34a865e93130c2418389888c470c243114e39815a08b271bc5710ae613a2660c2b9198137f66fe86a49c6b16841314e33841216642f5486f8b2221ba249c4c5097e0c5c2494e318412089a717c5ab04cd38b62d984ac9c5716742e84e29841209ac1134e27806e01a2712c20904da089a3e5c2fb0f95388e27a85b8845308a46fe8634871f016c1c74e2182ba016c0e74e1f8c6e08aa70dc2090455384e1e0807c9c170a6c10b82b70525380e37c822a9bff1a9435386370d0237fc11541dd82d607726ffc56d080d37f634084089bf725242f189e084a30abc31c82509bf30b142d385d49beb0c246bd43bd85ea0ef41bc4cc1998217526f7c5a50b0937b62cf84f29b3f0a946cf4deb86fe0ed41d94de5816e37926f3c5030a0a272a065c465062a032a6e5c2a51c1d37266ce82869b87343c2ef85d913f1343e4fb85db140507be0f78d0e9b8337042f085dd0bc629026e0cdc10bb617644b74dc192fa177c4b84dbb815a08a26d6c2af04a1367e10181e49b33)))) (q (q (ReplayFast.packedGroup 6 0xfbc10b81011bc93c9e2c5845f0b8d3c8671586bd0bd907862e085c503c100be01780648be30f9c247830909560d842f84d959af60f946ca442d87d210b278acf211e2a044c60e4f258a821312791c46708213c8608a8f149e3f16342c24e718af639c25efc2d1179506162d4818517be009278ec55b078e175278dc1f303813c660c481a298433c0c2ea4b73860a12aa5b3cb670226043c5b94b6796ce04546104bb7976e2d0a78bcbb502222efa5dbcbc102222eda78acb71021e2d8a773c2a702553b665eb81b89d3f11040824ddb97ae360a6cec2eb0659361605280e69a5b040c632c00b18c932fe1068284905f209c6ea882e98eb04d40814c6580420c7a630c0230042088435d460f8072018403282a70c1d2a7654e845b08ae1304626c2ef1d391c1e29d87068ee712543b94c37854a0ba237ac0af0de930ce22f8c849817031c11e4bfb97be3ac46d94bf5807e05e2364c16f1d3e08d42e186c897cb3adc01280b5046d08ee14e823a97c308d42e184be97bf127c19a84ee96c30a8c55ec2bf05bd2a762bf845708b60bf474e47b5877e0dda3d8c53d1c1d1e7e1ef836907611e1615e82e28d931b242dc477f8546337a3b9c50d097d1dc601f8ecc8ecf11d4759475f9b3a111a218c431085e2f5a0abc1bd0372055c298474f98662f8420b8c368e633194630841717c91c1e24b85328a17105428586c18d821c1a396c45f18e9142e20a872d082a1d3c134846d087a10147158b610ee2142c5ef8269082a11bc5b0807500e6005c00385110642143c2ad875f0ee60f4c1d687ac8a1710543a78269087a10142368e2b16c21dc403a8073008a010c1338583040e1cc43a5846f07ca1d34285850f0a22156c3ab87531afa165c24687670f111cc65ae84150e9e09a421e840508da38ac5b087710e6209a420a846f16c201d40398017000e143c288855b06421d7c1ea87728ebf0c1c3af8d7d0f3d1dce023804300822b0c20b8d228ee311b4715840500ea01cc023804500861dc43a3846f0ee61ed437f82670b06142c28785110f0a156c3d8877e8f6b1d1c3b8807500e6011c00b80070a1e14443bf83ad0642156c3d8c32907a635f43af8d228cc719ec331450b80ea01cc00b8007153a0c8477384550a160dbc2ad47a9855e313230cc1410c311d3e20a85db0e9d1e9629683788f1b03d46ed478b868e34b23bbc4671b091d3e2ce84150e0f177c3e746c18bb61052306c3f50c19105620a87b48c1b11d421a44cf8b0215e4133443795de134c58244158e9e1054267843b0f19105620a8047008a010c0208abd17ea0d3421b8bfa899f1d3c20a8269008e011420b843d099e142c28887a90f6232fa267c7770e9e011c0228017000e1e9419084ce882b09a42368047008a010c3c58c0b0e0e16845c1826709ea143c2888583040e1ea43d2874f0c1a12343c685970652105436086af09aa15247154c0b8f160924009874e8f171e2c20247b189fe1ec23c5c075008e010c0208017000e144421b874f07be304c5628351181610f4190443780ea0f7c3a7850f0f52144400b80070f160ca419084370f19142e24a8047008a142a6b8c2a51ae13a3e1558e8e8beb15042fa4797853a3b621d6c79700250eae1d685c107551866269861902fd3c4e2ce85d103f2341a788c2a902d208d2787c5a30ab2174a786c0af1ba93c2e15485c69e1300f418e4f0786ce1152782c2df1e070b0c160807c9e030eec2e84e77853639da77fc533199a13ca77ec04d00a60ec277dc04f00a6116a6b4ceb11ad13be606d82669def16ac0c48e5e9deb126418884bc9cc325c47304ef3898a12fc24c831c916722cc4354ef1824a2dac0784eef84c2063425f8eed8b0215e41324eeb81da0982774c3e7080d3b9e003801706393b961f783f31b693aa62d68ea8839706b40e5478f8f1e146a771c31107e21042770c04f00a20a5a766c0531d990a4e09d829283cf079c0de4edf83ce07b42994edd83ce06e276dc1ad050505260a481be9db3084411b4ed7826636d2766c2ef00490bee17d837699d70f0c19d4ce99b6a04a2580cb0119d20d1c6754ecb985a2b82764ce9d08b53b1e1768eb69d870d241aa8b049ad316b46b440b98172009275dc20b0f113ade109821500493ac610c8eb09d670fd46634eb184360092756c3b907b13a96066823c9b6716b46d94e9781c20982747c0bf047939c62c182628c2b185421f4d3b879a34ea72ec2210b0939662e7813904c10396072860c813b027404f85849caf14fc2e3450b8a16167c2774cc788c61152456c20b041222b20dbc3fd08ad03f615684970a7e06dc2998e5701fa118c66385cf0529395e72c84970a7e06dc299853707820ddc177816b0985223644683cb1115381e2d78dc0916722cc2d7826d10d52b0e6078ac30696302a6a3cb6b025131ae176833c940f123c28c49dd89f629424b6c3e707ca281a371c2090dc5258e39b8234907317742ec883892b30f9c1f2895890f70c2443d494590d20574455487d90fa30123a0c7410bc21f3a4a1c59b114122de76681d0916b13ec64e8a2a9143123c0ae82091dad21ee183898c90f30c24183898090bf127c6354185894206142774837861a104241ac46d1d2d005674780148e6f05840b680248e6b28d42ef8a4a802b370421d80148d8f3a94316441b8b36082436342a18612) (q (ReplayFast.packedGroup 6 0x38d27d6cc250cfd3eae24684fb09a907762a182a5040607724becf9d1a860a42438c0af08111be625686f91f4509be4be887f115609bc438497d92fa22f413888f492fb09ac136897c9f5311dc6314fa78a9e06cc29c853f19993e9605182209ed300f47b44fa3841608aa7d0c51117053e7e0d08f9d83ea062a7cdc5df10813e6601780f09a8f0afc6a34f978a7a2b2a62ec53b18b93e5623a84610acd3e4623a8f4987ea179234fc15d0d3e18bc7a484ac85430a844cd830513a12b7e040807f15bd15be24685970add3e3e15182de9f17155c2e846b989f21ae261ec5970d0a1aa461e4ec7808e3b1a7c1c103021204d422a4f81963a0e1458d4c0d8dbe30327bfc095067106c60fa81b08927007c0118e8b09260c827bdc03d1bb13de62878b82823b02bc08e4e7d80723762730c3b308c20dfc1d54e058b4617526ccce050ba930ae0d68e7c813f027c6cc4a459efe098215dc18705763a5a521c51b18560a0a4eec53f1b9525c604d8104910b39844b84397910a22520f1c53703c60f041cb49bb937629144ee85070a02290a4eeca4513ba292a4b8c97111492ace29e8ab293bb12a452289dc9e17008c0dc81bf03e6316245bc8b7095938d61f584c09c270c242554315862a307a6e8c2a3047933c61078ccf818608e2621ccf1199e09fc6214d6d855205a466f4d478546083c3bf8dd105b9039623e80e498bf014c02281f71c252ee614d82de976706541714b598b122eca5a6c49d092e144a5a5cb831c6a065416e4b478416057479d81ad196a044c1154b41815e1d642044b3f88c22cf62c68f0a953b324c54e40b18162049259dcd4701e12ce628384b0966f01841d84a998a8605ac3b942e1854e0b8215ac243056926ee4dd8bb917622732329c53d036508ee108823a8083011c03e801d0675000e54c8c5f16961bac59b80411f223e2c59e819903262ce459f8b3b1f022d1c6e68b4d09962d6430b865300061ab40f58b4104863e3a001cf8b167a066459c81931f22317c5a586eb00823e045a38dcd00062d3262fcf8b1ef1317624b84c296930bb462f4b4387760f7a14fc5c90b090a6614f8c5d05312cd62e5852b0b09186e2e885790a610cbe269832c80072cec0a08b4302fe185c30d8d6d0caa000c7c18f7a8007134c1978003166a2d247c1cd611f052cd606b8b349b9b07b46e64f93833e064c2764f919f1a3e0a7c7c2d105693e265eb81c095333e2454c4f8d80f20f7a7c5c08d166d3e260438b369f0f04d42ea4f85826e039a7c1cb471f03023c59b4f7f83260b8a1e2c1f918be0f1400e807c9efb010403e4b778d762dda7bdcb49082e2cd60768b349ef3067c59e4e4b81ba09920a9c1531ba50a2614482ad1b0538f60608a568e5738ec71e44299e2a1caa211c429084616126d0c1470351181675886049b2311a41d44d578b0e162c2ba861490db00f4068482990da20a40ae88e0980f029c0814b5f81ea3682590c34b06862c823a1c00d00460c821f6c3ed1c951cee0668c068dd71bac5af873a8bdf17bc11546eb8e861cfc6ab86eb1b2200443a1801d09ea1d7428087c7031212542d58e5f1ee30afc74b4d918dd63d740278d7185363642375c7430e7e150c0268d708dc31b843754c078556119c0964b5f8e86141c28487be8e771d0c3ae85030ea91cce2a08f708e5f36ac36146e18dc21cec399872f0e3206b45af4b91809a01446034b5f80a60134028804f00b62e445af836101ea1c927b8c46506263bf26abc5d90e8530a62ed87a68e7f17742ec873e8e8730a4037801d0e8610ec19c4be98a8a355a361c6410d8600423e4c57d0b0213a23a1c4f51c823dc45f487430f9216ac15f8f668f9339043e48f7117d21d0c037806d0fa213dc3e08f5d1eef156c64c4be99c822fa27b8ce411ee22fba7bac05b07213dc67b88bb705c93dc6152829b00210a5614a82a71ee20b927b9c49107d238ca560c4f5069a2b025dbcf7105292ad655a8bb69ee30ae47b7c20300213db6036806b00220b3264bc57d192d3926028804f058a39227b5c4f517053da62078320852b0a5461b8010852b014402782949ecf0624277858104c50a5614d82948c830144027829d0c813cd62d1849d1e693d961fa845c892715042494be18af215f45f04f63804600841104f618a8212f2768c1691d1d14661f483611da21acc28c447188ca0c4c23885f49ca7168c7294f5f80420fec0eb8c7508a93d760288053024505d62a1831902e93d6e24d81650be93d6623a8de29eaf176c2ec88e6831f063c0784f558b1215cc2b885870a263d4e0ca84f2951f29645478a929ea3161c2c5843e9e9f0da42984885912e0f4c4424a8f86962a3a7a6c4f30a253d2e7a58a1094ef022c0448a769e97178c4af46f187221bc42584f498ad6089a7a3c48d1e8b36fc2554f43933617644ce4957873e0c6a46ac48d1c6522ce2c38dc090d722cc43588d504d6255a4fcc81b015e27e27a0c0330d7d3cfe2c4858b0d7d3cf62ef89b892eb17844ba4f3b841606b4143428f851e051466b4f39893a153c29940f78b160ab407b4f3788ba057c21a42e9854a0afc17440278a92009a79ac54f09d138460068e109e6700d403444bf82d6150c25f4d699ad20092798c54f1c553cbe2d2847d0ba93cb61e383bf03650a4e09a82929e57168c2a784ea9e5317042e1812a9bcb) (ReplayFast.packedGroup 6 0xeb23a2c5e10e7901ce03a8073002e001c3ab875b0ea610ec21e874b06421d1c20a826907be11bc6c9846d0e9a1d147158d7d0ab5142e02380430a163a84134473d8e7a177c20a472f891a13dc25546c18d3a1a9c321862b0c6e2d1a142c5a3169a153c3b08e1709e501665328dd10e5e085421e80590e6e1b0420a405980b20a1426ec5d91d52141c1adc5db136d0a1602c82a3087a29942c188371ba22d6c7f9801702b60a1420684dd0a0a279c182835a89bb10e421e8b73134910364dc850514810d6e21e83cb10d2209402d83910cee18ac0e881fb05c90a1626e8b5b087a37445328583106e3fcc02c80170872056c1518dab0e5e23b451a89e5142a21944e0881f122a0f2c02d8285072219b433b8d9b0c561e340e78a29035606b416f845f14923f7c7ed8f02850b207c18083450822117c51483e90f1a11bc348876f0d122f6a02ccb5b1ba205b45328583106e3fcc0348439087a056c10a8207054636ac26e8da3081a2c8414288ed146a279450a88651382207c02d835b0602104422f810914520fa407a846f023e01645b1435b80b60f2c1c886710cee1994315835b01120742142ca650b0620dc6e88b5b1fe610f421c815b054636ac3ee8285101e214c4d289d70ebe28423eec82d11d223343ee875f11910a1626e8b5b087a37445328583106e3fcc00b815b05461cbc5b9857d040e0b7c1578fdf1e062ca414289d910262164512875f860a016c1e586f0850b0a1407a86038c06206a142c3e9050a1d7c326846d08de15bc2e8855714752dce21e84dd14ca081c39782a313721fec16f82af1fbe3c0c59489af08de2d7e1f48b5e965311dc3964b218ac6245425686a50cea2c84464859b13492c86594859b101e214c4eb8b2114212ca641688e9119a1f74590c05b07960c141c8491591da166c50a440d88720a8c6d5840d0bb639ba206ca65002e15f4151872f081a3c141df878b87821742206ca650b06005c2c0872f05461e2c48a840d05fe0ccc78249159ba229942c1883716b6162c2be85810f1610f41518fad0b8e151c79a854f12291e2e53285830afa160421c878b081a0bfc5e68b450ba11e2e6d18a650b062d6c41b8ff3087208541038f8308b617642ed8a33136e28e45118fbd13be0fa45b947298e522cc43c58d3692570a8c172472f8546031c397491583223d32418c5310a6e07cc76c47e383e23f02301c5df10491376532843d042a160c0638dd11b4613742088f23183e117c0848b5b02de05b403486031256244448a87e310620c1402d8b6700051ca663b8b21165113760638b5b09b91c8e2ef892c8c07176c7f844dd818e374401f8ff11b4613745328215178a1ca47fa80250c061c8a7fac43d1b460c442ed892a8e53031c6e8803f06023fc46d184dd14ca10f40ad82150b062f142ed88310e52009448888371fe624543f183cb00b6379c3784ff38546031c6d5846708723e66094812f16d63e627f8cda3087a3fbe49385d912492f161098a64883f11b420f47ab8a820c4c23287aa821f043c08981111789043e001810f16f1379e4968505122126f64de8a491bce294a7f6c5bf05c93fae31581ca9fd3016c0014fe7824a00546da4fe586420c742a08b649a6717644e24d2392ca25bc237895c838b21c405781c498df31bc49e85d9127d31be2ee85e1139931065d48d33070e348a227c44f077e0bea5cfcc6f173e0444620473f8e7e2fba754c5db14651b5635186d5072935a66a28410982b3aa46b4494d87d22532606c5d912252d562c283fd87fa0fec01246df8dbe30345aa838918293f8e15282e49fc331f443684c28fd31fb42ef87e88f4b0f043d24cc580a233127efc1330516301a6d7cdaf0b693f7627c8e469c13162c7044fdb80de0dcc22c845b0c0e15fc29c410b821604927dbc125025e118c76b4071980e3edc03884611a723ada5adc2a902d208f2085cb5b02153f6615c82e09b7f15f42c084ea98a30ebc62883a88efb02bc1f283090ef92dce5b9848d1b7d2dce27d848d16e53f5e15682a50fde17844124fd59efe13ca7e9c3e908de1a2a6d8c0f51b6212147464fd1826a041a7e7c2a51f9b10ec6e04fcb8bc224927e4c5a505da3efc19d41b38a9e06ca7e3c021001e0342055c0e3015515462a881b29f8b03d41f3875f8ebe32fa7e1cd7910d91d663ac86c485630ac465f4d8d980e3634081487392321f840578872990b31947dc41c5838a08aa531c3f508ea32142d285d51bde04cc60347098e12109c0af8a6298670fd423a8f59186616941db815f086a1c242a783bc9f8315f42bb85831f113efe23d8b949f7b176c2ec8a0e9f77028c7c24fb99f06116a7dbc0a702113ed62ef89e69f4f01e403d806f043a3ac41664f5f816e03140124f2b893a3e9a565cf9715952c861a48b2087db162c1f64d3986d63d7a2ebc0770bad2cfe2a28b3e906f119441b4c55893a3caa1dbc45f076d04c629d8c54821704c408546c98a221b2245ac5051169167e2cf8d388baf0b042eb4fad85da0bdc2084da9807636a216dc2db0b8d323e2bd8c8e8f731ee467e4e13891a13e47d64d93891a37d427b8d931c252b2e00a85451595338e2c1857b1cd211446714fad9f5a35ea7d9cfad1a993ec60c182669b03061c0c4855a8533360414c4d878b4e330410b82c51b0d3ebe0c48260874315141d04e3582c6))) (q (ReplayFast.packedGroup 6 0x1a844cd8995132e1d2448189910b3a16f42e085e1126214842a98e891d0614d47158c99055e376c23d88c30e7a263c106864d07d215ba39ec5350a6206ac2c08e151e22220a350c2fd0a2a0c2435089ad138a3014373c67f0d4639043ca46a190260bf43ad85148a5f17842ef89368a5b0c24482852d121d148600385c51e090bf60d8828186b627320d8c5df0bb226e2014c02906ba06c42c3859d1d060ddc17e8585040e327414089811202262c4bf8985130e0f9c27b848d0a5e20f42f0892f0d4214847158c9908da230471f84448d43171c2fc82a711021fc433ac15d015e1be2297c98b13ba21ea140ce8306ee003c011858700a60a044c88903133626544cb848d04fe14bc3398289126119ce2f0899a8a5f20fc4ca85c70bc224c415385f90fe601a4441817909a3016c07a86e684ff161c29f89dd167a171c156827e85030d7414089a9135a26ac43c872f0d4a19d435089a684ff3f3c13f428186ba0f9c28a8309050227142468789180a166433f88c70d463dac3ca42818612301433f86a30ce61cbc39e89b283a7210c2e385f9054e1fdc44480d100d23fa20d8c7dd005235740e98281093a35742a78c1b1e6a06540c485a304d214cc2e185d305ca06c2140c49d0a9e306c79a8195031233342d187610ba63f8c0d841d3805235743e78f4303a6144c4dd831b07ce134448789cd138a26fc1508591091a312466982811e8913461f381d30a2626ec18d8753061231246938cd30a5e0a0407a84d110eb17644e344d1951612347a288f709a2171c2908d308a5f0c24296c90b0a4f032c39741d38a5a14bc2938f430a2626ec18d83e703a627344e289bf0542384c24685911516268c7a282071bdd074e28989bb06361d4c1848a8b1892349c69881d3199a32ec269890b01ea23dc2e341d386122a2c46680f511da171a014c02903a61f94432c98b0bbe260a3f2c7e5105b26b4409c5df134d1f961e785150eb61df64cd85df13251d6e2ce83090eb62714602867f0d46388c3ca475f89ea2e0c463475b980a19fc351872f0bbe26ca32fce410bc224ec2a6c0cb0f2914ae0038f048a2b26fc1afc5df13610b4e2a98e2a8513001c2e18f0484ff0a244d48991135a267c43c83e504fd0a26409882d07ce0c2413f890f138a1fe444589a30416165c3be427f8fca197c27b835f0bc2082c43a41d380521f741e7831b0f9e26ec28987531e8614541f3830919a61d5c6248d2902aa09fc1408d190b9e14e4698848b09463d146758d2709a215346ce41559222176c48340298356055419782890b0e16742f68bd70aaa148c29581b90b8e16144ee8b3d1f9e074c156820711920c6c43288130eb600a441683e706121d7c487893d01ea0b4c618475f8cbe13dc1af465f8bc224ea1afc48d1e8a17842cb893285131f740aa875f0f9e0cbc28989bb06360a243a9810d06be240c41f80f500b6019c5b7435f87ce0c2468c8c4901ea233413e432f8b463112144c31b1376144c3a98f43199a14541f383091a323124694875719760d7c13e88f70512148c2e98d310b4a2cb469384d3065e153632f854c84fb243c4e689c504fa16447a348f78bb217843fd82a7127d23362ec89108ebf1f743af87dd0a7e06cc476851313760c6c466875291db3f5c15685d90ff123367a1853f06120a2654585c682ab06ac157828902aa161c2ce8ddb0a7e277459e81b30b8e3f3c01488c9931621ee2f0892e805300a4432c9ad10b3178449a4029902600a4416c99b0bc224c2014c3e70052178448789c51116268c2cb848d04161df2014c8f710ea24ec0148932902726fc3a0c5e11271055614481f10fba204c0dc8155105a1d043e7482d9ca616ec0d9474183e206e42528155063626ec289882d0a6216ec76c85cd0e8120b62e78b3514ce2a442218a9490271f743afc53f0ebe0a940d987cf06363d0c28989bb0ea60c2462480f5121e1f962f088f68ebf14fc18d8e570ae614c42a785531376144c5488a8b07060f74549428983e20a242dd853f1db2168c2ce8d5f0b9a1d7c3eec98d0bb2262a3afc75f0f9f26b43d7c5d9135d1d7e4dd831b0e831d5c3a0875f0f5b17644cd475f86121d4a3abcd2f1a52110c6244753938217644df428983e20c6c14481b902ae05542e7854f166a161c3ab4289836a1d4c2c389dd0b8e0a243adc7e50bc21fe23a9c31b0ea615cc29885cf0a9e1d5e4dd85131522299c54a8a8b088626a443c89908ea706d46b785c705123f5c2ee87e48e9b0c643d784108e9701a4376803508211d1e03486ed006e31723a2c15d19d91d064ce887b13811cf64e286a1130d03e600380f88e2702d4387c00712c51c2e2308df28e07001c0b0873709462d5237fc5550ba51bee646845489030afc5fb4415800e38d2134c54f0ec102e600380c9017101d624e853f0a7233346f640459f022a9a021c3471971004e15382e4800f004c0038075008a010c20a85db0bbe0f7c3e7826916ba1214240871317d6092462b4621868e31fa285c307091a3eca0e8c05b03a1004e0098be2875b11ac2e3407388be1882023c67f09ee123461240078e7a17740038740802f03341558f230b0608da003c0070b42010c0228c8f0a15001e20285110a1e01cc38786fb0e1601d40238017000e10ec21e870306421bfc1ef87ad171d01ce202850f0a2201cc3a2843b087a) (q (ReplayFast.packedGroup 6 0xff600383fc8cbf001c60a4607800e36a2302c0071ebd17e60038fa68927001c249409f800e027a2f9c00710bd17c60038bfa878b001c1e245eb800e2dda2d8c0070ee1167e0038dcc8aeb001c30243eb800e0faa2b7c0071bbd15ae0038c208a9b001c7904185800e0612296c0071e05149e0038be48a47001c7664521800e3ada28ac0071d6113460038736843b001c10e41df800e077a227c0070c0d111600386bc82cf001c0b3407d800e01f2012c00700490b1e0038d448527084414e82c70526341a1fbc4a307ed025604a85368843085c16285f286bf084478842fb891a1e22142c5a50e1100a63be8029050a118417e859d05f609fc210844f06be26fc3fc8845088a2724247840509ea134433a888a89a311842108845139206b41518b6105be231c157820d08760a0c28a89a2888b0dbc7c8853d1f5206cc4d18bf109a227141f2888b060212342cb8eba86bf00a417e828504fe113c17d840509ea0d7c2ef844489a30f7c6be444588c2108442087f509a226d4222848f054619d444344d186de14f40d98bf11366221c2468674889f00a417e828504fe118421082fb054e10cc26889bf108a272420282df09ea0afc21d88c7134608341f2859b089e2284445451587ca166c70644d185fa00a4142846104fe108421982a705f60d7c2ef8445908226d424781ad05be0abc15f88c5041a290c2a58444889f123c1f2859b0bd63a3c34e815b0c950a163be82fd00520a1423a8515080a13d44328309089e268c6fa867f0d461e5464e89c4889f0c242ef844f0cfe1a8c3978445993a26ca142c2fd0876145417e840509ea2194142844513450a1618483e51bea3af433f86a3050a1cbc2ef89b31e6226d2090c12108b10a1675e87950509113e6fa84458bbe2682218c26907790bee17d890e884315146e543cf82ba02bc362867f0d061a8c31b822b045a15ac716438b855e374a0f8c1c11e3607c42e9411f893a3bfa014c77d04fe0bf4014838b135a243c4df83e7079e211421d8431134610144db88c708de166c27a8421111622844e484330ff203d47e280af023e09143ac4433854e11a43d84421921e26b415182df055e0b0c7e284210ff10f3e2c382a517d21fe44db843b13460b7c23782af057e3f14463438b84fe0bf4014838b05f610cc21883cf102510c6202843b057e1c7c64c8ed51cb206543c243cf86be1344218820d088a0f3c05785df0d8a2104227868289a30f9c20284f508760a9c2348bf70f620afc22284311f36177c4d089431369113e0ae8e1e888b177c443443380520bf413f838b05f616741518d4700220b7c161835f0842204c21d82df055e0f9c2188433079e3f142368e2b0aa614aa219c20d0bbe1fd44d084331369108615184208867166c07a848f0d1a191c65f44318bbe2312210c46914d602fc5bd8128879f177c3fa438b83a609fa17dc5df120d074e15281d28197032c325427f8a5e09fa142c9c91e62271213fc93d0bc626da13ec5a3057e1c7c7b384331f5d074e10182e483633cf44e641558bb20d6a065cfeb0d4d025617d858480532194014882c80eb0f9472340298a2a01d4014877d06c20c241f38c050cfe19e435a8d9b140e3aac22240298a2a00a403a8999131232744e48527138501d63ee8f43005201d42d180950ea60c240aa89ad139227341f3848f0bba24f406585b110fa1e240ad8207041635cc44540cb86c20c2406541558f5e00a43a981550a063cf20aac30902aa0d8439086db0abe0e2a0aac5d91395032e2f888350db502564868909120a243c48883e70a063af203ac753061201d44d689c9139a27141f38fdc805321943be882d0a2a0c24014809501e6013c1f380cb180a19e46cd844708da38ac68385530266041c153852a8197145418481550052025406580f30362271449e8c050cfe19e435186430f2a0ac43af41b18a2a0c2401480950196197a0aac029012a032c0d88900819716742c38f31093a2b5c09a8b7b0b09025601480950a9e12742d185d10ba604ec56b8ed716f600842c287b50b7614c204ac7dd1e8626ec3a98075061226b42a689c480eb21d4184872f01961eba014c0290aea15ec2bf858302aa0bec0e98f310a9e06cc795832f079e01d429f8d83012a10c41e1859e83a7219401482fb0afe074c2e085310a6e154c028827d0ce61484498427d805215fc0aa82fb03a6170429b80510a62154c1f18515061209f44e286e7080109f6290875b10b1074e0aa81b100520bec2ba87e503a626444cd8995132e123413f85e1126209f441f85550a462f0c0dc85c70bf20034153888300d213443f941d382aa00a41f181d306120a143ad89ab0f061cba142c1d302aa1d6c4d641d3937e1d04014815505f61f942ba89dd03a609f62f68e2b1b06108400f8ec483a7155429181b9001a007c0e941b1921214b448141558052160c2bf857b0aea05542a781b104fa3cac2798269012a10bc142427d8af6113c2e841b19e6a31546ae8f2a82ab1f747a180291376144c2bf83e3063605542e087530612312417d81b10a6226b413e87570b9e346217dc57b05f6113c6314155805226ec289815507c60c6c3a98309189231bc2b789cd138a09f42c8848d1a323d1415f820d118d15be43a8c490e5e176435289af0d0203d420388f70ff602b4094402985fa327443282fd0052) (ReplayFast.packedGroup 6 0x11942a08ee31bd600dc0038f5b00c1231e1f788c705de116a476c1f70ba5236639984710bea02dc06283ea919b150c2c4878090df256443748c9862601ca18ac315046d231e1f78ec90e5923166c48dee906720cc4aa8951185623e239bc5410ee511f623e873683d307a40c544e79182139a18ac58306291c4e10887128e130ae438448c39f9231aa204c01b081101661518058918316947df483788c234e2262c499098917c612c8fba8b5b0fc441b41e383c614ca249c5ad0be110260068492829314340a44059881201623f1c50d1d251af62bd86bc86bf3c441af8169040637c43f182e28ff701e43fd45578aae14aa1f9c58307e60fc4268823891070a8c44148a188f614aa445c2ab1d4922261ef83aa82b3056401248838df614aa440c0cf09a208f211dc2110b1a37647bd816d04750c5610980cf062a1482437c94d12951c3e290870e8287050c23d852c90bf1fb423487ac9073168c2e882df0aae1c223f6c2a716751ec61578bf68f5b0194778470f8a4e007c38741d583aa0192389c29d0e261e5a3b8c16d018637422d9c2b91c0913e651984f91471164e2ec87b08ad30ee47804501841222ba09bc139026e175227ecda1034d13c623c83b689bb165443742298b2208a2064c13b05bd02e67ef813314ae08da024c04902da058405c40498556012411e80c90a4102e615580b90a4208da1adc569095d08a62c9859511b10556057822881a705540698d3309fa0d6a0aac0d30a0214243e740d381a60552205c5451c11051609a81448293125443d40d38ee22a642d78dc11cee1dc40698149054610260b78c0a829313d43b880d3092a21ec28480db04aa176c430881911ce28f44ef89251cf6016c0d6826d081205c40a48069171110262d184f5092a21ec2c5885f16ca1bb42e18b8905be102c6ed425588ce0a9c21c80c11f3106fe56084f116320d3c592411d9d862c241a68cfc81a7137454c80d30f5a034c28485db13ed034e2ec835b023a13740b780d309ea137408e85091d262d942a08e8b0bba16cc41c8e8f128e25e437687ed00b635ac0df88fd035a2e22069c4dd023a176c28480db11ce05bc27a8e930602165415184950b5e1bac11a823d17c2160c10380ad007a1024763867909d2325c31c817b05be0abc2e7825501a62caa08ec11d1c0d21f615782de823b0554284811d10f3176c451411d823a142426e80db09ea176c2d9887902b600544738861147a249471881ad0c6618b43148643039638540fd82af05c121e62d185891d262d942e08541054e00546308fe51e1200e4097411d8a12176c08e88a29057318418e411d89ea036c26e85090b66176c24a882b02b621e440c89df0606047243ccf610602047440c482b89ea3a4c5b283010a823f0c376882b041208a40578818905720ac3ed88cb00b602bc0014843841617ba41ec20b03891dc628385db0ee1197e18189e2831f04e42ea40e18b1212dc41e40db89ba1bac27a80e1092e14ec6498131097e393424b85890b4e197c04e80db031e1df232fc53b092e162442140e181c221e407085a709ea1d4c32f81871dd521e615f85af0bba176474c8c6e8cbf169c3a985d3030e07b40d345758b5e10fa262c30f1ec10bb61658e4a81c3137427a85a70312038407185af09ba125427a887909790aee38381230aa60dda072c5a704c5038e24a873905da397a070c43901c613742c485af0dd603840b88163096e197c2c1851505da1854072847b0576381a070c0e101c613742d786eb098a0c5c1878575057e3702262c4dd0b5e13d443c80e11de600f401980f081c7038c2e18abd1c0d038e26e84f5098a12f42c084990dd621042d380e304ca0afc703487b86263d8243cc5c3157a370243aca4501e121961f9884090bf1bac27a84c1098a15fc24c849b0b821814208485983e62f0a422c2030025210e42085b10bd60bc410b883085771bac15d807c908305c40b180248f7b39843de8060907f0af406e8260907b102c2c2403180620eaa409c2a71cc5055e0ab85348ff701cc696872c8ff30fbc22f809b9f72026c22d47f79d66057c7b247f38b160fbc2c247af859201f2067c0cf0f5d1fc61d48e7d075d1f9604d81088fbb141c01447cf8bb628e23dac71f078e32623d8c5db10311b1e3638dd48f5f02ec0124783856e2ee23bec21b1df115662ac855700f91d062d382c50e82361a3bdc5d91d511dde1578a428bdf0f9405785ee8eeb05b4678477193621424519475f86ea14c23acc20d0a3f06b43ac428f85720a6c2d3871f051e32621c3c48f0c8e192433786290d6a12bc65a83870a3d0a3e14787748d73082435c475b8b161dda3acc36107d203d46e4844885fb169423a85d4805300a421e82fc8eaf0afc64c859f05c51b1e07a86c680b3031c02c47539e3a174a3a4c69d0d623b3a3a0c7031ca91cf6166873d0bd90b3609d8e6b05991cf62ce85cf1e3a01dc76a428588ea0a1239bc47b00f90e2639b8389070a0e0c5cb438999ea0e245cd4045808a1dec1c1838915551cde5ce8d05070e33da384c2bf1eda14b237dc5a508f63e2a373ced71e5e36d2346c59d1c563c4c3468d988db73d8c7bf46bd8afe160c7ea46a1826604a2346c0790ab509fe67186fa843f17644db4145828a041410f8cd6805300a473b827e800f001c6b44675800e3312339c00716a9))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc1d58f8d0d5900c636e82a31ae60c3c05c803086630b7403882a3066208d40b0816d08450cc603882dd066a1dc429042dd85ba169403842dd8546059c02c86c306620b7411a8237007636dc289807102c2027c2c68f7b086a35842a342dd8546084c3b8870f061e05bc28982dd0afa1dc4151870f061e0fb46b08b430ba10fb66eb816f0052144c4dd87c5010e1cea187c2a3121a0c3c100851307d90cc64418070830b1904008854510ed059e5b08167087601c20b3c07105461b0c0b3818502c205b419884238b1a108c17c8526866301c4119842b01e106163618071054608f46b982130186149c198852a82cf0614495820107c201640b383ed02de127a0b3c18512561b0c03882a30336144c11e8d7302ce15f4450843581d610d21f6cd73034a084c0c541858d8601c41518185066a0fb40b0816d0a4d0fb636182a3047a35cc0618520830b24ac1f0818507da127c0b786c3054635cc2ab87c8893f0c6c2a343ed80e216a436182a3033606546b985810aae13ca0c2c6c3125601c4151849f07da08541098881001e24040c6819b0309240615186c300e2127c1f6821504262204007892b07c208f420787e3005206fc0ca855712012456486816f0a2613f40d381f505c524366b981a104263e7417149018b5217cc279427380861ee41b88249120209ca05cc0b91d8d1f16598808515611cee644834b1901195e32b890d068e0d4468e46579a2e2c441a58d12873b2ad43e2834716ce000c1ce811117690e765df834717810c56010832080e301c41ce82a30cae08f2038c0bf00e1005e39d8315002d0e761ce8070922327344c683d113710e7605f839c921b2c4c1a18b1680e30164038483589c60682401cd67179a179a365c91115dd0ec6124837195860dc41d846978c8200421d8c6971589033e29080ce86cb11941d84071854601c41b286cb00e11a2e029836d0e1d132e29f8d9e86bf0d7c26584cd1a050d7e65384c9196101c6495880300e2243421f407180e210fa13ccc5d0a46048a038c8031ba203ac0ca82030ee201846b58d7304263b7410a858100e20b3c11185af06be32743648f8f1fbe1fd4345827900511a2e18d8523191509e63dc868b04f220d41cd4803887e200c2024911994e0d2c655490f9ace13842f341f383e606e2299c5330a6a014c07c490d8b7215f46b9490b807a0c821cec2a3073a0b7a139c24904e5241603f808716e124066e3807f171a0d445c948358c7a17ec040883487af2f3417f4071887e01c4202404380860f5a038c071120210fa47cc5d90bb628f23ebc3071d7d1ca615183650d970a8c32bc19905c90c3e2a0830f0cad09ce1398dc70c7a2afc3658ace8ce7163432082110ce501c62ba80708a8f06fc014407180e210fa22ec8690bbe218a1ebcaf715e20d0c579439d846e17c4078404380860d441a58cb68087010c65e439b954e2ab41a18aa885bb069c7ce82dc80e31b240388028837f06fc394437186a20d1c60940b9807a00fc11e407180e202e4202436581de08f205cc2a30ee21b2464e85b703a60d7c05c85471256066c6b98cdf0b06160410986c305be383c2938fdf08d60d9422583710ad50d9647c845c86bf0f7c11dcd61077638aa05cc7710546074c03083ab00a61c3c1b2852a80e30b3c05c822304f218f42fd8405054601c40cf82e480e31b2418d839d08c20e6c27a86c90ee20c8400e802306360d7c1518061193a31ac2c685b70d7608ec107807107ad0e7636482a306361f5c1ce8e0e8faf1b243b8832105de0a8c18d835f00c213d41788021003a008c64e8c6b0b1a16dc35d823b041e01c47dc83d7900608f407582df055e3e741eb868b80fe021c5bc834b16e90f5e180883507ae1a2c24287d687af0f5c0408aac906b2aec56e8e1d1599200e1518db88faf243c485868a823b047440147b98f721f5c6048b08862b103c186831490072c34686834b1a0112862c082fe893f160424f84a1019f033c11b47f5965a2f347154751860e37f43a840b9817210fa3bfc3cb13cd02e615180b90efe36e45c147df9472283c19489b68faf2ff41a18b028173101427a8e77193a02e441a87f5102e1f5c401880b10321f7c248854b0b2e08341f283290d5520d620284f50d9200a42ef890e8173327420284f51cee167415189050d1624347898d070ba202e42ad83bb0d9200a43b881d300c220d2486c59d1cee101427a8c9d120a1a2c3648e77054600a43b881d305be01846b080b9106b0f5c486468b91ce28e450789b7124a27dc2cd820d09220ca41f2868b106a1aaa482c6c9122239dc151802905be02e4482490b921627ec47589291f8a289a485c7210d3a366c485896d1c85242e4f689190f1a27ba482cd610ee2074c030890d120a121c4854911880a39dc2ce82a31e26341c2e880b9179a156c1dd86c900521dc40e98061121a0b945cf819f09063b2a486c90d18d9243e40e880d1c8a201a486cc3f02222e72482c2a31f1e2414172490b81de2b846b08c2d18da38641a88c66921307b42ad49058f2e08f405c8dd70851240648086c9193a13d421d82a305ca066c6b98cdf040e24144798a1b149a291c500859b091a0c1c1f28f44920b177c50689f5146e142c5184903860e3afc6a64901936a177c4e448fd94a6177c51f48f9968a0bfa47bcdfd0e5d11c623887330626) (ReplayFast.packedGroup 6 0x26ec2898ba7101231240888c7a80d31e6c018858d16b6025403a820f0b4e22043ba85f70c3a01a40bb81e103de10143fa819d03220f843a980291bb21df43dc82cb02060e6c3104075812a00c45ad81210386078417784050fea13d4014831b07c201d40ad819b033a1ee41be839d0f3e1a7435286b10d0208544198d7b117e257210ac5e10bc60b543ef8ce680eb0bbc04a8b5b0242070c0f08029080a13d40188239047a160c10a85c51f720d741be8075073b0a84151c5df02e501d668f82a3117e255403a895c854717842f182a312490df6411831f8bc2178c51941ef82b61cac41d87ef0d4a07bc3408d7b1e950bbe3cd80950242070c0f08b5b101d07861f7845f06fa01ca0e1c16f0c3a08f42c1857d0b0208542e185c509863ee41778379189a1e2a090c09500622d6c3cd8121063e1d64202859d0fea3a1427a831b00520f844418067059a32440f086e10d16056c0ce839d038620043f387fd0ffe2c72345cb5b006208e410984a103ee0fb60258520859b38ac16685ec863f2d6c04a88f2824302540188b5b0f3610f43ac4095863e1a2c6d585c50b8617dc04a84050322048204ac68b16b61b0c04a843e824305843ba85a7041e1df413183ed0ebe0b2c2e7805302410c7e3458b5b0d8602542fb877500d2169c0188883052e10143fa819d063600a41ce81e10fd102566d585c50eea169c1078095063e1fca04ac20f01291a2e29186ff103e10143fa831b02ee2404025819d047208f42c18581042608542e28efb0d160092480c81f0fea0f8437f8523063600a40188b5b0f7203c4310843516d6389c1cdc39d05ae1fa20bbc81f0dfe00a4291831b080a0f8427a87f50b3a2d6c441806702ee056c0cd819d073a20043fe8b010386020c1cd47fd87a60f343fe417796b600c440f859d00ce220c37f80290a460c6c20284f50472081c0f08823117e348c0bb48bf8bbe253c4ad850b12d5208e4b485df12e5078618d85e10bc6078445f8818886b2d6c01882390426085421a47c996b600c411c823d0afa160410985c30b921f240d0481f8dfe148c5ad879b101f00a4293831b0a2626ec0338bd9174e202408a8c7a9013208c40788090a16207a37fc5230d9210fa291c0311ce502565ad858d047208dc0b0816d0b86171429186ff012a0c7e2bf84a3063e1042291c57b0af2104463285230a6314dc2988555178523fe16b827291e700c43cd86c90eb31d642f088f28f230aec177812282ef1e440bb88be91db37842f648019022201c4008ec1103923161fc88c4917f2d9c78b8002907737ec18481ee8fdf12bc5d1848d149d17260c58f9d11d90ede2e483b68eb320ec3f788bf1292257c47f89670eb225ea479ca5313ce23d450e8869104a28b43ac892c91cb353c6de85d28dff06e46c186fe86ef003c00685550aa606e41bb85369107041c0998f868ff739446f546c382de17dc361803d1ad6031c05a8e8b0ff609e221ac49f0e510be617c84348d170ff434547ff86060c1c3ff42f581f20bd401247fb999a360c76e87fb04c11d7e299805101f21d7c012444b88961742440c5a70592061c13143ed82c20ff41f684d08ff703a40d043f387e6001c78f8d890ff51d066b5829d0c82083c2c68740906720cc4a946538a7a168c2a786531ace047a3cdc0311c0d0a5e0188dc08377393c0dd897085230a5c14889708c431e6c61183510c4106ee03b81bb05230a440998296906b1b746ad8530906311946f9437d86fa32123fdc58d0bd608e23e4cedf04091dc66ec877106351f165f68f828f23208440e88070f2220322a8c49d0aa22f0c29b479f89622e8c6bb8505149913f627e84b08ee30c842bc82f48caf17142e1879f07650cc632b833f067a01ec011833086fb0df462687fb19911ca607380f089ab3b740d041f799220cc40fb81a082ef0a840bb44ad891a135454084ac8943160c25046c382de317234bc4a305eb3c2c17a4695805e04ba1d8c7b90762010a345c37505fd16a629f8f110b02160c21d8b3d08d60dd41eb85308a8b20d40d445278a8a16a44fe44fd974626f20f4c16d17a506960d481e9034908d6293823d046a030c2c1857d0b0213f2293c16d02de05842c6868b0cbe16042bc84a3046e3dec02c85268cbf14f464581f30a6116a6181830713c91516182830713a514a669e891089fb1634345853d1061127e03b8330866b01dc19a851309f90c3e10885211e160c3a211c02108be0fb61ba8fb8866b01dc1024331840a1a52191c58d08ea3d641fe8f6506ea14a42908dee861f160429082f586da322a16ec5df144901c60ed81e50a7e3e22018c72900e22bfc018407180e23b44018407180e224aa151c9f7147a21840d6832280e301c4535803080e31a5c03882dc82ef197c4fd40df93e20c0c4ed40718466084410a803100e20a8c100816d01e2037c085807d03aa05dc2348ce885bb3a3c01841e194660c1c4fb41859972303c1248cf682e70c1418389ce82cf233c470875111c902e647588f30ea2234a018c071087600c202cc04d00a601bc444403196c200c448a816700620cc4028804d0c8200440f0818480630b7402c8167054635640b98031047a08dc6eb821501720eac17a84d08063059c02c82dd1ab205cc198803082e7002402680530c8200441d581730d7d00c636e820104063944018816f02da)) (q (ReplayFast.packedGroup 6 0x6d41b98c5d192614340f48707081e078404a801f038507a629d8f27053606d41b983ef18ba324c24b858903c2103c07881c302be028c14f872c83c3067c38482e28213381c08481d79cee063a084cc5d0b1214ec5b48001021207562ed85d91eae09b445141099c0e0a6c62e87910e8e175c0dc801f0212164c2078428838703c40af813f0e5906d622f83ef092e13c40da845b180e1fca0ddc3bb18a106de4ff89ed0652266a0c7c53b18ba125c7458d79031e15541bb81b904f106d61db85e6836713d464980d2831f1c1c2f381b900f62d4a0bec1b503c50386070807280ef169c03b82cb0ea505de2a7870682df0b2c3d7416d8dba359429a41698bb2277a0b3c7490c9505862be85830ba2331c12785d482a315542a9807c828f11f42b54037806e075209ec5df13fd04b62ed886082430b0478741058b4a0fd423a8f590baa07e42ad88c107823cda07fc287049603560d580c386ba048a05dc5a30a7e153c05d81b2817f168c29f854f036609a42e983bf058611fa05dc44b1add02d651d85df14a10286391892680af015c46e859711e1015e2cc859b14310126464847080633ed44f040178bae2f0a000c001193a0a5a000c2970876000400b8aff0141000614b80170f2e02b43648031080a00a427a80011b4604843cb80ad0bc20df42f189f70ea228f2000c297002e1e5c1498ca11ad610140cd84f50d9200a43fa859d015a056c1088f11053a190400080310b1a3e5c38588311daa1c4c2518c590b0a15242e783e300920df40828da70fae100a024c049080619fc351831f060e12c2024c0490bc2234c4ff80d513d9012640289f113d627ec425813d03fa1cc200bc05715fe015c05f8031052e1634000805708d20aac6f986c917d2005c01487f5025a08f411b804902b6160c0a8836b0942075c18080f306fa1e7c34e86a50c861ac434080b51066353405cc95b0bbe257205ac0b51a9a178c75a40b58bc2234c158891880af03fc14b80571ada168410786c90002163420280bb0a461dd405a80eb04ce060c0c88cdf0b86171443b80b9106e009205dc297080a16841078d6d0d9200042c68dab0bee170c2e2816102da21dc1f98dd90176051a02bc0ff052e1b2400080310b3a1a340a8883700ae11dc0b48b3f02ce3da4061870f0b8635843de4169852e1b242c6816102da0ff425385210b09059e14b8001006203fc0a88057106e08e41f6843482a31cf434640ff800203fc6b68697052e1684107853d0d92163420285230eea08d43b885c51dfa051c2fb80b501d63ec417a414783221df4268410592b625ac080c597022103fe00082970d9200c420284f5005203fc1548f1108162cfc103837d020221bc45f895d1a461dac4bb4101859a15242f085e31472239c4fb87df091a16644b686aa81ff00042c680ff106208d207fc0010a7a171443b80ff046208bc187804b0f9103fe14b843d0d9200042c680ff02da333a07fc77100c2195a06ac5990221028614e8cdf02da35b410885a7058a33043a080a104c9033e1fa8dee819b169c17640b99bb202e401280bb8f962cda05cc0230ff5027e23c80ff036d01d60738f85031d01a618b84c280873c4c2ad4001800210ec14b400180023b440008aff00020aac0f480bf1d1e010c21f8405033a1eb2021c001111605b40b48467019a0aac032812e800301a46b5816d0c82058400083fd02de1e5c108858d008637bc2d2847500ea0be425340758b4a05b40b082110c82163438181010645010e0a3800100d21e5c05682111e2235ac0b6816f02c2190414b84050b3a1fd427a8191033a0c6c014867307c21c4c05a80eb09461d0405c400180d235ac0b086410f2e05b4000809f04223c4414e81bb052216341fb8def019e14941d6400180d21e5c6b5816102da0844788829d037601d405d816f0f36088c6c3840505261fd44be819d063600a465083e10762010c1b887b904ea18f42fd861101aa00040be40bb842219042c680bb058e03e42ce858480eb051c0348d6b04223c443cb829d1c4e05bc3cd80311b0e02d418d8075020a03bc19a41479b4601a2088c3290959036602d86f080d300c47e68068818f178c4fb40b98762059c2ef80b880d301a414b80ef0fea1b2401480c706360f84310803101b2101427a80ad022204864118d1f117e1d444aa411187c20c6c16b87b881b301a405a80c701860364788853f04262e4401282970d920c6c2d440d980d202d40618111080a167407580d90242083c13282670596060c0c88a5719be170c2e2875f0b9e317c22c4121806201a406381110d921fd420283e100520c6c077862101b203ac27a859d1e6602d4061858d044604842e48147076208cc38187010e2a1c3437e87051b261c420a3c7b9093e02542e48a57034209cc1688b850661048618d83710f7200c42c68213094a16141f182d7104622fc45e8955054225dc126824105f5036608886c9005210141f087f500d2031c18d80ef0c4203ac1b887b90b3a02d4061879b04461f94090823f041e09941338275199a06440ca863d19be17ec2e180d91bba14cc2e7808d0e9d048603487e502221b2401483e10fea031c18d80ef0c4203ac3dc859d1e6600c42c68223059a155410281211786051c47f412183ee06840118d6302a1044603480c7087d01d603a8028812b350c26a40758a4e) (q (ReplayFast.packedGroup 6 0x336c6668cc284c7162c2d38abd19320afc3da871f04260a7c2e28d8104c639c4664883f180e116c23f40dd9ce610e415f87b50e3e0ac423f80dd10e90b561f8828685a314a4520877f13990b3603083648523120473940cd859a033414880011c0e12a4004801b02f201bc029804d003a12040eb832111110b360668e070872045c037806b059711fc38f42c9831238ba066c001019900ee01d8178853f0afc3da8f2f05550336066829f05920a442d785d90bb639fc6e1859314460f3c43042c99c0e03dc066829f1c0e0a443c185db0bb216bc73f8dc31f7a164c430892502ba210a066c29108720a7c70382b11cee326415f87b50e3e11fc171883f01ba03340c1818d1b0221d410d81d7018a0bd2158c2bf0f6a0ab638f8479055715bc17142a986d2055a14fc4811c0d02561fa809508ea1d9c2188614853b08640c18db2853315247d542938526228a055c3f901550a5e2bb8266852709c44b7429185d2381a147c307060a2502143c30d18b20db41eb42838b5e144a11ec03306410586000823d02c109fe2e685cf07863d4c27441e38eb611a415380c117ee1a840f141e99cee00440f4427588ee3c1a0f4c53d054e39dc16f82e51aa635540f582c303d209fc00f865f06d201f20f4c53d1aa609cc0ef416183aa05820a6c14d0c0e08843e5416183d20a9c16f81e902c2162c13a8acb0eb60b0c0f1c469054e03040f18129074e3b9460f416183d221140b0427f9dae2acc2e785e482c30a0c15c82c303d209d423482a70b5e12a41478233052216ec29e8161073209fc149843e82c314f42dd82b9058611a41538c351dce02cc6da828708ee0d9c10a8cc702c215ec7bd42938ece1bec3738b7b11890a4623482a70b8e2a1c534819f010e2952147c01303d109fe09480ad04fd0a1e23b83670756331c2bd856885072fdc0f4427f872a1b442ec862f03d2005443c869f105d09e605e8ed284eb0e543688e7f0d3e176413a81d3108d09d62ec83950da21a7c0f48623108a07a412a884c83d300040ea81e884e714f40a88f4e84a308cc17141e99c0e07a411ec507047312a401441e9800208f411c858b08ca30640f48e7f0bb2176c7ab86e310c108e60e9825083d3074c1288e7f11f208f4232858b0a7a1d8c0f4815d0bb608e2128c25104e6176442681c30fa909ce34f86d10729094625485d9072a224436886f3005108f62548001047a05a62ed8168849f1b04325423d8fba075411e424d84161402120ce1117e908f601481d702b60c1436a8b38830f0b240c38b4f03da06820f0c309080d075e70380250ef6074c000802503ae176c28180db01a613d427c88a310c2239c2d18c550a9e05742ca826d041238940bd85d304a218b20ebc5db000208dc0f081211cee08f40c487b5107e075a11ec23d04731764492877903aa36ba0f0c169046e000411c859303c20afc0ae805b0bb228e424688b703f60b8a11cc239047b05740f042398bb228e447381d50d7108de0008e7e846b0ae4197423384022edc03e4173895205ca118c8f911f908be1f78422843b117c4634205801a081210ac5b31071039615f80e484270a3c705421182ba0e1a107c5050a15081600d841483fb02bc23941f98bbe229a0b9c3050051037e0b980de83ef3d8c3e541c1838232446dd4025804a381a04ac46301290496017812483df0b240c38e96825b169c10b82c51c92328c1328299042e0fbc6f287f31cce12641f58319020b181403940e388ea37e4082409588ea159a012c095004a04b415f85a7193207b40718f1c83c7119c40940e38b5614340c487e31d2e038a0eec09d1fc1075e601807c8383143478c418f8b12171a0bec0ef0d2904b601280fd857e0b8a07bc4750e3d025607b8025012a31741888f5d0632145415f85a719321c7c15d8265027219d207bc0251eba317424b809506320c4428a85a70fe502560128481004a025423582e9031d02562d780250a76317424b8773087e20d41fa84750c2901761538780804b009400081d4804b3d5c04a8589025a150c703802508ce35ba012c05d03ae0094703812d0a8607742eb81c11d16224a02ec095025a381c1018fd8804b04b42a1809501ee16bc6e08001012a04b407e81d7092e150c62e82ad03c605f47ae85890406132c6bc805d0db2088401285e705e22cd417041d7812a07bc096c1b30002075c04a8e071cfe176410480150b2a04b42da85db11f21b444928645035a1ec414141d78b5e370429d80950b120a9c3c0875b03ad051e37d814683df0ab446641e98bb204b20f0c5d910c1070e05785651aea16d20dac4751d21025670380950a86367c0ee8a99040606bc6a181a0812b025400081b30213176443c8f5704da0e5436885930c5e09b42d786f51b8502562ec80950bb6277a04ac001036602540ea8394812b164c368862f0d9e00042ec8e07012a070c22f8109036a176c47c8f5703aa228c4308a390fbe016c2488e330ada1bb44618b9883871b4432c86cf0002176c47c8f57114621845118361071e0c043f1843914723dcc7de410987de117c08b84950a1a168c3f18a9d0fe60c4418c8fdf014e08743e28e04812b381c0008589092e317408480951d1635e40e185a508ea033c73482208387381c235818f8a7616243b1818e836b117c619847504fd04262ba80958212381c29d8f270536) (ReplayFast.packedGroup 6 0x3965fb813b0406025414f8087059e06c410080e917ee025414a844f027615bc0788291018202f4059808f16662c94072818115ee06540df8409034a17cc13f418189a617fc04082ed15b103965928095031a066c57b8b3109da133412488ef030214240724291810e023c56440e997ee04ec1488444808301042b78dbf009e0a5407482c885e30c94178819f032606641af8c95195e186468842f1961e13242698b0d032a2bba177c5cf17ed0bb608d8aac853f109c14f42e187860326064856e853f039c650800b10bd032615380c8824b0a9c02983bf019215ba074c0e9162a03a40924291809e01bc0ef83dc845f0a7c29d8f5d052208ba14fcf5d053d0b5e1c48bf5097234241c28ba083630a042ec82d7036106e615381b885030a0416bccb300510ac628885b8837b06b43c78dd48297052c7d2405f88d20ebc6c8805f0641005600a81bc855b2c1c585844315a10a8e0ae8af4853b1b6c19c429389c22f32145c28b04410a3e1458b7a850f022c636427180160c5210fc1eb0bd9086e5a1854c83df2b8403f8b7083831ab427940c7803e002c0bc4095838202540638fa10e7d031e04a80c70f4e177c3df41c1838206247b881ef038206242d5850d0e720254037801d067107be0e08c9d0435070604a81ef1eba07020f7c1ef043702540638c290f8107be04a806f00a6013400e80190012006c0638fa1087610f43d387bb0eaa2d5c3c983210f7e0f7c1e98329075631043b441c180de01b47bb4095800202520dcc589024d010e0218e2a821f043c613810f16da2eea0bac57f02ea0b1a082c313087d02560828dc105d20252082cfa10209060e0c18e3b12e9060e0e08a4a820b025406382e906f902ae10d80aa812b060c0828095043d060e2ed8105855a041404a89b8820b02541568e78812b06e404a8183052606e404a80db0306031c51988a3054628e464c871f09020a7c2a4846d1032283c082832913ee30f433c8d508383229c13889728373176c04a40e3850e126c43d409583060ab4455828f03060ab40638a4b05620b5c07b83f508ea18540f7829d03823e5421081b9012a1b7409180e285af060c15682b1143a3704501871f09020a8c2368d1b18022942158c43903060ab40638a4b020a3702147c2ad03060a3c6e08abd0b860a7c117428f818e292a143c4c50c0a1eaa003c497000e143443d40078872001a131c8d90049041655e85c3045e169c73b84810f6a0afc0828c98845f1c7c15f8299051e0b5a0c1c5d90561001e24b831308ca23644498171058e001c1438604820b08bc0828d810306098a158c5df055a0ac46e041c18a1a07040c4817109250ac614f80c7146a0ac455e82bf0e3e0a6414785c305af04e47778784825b143424a84c51ded04162a0831307de224c72d8105025a20da156cfa1018e0ab41be422f87de117c29d84970fe608bc3a68514824f11a409342ad8f6a0afc5c1843b055a0a3a165c0f307150af62a7811e83770da40dd8156852332641488150856f380c67242b5842e0adc14d8b4a851f1c7c3da82bf19320a3c23f42a18b860b9214cc7b505950a4623c871e851f2ecc72c4279854e0af416f424f860e1cba088c4fb022103361838298818f031c127806f00a6013400e80090952033421d843d07be0c841d582e90541033606680c70fa2031c06686e4849f09e421d80c71c92031c037827907be03341278053009a0074004800109520ad416b832107560a3c14842d7887a09e215ac6f70f661f1c3cc875d0e4e12341058fd30f42045c3c383071d5d09e60668bef018d093e7bc8bee84270574127413d82ba17ba06ec48d0df1031e063829f01b90406153827881bb031c17480c701ba000425482d7020210fc2c38b830b4213d409e82b505da12041098029060e083c44a884f10160b8448d42ed90c2283c45182b3136d04f62ef84a9027a12041098029060e0a6444b8851123a2034170c15d107904f64338a17138a0acc4544101800212a421f8b8309ea32640148549027a223c4f9884913d20574080413d89ea000409e85df112227b40db884d0b2e057425642d7818e0a8e0c4883f0ab23262150c001087e2e0c27a82a305420b5c17087950d4a1a046bd88970bbe2252170c43f170613d40008c9d1152177c15a42a18542177c26342d7854612a421f8b8309ea168464e8001090200a416b879505321a943408871101a177c40542d7895200a415a85df10ce0acc50b42a385ae12a415082a300510b5e254843f170613d464e802905ae1e54352866905c227dc4e78d3b13d10b862ef89d11a7e27b216bc9ff0bbe27ca14cc3290b2e35ec6ca867f08da1abc14c85d0818f0b5c06e80c70a5e17842ef8307129d031e25480c7060e00a216bc0dd0522370215ac9b3113e282c42e82b382ba240a147c52f0bc20a3a148c5a1095216e47bc843b005213d414885e10bbe25ac4ad820f129d0a4606382910f2a1a943408d7b141e178c4ae429192ee178c51c40c7818e255213bccb9188e1b4c66840e58c2e18fc13b40dd9ce60ba407280dd1ce6326415f87b51b02060e075826081cb037405b80c51ce60a442c5818304261a5c17a851501c9060e06e8e73087a033411f82cf04ee18f432782910b1612a464c82bf0e3e084c2a78c73056503960c180e485670f8416889bb0a26348462782b3056a)))) (q (q (ReplayFast.packedGroup 6 0x15446b382bc8617036c368862f046e12540a1809502b638e423384951dc6143477b40db81b602541ca430582c6360c16181510e0d07762c481dc85f715cc2c48f4c85f33a1c44642f782ae176c05040c18c86366c07a80c1064d0bc67c280f085df057438b8e28826704cc09a8d0685db167c2a642b3841e32cc513420f841e288c2f1843d05e20bdc0b4882d0bbe141417682ef0566215217bc2f1087a20b4000889b13de259442b8307116a05743e186a50d0221c4408848111be082464e843b145625b45c342f1841e2594000889b05d2237c104882d087a27bc1838c9d145612342cc843b12da1e22107c43d02d220b42ef82ef041e327451042ef8bbe10ec50242ed8002177c0c040638bb61b44317806285d7025413688de85c3177c4b042db89c2144a031c181115a018a164c5d90f9d03fe07a8ee90cfa03fa14fc07b055109fe13f8180852b05843bd4291812a08fc6658c3f0ca233ba031c2270301006600f80190042181404a8f6901de35e41488ae10102018c5524291812a2414031c3a500c63942147c4750fee18320e3c6eb009a01440278c43038e1ba2114c2290b4a15ac048855508f90a3652f85c685171444504428789ee13ec140427f9baa055a13ac4e11c2e38aa137c5e3141d087e0f6821e84d3178451c424f8fd6178c40b422980de154c04841698bbe035a053c0a7051500c60b4803081c71ccc07140578452015a102c01f0409092e73f88aa828b05147e84239895213f20b5c0af07ce03d436387a902a503260b580c9004908362a484da831b02544424181910e39fc45281810a222274451818d113e39fc452843b112a10f40f2c20f01ad063673f8c9d1149060673f8405114903ee2a785a3193603ea0bfc15d035a373c3198629196a020c0e5417d9cee3702013c63b004e3b6a0abc1571fdd05de7e588fa82af10ec48d843d080a241c06b85b70a1e055c491867f0d461444490824f1249055e48380d71a9a0ac4490411d8052144c08e41438bea009209dc3c31729030e07a80c2824b00047404121835a08342cc84910a9630ac26b8a4281ff1a4432380fe81f716242a7812104d2168c07d411f8b122ef2088c09504dd03ee29d8177023e3cb46668ed9085e1af2011c023001e05e2074c437161d035e06b88491d72074c4a740d79b863ae44a780d70f06245c04a89f701d200047d0888f13e2082c3a240d781ae39046e140d7919e00044478dc30b3a08244fb80e90b7216644c9851113e20574676848d1aee1a7434286a9087627a4194811109b21524124841f1c5502460a18de280c73f3c5ac402d98a604ec6ac8ca700c6329401681251792021c0468aef193e03b40cf8bf3195e024c1a280d680c702045c0839f07c100b66568063194e00b407d8cab0d960d24657819f0122327a07dcd61195900b6656813b005a0ee41ec839f02f900b60bf8ca900c6329c1758ca5005a0cb409d8087011a327c5a182f0805b05fc6548063194e0bac32e865b024a2f24016817f195203ec0ab8caa81f7196c1c180fa80c72d1464e81e5084a0f0c19c82f7001e04940c08e19087e3c8c031818d170107965a2842507860ce409285ad193a10fa0c0c3c307bd05fe6298181170206341da817f07b106060c083931956023c629418198a6060409d40d781ae105c30086550655063e1e583d1050106360428caa83030ed41ed417f872605f60408b8082af3ab41c080fa8277023c6554127875637a46e2412581de2bbc0438c5281f708e418540e9993a27ca06acc9111d903260b580c91e4a16242a180d5097e15e42dc8dc081ab0a9410180d48193074c06440e59a3622aa06ac5c7074a0792064c5111b81030e786862d1b36190c12580d5064d03060d580c3089102c63da890905c5017e25c831a80830254435402f840203a4020802f033e017c1438ae080bf08040748095052a0b84017819f0082017c63f808b15c9017e017819f04060a9c16f813b012a0a7c07880c103620804074829505c2173c7aa80410c42017c1a5818108d201fc3078b7880bf00bc0cf8203054e0b7c09d8095053e03c406082950362080407482e10b9e3d540208621024a06540cd8aed15ce2b6c56e8abb03020bac0a0817f09a60e0423481270c2617fc16d890b0cd62b341d3802306c62a7c57c851715bd00be0588201036203a4020805f05c20bbc01780c9069a0d2457440c998fe0d5457240b1840206c4074804100be0b84177873b005e2baa02fc6eb052a0254638404185de0394017c2010096067c0208199040604947c980c900f202c4017805f1cee01e42348db515ae09d202fc2a70402080c092804b033e06640208f93019201e4058802f08d2007c01080a71a92017c2dd85410a7a09fc16f405f8402080c092804b033e06640208f93019201e407480b1005e008423482a7031e1d6c02f402f81de0a9c0be802f0b8216f4233844d1de60b7c147818d003e008407d80a902ae09fe25385cd0b0906367db8fe7051a14d2058c2a701de02c2064c0c901de1a1a020c193033e0804153820307862fdc09d85cf008103961018bf701ca0f0c38441818302002400e831c81cb120407281b1040203a408e87b917ee04ec153820300020a5414f844f01e23d5405980c1030211a409382db1ed20e9c011812b0516357c35d4181854e0c6c28888a1087d) (q (ReplayFast.packedGroup 6 0x63201fc04114aa29f401f805f03222a1c79f809a80bf010453e8a5500a2162c0d3805f00fe01da020c5890b0e162c2c6809d00820332069c3530361033652a8051011229d2064c347036101060c1804101570c1c0d8409d80a23fb2048c5890b0e0b6a03bca7d073e296a028c0511ea101b61228d8a80a322cc0368051040202aa036c077012a22cc2bb85bf00d901de03b80910856109c6ab4091812201dc2b88296812301dc0c4805080ef032403b81950122356403b8195150e032452a809b94fe0d340d84091813606c203bc0c91166080402881b1013a01bc03c8337012201da04ec8b3046603247c6809d1505032645980510ae615c40c9819f09de2a1c19b86eb0ade06c42c4858b00963e3435f8a83069e29f2055c571028d02760458a5481372a1c541835514a902462b985710b3e0702036cee11edd01462c485870a26161c6e080510b0e16242df852b114202444dd8b431182305c076809a80a315cc2c385bb00a2014c036806f0dd614dc5398a910ab62a5c28b86930f99026e5498a5903622a3c6ad8351151501de52a8a83069629fa035c2f9030101a606b85df13f500a62548069005208c464e802500d6177c51b81e508762832035cc9d149a033421d8a1a80d3035c2ef8a0080c701440298c8a80bb060470a8156808f14f42a982a8806f005c70340258b4a167421f4023808e35ea00cca4b049624b44a280dc802f00640648023006e005c3da82bf0e3e32646c0842704c1005e0318019002e00dc012801100ba008c0dc800101a601ac2c4809100d235fc08440698782026a031c037004a00445a18090806f00940118019002e06e401b80d300c6236403440378032036c01b406981a6000408440378046017403b8298804b008c00c8017037201ac2c4805d05360ae47348d71028a174a011c019045e39dc01280190046317418084970286005c0dc800100ba39fc13685d901560bac12688d3115e02bc07f40258002006400b81b901f6008c0d984970286009462e83010a8201a42ec8019000239fc24b8017037201ac2a081dd00ba220c2da86d10cf600dc4038061085100de0e18c05102100962ca859111a213740e187d8804700640b180170d2e00647ae802310ca15d400c801700461a5c7ae83f91081008e00c8f5d045201ac00c80170b12125c00085850442027430f8574802f005c01287b507ba008a012c019004a39dc00b80d300c5005e02e8019004a39dc00b806b0b12000429d84970a620aec11781f68047017473b80d3003200940b180010046389c0358883002e16bc16780950f6a0afc64c8d81005a0dec14882d70061008e73b8bf705860afc7b68019004a05c41538e7700d6017400980370332008c2e080f707d602cc08580f081ef004c0cd816302e203dc2c48001105612f207bc58900021d6c23382c7097612d4208809d1cb902ae73f826d0fb501ae2d280190b5e01ac73b80ab0582172c3838bc302d20092058c07904e502ae73b806b0af202c405540cf833e0b8a055c01900ba009400b879101560b8a058c01900d616942bc85af05c60414055c53b0262066c261406b8b4e00040ea800100ba16942d185a701a6163c2da86cf0b5e176c2ec8e7f04623d5c1648fbd1ee6288a011c12b0f4604ba00dce6d0ba9006614a848103a60a5407e8c990f6a0254067802900022d0c00c81d7004609040cc833b0f71006638f82bf0b4e017400c821900d6369414c4019819e16bc3c180190f6a003c19d8c9903da2d0c15f85a7012a1d4c08e8dc50066195c55e4019993207b45a1801b0e3e0afc3da85a7019e02c402e888303e61d4c29e869705ea05b428a806b05323df405580190a8d01ae09c82648037326438f82bf0f6a033c058805d0002006c028800900a601ac72481790532075c21380f71dda322c48440f7812a071a067c2950162017413e40b1852a0a0c02e82bf1932138c41f8e970531026e00081f706fd0176601805d08f211dc29682aa805f00bc009405d8e3e058402e877a80c7056c031405d80ba16bc04d843e813f0afc0588c988137162407b81b51eb20bf4161809f013611840dc8285092a298a04dc09b0049027e2d2876718220a3c60384e7019d026e2d28589000207dc1e083790f3a1e9429d854f019e05b40a5860c80c70004031405d88be045c1f785890002098c02e8e77013e12e403980b70136038416182bf1c7a1cb42e6814c81c3066c171409f88be038c1f0826300ba0fbc070809f00e603bc04d83bd037e06c2070c131013f162422f826309761d8c25b831100ba047c08b8841013e0384298830506e60aaa070c40f0626056c00080d3043a301c07085a700c707540008063072901761f7858900ba12ec72d41759d4e035a0b4c8d9087d05960b48954825b0fc46fb406980d2009206dc0db0f06381a06dc12d046e036c368862f012a0594012815b1b9e30320b2c237012a036c368862f004a056c6e781650cf6176448c891d1d360a020b2c237092a16ac06d86d10c5e02540a1815b06160594113822d040e02b43f98175057a01220bac0db0da218bc0ad8095045a373c2d58e270bb21f844418f1482cb08dc04a80db0da218bc24a814302b6373c18685890b5605940ba8e650b090c3606d86d10d1e3d74399871d0e4a17f438d842d0bba11b438f8718857b12540a185ab0a76) (ReplayFast.packedGroup 6 0x30c10c80d983e607b406c40c3834e06ec0da805b0002060429d80fb0e8e052c14180b508720cfc11781c2812337040e9812304f600046e082810416069c04882190e8a057405a8dcf0b46153c24e87610c5a174c32182af00ba06ac29c83bf0e1102466e08281034e06ec29d80fb016a030c14180db0e8e06d402d814b087202440e18341045f0f840f982991751052e0d381bb036a016c01b802a81b70a9c06d40c39b820a040f081230296070c21c8dc3018606d411781468297370414081e10376048c1f48319029606d218cc1a704f6016c060866d00650a0600081808247048c6e0402b804a000424b853b0e8e00aa091ce7705ed00ce0198f75071a0c040b9835d06c20864118812318ba21642f340bf853202d2048c4391dea0a0404880be85af01dc08f42ad80362fe20a1c2d702860a7c1564315862a0a8218bc2d7055a026c67f8c3b088633ea18ac3151606026c679431585560a7c582430985b62f3a00bc28d1d3a005a01fc15d061208ac6ff86350d0200fa188c077050a0ea2187c15d024903660188173024a00c40ae80d8861b0864103812502ba0c2c11585df0412064a185c2190402092c70d8182860f081c10781250d820bda182cc7f19fa347465e8bdf19a90a8e6438c830886309a150ccf71612032467e41e99e7608c20bdcdc1037e02740bd81b300b607a43a3822783e60f845ce41e983d239dc0c841e982f606fc0d9809d043205746e786330c5207440fd8e2103561a8c1508f39016a05cc151417b82f607a410c417b854e3a540c8820b013a057411386330c5a1a8c31c8abd03060c1425882a3095e13d405a848b0ac6168c2a784eb0ba605ec6d6430582e606fa0f4c22f03ae051a088c00103ae025408881e9028d0c0e0b7826085fb124405a42fb8b4602d217cc4911a2a1bba14ac29501b9036e11b80da85d70f9c6e142e787ce365c74642d785ae3412170c1c305bb177c0ea42db956e03245e842d79a16110c61f42d5833235040ea42d1845a0582164c2031b810b1e1dc8bf8857b0a1403b865f051a058400f8c74857701dc142828e8507154c141826d0c350ae61148177002d06c61ac81b085670d5c0d842ab868606c2154c3d503610a7e1a881b0853b0d3c0d8429b87a606c214cc32903610a5e28281b0852b11041ff41078882041a148c4411b69005e22b8016851f116400b428d88b6005a145c367002d0a161b7801685070dcc00b428186ea005a13ec36b002d09ce23c801684db11dc00b426388a6005a12fc451002d09361fd8016846f118c00b422d88be005a114c3f5002d07a624081e881630a2c0e1405f8a7a017a003cf5d000d01ee25182d480c7018c058404780f6011a096c53d053d02fe188812c800f14ec00340bb817602fa110c15b0e6e02d2084c00102120c82013c20b004d06261058209031108762e885d50a921dda0bbc475002d054e0c0815302ed05361c0835d06c2005c3fc814c806f00dc4fc4219806e1cd2050c0370141006601b8018841f00dc3014125806e0492072c03701c902d601b80b4840f00dc22e4201806e25120fbc0371a3507ce01b82d083db00dc20641e5806e379a0f0c0370f6d075e01b87d083ab00dc50e41c7806e247a0e1c0371421070601b8898837f00dc4f341bb806e27820dac037103506ce01b8824834f00dc4314199806e29020c9c03711d1064601b892c831300dc4584183806e23d20bcc03710a505c61f7801682db085c06e41699b9e21cc11641639e92005a039c073002d04ae15384690255058622a801682a30c0c0d8414d843a01ca0a5c481028f09545fb802f004a0b0c0a885d0828b137c27280dc828733e467a84431871050641380af109904e65698443163500162ce80010fea3de4002829c8263001472b40bb800a02ea097c0050fe101c60028070825700146f9411f800a306208ec00504bd04660028d8c822f00141d0410b800a17aa084c00518c104160028dd881ff00146f740fd800a1d8a07bc0050d75037e0028d6e81bb00142c240db800a171a066c00515950286304811901ea0282049c00d001e129a048c90f100501de230801680bf01ec0dd4051800a2fa2020c4ff036100ce1e681b0802f00cc00b82b31459005e2f0801705c100ce7038017802e00cc16e85d9002d00fe184835b03c1005e0198017145900ce15985df1966083c50f402b83ba000a002c0330056001471b80510b12161c4dd8a7b011a29b2015c02b0067010400280908057001401f85710b0e065c17d400580be16f42c4858b0b7606c403b8a8716862a0c0028a7f169213841498a7d0dba10941d48a8501be120c53440059506161c0d8803f0b1610fc076841314c200141a18a7c800b00fc2de85890b7e162c2dd803306420b9c077819d032e0a34537802d00560504049800480ef06c42c4858b019a29fc1a2834914fa2a0c18d8a69010201da066c1b1019a29f41a78d591505033601f85890b163d02020c5870b16109421f403f807e010204ec03710d100fe028803f14ed026e1a581b0807f00fc27a809a812315c42e8403f812211b401f80510b1215c42c385d1035215142894091808235840d880510b1215c42c58a950ba229e40488a8d068e020c544895714b9010602885870b1a3fb40208a54813700fc02881a8807f00fc02fc5870b1a0274020c1110bbe))) (q (ReplayFast.packedGroup 6 0x119421c80b50002015c3ad80fd023e04940c4805f006605c4142802500560af4139801f018e15e411985c9034500ce103801b0872057453883e905c1009614280248063006c21c807b002500ae1168032804b05c4168401b824a05f402e805b0062088c0368037004a004c04a820b04f600ac6e081d3034e0224023801b04620abc76d86470c9218c435a830d045630ac110408980b637040f080250ad6016c01882231b82074c04a819300da00dc06b820f004a11b404482eb01ea3f1422382af048a091c34882df00e21dbc31885c3026e04d4245830d03ba2eba044c177087d01c604a82508063370c02d827b00da088c0098025041e00dc13f816b0c5a18d403b86430d0200c455c81c280db00ac6e08e950902062403685df1b82004c0dc8219025608c42478051004a01c40d3406d9d2a01760ab805b8bbe00ae6e08e7700ba06cc0c880131a1e3704000824b00560a9416b80f503fa21f46e9402b83220004125820b00ba039401281b30026343c04e802b046206b402d8ab903aa01b407a81fd1e7501b603b8177057208a410e85d51fbe122c07f405b805608c468780130332064402e81b300020094072808904320274125820b0cf21a0c321868500b618dc76d80771e1a0abc01880950baa07540c1846d07ca01b2015c0131a1e06640c8805d0366000401280e50112086404e824b012219e402d802b087d0246000805d01ca004c6878ab903aa1b140154089813a092c1008fa30c6618b431a86b51b36190c3058681004e2ae46d882310056075202ec19100263704234805d04320004012811f04960274095820b0462123c038c1ad005e087202ec0130372370202dc64307ce03d406081e880ab005c14c855f083a092426d404180ee0a3a01fc0410241005e6bd8663002d00c60bb8031057100ae0bb81628027004c2ef802a80630b2c2ea402b806200ac11881230002092c1058dc1108a017404e4031805608c401f80311a1e0f9409180010496082c6e081b303ee17bc55c825302b619e434080950c86060c20d848f0922086405a81d30ee602742e1887d1db500ae01f80311a1e00041258dc1024601540fb8ab904a61a0c04a863703a60c34044802a80ab00046e0824b03a6026201fcdc103a6015409280130bbe02440868123041600c40df81f7013a343c02d8071046200ac01f821880e306fc048809d00b600c4687810d03ee075c091820b000200946e081ad00e237547d1809502b6060c05f830b014202d205fc59909220874236817701ea0b9a050c6fb05121dca038c031004a048c13d862d0c62190c05080711db5024600985df041e02640488230813304440bd4091841e081c091820b00bb06b402e407182ee39d202ecdc1054e048c0188025005e085417e821c80ab0b740094031802610e416e80311b82120442282548063004c09181250416015423783e900ba00c42ef820f040e1e345af851f0d2208c4344817b012a01b40c1405d824a01546e0801308de048c105820f16be0abc61b4055824604941058dc1045a05c402e82a516b204c406f82190462123c0f98031041e05cc02a83910ce219bc34d84ab02b601c427a81af03b206a202acdc1054a2d6410c81310462123c091820b00aa01c411c869b0d4e191c31b8c371f460abc0898dd280e33704152812304f6056c61b82c90582076c038814f1abe068a02ec05d011300c4107805b040d01760b8822d0e9601740018013006210e41f081f3081e03bc5d28aad16f205cc06980c9090a08645d68ba917561434596405d840e083c0188171045a1d2c092800102463704056807306020f840f983910ce219dc332862b044e08940e881cf16fa06b41208089046206c407d80be80673e0c14640178532010415940138332004c0e98dc0802737040008017024609ec04a8011012200cc11881810376069c4568193035a004c06c8bf7036a016c02e81cf0c4e189431886430d623e8c193851d006e03cc0a6405d80b608c40d6827b02b6089417181fb03ce019c0e68b8b0006189412182450d622dfc5a8851d0a3606540af8099091613040a6886c802706ec019823102460abc76d86490c521ad461580b50b46004c0ad87730b86155c296813b1b1d004e0d681cf0396016c0fd80130369005e00b80b500ba0a9c017821480bb00cc1188123034e000402e81ad037609ec0da805b018609fc319862903fe0732061c1a7037606d402d8001030200dc0b8822d0e96089a00bc05d006602441188123034e00040c0820b0a9612440de8c2f015a03cc061803702e208b4771801681870a9c11b812880bb00cc04882310246069c0008181035a082c0dd827b06c2030c35986b70c6219346ea8dcf064e0174056815b01e603d415781b5054e12040c980d901b602d424882f90a320bac21c81c281b73a8c3b940d98a92152c17d85d2818708c41b08123035a09ec6158d4b016a15242d18d8f0a1a23941de855d19b102460918001006608c410c8091030205fc0d34091843200cc1188123012a024405a8bb1032604840d340918002025401982310432123c091827b0b4606040dd88ad034e06b4108821d004e00bc35b81b50c563882019c00101220254091827b030206340dd81e103a6069c0a381b500b6030c06c8033043219b40a580c108720fa40e140c383c2074c0a381b5034e) (q (ReplayFast.packedGroup 6 0x342ce800303a60254007843b0022371403080f1001601d2008c003006239dc0e98095002200d2018c007001a16741588c9d005e00a473b800f0076043c09980310206041c054826d05a6046201dc1d3001e019a018c007000639dc0e98095002204cc03882c100f90036003859d00060ac464e802b1cee074c04a8011000200bc00782cf1f8e03ac077890b08760cf4006803b008e3b742e4821f00ba394401a8031008a01f438480490ad604d468b8cb9188e2f2c6684045800e01e47418a570dbe011462080c9030a09da01ac00700b60eac2e28056801b0004015800c8007001c64e8007080a1444003843b000e101427a8029006a000c007807b005639dc00081690c661a8c034805500c901a603d802b015e27fc563806880ab00ac0e9800f000203bc02a80c718f9019600387f5001e01ec0148035005639dc000800302d218d4340840517a22f1c0db819d05b621c2001c007080a00bc0e98035005239dc2ce80650876000c07780cf17aa0afc7b685690a59000e014803503a601940ad80550005019603d8001005602bc0a0815d00d1015600387f5005600bc00780011f8e242c15083e11f1a01641768757008e0036006801f01a1000e00387f5005e2f5455b830907c20e7c03f8002805f0aa4017404f89660772018c00703a600d4014802b1cee167403d884713a2244c10582b10876278c09e89d48053001c20284f5001e00c401a80290a222072014c02b100e0f94209807b0156391c6bd80290cfe19e435187c30faa0ba405d87db11aa2082018c007087600bc0078030807f32cc00340358bbe00ba018c5df101900be003807b005639dc0ab820b001e035c20284f50b3a32741588031012a00d405781d3005e02ac51788e10b3210ec05883e50532100c33f86790d5e1a1420c841d08da092410685d0805f001c03d802b01ae000404a84f510e2071433f86790d5e1a14414802f146628bc2cc843b01620f9402a402f80f605740174035800e00ac06b8819102e2054055843b0046202a018c0070b3a0ac464e803100f639dc0ab820b001e00d440c8817102a1d140e9802e806b001c01580d70b3a01ec0b58b41060202ac0a889db0a7a0c44019c28307bd00c60e980071cee055c007840500621444003802b01ae01ec40a8a3310b628c40578c9d145e152c24881bd012a00fc470403180f613d40158029005e06b40ae82130196059c2b08818805f001c01580d700f61f4c43080af193a217405588f6802b1444003400f854e0b94007819b0111003e15382e50406001c15382e5001e067c202400f800e00ac64e800f0a223e840d284090409003e018801507c20a9c16f82e5001e00ac18d802f006600d40438c66806b0a7c04b403395c20204552402f800e00bc21d8c9d012a217c0758033006a013c06480870fea31fa027caad01022ba201ac09500020a7c14e8085153e2a845588aaf153606542418aa3049220a2019c03301162a9c0408ae280672c740438c788063005415382df001e001c00582a705be10ec05e80f11f6e0ad47c2400f800e01945ee800b001e00d464e83e10062025418a843b067900c6003843b05e1005615382df0586001c0668845009e00440dc802f193a0a9c16f82e503d610cc00a8101087611a4015807d0b3a101402e87f51d0604240cd8195033e00c402d83150fda03ac059811b012201b40198087054501b6036808b027101b614f82ab1646110c56a404f800e00bc15382df05ca07ac4228433002a03340808469012a16845c18279033606540cf877d1c1e013c04882911e5201b41d3839902850246037828b02c209340ac404f854e0b9413c82df03d6077c027807c80f7001c03d859d056200040fc818080f700040c085df000e02242878001030200ac44880ab00e6225c1f284010cfe199c03d88a905320aa41594089880a001a03dc007000213d41438297039222a2039c43b000d01b679483a307c1017e64e800680bb086c0034049800e074c2b787090266012202dc00707660eac2e180579d0614aa024c03301920c1462540479f3e0b8a01bcd61165a0c52019cafb15ee2b2436b8ad8806300c458f8b2f05562c9a018c031053e026c69240319a56032469a402b887a001a013c1c9000d009603b828c80373e3439440199b320ab47008bf88027143c003cdc10036001c009814902fa004c00d8465023e00641188001000e168c10c848f004e079414b81250416066404e8201004a06b434e86250c5a1a6410e8cb517463e8c0f1846d053a06cc08a8488804f0864013830f0036004c232811f040d009e009801b08ca047c103801904620864325869d05ee00963588643003208c400385a3004e049200cc0130036119408f8007087208d432940079cee001c11880b5003610e40098465023e078c00c804906261ccc07188d90a8202b406280b702b60b3442080e106ba09f415f8125031208ac319862d0d6a366c37782d48033001c009801b08ca047c00080b5043226ec04f802b060200940568019040e02d4092830f03120ada015c231060e1c82012c01b0872001c009809f00ae26ec10c8465023e02d40398125031200ca003c0070a7a004a003c013003610e4018833d016a000400382191376144c01280950f06340414c81c103aa071c105874505d205e2012c01b0026001c28989bb0432) (ReplayFast.packedGroup 6 0x22400a800900160014000802b000601b400381a104b6041401c80108013000c0368001026e0034002802b04e21d0c18d8009021616c42c18259004a01fc21382ac801703b40004007800601b40008137000e0024057807c80030024003800302de000c0038005005609c43a1831b00120224036800100ea09941308217032e360429e80f1007a013c02882f4800f00ac00983b9005e0f1c0028e190006022c162800d04e20c6c004808900da0254000808d001e04b4031853d18b203e4028804f047a00e4078842904ba001c074809b0015003e001808d0056004c23d83b9005e001404582c5001a1d0c036809503e2005c12b85f1001d005e009826d08f600140158271000601b408280f701260a52009c00301160b14042800d000a00ac3a1831b0102028478d804101020eec0178089011601e41e280850006025418b80ed032e003e016808f0006025411f8be718b61b4c60e400d800a00ac138831b0602004c03b800d010a09b40b080a107c600d404484f500f6391c007400d8152001401582710006003400b8df90205005e006800500560c6c138801300ee1d0c0668051002e05842bf805f0cbe010a00bc00500560c6c00682710026000c142808d00850036002802b063609c4009825f0019004e0548291019a3a7a006c00500560c6c03b8263001a017c001802b000a0bcc0368581020a00e418d8743094e14f45ff40118022000c04a81ee802300440018095010e2bf2008c003012a021c0418aa4801b00ac13180050636386407982710e860024001806d012a00040b68c7500a22fd432f805f001a061c3a982af023a03c405680b107be000c04a802f090e02d2006c089000603b40cb830280130014004801d007e00ac190400580060254002804d00a601bc02c83df005e0e243b2829b0ed90016039808900060044162800d0132027c1998004801b017c001809500260c54008807302de00dc0064013802203b4044800300da012c0cb816f099e323c133808505fe025a008c0730112000c04a80750526017c008831501da065c130401180fe01cc001806d0cc23e3416380330ea500361dd80808017000c04a86cc800701cc04480710016017c00c80eb16d60054009800d1f1a006c6c280a301ba36242f48003006500360058089002a00ac02f8011003200bc006831504e2007a006c089002a0034000805f0172005c032400d8002017c05c8089002a00342f1803a801b000402f80b90056008c0064013813a022400580130032008400fc13f1f0a01fa009c00b002617c47c281f5003e02940c581450111004e0148013004e00a6044800b005204fc03f402980e2007c2e440218002005406381a0803303b40054011867a0cfc010807901cd002e01f80450022002c2f084390165002e00c800b005d00660088045003217840398a0e80330044023804500e6063c14d8017011213d4000839711b627b450989d50412123417780ab10a20554028880c802f000403980b7053600ea008c047008a00042098597053200a400b802f005600c401d829b00aa004400c846d009100ee000802b030200ec13580ba80ab000414d846f002201266ca80ab114e09ac4754031800200ac035826b017600ec0c788ca803301fc0008017005601a402f80770062024402180cd022e02140b0824d00320eac0938e5101e1006601580690002006411e80f0806301dc29e8031050a0aec3a180a7025d005e01484130112011400083c90056005a014c00b008e0a6402f84130132022401480450092067c16c8cdc809300ac034800101e2006418a4047808a017c2f18268808b01140398064808b017c006805f008a019c2ef8054808b00ac011c0610046016c2ef805c80670f8429e803280470f94000848d0156008c6bd80571c6619e2006c049008e00ac030800d008902e605c80bd04d6238c14d88ee817b015414d806681770a6c06b88d7001a238205cc181053622a201dc8e704d600ea05bc065016e236a048c09100f2010a05bc26b112d02d6570809b18d102ce1378064809f3f1c027890a803300f413880d106360334084400380060062058c00302a5001e001824e800b001400340af843e001a054c133000d02861698006813f09d4003409d8006035400340438086001a04cc7f5000d025e00185f88123000c6cc408d9ef2001a045ce89000d02167418006810338ac003407f9a0e001a03dc0031a3d01d62f6800680e316dc003406d8b42001a034c59d000d019e001896a80cb000c05c40618006059202ec00312e5016e001896880af000c43f4055800625da024c0031175011e00188b8808b000c45e403b800625ba01ac00306f900be0038035000200bc202843d0876005e2f18007012a060406b850f196609ac47188e711c2235c0558016806b001c001843d0876059405c805f006a177c4b58cb3002e02ac4b44035800e000c21d805f087a059405c83e5005e0254000887f117a25dc65982090b3625cc24680ab0f1100c629e8310805f001c2028097033e31b40468ce08053001c3fa829918d10046001800102ca224413588d2801f000c0ba400d8156008a001c00300170f7c11d80068007001c006859d00060ac40158e77012a00bc014800f001609c40848039021e04cc081400b800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23046 : (runProg 6 (evenMask 217) (s23046,get4 s23046 0) p23046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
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
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h8 h64 h76 h80 h84 h92 h100 h108 h112 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23046 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5009 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1213 84),(R Z5783 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7245,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3430⟩,⟨⟨(R u8 (R u7 Z336 7) 8),(R Z5352 u100 100),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1464,(R Z6546 u92 92),Z1464,Z1464⟩,⟨(R u64 Z2462 64),(R Z7472 u80 80),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3713⟩,⟨⟨Z644,(R Z5521 u100 100),Z644,Z644⟩,⟨Z1712,Z6834,Z1712,Z1712⟩,⟨Z2674,(R Z7752 u92 92),Z2674,Z2674⟩,Z4332⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5655 u100 100),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1924,(R Z6961 u92 92),Z1924,Z1924⟩,(R u121 Z2962 121),Z4574⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5048 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1282,(R Z5818 u112 112),Z1282,Z1282⟩,⟨(R u108 Z2216 108),(R Z7299 u80 80),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3521⟩,⟨⟨(R u65 Z424 65),(R Z5399 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1536 126),Z6717,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2548 121),Z7582,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3778⟩,⟨⟨Z695,(R Z5566 u112 112),Z695,Z695⟩,⟨(R Z1762 u100 100),Z6861,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2748,Z7789,Z2748,Z2748⟩,(R Z4396 u112 112)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R (R Z5673 u100 100) u112 112),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1965,(R Z6999 u92 92),Z1965,Z1965⟩,(R u121 Z3048 121),(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5251 u100 100) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1344,(R (R Z5850 u112 112) u120 120),Z1344,Z1344⟩,⟨Z2295,(R Z7359 u92 92),Z2295,Z2295⟩,Z3586⟩,⟨⟨(R u76 Z479 76),(R Z5443 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u127 Z1588 127),(R Z6754 u92 92),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2610,Z7624,Z2610,Z2610⟩,Z3833⟩,⟨⟨(R u1 Z814 1),Z5598,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,Z6892,Z1817,Z1817⟩,(R u126 Z2815 126),Z4462⟩,⟨⟨Z1075,(R Z5696 u100 100),Z1075,Z1075⟩,⟨(R u71 Z2019 71),(R Z7075 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3207 126),Z4688⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z5295 u112 112) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1388 u92 92),(R Z6194 u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2382 126),(R Z7437 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3651⟩,⟨⟨(R u76 Z529 76),(R Z5488 u112 112),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z6783 u80 80) u92 92),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2645,(R Z7692 u92 92),Z2645,Z2645⟩,Z4072⟩,⟨⟨(R u84 Z892 84),(R Z5625 u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1879,Z6921,Z1879,Z1879⟩,(R u64 Z2887 64),Z4516⟩,⟨⟨Z1126,(R Z5736 u112 112),Z1126,Z1126⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u112 112) u120 120),Z7177,(R (R (R (R Z2082 u72 72) u100 100) u112 112) u120 120),(R (R (R (R Z2082 u72 72) u100 100) u112 112) u120 120)⟩,(R u64 (R u62 Z3279 62) 64),(R Z4976 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5019,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1239 57),(R Z5796 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7260,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3454⟩,⟨⟨(R u8 (R u7 Z340 7) 8),(R Z5357 u100 100),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1475,Z6618,Z1475,Z1475⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z7481 u80 80),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3719⟩,⟨⟨Z650,(R Z5526 u100 100),Z650,Z650⟩,⟨Z1729,(R Z6843 u92 92),Z1729,Z1729⟩,⟨Z2683,(R Z7757 u92 92),Z2683,Z2683⟩,(R Z4344 u112 112)⟩,⟨⟨(R u84 Z952 84),(R Z5659 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1937,(R Z6972 u92 92),Z1937,Z1937⟩,(R u126 (R u121 Z2996 121) 126),Z4584⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5215 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5826,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2223 108),Z7314,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3531⟩,⟨⟨(R u65 Z431 65),(R Z5409 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1544 126),Z6724,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2560,(R Z7591 u92 92),Z2560,Z2560⟩,Z3784⟩,⟨⟨(R Z701 u80 80),(R Z5574 u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1773,Z6867,Z1773,Z1773⟩,⟨Z2757,Z7806,Z2757,Z2757⟩,Z4414⟩,⟨⟨(R (R u84 Z1022 84) u92 92),(R Z5681 u100 100),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1971,Z7017,Z1971,Z1971⟩,(R u121 Z3058 121),(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R Z5270 u112 112),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1349,Z5858,Z1349,Z1349⟩,⟨(R (R Z2320 u46 46) u61 61),Z7375,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3594⟩,⟨⟨Z483,(R Z5452 u100 100),Z483,Z483⟩,⟨(R u127 Z1597 127),Z6759,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2619,(R Z7646 u92 92),Z2619,Z2619⟩,Z3840⟩,⟨⟨(R u65 Z843 65),Z5606,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,Z6898,Z1824,Z1824⟩,Z2825,(R Z4476 u100 100)⟩,⟨⟨Z1082,(R (R Z5702 u100 100) u120 120),Z1082,Z1082⟩,⟨Z2030,(R Z7097 u92 92),Z2030,Z2030⟩,(R u127 Z3254 127),Z4704⟩⟩,⟨⟨⟨Z298,(R Z5310 u120 120),Z298,Z298⟩,⟨(R Z1392 u92 92),(R (R Z6310 u80 80) u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2394 126),(R (R Z7446 u80 80) u92 92),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3658⟩,⟨⟨(R u76 Z574 76),(R Z5492 u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1663 1),(R Z6788 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z7707,Z2660,Z2660⟩,Z4200⟩,⟨⟨(R u84 Z901 84),(R Z5632 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1900,Z6925,Z1900,Z1900⟩,(R u57 Z2945 57),Z4532⟩,⟨⟨(R u71 Z1161 71),(R Z5754 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z7196 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3321,(R Z4984 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5033 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 Z1268 121),(R Z5800 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2187,Z7272,Z2187,Z2187⟩,Z3498⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R Z5379 u120 120),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R Z1495 u125 125),Z6666,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2518 57),(R Z7525 u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩,⟨⟨Z654,(R Z5530 u100 100),Z654,Z654⟩,⟨Z1746,Z6848,Z1746,Z1746⟩,⟨(R u84 Z2707 84),(R Z7768 u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4352⟩,⟨⟨(R u84 Z1000 84),(R Z5664 u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6976,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z3020 57),Z4598⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5233,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1320,(R Z5839 u112 112),Z1320,Z1320⟩,⟨Z2232,Z7345,Z2232,Z2232⟩,Z3566⟩,⟨⟨(R Z461 u12 12),Z5429,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1554,Z6729,Z1554,Z1554⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7596 u92 92),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R u71 Z742 71),(R Z5588 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1802,Z6876,Z1802,Z1802⟩,⟨(R Z2766 u125 125),Z7817,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4434⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R (R Z5687 u100 100) u112 112),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1975,Z7047,Z1975,Z1975⟩,(R u64 Z3076 64),(R (R Z4662 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5282 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1363,(R Z5866 u120 120),Z1363,Z1363⟩,⟨Z2334,(R Z7405 u80 80),Z2334,Z2334⟩,Z3609⟩,⟨⟨Z491,Z5468,Z491,Z491⟩,⟨Z1612,(R Z6769 u92 92),Z1612,Z1612⟩,⟨Z2630,Z7662,Z2630,Z2630⟩,Z3859⟩,⟨⟨(R u65 Z851 65),Z5612,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z6905,Z1831,Z1831⟩,Z2864,(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5714 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2044,(R Z7130 u92 92),Z2044,Z2044⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5324 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1407,Z6470,Z1407,Z1407⟩,⟨(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R Z7451 u80 80) u92 92),(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R (R Z2426 u15 15) u39 39) u63 63)⟩,Z3674⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z5501,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u65 Z1694 65),Z6810,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2664,(R Z7739 u92 92),Z2664,Z2664⟩,(R Z4228 u112 112)⟩,⟨⟨(R u84 Z906 84),(R Z5636 u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1908,(R (R Z6936 u80 80) u92 92),Z1908,Z1908⟩,(R u121 Z2949 121),Z4554⟩,⟨⟨(R u71 Z1169 71),(R Z5768 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z7212,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3341,(R Z4991 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5039 u112 112) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1276 121),Z5809,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2210 u44 44),Z7284,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3505⟩,⟨⟨(R u65 Z415 65),Z5388,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1499 u125 125),Z6713,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2541 121),Z7552,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3758⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5548 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1758,Z6856,Z1758,Z1758⟩,⟨(R (R Z2740 u54 54) u61 61),Z7774,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4372⟩,⟨⟨(R u84 Z1008 84),(R Z5668 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1960,(R Z6994 u92 92),Z1960,Z1960⟩,(R u57 Z3033 57),(R Z4612 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5244 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1338 u92 92),(R (R Z5844 u112 112) u120 120),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z7354 u92 92),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3572⟩,⟨⟨Z472,Z5437,Z472,Z472⟩,⟨(R u127 Z1583 127),Z6742,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2602,Z7607,Z2602,Z2602⟩,Z3823⟩,⟨⟨(R u71 Z749 71),(R Z5592 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1813 u100 100),Z6887,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2771 u125 125),Z7826,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4450⟩,⟨⟨Z1070,(R (R Z5691 u100 100) u112 112),Z1070,Z1070⟩,⟨(R u71 Z2012 71),Z7062,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3119 u92 92) u128 128),Z4674⟩⟩,⟨⟨⟨(R u8 Z263 8),Z5290,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1379,Z6022,Z1379,Z1379⟩,⟨(R Z2345 u125 125),(R Z7420 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3620⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z5476,(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u64 Z1626 64),Z6774,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2637,Z7676,Z2637,Z2637⟩,Z3868⟩,⟨⟨Z859,Z5617,Z859,Z859⟩,⟨(R Z1840 u44 44),Z6914,(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u127 Z2869 127),(R Z4498 u100 100)⟩,⟨⟨Z1118,Z5730,Z1118,Z1118⟩,⟨(R (R (R Z2078 u72 72) u100 100) u112 112),Z7150,(R (R (R Z2078 u72 72) u100 100) u112 112),(R (R (R Z2078 u72 72) u100 100) u112 112)⟩,(R u64 (R u62 Z3275 62) 64),Z4961⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5344,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1420 u12 12) u20 20),Z6522,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u127 Z2443 127),(R Z7463 u80 80),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3707⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5511,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u65 Z1701 65),Z6823,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,(R Z7745 u92 92),Z2668,Z2668⟩,Z4308⟩,⟨⟨Z915,(R Z5647 u120 120),Z915,Z915⟩,⟨Z1920,(R Z6941 u80 80),Z1920,Z1920⟩,(R u121 Z2955 121),(R Z4564 u112 112)⟩,⟨⟨(R u71 Z1175 71),(R Z5772 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z7222,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3418,(R (R Z4999 u100 100) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5014 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1219 84),(R Z5786 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7251 u92 92),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3441⟩,⟨⟨(R u8 (R u7 Z337 7) 8),(R Z5353 u100 100),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6550 u92 92),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2463,(R Z7474 u80 80),Z2463,Z2463⟩,Z3715⟩,⟨⟨Z646,(R Z5522 u100 100),Z646,Z646⟩,⟨Z1723,(R Z6840 u92 92),Z1723,Z1723⟩,⟨Z2677,(R Z7753 u92 92),Z2677,Z2677⟩,Z4334⟩,⟨⟨(R u84 Z945 84),(R (R Z5656 u100 100) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1925,Z6964,Z1925,Z1925⟩,(R u121 Z2963 121),Z4576⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5049,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1288,(R (R Z5820 u112 112) u120 120),Z1288,Z1288⟩,⟨(R u108 Z2217 108),(R Z7300 u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3522⟩,⟨⟨(R u65 Z427 65),(R (R Z5400 u112 112) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1539 126),Z6718,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2550 121),Z7585,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3780⟩,⟨⟨Z696,(R Z5567 u112 112),Z696,Z696⟩,⟨(R Z1764 u100 100),Z6863,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2749,Z7798,Z2749,Z2749⟩,Z4398⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R (R Z5677 u100 100) u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1966,Z7003,Z1966,Z1966⟩,(R u127 (R u121 Z3055 121) 127),Z4644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5252 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1346,(R Z5854 u120 120),Z1346,Z1346⟩,⟨Z2310,(R Z7360 u92 92),Z2310,Z2310⟩,Z3589⟩,⟨⟨(R u76 Z480 76),(R Z5444 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u127 Z1589 127),Z6756,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2611,Z7625,Z2611,Z2611⟩,Z3835⟩,⟨⟨(R u1 Z817 1),Z5600,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z6894,Z1819,Z1819⟩,(R u126 Z2816 126),Z4464⟩,⟨⟨Z1076,(R Z5698 u100 100),Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z7076 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3208 126),Z4694⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z5296 u112 112),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1389 u92 92),Z6210,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2384 126),(R Z7438 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3653⟩,⟨⟨Z535,(R Z5489 u112 112),Z535,Z535⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z6785 u80 80),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨Z2646,(R Z7694 u92 92),Z2646,Z2646⟩,Z4084⟩,⟨⟨(R u84 Z894 84),Z5628,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z6922 u92 92),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u57 Z2939 57),Z4524⟩,⟨⟨Z1127,(R Z5740 u120 120),Z1127,Z1127⟩,⟨Z2083,Z7185,Z2083,Z2083⟩,(R u64 (R u62 Z3280 62) 64),Z4977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5022 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1242 57),(R Z5797 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2164 108),Z7265,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3456⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R (R Z5360 u100 100) u120 120),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1485,Z6622,Z1485,Z1485⟩,⟨Z2507,Z7495,Z2507,Z2507⟩,Z3722⟩,⟨⟨Z651,(R Z5527 u100 100),Z651,Z651⟩,⟨Z1735,(R Z6845 u92 92),Z1735,Z1735⟩,⟨Z2694,(R Z7760 u92 92),Z2694,Z2694⟩,Z4346⟩,⟨⟨Z969,(R (R Z5660 u100 100) u120 120),Z969,Z969⟩,⟨(R (R Z1945 u46 46) u54 54),Z6973,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 (R u121 Z2997 121) 126),Z4590⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5219 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5829 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2224 108),Z7326,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3534⟩,⟨⟨Z436,(R Z5415 u120 120),Z436,Z436⟩,⟨(R u126 Z1545 126),Z6725,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7592 u92 92),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3786⟩,⟨⟨(R Z702 u80 80),Z5575,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R Z1787 u3 3) u39 39),Z6869,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2758,Z7809,Z2758,Z2758⟩,Z4416⟩,⟨⟨Z1023,(R Z5682 u100 100),Z1023,Z1023⟩,⟨Z1972,Z7028,Z1972,Z1972⟩,(R u121 Z3059 121),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5271,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1350,(R Z5860 u120 120),Z1350,Z1350⟩,⟨Z2323,Z7378,Z2323,Z2323⟩,Z3595⟩,⟨⟨Z484,(R Z5461 u120 120),Z484,Z484⟩,⟨(R u127 Z1598 127),Z6761,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2620,(R Z7647 u92 92),Z2620,Z2620⟩,Z3841⟩,⟨⟨(R u65 Z845 65),Z5608,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,Z6899,Z1825,Z1825⟩,Z2826,(R Z4478 u100 100)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5703 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2041,Z7101,Z2041,Z2041⟩,(R u127 Z3255 127),(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5317,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1395,(R Z6326 u80 80),Z1395,Z1395⟩,⟨(R Z2396 u112 112),(R (R Z7447 u80 80) u92 92),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3663⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5496 u120 120),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u1 Z1672 1),(R Z6791 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2661,Z7713,Z2661,Z2661⟩,Z4204⟩,⟨⟨(R u84 Z903 84),(R Z5633 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1902,Z6926,Z1902,Z1902⟩,(R u57 Z2946 57),Z4534⟩,⟨⟨(R u71 Z1163 71),Z5755,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R Z7197 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3323,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5034,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1270 121),(R Z5804 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z7273,Z2189,Z2189⟩,Z3500⟩,⟨⟨(R u1 Z389 1),Z5380,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1496 u125 125),Z6682,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 Z2521 57),(R Z7528 u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3739⟩,⟨⟨Z657,(R Z5539 u120 120),Z657,Z657⟩,⟨Z1755,Z6849,Z1755,Z1755⟩,⟨(R (R Z2713 u100 100) u120 120),Z7769,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R Z4358 u120 120)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5665 u100 100) u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1954,Z6977,Z1954,Z1954⟩,(R u57 Z3021 57),Z4600⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5237,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1322,(R (R Z5840 u112 112) u120 120),Z1322,Z1322⟩,⟨Z2233,Z7346,Z2233,Z2233⟩,Z3568⟩,⟨⟨(R u76 Z467 76),Z5433,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1574 u15 15) u23 23),Z6732,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2589,Z7599,Z2589,Z2589⟩,Z3805⟩,⟨⟨(R u71 Z745 71),(R Z5589 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1803,Z6877,Z1803,Z1803⟩,⟨(R Z2767 u125 125),Z7818,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4440⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R (R Z5688 u100 100) u112 112),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1976,(R Z7058 u92 92),Z1976,Z1976⟩,(R u64 Z3089 64),(R (R Z4664 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5283,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1364,(R Z5869 u120 120),Z1364,Z1364⟩,⟨Z2336,(R (R Z7413 u80 80) u92 92),Z2336,Z2336⟩,Z3610⟩,⟨⟨Z493,(R Z5470 u120 120),Z493,Z493⟩,⟨(R u64 Z1615 64),Z6771,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2632,Z7665,Z2632,Z2632⟩,Z3861⟩,⟨⟨(R u65 Z853 65),Z5613,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,Z6909,Z1834,Z1834⟩,(R u127 Z2865 127),(R Z4490 u100 100)⟩,⟨⟨Z1104,Z5715,Z1104,Z1104⟩,⟨Z2047,(R Z7131 u92 92),Z2047,Z2047⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4930 u112 112)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5337 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1415 u12 12) u20 20),Z6486,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2438,(R Z7455 u80 80),Z2438,Z2438⟩,Z3675⟩,⟨⟨Z599,(R Z5503 u120 120),Z599,Z599⟩,⟨(R u65 Z1695 65),Z6811,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,(R Z7741 u92 92),Z2665,Z2665⟩,(R Z4244 u120 120)⟩,⟨⟨Z908,(R Z5640 u120 120),Z908,Z908⟩,⟨Z1911,(R Z6938 u80 80),Z1911,Z1911⟩,(R u121 Z2951 121),Z4558⟩,⟨⟨(R u71 Z1171 71),(R Z5769 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z7217 u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3353,(R Z4992 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5040 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1277 121),(R Z5811 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2212 u44 44),Z7286,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3506⟩,⟨⟨(R u65 Z418 65),(R Z5394 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1530 126),Z6714,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),Z7572,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩,⟨⟨Z683,(R Z5552 u112 112),Z683,Z683⟩,⟨(R Z1759 u100 100),Z6857,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7776,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4380⟩,⟨⟨(R u84 Z1009 84),(R (R Z5669 u100 100) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1961,(R Z6995 u92 92),Z1961,Z1961⟩,(R u57 Z3034 57),(R Z4622 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5245,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1339,(R Z5845 u112 112),Z1339,Z1339⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z7355 u92 92),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3575⟩,⟨⟨Z476,Z5438,Z476,Z476⟩,⟨Z1584,(R Z6749 u80 80),Z1584,Z1584⟩,⟨Z2605,Z7610,Z2605,Z2605⟩,Z3824⟩,⟨⟨(R u71 Z751 71),(R Z5593 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1814 u100 100),Z6888,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 Z2803 126),Z4456⟩,⟨⟨Z1072,(R Z5693 u100 100),Z1072,Z1072⟩,⟨(R u71 Z2013 71),Z7063,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3204 126),Z4676⟩⟩,⟨⟨⟨Z267,(R Z5292 u112 112),Z267,Z267⟩,⟨Z1381,(R Z6062 u92 92),Z1381,Z1381⟩,⟨(R Z2346 u125 125),(R (R Z7424 u80 80) u92 92),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3633⟩,⟨⟨(R u76 Z522 76),(R Z5478 u120 120),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1634,(R Z6779 u80 80),Z1634,Z1634⟩,⟨Z2638,Z7680,Z2638,Z2638⟩,Z3875⟩,⟨⟨Z864,(R Z5618 u112 112),Z864,Z864⟩,⟨(R Z1844 u44 44),Z6918,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R Z2874 u120 120),(R (R Z4502 u100 100) u120 120)⟩,⟨⟨Z1123,(R Z5732 u112 112),Z1123,Z1123⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),Z7152,(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,(R u64 (R u62 Z3276 62) 64),(R Z4963 u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5345 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1447,Z6526,Z1447,Z1447⟩,⟨(R u127 Z2444 127),(R Z7466 u80 80),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3708⟩,⟨⟨Z631,(R Z5514 u112 112),Z631,Z631⟩,⟨(R u65 Z1703 65),Z6824,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,(R Z7748 u92 92),Z2669,Z2669⟩,(R Z4322 u100 100)⟩,⟨⟨Z917,Z5648,Z917,Z917⟩,⟨Z1921,Z6953,Z1921,Z1921⟩,(R u121 Z2956 121),Z4566⟩,⟨⟨Z1182,(R Z5776 u120 120),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z7225,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3422,(R Z5000 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5015,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1232 u72 72) u120 120),(R Z5789 u112 112),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7252 u92 92),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3446⟩,⟨⟨(R u8 (R u7 Z338 7) 8),(R Z5354 u100 100),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6558 u92 92),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u64 Z2464 64),(R Z7478 u80 80),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3716⟩,⟨⟨Z647,(R Z5524 u100 100),Z647,Z647⟩,⟨Z1724,(R Z6841 u92 92),Z1724,Z1724⟩,⟨Z2678,(R Z7754 u92 92),Z2678,Z2678⟩,Z4336⟩,⟨⟨(R u84 Z947 84),(R Z5657 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1928,Z6965,Z1928,Z1928⟩,(R (R u121 Z2964 121) u125 125),(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5054 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1302,(R Z5821 u112 112),Z1302,Z1302⟩,⟨(R u108 Z2220 108),(R Z7301 u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3527⟩,⟨⟨(R u65 Z428 65),(R Z5401 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),(R Z6721 u92 92),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2551 121),(R Z7589 u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3782⟩,⟨⟨(R Z699 u80 80),(R (R Z5569 u112 112) u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1765,Z6864,Z1765,Z1765⟩,⟨Z2752,Z7800,Z2752,Z2752⟩,Z4408⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R Z5678 u100 100),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1968,Z7011,Z1968,Z1968⟩,(R u127 (R u121 Z3056 121) 127),(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5255 u100 100) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1347,Z5855,Z1347,Z1347⟩,⟨(R (R Z2316 u46 46) u61 61),Z7364,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3591⟩,⟨⟨(R u76 Z481 76),(R (R Z5447 u100 100) u112 112),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u127 Z1592 127),Z6757,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2612,Z7626,Z2612,Z2612⟩,Z3837⟩,⟨⟨(R u1 Z823 1),Z5604,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,Z6895,Z1821,Z1821⟩,(R u126 Z2818 126),(R Z4470 u100 100)⟩,⟨⟨Z1077,(R (R Z5699 u100 100) u120 120),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z7077 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3209 126),(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5301,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1390 u92 92),Z6270,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2391 126),(R Z7441 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3654⟩,⟨⟨Z538,(R Z5490 u112 112),Z538,Z538⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z6786 u80 80),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨Z2648,(R Z7695 u92 92),Z2648,Z2648⟩,(R Z4096 u112 112)⟩,⟨⟨Z897,(R Z5629 u120 120),Z897,Z897⟩,⟨Z1898,Z6923,Z1898,Z1898⟩,(R u57 Z2940 57),(R Z4528 u112 112)⟩,⟨⟨Z1128,Z5741,Z1128,Z1128⟩,⟨(R u57 Z2086 57),(R Z7191 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3317,(R Z4979 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5026 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),(R Z5798 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2173 108),Z7266,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3470⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R Z5370 u120 120),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1487,Z6642,Z1487,Z1487⟩,⟨(R u57 Z2509 57),Z7498,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩,⟨⟨Z652,(R Z5528 u100 100),Z652,Z652⟩,⟨Z1743,(R Z6846 u92 92),Z1743,Z1743⟩,⟨(R u84 Z2696 84),(R Z7761 u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4348⟩,⟨⟨(R u84 Z997 84),(R Z5661 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6974,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5220,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5835 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2225 108),Z7329,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3563⟩,⟨⟨Z440,(R Z5424 u112 112),Z440,Z440⟩,⟨(R u126 Z1546 126),Z6726,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7594 u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3787⟩,⟨⟨Z703,(R Z5584 u120 120),Z703,Z703⟩,⟨(R (R Z1788 u3 3) u39 39),Z6873,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2761,Z7810,Z2761,Z2761⟩,(R Z4422 u100 100)⟩,⟨⟨Z1032,(R (R Z5684 u100 100) u120 120),Z1032,Z1032⟩,⟨Z1973,Z7029,Z1973,Z1973⟩,(R u121 Z3060 121),(R Z4658 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5274 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1351,(R Z5863 u120 120),Z1351,Z1351⟩,⟨Z2325,Z7383,Z2325,Z2325⟩,Z3596⟩,⟨⟨Z485,Z5462,Z485,Z485⟩,⟨Z1600,(R Z6764 u80 80),Z1600,Z1600⟩,⟨Z2623,(R Z7649 u92 92),Z2623,Z2623⟩,Z3854⟩,⟨⟨(R u65 Z847 65),Z5609,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,Z6900,Z1828,Z1828⟩,(R (R (R Z2851 u23 23) u39 39) u63 63),(R Z4482 u100 100)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z5705 u100 100) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2042,Z7112,Z2042,Z2042⟩,(R u127 Z3256 127),Z4716⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5320 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1398,(R Z6342 u80 80),Z1398,Z1398⟩,⟨Z2401,(R (R Z7448 u80 80) u92 92),Z2401,Z2401⟩,Z3671⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5497,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u65 Z1689 65),(R Z6792 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,(R Z7735 u92 92),Z2662,Z2662⟩,Z4216⟩,⟨⟨(R u84 Z904 84),(R Z5634 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1903,Z6927,Z1903,Z1903⟩,(R u57 Z2947 57),(R Z4544 u120 120)⟩,⟨⟨(R u71 Z1165 71),(R Z5758 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R Z7199 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3331,(R Z4988 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5036 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1271 121),Z5805,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2202,Z7278,Z2202,Z2202⟩,Z3501⟩,⟨⟨(R u1 Z392 1),(R Z5383 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1497 u125 125),Z6702,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2535 121),(R Z7529 u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩,⟨⟨Z663,Z5540,Z663,Z663⟩,⟨Z1756,Z6850,Z1756,Z1756⟩,⟨Z2719,Z7770,Z2719,Z2719⟩,(R Z4360 u120 120)⟩,⟨⟨(R u84 Z1003 84),(R Z5666 u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1955,Z6987,Z1955,Z1955⟩,(R u57 Z3022 57),Z4602⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5240 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1336 u92 92),(R Z5841 u112 112),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2241,Z7347,Z2241,Z2241⟩,Z3569⟩,⟨⟨(R u76 Z469 76),Z5435,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R (R Z1578 u15 15) u23 23) u63 63),(R Z6733 u80 80),(R (R (R Z1578 u15 15) u23 23) u63 63),(R (R (R Z1578 u15 15) u23 23) u63 63)⟩,⟨Z2593,Z7600,Z2593,Z2593⟩,Z3806⟩,⟨⟨(R u71 Z746 71),(R Z5590 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1805,Z6884,Z1805,Z1805⟩,⟨(R Z2769 u125 125),Z7824,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4442 u112 112)⟩,⟨⟨Z1056,(R (R Z5689 u100 100) u112 112),Z1056,Z1056⟩,⟨(R u71 Z2007 71),Z7060,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3095 u44 44) u58 58),(R Z4666 u112 112)⟩⟩,⟨⟨⟨Z247,(R Z5285 u112 112),Z247,Z247⟩,⟨Z1367,(R Z5990 u92 92),Z1367,Z1367⟩,⟨(R Z2342 u125 125),(R Z7417 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3611⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5471,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u64 Z1624 64),Z6772,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2634,Z7668,Z2634,Z2634⟩,Z3862⟩,⟨⟨(R u65 Z854 65),(R Z5614 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,Z6911,Z1837,Z1837⟩,(R u127 Z2866 127),(R Z4492 u100 100)⟩,⟨⟨Z1114,(R Z5722 u120 120),Z1114,Z1114⟩,⟨(R u8 Z2048 8),(R Z7132 u92 92),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z4934 u120 120)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5340 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z6494 u92 92),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u127 Z2439 127),(R Z7461 u80 80),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3677⟩,⟨⟨Z609,(R Z5506 u120 120),Z609,Z609⟩,⟨(R u65 Z1698 65),Z6812,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R Z7742 u92 92),Z2666,Z2666⟩,Z4248⟩,⟨⟨Z909,Z5641,Z909,Z909⟩,⟨Z1914,(R Z6939 u80 80),Z1914,Z1914⟩,(R u121 Z2952 121),Z4560⟩,⟨⟨(R u71 Z1172 71),(R Z5770 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z7220,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3412,(R (R Z4995 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5044 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1279 121),(R Z5814 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2213 u44 44),(R (R Z7297 u80 80) u92 92),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3517⟩,⟨⟨(R u65 Z421 65),(R Z5397 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1533 126),Z6715,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2544 121),Z7575,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3775⟩,⟨⟨Z684,(R Z5556 u120 120),Z684,Z684⟩,⟨(R Z1760 u100 100),Z6858,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7777,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4388⟩,⟨⟨(R u84 Z1012 84),(R Z5670 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1962,(R Z6996 u92 92),Z1962,Z1962⟩,(R u127 (R u121 Z3045 121) 127),(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5247 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1340 u92 92),(R (R Z5847 u112 112) u120 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7356 u92 92),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3581⟩,⟨⟨(R u76 Z477 76),(R Z5440 u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1585,Z6751,Z1585,Z1585⟩,⟨Z2607,Z7613,Z2607,Z2607⟩,Z3825⟩,⟨⟨Z774,(R (R Z5595 u100 100) u120 120),Z774,Z774⟩,⟨(R Z1815 u100 100),Z6890,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u126 Z2806 126),(R Z4458 u120 120)⟩,⟨⟨Z1073,(R Z5694 u100 100),Z1073,Z1073⟩,⟨(R u71 Z2016 71),(R (R Z7072 u80 80) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3205 126),(R Z4682 u120 120)⟩⟩,⟨⟨⟨Z290,(R Z5293 u112 112),Z290,Z290⟩,⟨Z1384,Z6090,Z1384,Z1384⟩,⟨(R Z2347 u125 125),(R Z7428 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3644⟩,⟨⟨(R u76 Z525 76),Z5479,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z6780 u80 80),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2640,(R Z7690 u92 92),Z2640,Z2640⟩,Z3881⟩,⟨⟨Z882,(R Z5622 u120 120),Z882,Z882⟩,⟨Z1871,Z6919,Z1871,Z1871⟩,(R u64 Z2883 64),(R (R Z4504 u100 100) u120 120)⟩,⟨⟨Z1124,(R Z5734 u112 112),Z1124,Z1124⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),Z7158,(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,(R u64 (R u62 Z3277 62) 64),Z4964⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),Z5348,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1459,(R Z6538 u92 92),Z1459,Z1459⟩,⟨(R u127 Z2446 127),(R Z7468 u80 80),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3710⟩,⟨⟨Z635,(R Z5518 u120 120),Z635,Z635⟩,⟨(R u65 Z1704 65),(R Z6829 u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2671,(R Z7749 u92 92),Z2671,Z2671⟩,Z4328⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5650 u120 120),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1922,Z6954,Z1922,Z1922⟩,(R u121 Z2957 121),Z4568⟩,⟨⟨Z1197,Z5777,Z1197,Z1197⟩,⟨(R u121 Z2128 121),Z7235,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3425,(R Z5005 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5018 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1235,(R Z5793 u120 120),Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),Z7259,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3447⟩,⟨⟨(R u8 (R u7 Z339 7) 8),(R (R Z5356 u100 100) u112 112),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6562 u92 92),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u64 Z2474 64),(R Z7480 u80 80),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3718⟩,⟨⟨Z649,(R (R Z5525 u100 100) u112 112),Z649,Z649⟩,⟨Z1726,(R Z6842 u92 92),Z1726,Z1726⟩,⟨Z2680,(R Z7756 u92 92),Z2680,Z2680⟩,(R Z4342 u112 112)⟩,⟨⟨(R u84 Z948 84),(R Z5658 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1931,Z6968,Z1931,Z1931⟩,(R u126 (R u121 Z2992 121) 126),(R Z4580 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5205 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5825 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2222 108),(R Z7302 u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3530⟩,⟨⟨(R u65 Z430 65),(R Z5405 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1542 126),Z6723,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2556,(R Z7590 u92 92),Z2556,Z2556⟩,Z3783⟩,⟨⟨(R Z700 u80 80),(R Z5570 u112 112),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1768,Z6866,Z1768,Z1768⟩,⟨Z2755,Z7801,Z2755,Z2755⟩,(R Z4412 u120 120)⟩,⟨⟨(R (R u84 Z1021 84) u92 92),(R (R Z5680 u100 100) u112 112),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1969,Z7014,Z1969,Z1969⟩,(R u127 (R u121 Z3057 121) 127),(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5265 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1348,(R Z5857 u120 120),Z1348,Z1348⟩,⟨(R (R Z2318 u46 46) u61 61),Z7372,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3593⟩,⟨⟨(R u76 Z482 76),(R (R Z5451 u100 100) u120 120),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u127 Z1595 127),Z6758,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2613,Z7637,Z2613,Z2613⟩,Z3839⟩,⟨⟨(R u65 Z840 65),(R Z5605 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,Z6896,Z1822,Z1822⟩,(R Z2821 u120 120),(R Z4474 u100 100)⟩,⟨⟨Z1079,(R Z5700 u100 100),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R Z7085 u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z5304 u120 120),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1391 u92 92),Z6286,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2393 126),(R (R Z7445 u80 80) u92 92),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3656⟩,⟨⟨Z545,(R (R Z5491 u112 112) u120 120),Z545,Z545⟩,⟨Z1659,(R Z6787 u80 80),Z1659,Z1659⟩,⟨Z2651,Z7705,Z2651,Z2651⟩,Z4116⟩,⟨⟨Z899,Z5630,Z899,Z899⟩,⟨Z1899,Z6924,Z1899,Z1899⟩,(R u57 Z2941 57),Z4530⟩,⟨⟨(R u71 Z1158 71),(R Z5750 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R (R Z7192 u80 80) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5027,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1265 121),(R (R Z5799 u112 112) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2177 108),Z7267,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3491⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R Z5375 u112 112),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1490,Z6646,Z1490,Z1490⟩,⟨(R u57 Z2512 57),Z7506,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3735⟩,⟨⟨Z653,(R (R Z5529 u100 100) u120 120),Z653,Z653⟩,⟨Z1744,(R Z6847 u92 92),Z1744,Z1744⟩,⟨(R u84 Z2701 84),(R Z7762 u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4350⟩,⟨⟨(R u84 Z999 84),(R Z5663 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6975,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3018,(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5232 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1319,(R Z5838 u112 112),Z1319,Z1319⟩,⟨Z2226,Z7337,Z2226,Z2226⟩,Z3564⟩,⟨⟨Z459,(R Z5428 u120 120),Z459,Z459⟩,⟨Z1553,Z6728,Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7595 u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R Z704 u80 80),(R Z5587 u100 100),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1791 u3 3) u39 39),Z6875,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2764,Z7815,Z2764,Z2764⟩,Z4428⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5685 u100 100),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1974,Z7037,Z1974,Z1974⟩,Z3071,(R Z4660 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5278 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1358,Z5864,Z1358,Z1358⟩,⟨Z2332,Z7390,Z2332,Z2332⟩,Z3606⟩,⟨⟨Z486,(R Z5466 u112 112),Z486,Z486⟩,⟨Z1606,Z6767,Z1606,Z1606⟩,⟨Z2626,(R Z7650 u92 92),Z2626,Z2626⟩,Z3858⟩,⟨⟨(R u65 Z849 65),(R Z5610 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,Z6901,Z1830,Z1830⟩,(R u127 Z2862 127),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5710 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u8 Z2043 8),(R Z7129 u92 92),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u127 Z3257 127),(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5322,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1401,(R Z6362 u92 92),Z1401,Z1401⟩,⟨Z2402,(R (R Z7450 u80 80) u92 92),Z2402,Z2402⟩,Z3672⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5500 u120 120),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u65 Z1692 65),(R Z6808 u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,(R Z7736 u92 92),Z2663,Z2663⟩,Z4224⟩,⟨⟨(R u84 Z905 84),(R (R Z5635 u112 112) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1905,Z6930,Z1905,Z1905⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4548⟩,⟨⟨(R u71 Z1167 71),(R Z5765 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z7209,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3337,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5037 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1274 121),(R Z5808 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,Z7281,Z2207,Z2207⟩,Z3503⟩,⟨⟨(R u1 Z398 1),(R Z5387 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1498 u125 125),Z6710,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2538 121),Z7533,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3757⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5544 u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1757,Z6851,Z1757,Z1757⟩,⟨Z2735,Z7771,Z2735,Z2735⟩,Z4364⟩,⟨⟨(R u84 Z1006 84),(R Z5667 u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1957,(R Z6993 u92 92),Z1957,Z1957⟩,(R u57 Z3032 57),(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5243,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1337 u92 92),(R Z5843 u112 112),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u108 Z2271 108),Z7350,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3570⟩,⟨⟨(R u76 Z470 76),(R Z5436 u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1580,(R Z6738 u92 92),Z1580,Z1580⟩,⟨Z2596,Z7605,Z2596,Z2596⟩,Z3809⟩,⟨⟨(R u71 Z748 71),(R (R Z5591 u100 100) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1808,(R Z6886 u80 80),Z1808,Z1808⟩,⟨(R Z2770 u125 125),Z7825,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4444 u112 112)⟩,⟨⟨Z1058,(R (R (R Z5690 u100 100) u112 112) u120 120),Z1058,Z1058⟩,⟨(R u71 Z2010 71),Z7061,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u108 Z3105 108),(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u8 Z261 8),(R Z5289 u120 120),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1378,Z6006,Z1378,Z1378⟩,⟨(R Z2344 u125 125),(R Z7418 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3613⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5474 u112 112),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u64 Z1625 64),Z6773,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2635,Z7673,Z2635,Z2635⟩,Z3866⟩,⟨⟨(R u65 Z856 65),Z5615,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1839 u44 44),Z6912,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u127 Z2868 127),(R Z4494 u100 100)⟩,⟨⟨Z1116,Z5723,Z1116,Z1116⟩,⟨(R u8 Z2049 8),Z7139,(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4959 u112 112)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5342,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1419 u12 12) u20 20),Z6514,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u127 Z2441 127),(R Z7462 u80 80),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3679⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5509 u100 100),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u65 Z1700 65),Z6813,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R Z7743 u92 92),Z2667,Z2667⟩,(R Z4304 u120 120)⟩,⟨⟨Z910,(R Z5644 u120 120),Z910,Z910⟩,⟨Z1919,(R Z6940 u80 80),Z1919,Z1919⟩,(R u121 Z2953 121),(R Z4562 u112 112)⟩,⟨⟨(R u71 Z1174 71),(R (R Z5771 u112 112) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z7221,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3413,(R Z4996 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5045,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1280 121),(R Z5817 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2214 u44 44),(R Z7298 u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3519⟩,⟨⟨(R u65 Z422 65),(R Z5398 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1535 126),(R Z6716 u80 80),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2547 121),(R Z7578 u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3776⟩,⟨⟨Z685,Z5557,Z685,Z685⟩,⟨(R Z1761 u100 100),Z6860,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7782,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4392⟩,⟨⟨(R u84 Z1015 84),(R Z5672 u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1963,(R Z6998 u92 92),Z1963,Z1963⟩,(R u121 Z3046 121),Z4626⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5248 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,(R Z5848 u112 112),Z1341,Z1341⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z7357 u92 92),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,Z3585⟩,⟨⟨(R u76 Z478 76),Z5441,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u127 Z1586 127),Z6752,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2608,Z7616,Z2608,Z2608⟩,Z3830⟩,⟨⟨(R (R Z781 u12 12) u15 15),(R Z5596 u100 100),(R (R Z781 u12 12) u15 15),(R (R Z781 u12 12) u15 15)⟩,⟨(R Z1816 u100 100),(R Z6891 u92 92),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u126 Z2807 126),(R Z4460 u120 120)⟩,⟨⟨Z1074,(R (R Z5695 u100 100) u120 120),Z1074,Z1074⟩,⟨(R u71 Z2018 71),(R Z7074 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3206 126),(R Z4684 u120 120)⟩⟩,⟨⟨⟨Z291,(R Z5294 u112 112),Z291,Z291⟩,⟨Z1386,(R Z6130 u92 92),Z1386,Z1386⟩,⟨(R u126 Z2380 126),(R Z7431 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3649⟩,⟨⟨(R u76 Z526 76),(R Z5485 u120 120),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z6781 u80 80),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨Z2643,(R Z7691 u92 92),Z2643,Z2643⟩,Z4056⟩,⟨⟨(R Z885 u20 20),Z5623,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1876,Z6920,Z1876,Z1876⟩,(R u64 Z2886 64),Z4514⟩,⟨⟨Z1125,(R (R Z5735 u112 112) u120 120),Z1125,Z1125⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120),Z7162,(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120)⟩,(R u64 (R u62 Z3278 62) 64),(R Z4972 u112 112)⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R Z5349 u120 120),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1461,(R Z6542 u92 92),Z1461,Z1461⟩,⟨(R Z2449 u112 112),(R Z7469 u80 80),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3712⟩,⟨⟨Z638,Z5519,Z638,Z638⟩,⟨Z1706,Z6833,Z1706,Z1706⟩,⟨Z2672,(R Z7751 u92 92),Z2672,Z2672⟩,Z4330⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5653 u100 100),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1923,Z6959,Z1923,Z1923⟩,(R u121 Z2961 121),Z4570⟩,⟨⟨(R u8 Z1198 8),(R Z5780 u120 120),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨Z2131,Z7242,Z2131,Z2131⟩,Z3427,Z5006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23046 ok23046)
