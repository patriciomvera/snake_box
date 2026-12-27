import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s32497 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 7305793440084505690132) (lf 57349)) (node (lf 12013854883) (lf 837755296490422296) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 8043600165833586163756) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407546245323) (lf 1103483073708097556) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 80999653353768227677749252) (lf 864776894657298443) (lf 828747000140202010) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1035933474257109016) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 117653516124212) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007269) (lf 828750301493657632) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 117653515960331) (lf 8781559997477323096102) (lf 14161191059)) (node (lf 1387137825643986964) (lf 7896026204447548293148) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510330785941) (lf 8634103147273783115830) (lf 121510330785941) (lf 121510330785941)) (node (lf 3490073) (lf 1071967771116290122) (lf 3490073) (lf 3490073))) (node (node (lf 8043618172539877081226) (lf 117653516124167) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 837769590141796392) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 1053954470104891464) (lf 14832803997) (lf 14832803997)) (node (lf 3522881) (lf 7305739392490930634764) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204363) (lf 3383707) (lf 7453205264187376533526) (lf 1204363)) (node (lf 1026915284114751620) (lf 117653515862040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687948871) (lf 954857684640268332) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941677) (lf 792710509358350348) (lf 1941677) (lf 1941677))) (node (node (lf 7527046286980976582794) (lf 1053928084040663068) (lf 7453313356075991760928) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 1053958868151468056) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 1117009263874179124) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 792724803009511462) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670533) (lf 918834388870463542) (lf 7453340386469849055280) (lf 117108525670533)) (node (lf 101717107957911) (lf 954848888547246108) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 1116994970222919738) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293473) (lf 7453151215494289850380) (lf 3293473) (lf 3293473))) (node (node (lf 121506840682645) (lf 1026932871938015243) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691372703) (lf 954868679756480552) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 1117012562409111624) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 6124994653782087483412) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 100064618266648) (lf 7453313350578433622038) (lf 10000375941)) (node (lf 31339370061861) (lf 112155286732824) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663051) (lf 9150566939844758159404) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 882786899952435220) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302663) (lf 128652189450280) (lf 7453277329477995986980) (lf 1302663)) (node (lf 26941055115281) (lf 918820090991149084) (lf 26941055115281) (lf 26941055115281)) (node (lf 1513254010252492816) (lf 864791188845625398) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 991297) (lf 882802293115224112) (lf 991297) (lf 991297))) (node (node (lf 963870385950048390) (lf 918836587893719098) (lf 7969930296323065118788) (lf 963870385950048390)) (node (lf 66524279136309) (lf 9150539909450900865052) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 7896125303430559924288) (lf 66526426882121) (lf 66526426882121)) (node (lf 3375405) (lf 6272586616372495335436) (lf 3375405) (lf 3375405))) (node (node (lf 4228112407) (lf 1117009265149542484) (lf 4228112407) (lf 4228112407)) (node (lf 4362543153) (lf 1035940071326973992) (lf 4362543153) (lf 4362543153)) (node (lf 15369789605) (lf 8486466160781729382484) (lf 15369789605) (lf 15369789605)) (node (lf 3391835) (lf 7231844334202947633172) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79174032212100) (lf 119856096296984) (lf 7231844337501482516506) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 1035927976698888216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 864793387331960884) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 891795198718820374) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 1026915279751708683) (lf 7453250308979743342630) (lf 11879456909)) (node (lf 3959857203) (lf 837755296490618908) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 1116992771199664182) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 972881982244192318) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 954868683179196480) (lf 1269787) (lf 1269787)) (node (lf 66524279021593) (lf 94562832187432) (lf 66524279021593) (lf 66524279021593)) (node (lf 1558295504352788506) (lf 9150548936441364922432) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522869) (lf 6272631652368769122316) (lf 3522869) (lf 3522869))) (node (node (lf 10805829789) (lf 1035953265466703883) (lf 10805829789) (lf 10805829789)) (node (lf 5570617411) (lf 819749693805723692) (lf 5570617411) (lf 5570617411)) (node (lf 16040911015) (lf 9150639022727563657306) (lf 16040911015) (lf 16040911015)) (node (lf 3359079) (lf 7231871355800711905300) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 155659) (lf 3539315) (lf 882786897133862932) (lf 155659)) (node (lf 8338730055520019054755) (lf 1026906483658555416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 837764093523214380) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407411765419) (lf 1103472078994309146) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000834017453136196747268) (lf 918820095219302428) (lf 7674755346455666966554) (lf 81000834017453136196747268)) (node (lf 792728653582860428) (lf 116553870278680) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8117504253868195217548) (lf 128649974579252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147479) (lf 909815094786474016) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 125351036878859) (lf 7969786166841337839658) (lf 12013756563)) (node (lf 34638441930775) (lf 7084387479601361141788) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002018649834406084) (lf 9150639002936354357302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277083) (lf 118756383375448) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 119856096297032) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816283967642) (lf 954863182198259752) (lf 102816283967642) (lf 102816283967642)) (node (lf 1576312102153994270) (lf 1026937269984591944) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3227975) (lf 8781478918390379118604) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 117656804573195) (lf 7231862349700968775702) (lf 1597587)) (node (lf 56628540153895) (lf 128649974317080) (lf 56628540153895) (lf 56628540153895)) (node (lf 963883583311200390) (lf 1035922479140896812) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 891789701160681484) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 94567328481320) (lf 7969876233336327274528) (lf 385041)) (node (lf 11879702699) (lf 1035945568885194776) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 1053959967663112244) (lf 14027448523) (lf 14027448523)) (node (lf 16712130745) (lf 891803994811842598) (lf 16712130745) (lf 16712130745))) (node (node (lf 116558232961156) (lf 981884780365135883) (lf 7969849224932702535736) (lf 116558232961156)) (node (lf 135802102669463) (lf 1035913683047874588) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 9150611983537613340730) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227943) (lf 8781316788803793485836) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489084564) (lf 1117004865827602443) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015911309487) (lf 1053947873035026472) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789635) (lf 1053968763756265544) (lf 15369789635) (lf 15369789635)) (node (lf 3244369) (lf 7453160227091591118868) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 9060286488) (lf 7453340372176197894166) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 125351036878872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 9150638997438796218412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040960177) (lf 972858892500008980) (lf 16040960177) (lf 16040960177))) (node (node (lf 1695903) (lf 819749699509993516) (lf 7453313358275015016484) (lf 1695903)) (node (lf 11215908654132681342992) (lf 1053928081825529884) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712333) (lf 8043645207327418089526) (lf 1712333) (lf 1712333)) (node (lf 3285391) (lf 972874285662797872) (lf 3285391) (lf 3285391))) (node (node (lf 31337759301653) (lf 981886979388424203) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772715033) (lf 8634040082585348653084) (lf 31339772715033) (lf 31339772715033)) (node (lf 48933972287513) (lf 8633995066380284166208) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522861) (lf 7453178237092054122508) (lf 3522861) (lf 3522861))) (node (node (lf 10805829783) (lf 1026938369496236043) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 1026937269984591912) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369543845) (lf 8634103163766457532500) (lf 15369543845) (lf 15369543845)) (node (lf 3539291) (lf 7969714097152671875092) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1138699) (lf 136347495104523) (lf 7969714100451206758426) (lf 1138699)) (node (lf 24741897609229) (lf 102259413696536) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104516) (lf 1053944574500094004) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023669) (lf 720660611901685786) (lf 2023669) (lf 2023669))) (node (node (lf 14026940553) (lf 1116987273641295883) (lf 7231952430489609371686) (lf 14026940553)) (node (lf 3959840787) (lf 954848888547082268) (lf 3959840787) (lf 3959840787)) (node (lf 14430134419) (lf 9150503894947532996662) (lf 14430134419) (lf 14430134419)) (node (lf 3293455) (lf 936856483760046148) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 981890277923356683) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136352328261814) (lf 1116987273641295912) (lf 136352328261814) (lf 136352328261814)) (node (lf 120960977617050) (lf 9150566950839874437184) (lf 120960977617050) (lf 120960977617050)) (node (lf 3473719) (lf 7453223273088327909388) (lf 3473719) (lf 3473719))) (node (node (lf 12953329821) (lf 1053968763756265483) (lf 12953329821) (lf 12953329821)) (node (lf 14161584323) (lf 918828887084269612) (lf 14161584323) (lf 14161584323)) (node (lf 1892581) (lf 134700107628564) (lf 1892581) (lf 1892581)) (node (lf 3539303) (lf 7969741118750436147220) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 7969903248337021779988) (lf 1106053)) (node (lf 55528357437477) (lf 94560953106456) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026932878448541828) (lf 7822284272944942678060) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1062978719843958954) (lf 1103483074781839396) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 112710479126669) (lf 963856087935844363) (lf 6789149504627947126816) (lf 112710479126669)) (node (lf 1062946280693858444) (lf 128649974579224) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898083468) (lf 1035940071326974004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986667575) (lf 765702105733611556) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122323) (lf 128652189450292) (lf 7453376411968333201450) (lf 46732801122323)) (node (lf 65424633159703) (lf 7527136358968959959068) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834291348) (lf 8633941019886220738618) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3440925) (lf 6051198665889813790732) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305635340) (lf 126450682888203) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576148527) (lf 1053942375476805672) (lf 34638576148527) (lf 34638576148527)) (node (lf 14564335777) (lf 981902372551442504) (lf 14564335777) (lf 14564335777)) (node (lf 3408201) (lf 7969885229540465754124) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409392645) (lf 85771235328024) (lf 7453232285785140805654) (lf 1409392645)) (node (lf 819750800901554310) (lf 94562832187416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466157489704943750) (lf 7896161321232462676012) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943847) (lf 693635715602530324) (lf 16040943847) (lf 16040943847))) (node (node (lf 1187979) (lf 102263909990440) (lf 6789149506826970382372) (lf 1187979)) (node (lf 11745452199) (lf 1117018059967332376) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 1053967664244621364) (lf 16040714443) (lf 16040714443)) (node (lf 2007261) (lf 792727002032767018) (lf 2007261) (lf 2007261))) (node (node (lf 47830836387863) (lf 1053942377423388726) (lf 891813887597920312) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 8486421093999130017820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270019068054) (lf 954868679756546112) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3408169) (lf 6493929530858903093260) (lf 3408169) (lf 3408169))) (node (node (lf 1302559) (lf 963886877818667092) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 117653516124200) (lf 12819292335) (lf 12819292335)) (node (lf 8634112179769926238370) (lf 9150539935839179931724) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424597) (lf 6789095454835348815892) (lf 3424597) (lf 3424597)))) (node (node (node (lf 319495) (lf 112159514787864) (lf 7969885235038023893014) (lf 319495)) (node (lf 102816082665643) (lf 837769590141796376) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416439491) (lf 918834384642424884) (lf 120410416439491) (lf 120410416439491)) (node (lf 1941713) (lf 720658412878430230) (lf 1941713) (lf 1941713))) (node (node (lf 2214731789) (lf 94567328710700) (lf 7305793448880598712356) (lf 2214731789)) (node (lf 12953460911) (lf 7084324429206577840156) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 9150449851752004452406) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 936849886690279480) (lf 3514795) (lf 3514795))) (node (node (lf 48932092846103) (lf 1035930175722176523) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953542169) (lf 8634103132980131954716) (lf 35737953542169) (lf 35737953542169)) (node (lf 136903762043093) (lf 8412670166292385923136) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260721) (lf 6272613637970259607564) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 1117010363385823243) (lf 12819095703) (lf 12819095703)) (node (lf 106115624272032) (lf 981902372551442472) (lf 106115624272032) (lf 106115624272032)) (node (lf 13208400242012121219142) (lf 9150639019429028773972) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342687) (lf 6789140490831622602772) (lf 3342687) (lf 3342687)))) (node (node (node (lf 614411) (lf 774704907143184412) (lf 7453232287984164061210) (lf 614411)) (node (lf 11068262641749675245580) (lf 1035930175722176536) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1495239061920055308) (lf 963875879145439284) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023651) (lf 882790198487318554) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252833928) (lf 102263909990452) (lf 7969822193439333613606) (lf 7674638256168252833928)) (node (lf 12550824099) (lf 1035913683047710748) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 8634031089679745056822) (lf 1744981) (lf 1744981)) (node (lf 3227925) (lf 909835985507401798) (lf 3227925) (lf 3227925))) (node (node (lf 120407060603027) (lf 1035933474257109003) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 4832264232) (lf 1531963) (lf 1531963)) (node (lf 1810651) (lf 8634112159970596012096) (lf 1810651) (lf 1810651)) (node (lf 3440955) (lf 7453232280287582666764) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 1117019160754192486) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 1035922479140732972) (lf 15235342531) (lf 15235342531)) (node (lf 16644882660) (lf 134702523547704) (lf 16644882660) (lf 16644882660)) (node (lf 3457387) (lf 7674638249566820237332) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 7453178242589612261398) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 105557411561496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 8486367059599694495788) (lf 1630279) (lf 1630279)) (node (lf 15906726093) (lf 693631317556019212) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552966797) (lf 1026906483658555403) (lf 7305703374689027883040) (lf 112711552966797)) (node (lf 4228259887) (lf 1117004865827602456) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 981901273039798324) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 891802895300214820) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801187861) (lf 837769595577647158) (lf 7453313364872084783152) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 8486367050803601473564) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106488855) (lf 981886979388538938) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178785) (lf 6789068428839538032652) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397517) (lf 963882479503720524) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405495) (lf 963872580610506792) (lf 106115691405495) (lf 106115691405495)) (node (lf 14497218720) (lf 1117010363385823304) (lf 14497218720) (lf 14497218720)) (node (lf 3195211) (lf 8781559983183671934988) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 94560952975371) (lf 7305703369191469744150) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 100059182432280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 8412679162496524402732) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958119) (lf 765693309640589332) (lf 1958119) (lf 1958119))) (node (node (lf 1695889) (lf 4832165899) (lf 7231889378995314442276) (lf 1695889)) (node (lf 16040452263) (lf 819740897712603164) (lf 16040452263) (lf 16040452263)) (node (lf 44535388905489) (lf 1117021358502264884) (lf 44535388905489) (lf 44535388905489)) (node (lf 2015470) (lf 909820592344612906) (lf 2015470) (lf 2015470))) (node (node (lf 84023517546408279848181766) (lf 1116992772475125814) (lf 1071957873766678584) (lf 84023517546408279848181766)) (node (lf 1515577) (lf 8043735265026314502172) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1035933474257174592) (lf 1777753) (lf 1777753)) (node (lf 3244331) (lf 7674521151578461880332) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 1035944469373550603) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 136347495497768) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 8486529206778466173004) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359063) (lf 7674539170375017906196) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 117656804573208) (lf 8781559988681230073878) (lf 1368199)) (node (lf 6862972516324592599178) (lf 954863182198259736) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478226456714) (lf 1026920777309929524) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130857723101360) (lf 792716006916489238) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 5436088337) (lf 954857688331354156) (lf 7674755351953225105444) (lf 5436088337)) (node (lf 12953460881) (lf 7895981168451274506268) (lf 12953460881) (lf 12953460881)) (node (lf 5704933395) (lf 981884780365283382) (lf 5704933395) (lf 5704933395)) (node (lf 3244301) (lf 882809989696618558) (lf 3244301) (lf 3244301))) (node (node (lf 48932092911641) (lf 1116994971498381370) (lf 48932092911641) (lf 48932092911641)) (node (lf 66524279119897) (lf 9150638988642703196188) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 8043744292016778559552) (lf 1794139) (lf 1794139)) (node (lf 3391797) (lf 7453205258689818394636) (lf 3391797) (lf 3391797))) (node (node (lf 87045020344130017658339344) (lf 1053962168901124186) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1597507) (lf 1117012562409111592) (lf 1597507) (lf 1597507)) (node (lf 16040911075) (lf 9150621006130030886998) (lf 16040911075) (lf 16040911075)) (node (lf 3424613) (lf 7674584206371291693076) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1663115) (lf 819740897712504843) (lf 7453277323980437848090) (lf 1663115)) (node (lf 97318390292645) (lf 918839882200645656) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 1053947873035026484) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859763) (lf 972862191034892314) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 9060286516) (lf 7453367402570055188518) (lf 1812127763)) (node (lf 31339638464533) (lf 7084369465202851627036) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531272257522515988) (lf 8634040096878999814198) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277079) (lf 1071965572093034566) (lf 3277079) (lf 3277079))) (node (node (lf 6862900449933387776138) (lf 112159246352456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814563866) (lf 125351036878888) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1810645) (lf 963882476215304264) (lf 1810645) (lf 1810645)) (node (lf 3211583) (lf 6789194529629104635916) (lf 3211583) (lf 3211583))) (node (node (lf 11476967587) (lf 85764591550488) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 7084369473998944649260) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098538) (lf 16442785886) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3309935) (lf 7453313349478921994260) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 90117) (lf 3424627) (lf 7453367392674450538516) (lf 90117)) (node (lf 15235080355) (lf 864776894657298456) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 8412535047308448284716) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407546245291) (lf 1103486372243030036) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 81000833945388945089052676) (lf 85770967253020) (lf 7453340374375221149722) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 1053947873035026456) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 119852807815220) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007253) (lf 855771899257929760) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 117657073008692) (lf 7969930279830390702118) (lf 10403111059)) (node (lf 1387139475112755220) (lf 8486322014807327686684) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510599237829) (lf 9150611981338590085174) (lf 121510599237829) (lf 121510599237829)) (node (lf 3522841) (lf 972891877848842320) (lf 3522841) (lf 3522841))) (node (node (lf 1286173) (lf 117656804573256) (lf 1286173) (lf 1286173)) (node (lf 104466155454634) (lf 864791188308672552) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832738461) (lf 1117004865827602504) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 7453313345080875483148) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 9059893259) (lf 7969714098252183502870) (lf 1335435)) (node (lf 125355399856260) (lf 119852807553048) (lf 125355399856260) (lf 125355399856260)) (node (lf 98530627489893313900199942) (lf 963864884029227052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676941) (lf 828739306377379852) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980775231620) (lf 1116978477548142603) (lf 7969822190140798730272) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 1117009263874179096) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 981902372551442484) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 828753600028540966) (lf 2039929) (lf 2039929))) (node (node (lf 85771907383428) (lf 954863182198259723) (lf 7453367408067613327408) (lf 85771907383428)) (node (lf 105015777091751) (lf 963856087936204828) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 9150503897146556252218) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227941) (lf 7674512144379207122956) (lf 3227941) (lf 3227941))) (node (node (lf 121506840682637) (lf 1035940071326973963) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575607) (lf 963875879145439272) (lf 12953575607) (lf 12953575607)) (node (lf 7181492323) (lf 1035953265466703944) (lf 7181492323) (lf 7181492323)) (node (lf 3539277) (lf 6272568606372032331796) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074117765) (lf 100064886702104) (lf 7969822184643240591382) (lf 11074117765)) (node (lf 1333096278779019300) (lf 116553870114840) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 50033081294923) (lf 8486529189186280128556) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 891794099207192596) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433735) (lf 136348502523944) (lf 7969786163542802956324) (lf 1433735)) (node (lf 35737416572945) (lf 954848888546983964) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027448525) (lf 7527136373262611120182) (lf 14027448525) (lf 14027448525)) (node (lf 3195139) (lf 891809492369981488) (lf 3195139) (lf 3195139))) (node (node (lf 963870386419851398) (lf 954865381221548043) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35737953558569) (lf 8043744272225569259548) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106505241) (lf 8043699256020504772672) (lf 48934106505241) (lf 48934106505241)) (node (lf 3440941) (lf 6789095450437302304780) (lf 3440941) (lf 3440941))) (node (node (lf 6375596055) (lf 981902375571374166) (lf 6375596055) (lf 6375596055)) (node (lf 4362477601) (lf 1117004865827602472) (lf 4362477601) (lf 4362477601)) (node (lf 125909316706469) (lf 9150548947436481200212) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440987) (lf 7305631310497920057364) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9195012228) (lf 126452897726488) (lf 7305631313796454940698) (lf 9195012228)) (node (lf 1417261) (lf 1053942375476805656) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 102259413696564) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 909809597228335126) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 1035922479140667403) (lf 6789194543922755797030) (lf 14026940557)) (node (lf 3557187603) (lf 864776894657495068) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 7822338321638029361206) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 104462732214334) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 954868679756480523) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184567) (lf 954857684640038952) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733373595) (lf 8412697187890150195264) (lf 121510733373595) (lf 121510733373595)) (node (lf 3359031) (lf 6789140486433576091660) (lf 3359031) (lf 3359031))) (node (node (lf 12953329823) (lf 1053967666190827620) (lf 12953329823) (lf 12953329823)) (node (lf 6644359235) (lf 837764092583641132) (lf 6644359235) (lf 6644359235)) (node (lf 16577781959) (lf 9150621013826612281444) (lf 16577781959) (lf 16577781959)) (node (lf 3408231) (lf 7305658332095684329492) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 7453376399873705295892) (lf 286739)) (node (lf 1351717) (lf 1035913683047514136) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 7896044227642150830124) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071986469458690250) (lf 1103492969715548186) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 95117487743109) (lf 954848891969896476) (lf 909811793433018394) (lf 95117487743109)) (node (lf 1062946280693907620) (lf 117653516124184) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707800064226900869260) (lf 136347495497780) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147447) (lf 936836692550746144) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 126450682724363) (lf 7453313361573549899818) (lf 14161240211)) (node (lf 31339772698647) (lf 837755297430192156) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406036) (lf 864793387868880954) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293467) (lf 5534689831825006821388) (lf 3293467) (lf 3293467))) (node (node (lf 18143888187405) (lf 125353386082376) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 963870381587218472) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832836817) (lf 1035944469373550664) (lf 14832836817) (lf 14832836817)) (node (lf 3260743) (lf 7453340366678639755276) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 126452897726475) (lf 7453223278585886048278) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 136347495235608) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035941177349128326) (lf 1053936877918814252) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503516619794991923246) (lf 909804099670196236) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647185) (lf 9060122664) (lf 7674755349754201849888) (lf 647185)) (node (lf 11879702695) (lf 1117010363385823256) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 1117010363385823284) (lf 14027448519) (lf 14027448519)) (node (lf 16711884985) (lf 909818393321357350) (lf 16711884985) (lf 16711884985))) (node (node (lf 954848892909928580) (lf 981884783653765174) (lf 7305793459875714990136) (lf 954848892909928580)) (node (lf 105015642841239) (lf 1053928081825792028) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 9150620990736868098106) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260711) (lf 5682272791614206427148) (lf 3260711) (lf 3260711))) (node (node (lf 990879889489084556) (lf 1117004867103031372) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325111) (lf 1116998268757737512) (lf 12819325111) (lf 12819325111)) (node (lf 15369789603) (lf 1117019159478976584) (lf 15369789603) (lf 15369789603)) (node (lf 3342673) (lf 7969669061156398088212) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221798021) (lf 9328721944) (lf 7453367393773962166294) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 126450682724376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 837769590141796404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958097) (lf 81372988030996) (lf 1958097) (lf 1958097))) (node (node (lf 1695919) (lf 837764098019508268) (lf 7969822192339821985828) (lf 1695919)) (node (lf 11215908654132681310224) (lf 1116978477548240924) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027432081) (lf 8412580088802280210486) (lf 14027432081) (lf 14027432081)) (node (lf 3293443) (lf 882806691161735224) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 981886982677020730) (lf 48929945346069) (lf 48929945346069)) (node (lf 66524279136297) (lf 9150548916650155622428) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426865689) (lf 9150503900445091135552) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178801) (lf 7674539165976971395084) (lf 3178801) (lf 3178801))) (node (node (lf 12819112095) (lf 1035945571099918422) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 1035944469373550632) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074083391570215076) (lf 9150611997831264501844) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162463) (lf 6125057704176870785044) (lf 3162463) (lf 3162463)))) (node (node (node (lf 106507) (lf 85770966990876) (lf 6272631660065350516762) (lf 106507)) (node (lf 26941055082509) (lf 954865381221548056) (lf 26941055082509) (lf 26941055082509)) (node (lf 12248998395249496195084) (lf 105557948629044) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007267) (lf 738675010411200538) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 1116987274916986924) (lf 7305739406784581795878) (lf 11879587985)) (node (lf 12550856883) (lf 963856087936040988) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 7896161326730020814902) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 972885280779075652) (lf 3326223) (lf 3326223))) (node (node (lf 102815008792731) (lf 1026926277217255488) (lf 102815008792731) (lf 102815008792731)) (node (lf 16644513974) (lf 100059182432296) (lf 16644513974) (lf 16644513974)) (node (lf 120960977551514) (lf 8486529200181396406336) (lf 120960977551514) (lf 120960977551514)) (node (lf 3522871) (lf 7969732107153134878732) (lf 3522871) (lf 3522871))) (node (node (lf 12953329809) (lf 1117019159478976519) (lf 12953329809) (lf 12953329809)) (node (lf 15235326147) (lf 954857684640104492) (lf 15235326147) (lf 15235326147)) (node (lf 16711999717) (lf 134700241846294) (lf 16711999717) (lf 16711999717)) (node (lf 3359083) (lf 6494019607249497178132) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 5903651740395191353366) (lf 1138821)) (node (lf 55528894308389) (lf 3489988632) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276495052932) (lf 7896071249239915102252) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071985919098699946) (lf 1103486374658949176) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112711552868493) (lf 963856091493089308) (lf 7453232291282698944544) (lf 112711552868493)) (node (lf 1433647) (lf 136347495497752) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1053954470104891444) (lf 1695823) (lf 1695823)) (node (lf 2040055) (lf 792723703497883684) (lf 2040055) (lf 2040055))) (node (node (lf 29139004497941) (lf 136348502523956) (lf 7969903260431649685546) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 7822284264148849655836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 918836583665827898) (lf 1761367) (lf 1761367)) (node (lf 3473693) (lf 6124985642184786214924) (lf 3473693) (lf 3473693))) (node (node (lf 1279038238836817932) (lf 128651921014856) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96111964126363120197550110) (lf 1116992771199516712) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14765719760) (lf 1026938369496236104) (lf 14765719760) (lf 14765719760)) (node (lf 3457353) (lf 7674755338759085572108) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483134469) (lf 9060024344) (lf 6494019608349008805910) (lf 2483134469)) (node (lf 1035923583015338118) (lf 954857684640038936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 8486457131592242069548) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958123) (lf 720657313366802452) (lf 1958123) (lf 1958123))) (node (node (lf 1187975) (lf 105562176487464) (lf 7231871364596804927524) (lf 1187975)) (node (lf 12819226795) (lf 1117019159478976536) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 1117018059967332404) (lf 16040714439) (lf 16040714439)) (node (lf 1941725) (lf 855777396816068650) (lf 1941725) (lf 1941725))) (node (node (lf 47832447000599) (lf 1053942375476805643) (lf 8781541992974418231352) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 8633995046589074866204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 963875879145504832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3457321) (lf 6789077436038792790028) (lf 3457321) (lf 3457321))) (node (node (lf 2214846491) (lf 981901273039798283) (lf 2214846491) (lf 2214846491)) (node (lf 12819292319) (lf 119852807815208) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 8486466156383682871372) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 7231817312605183361044) (lf 3473749) (lf 3473749)))) (node (node (node (lf 581639) (lf 116557292929048) (lf 7674755344256643710998) (lf 581639)) (node (lf 129204361732267) (lf 864791188308672536) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 954863182198259764) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941681) (lf 738672811387944982) (lf 1941681) (lf 1941681))) (node (node (lf 3288473613) (lf 918828887084204043) (lf 7674728330355460833316) (lf 3288473613)) (node (lf 106114751766673) (lf 774704902646890524) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 918834384642572342) (lf 5839167571) (lf 5839167571)) (node (lf 3547567) (lf 972878683709308984) (lf 3547567) (lf 3547567))) (node (node (lf 31338296188949) (lf 1035930178205564986) (lf 31338296188949) (lf 31338296188949)) (node (lf 66524816023605) (lf 9150611967044938924060) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885015) (lf 8486457142587358347328) (lf 16711885015) (lf 16711885015)) (node (lf 3309873) (lf 6493974566855176880140) (lf 3309873) (lf 3309873))) (node (node (lf 1318945) (lf 1026940568519524363) (lf 1318945) (lf 1318945)) (node (lf 106115624206496) (lf 1026938369496236072) (lf 106115624206496) (lf 106115624206496)) (node (lf 13208400242012121219110) (lf 8486484176279750525014) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3514795) (lf 7231862348601457147924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155211) (lf 85770967089180) (lf 747682206847385626) (lf 1155211)) (node (lf 1351106279510458380) (lf 1053944574500093976) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724082885) (lf 981890277923356724) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 891797397742075930) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 105562176487476) (lf 828753597209968678) (lf 1204243)) (node (lf 12550824083) (lf 1053928081825628188) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 9150539923744552026166) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162391) (lf 936857583271673926) (lf 3162391) (lf 3162391))) (node (node (lf 120409073885339) (lf 1053947873035026443) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 112155286732840) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 9150620994035402981440) (lf 14832853205) (lf 14832853205)) (node (lf 3473723) (lf 6789167508031340363788) (lf 3473723) (lf 3473723))) (node (node (lf 2885984291) (lf 1117021359509012586) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 1053936877918650412) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 134703463071814) (lf 1925227) (lf 1925227)) (node (lf 3506539) (lf 7969786154746709934100) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 7969687076654419230742) (lf 1204359)) (node (lf 125905692565667) (lf 4832165912) (lf 125905692565667) (lf 125905692565667)) (node (lf 56629748359235) (lf 8633941012189639344172) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906726061) (lf 720652915320291340) (lf 15906726061) (lf 15906726061))) (node (node (lf 6346382602072256233604) (lf 1026906486276390940) (lf 7453277327278972731424) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 963886874261880856) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 1026937269984591924) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 909817293809729572) (lf 2023655) (lf 2023655))) (node (node (lf 83417800140907063963435012) (lf 864791193073483830) (lf 7674674293757002055728) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 8633941003393546321948) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 1026922976333332538) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211553) (lf 7010429357724455305228) (lf 3211553) (lf 3211553))) (node (node (lf 121506840682651) (lf 963882476215304203) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691405487) (lf 1116994970222805032) (lf 106115691405487) (lf 106115691405487)) (node (lf 120960776274080) (lf 1026940568519524424) (lf 120960776274080) (lf 120960776274080)) (node (lf 3391821) (lf 5682272796012252938260) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 94567328481304) (lf 7453277321781414592534) (lf 10000343173)) (node (lf 26940786663461) (lf 102258474123288) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473106039095364) (lf 8486466138791496826924) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1958095) (lf 792714907404861460) (lf 1958095) (lf 1958095))) (node (node (lf 1302667) (lf 112159514787880) (lf 7453250307880231714852) (lf 1302667)) (node (lf 16040583343) (lf 837755296490520604) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 837769591081353270) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16510730430) (lf 972870987127914538) (lf 16510730430) (lf 16510730430))) (node (node (lf 84023517546408279781031942) (lf 864793387331960843) (lf 7674755366246876266558) (lf 84023517546408279781031942)) (node (lf 35737953558581) (lf 8412670146501176623132) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 1053947873035092032) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260715) (lf 7969669056758351577100) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 1053958868151468043) (lf 2080595991) (lf 2080595991)) (node (lf 4362592305) (lf 954875276826345512) (lf 4362592305) (lf 4362592305)) (node (lf 1603336999258325028) (lf 9150611993433217990732) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408215) (lf 7969687075554907602964) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1630343) (lf 117653515730955) (lf 6125039693076896153626) (lf 1630343)) (node (lf 8633859947400709554314) (lf 963870381587218456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058123378647646346) (lf 1035927976698888244) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974947) (lf 828744803935518742) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 963864884028997643) (lf 8781559996377811468324) (lf 5436219409)) (node (lf 864788446912544912) (lf 8633850931400998748188) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 1026920777310076982) (lf 6107619411) (lf 6107619411)) (node (lf 3260685) (lf 891817188951375934) (lf 3260685) (lf 3260685))) (node (node (lf 10330428900450345598996) (lf 105562176553024) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953443865) (lf 94561490010152) (lf 35737953443865) (lf 35737953443865)) (node (lf 52232909840411) (lf 8412679173491640680512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 7674566187574735667212) (lf 3424565) (lf 3424565))) (node (node (lf 10625473221738958618640) (lf 1117012563415990362) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4765294659) (lf 1117018059967332392) (lf 4765294659) (lf 4765294659)) (node (lf 15504007367) (lf 9150639020528540401750) (lf 15504007367) (lf 15504007367)) (node (lf 3457381) (lf 7969732111551181389844) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1155085) (lf 819740903416971292) (lf 7231952423892539605018) (lf 1155085)) (node (lf 97318390292621) (lf 954868679756480536) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1116998268757737524) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 738678308946083872) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 116557292929076) (lf 7969876236634862157862) (lf 10134659219)) (node (lf 1387139475112869924) (lf 819740898920677404) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12544182333624451366932) (lf 9150548930943806783542) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293463) (lf 936859782294929482) (lf 3293463) (lf 3293463))) (node (node (lf 8043492070650799079562) (lf 112159514787912) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414162721943142426) (lf 126450682724392) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1810637) (lf 981896874993221704) (lf 1810637) (lf 1810637)) (node (lf 3244351) (lf 7453277316283856453644) (lf 3244351) (lf 3244351))) (node (node (lf 12013838499) (lf 774704900767711256) (lf 12013838499) (lf 12013838499)) (node (lf 46734412128323) (lf 819749695013699628) (lf 46734412128323) (lf 46734412128323)) (node (lf 1630363545428901930) (lf 1103475376589717516) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3342703) (lf 7674674278363839266836) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 155653) (lf 3473779) (lf 7674728321559367811092) (lf 155653)) (node (lf 12013887651) (lf 85766739034136) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 8633895976193365557292) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307900137643) (lf 1103492969312894996) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 81000834017446539126980612) (lf 85771235688476) (lf 7674728324857902694426) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 1116998268757737496) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 125351037042740) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023543) (lf 882793497022201888) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 119852807651339) (lf 6789194546121779052586) (lf 12013723795)) (node (lf 1499191) (lf 8633895967397272535068) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 8634112154473037873206) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195163) (lf 114358336864336) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 117657073008712) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454618) (lf 100060390408232) (lf 104466155454618) (lf 104466155454618)) (node (lf 52232909938767) (lf 963886874261880904) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195205) (lf 7674674273965792755724) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 100064618266635) (lf 6272631657866327261206) (lf 1597579)) (node (lf 1026915284114751620) (lf 125351036780568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 981879282807144492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 855760904141651980) (lf 15906676909) (lf 15906676909))) (node (node (lf 139275) (lf 1116978478823964700) (lf 7453340377673756033056) (lf 139275)) (node (lf 7449468967) (lf 981902372551442456) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 1026938369496236084) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264353848) (lf 855775197792813094) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 954848892909928580) (lf 954863185889493046) (lf 7674755358550294872112) (lf 954848892909928580)) (node (lf 105015777091735) (lf 981870486714122268) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415303) (lf 8634031091878768312378) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162407) (lf 7969660049559096819724) (lf 3162407) (lf 3162407))) (node (node (lf 121506572181645) (lf 1053954470104891403) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 1026926274868150312) (lf 12953575599) (lf 12953575599)) (node (lf 6913024067) (lf 1053967664244621384) (lf 6913024067) (lf 6913024067)) (node (lf 3178833) (lf 7010438369321756573716) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 102263909990424) (lf 828744801116946454) (lf 13221601413)) (node (lf 1400875) (lf 117653515960344) (lf 1400875) (lf 1400875)) (node (lf 50032947060803) (lf 9150611975841031946284) (lf 50032947060803) (lf 50032947060803)) (node (lf 1958125) (lf 909808497716707348) (lf 1958125) (lf 1958125))) (node (node (lf 1695879) (lf 136347495235595) (lf 7231952429390097743908) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 963856087935942684) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027448525) (lf 7822284278442500816950) (lf 14027448525) (lf 14027448525)) (node (lf 3227907) (lf 909823890879496240) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551422750854) (lf 954865384912748602) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558553) (lf 8412679153700431380508) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426882073) (lf 8412634137495366893632) (lf 66526426882073) (lf 66526426882073)) (node (lf 3457325) (lf 7231817308207136849932) (lf 3457325) (lf 3457325))) (node (node (lf 6375858207) (lf 981902372551442443) (lf 6375858207) (lf 6375858207)) (node (lf 11806208975238511067168) (lf 963886874261880872) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15906676933) (lf 8634058127770183745620) (lf 15906676933) (lf 15906676933)) (node (lf 3473755) (lf 7453205263087864905748) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9664798854) (lf 128652189450264) (lf 7453205266386399789082) (lf 9664798854)) (node (lf 26941055131685) (lf 1116992771199516696) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 954865381221548084) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 936831194992607254) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 1053936877918584843) (lf 7453277330577507614758) (lf 10805715081)) (node (lf 3959873587) (lf 85766739230748) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 8412634131997808754742) (lf 14698602707) (lf 14698602707)) (node (lf 3244303) (lf 891820487486259268) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 954868683447631936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12886417590) (lf 963864884028997672) (lf 12886417590) (lf 12886417590)) (node (lf 120410684874907) (lf 8486484164185122619456) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408183) (lf 7231862344203410636812) (lf 3408183) (lf 3408183))) (node (node (lf 106113677893777) (lf 1053967664244621323) (lf 106113677893777) (lf 106113677893777)) (node (lf 13356277955) (lf 864785690750517292) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 9150639028225121796196) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424615) (lf 7453232284685629177876) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 7969885233938512265236) (lf 548883)) (node (lf 29139809902627) (lf 1053928081825431576) (lf 29139809902627) (lf 29139809902627)) (node (lf 1026937276964839618) (lf 864785691287486508) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1071986469458690218) (lf 1103483074513403936) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 112709673787525) (lf 954848888546885643) (lf 8781559990880253329434) (lf 112709673787525)) (node (lf 1062946280693907596) (lf 119852807815192) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132620) (lf 954875276826345524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798679) (lf 972865489569775648) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 128651921014836) (lf 8781478934883053535274) (lf 1220629)) (node (lf 30239992635415) (lf 8043618171436002656284) (lf 30239992635415) (lf 30239992635415)) (node (lf 9002984002601856041108) (lf 7822284280641524072506) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3375389) (lf 5682263784414951669772) (lf 3375389) (lf 3375389))) (node (node (lf 10477894764999764770828) (lf 125353654517832) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564735) (lf 1026920777309929512) (lf 1564735) (lf 1564735)) (node (lf 14832836769) (lf 1053958868151468104) (lf 14832836769) (lf 14832836769)) (node (lf 3293511) (lf 7969876222341210996748) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 85770966892568) (lf 7969732112650693017622) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 94561490010136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 1116987273641525292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1648378493627121710) (lf 936825697434468364) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 647199) (lf 3489988619) (lf 909815091967901728) (lf 647199)) (node (lf 12819243183) (lf 1035947767908483096) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 1053962166686400564) (lf 16040730831) (lf 16040730831)) (node (lf 1121531563521802424) (lf 936839991085629478) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 116558702747780) (lf 1026920777309929483) (lf 7453367412465659838520) (lf 116558702747780)) (node (lf 7010591510958326464662) (lf 1116978477548503068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270019068102) (lf 9150639005135377612858) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3309863) (lf 6051207673089068548108) (lf 3309863) (lf 3309863))) (node (node (lf 990878240020267148) (lf 963886877550231636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325103) (lf 112155286896680) (lf 12819325103) (lf 12819325103)) (node (lf 15772475619) (lf 1117021358502264904) (lf 15772475619) (lf 15772475619)) (node (lf 3375445) (lf 6125012668180596998164) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 112159246352408) (lf 7674728322658879438870) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 128649974415384) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120410416455883) (lf 864791188308672564) (lf 120410416455883) (lf 120410416455883)) (node (lf 1958065) (lf 1071938084302340116) (lf 1958065) (lf 1958065))) (node (node (lf 7600842271574581133446) (lf 864785690750451723) (lf 8781478931584518651940) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 774704901304713244) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432081) (lf 8486367065097252634678) (lf 14027432081) (lf 14027432081)) (node (lf 3318163) (lf 891813890416492600) (lf 3318163) (lf 3318163))) (node (node (lf 31338296188951) (lf 1026922976333217803) (lf 31338296188951) (lf 31338296188951)) (node (lf 66524279136281) (lf 8486484144393913319452) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426767385) (lf 7896161332227578953792) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211569) (lf 7969687071156861091852) (lf 3211569) (lf 3211569))) (node (node (lf 10671579287) (lf 1035945568885194763) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 1053958868151468072) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 8634112170965712289876) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 6272631656766815633428) (lf 3277151) (lf 3277151)))) (node (node (node (lf 221195) (lf 85771235426332) (lf 7453223280784909303834) (lf 221195)) (node (lf 11068262641749675245580) (lf 963872580610506776) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1495239061920104460) (lf 918839882200645684) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007251) (lf 747682209665957914) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 100064618266676) (lf 7453313359374526644262) (lf 14027071633)) (node (lf 12282388643) (lf 981870486713958428) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 8043735279319965663286) (lf 14698569875) (lf 14698569875)) (node (lf 3178773) (lf 107761267097668) (lf 3178773) (lf 3178773))) (node (node (lf 120407194837147) (lf 1026926274868150283) (lf 120407194837147) (lf 120407194837147)) (node (lf 136352328261814) (lf 102258474123304) (lf 136352328261814) (lf 136352328261814)) (node (lf 990912328639266970) (lf 8634103152771341254720) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3359035) (lf 8781388846397831544844) (lf 3359035) (lf 3359035))) (node (node (lf 864779649745649808) (lf 1117019160485757030) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13624729795) (lf 963864884029063212) (lf 13624729795) (lf 13624729795)) (node (lf 2040039) (lf 134700912934944) (lf 2040039) (lf 2040039)) (node (lf 3391851) (lf 7453250299084138692628) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 6272586621870053474326) (lf 1204357)) (node (lf 55528894341157) (lf 100059182333976) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 8043645201829859950636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941739) (lf 1103489673193881656) (lf 1941739) (lf 1941739))) (node (node (lf 95118293049477) (lf 981870486713761803) (lf 7453250305681208459296) (lf 95118293049477)) (node (lf 3288719403) (lf 954875276826345496) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 1117004865827602484) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 828752500516913188) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 136347495333899) (lf 909820589526040618) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 7896071240443822080028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775721031) (lf 954865381221662778) (lf 52232775721031) (lf 52232775721031)) (node (lf 3490077) (lf 6272559594774731063308) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305586188) (lf 136348502523976) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732417495893935505438) (lf 864793387331960872) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14765719712) (lf 1035945568885194824) (lf 14765719712) (lf 14765719712)) (node (lf 3490121) (lf 7969903243938975268876) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630618117) (lf 2684551179) (lf 7453250300183650320406) (lf 4630618117)) (node (lf 1035927981061849222) (lf 963864884028997656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 8634031084182186917932) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943823) (lf 738671711876317204) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302673) (lf 105557411561483) (lf 7453232293481722200100) (lf 1302673)) (node (lf 16040452267) (lf 774704900767809564) (lf 16040452267) (lf 16040452267)) (node (lf 1071971074416656582) (lf 1053968763756265524) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16376496348) (lf 882798994580340778) (lf 16376496348) (lf 16376496348))) (node (node (lf 84022336846697872777953286) (lf 1053942377691824182) (lf 7674755362948341383224) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 9150503880653881835548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270018969750) (lf 981890277923422272) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3162411) (lf 7231799293808627335180) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 981901276328181844) (lf 2214846487) (lf 2214846487)) (node (lf 7084410014100092207262) (lf 125351037042728) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 195719848542276) (lf 9150548943038434689100) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490133) (lf 7305604288900155785236) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122439) (lf 116553869885451) (lf 7969903249436533407766) (lf 1122439)) (node (lf 129204227498147) (lf 100060390408216) (lf 129204227498147) (lf 129204227498147)) (node (lf 8043708269824413548682) (lf 963870381587218484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906513073) (lf 747680010642702358) (lf 15906513073) (lf 15906513073))) (node (node (lf 5435957261) (lf 918828891312324652) (lf 882795693226885156) (lf 5435957261)) (node (lf 12953460909) (lf 7527046286976412385308) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 954863182198407222) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 101164197331000) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233365) (lf 1053944574500093963) (lf 48930482233365) (lf 48930482233365)) (node (lf 31339638497305) (lf 8634112140179386712092) (lf 31339638497305) (lf 31339638497305)) (node (lf 16711885013) (lf 8634031095177303195712) (lf 16711885013) (lf 16711885013)) (node (lf 3326257) (lf 7231844329804901122060) (lf 3326257) (lf 3326257))) (node (node (lf 18144022470681) (lf 1035947767908483083) (lf 18144022470681) (lf 18144022470681)) (node (lf 869299194036617376) (lf 1035945568885194792) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13208400238163494748198) (lf 9150566962934502342742) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375461) (lf 7305649324896429572116) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1269899) (lf 85765396856843) (lf 6789167515727921758234) (lf 1269899)) (node (lf 1351104630041640972) (lf 1116994970222805016) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323595) (lf 1026926274868150324) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023603) (lf 909811796251590682) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 105557411659787) (lf 8781478932684030279718) (lf 1543675923)) (node (lf 837769598262853778) (lf 1116978477548339228) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972254741) (lf 8412679167994082541622) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211543) (lf 972886380290703430) (lf 3211543) (lf 3211543))) (node (node (lf 120409073901723) (lf 1116998269764829248) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814629418) (lf 116553870114856) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853197) (lf 9150639008433912496192) (lf 14832853197) (lf 14832853197)) (node (lf 3506491) (lf 7453250294686092181516) (lf 3506491) (lf 3506491))) (node (node (lf 2886000675) (lf 1117021358502264843) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 1116987273641361452) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 134703731507274) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539307) (lf 7231952420594004721684) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 693636812295585814) (lf 1335431)) (node (lf 94569074278532) (lf 112155286634520) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630151028807) (lf 9150449846254446313516) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941733) (lf 738667313829806092) (lf 1941733) (lf 1941733))) (node (node (lf 7526974222789667537028) (lf 1035913683047514123) (lf 7674638256163890004000) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 1026937269984591896) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 1035944469373550644) (lf 5302214727) (lf 5302214727)) (node (lf 2023639) (lf 936838891574001700) (lf 2023639) (lf 2023639))) (node (node (lf 83418980732527781374738436) (lf 864791188308672523) (lf 7969822198936891752496) (lf 83418980732527781374738436)) (node (lf 105015777091763) (lf 9150449837458353291292) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641372183) (lf 1035930175722291258) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244321) (lf 7231790286609372577804) (lf 3244321) (lf 3244321))) (node (node (lf 86322065875085) (lf 963882479772155980) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405471) (lf 105557948629032) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 1035947767908483144) (lf 1859683) (lf 1859683)) (node (lf 3440973) (lf 5903633724897170210836) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074084997) (lf 9060122648) (lf 7674638250666331865110) (lf 11074084997)) (node (lf 31338833174565) (lf 105557411659800) (lf 31338833174565) (lf 31338833174565)) (node (lf 1477229061188665412) (lf 8634040091381441675308) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1958063) (lf 828743704423890964) (lf 1958063) (lf 1958063))) (node (node (lf 1433739) (lf 119856096297000) (lf 7969759141945038684196) (lf 1433739)) (node (lf 1450033) (lf 864776894657396764) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 7822257256844736544822) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2015422) (lf 828759097586679856) (lf 2015422) (lf 2015422))) (node (node (lf 819742003734659206) (lf 102263641669690) (lf 7969903271426765963326) (lf 819742003734659206)) (node (lf 31339772813353) (lf 8486457122796149047324) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882133) (lf 1116998268757803072) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309867) (lf 6051225687487578062860) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 1117009264881107028) (lf 4228112411) (lf 4228112411)) (node (lf 4362592289) (lf 963882476215304232) (lf 4362592289) (lf 4362592289)) (node (lf 195719848296484) (lf 9150621000632472748108) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424599) (lf 6051252713483388846100) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79174032212100) (lf 117657073008664) (lf 6272613645666841002010) (lf 79174032212100)) (node (lf 8633913991695816810634) (lf 981884780365135896) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478159274122) (lf 1053942375476805684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974931) (lf 855766401699790870) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 963864887586111532) (lf 6789167522324991524902) (lf 9731940489)) (node (lf 1466419) (lf 9150359765465805717532) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1035927976699035702) (lf 14430150867) (lf 14430150867)) (node (lf 3293453) (lf 909831587460890686) (lf 3293453) (lf 3293453))) (node (node (lf 84628054252200188107210772) (lf 105562444988480) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524816023593) (lf 819749693805658152) (lf 66524816023593) (lf 66524816023593)) (node (lf 1558297154224275530) (lf 8486466149786613104704) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473717) (lf 7969714092754625363980) (lf 3473717) (lf 3473717))) (node (node (lf 10625612834976808796184) (lf 1117012562409111563) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 5033730115) (lf 1117019159478976552) (lf 5033730115) (lf 5033730115)) (node (lf 15504007335) (lf 9150612001129799385178) (lf 15504007335) (lf 15504007335)) (node (lf 3506533) (lf 6494001592850987663380) (lf 3506533) (lf 3506533)))) (node (node (node (lf 42333143932933) (lf 837755296490422283) (lf 7453313352777456877594) (lf 42333143932933)) (node (lf 95119232770189) (lf 963875879145439256) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 112155286896692) (lf 121510062301381) (lf 121510062301381)) (node (lf 1108019663920054450) (lf 747685508200841248) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403094675) (lf 116553870114827) (lf 7969885243834116915238) (lf 10403094675)) (node (lf 1387139475112869908) (lf 7527091322972686172188) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531270608053633044) (lf 8634058111277509328950) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326231) (lf 972888579313958986) (lf 3326231) (lf 3326231))) (node (node (lf 8043618172539944263818) (lf 116557292929096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276715) (lf 128649974415400) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810589) (lf 1026932871938015304) (lf 1810589) (lf 1810589)) (node (lf 3277119) (lf 7969786150348663422988) (lf 3277119) (lf 3277119))) (node (node (lf 15235063971) (lf 85765396856856) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021443) (lf 7822239236948668891180) (lf 55531042021443) (lf 55531042021443)) (node (lf 1630361895557480490) (lf 1103492968776024076) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3482023) (lf 7969822183543728963604) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548871) (lf 3506547) (lf 7969876226739257507860) (lf 548871)) (node (lf 15235113123) (lf 963856087935844376) (lf 15235113123) (lf 15235113123)) (node (lf 97926090784102505085681668) (lf 9150404810258172526636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407411962059) (lf 1103469879702585366) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000834017453136398098442) (lf 918820090991050763) (lf 7453376403172240179226) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 112155286896664) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 126450682888244) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147495) (lf 891800696276959264) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 119856096297012) (lf 7453277332776530870314) (lf 14161207443)) (node (lf 34638441930791) (lf 9150404801462079504412) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 9150620988537844842550) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244315) (lf 1071971069651173456) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 119855827861576) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155389082) (lf 918834384642424872) (lf 104466155389082) (lf 104466155389082)) (node (lf 12913148743045081579550) (lf 981901273039798344) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211591) (lf 7969822179145682452492) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 112159246352395) (lf 6493992586751244533782) (lf 1335443)) (node (lf 125355869642884) (lf 126450682626072) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217821735768159698950) (lf 1026915279751938092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906480301) (lf 882782501905924108) (lf 15906480301) (lf 15906480301))) (node (node (lf 253969) (lf 94560953106443) (lf 7453367399271520305184) (lf 253969)) (node (lf 7449600047) (lf 1026938369496236056) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 1035945568885194804) (lf 7449862223) (lf 7449862223)) (node (lf 16712130777) (lf 882796795557085222) (lf 16712130777) (lf 16712130777))) (node (node (lf 116558702747794) (lf 963870385144250422) (lf 7453340390867895566392) (lf 116558702747794)) (node (lf 135802505339063) (lf 1026906483658915868) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441649815) (lf 9150539925943575281722) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211559) (lf 666609716973174796) (lf 3211559) (lf 3211559))) (node (node (lf 720662262378037388) (lf 1053954472319729740) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575583) (lf 1035933474257109032) (lf 12953575583) (lf 12953575583)) (node (lf 15772459235) (lf 1117018059967332424) (lf 15772459235) (lf 15772459235)) (node (lf 3211601) (lf 7231799298206673846292) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 105562176487448) (lf 8781478923887937257494) (lf 11074183301)) (node (lf 58827831877675) (lf 119852807651352) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 9150620983040286703660) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040960209) (lf 936830095480979476) (lf 16040960209) (lf 16040960209))) (node (node (lf 1433759) (lf 94561490010123) (lf 7305739405685070168100) (lf 1433759)) (node (lf 11215841098488869093392) (lf 1035913683047612444) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712335) (lf 7896071254737473241142) (lf 1712335) (lf 1712335)) (node (lf 3260675) (lf 936845488643768368) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768341) (lf 963872584167505978) (lf 18143619768341) (lf 18143619768341)) (node (lf 66524816023607) (lf 8486466129995403804700) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426865737) (lf 8486421113790339317824) (lf 66526426865737) (lf 66526426865737)) (node (lf 3506477) (lf 7305604284502109274124) (lf 3506477) (lf 3506477))) (node (node (lf 10805829787) (lf 981902375839809622) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 981901273039798312) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676901) (lf 9150566961834990714964) (lf 15906676901) (lf 15906676901)) (node (lf 3490139) (lf 7674566191972782178324) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9664798852) (lf 136348502523928) (lf 7674566195271317061658) (lf 9664798852)) (node (lf 26941055131661) (lf 864793387331960856) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 963872580610506804) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 972859992011636758) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456905) (lf 1116987274648551468) (lf 7010591501604692099110) (lf 11879456905)) (node (lf 3959840803) (lf 918820090991247388) (lf 3959840803) (lf 3959840803)) (node (lf 14430134467) (lf 8633995060882726027318) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 909834885995774020) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 963875882433953856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136352328261814) (lf 1035922479140667432) (lf 136352328261814) (lf 136352328261814)) (node (lf 120960977617098) (lf 8634058116775067467840) (lf 120960977617098) (lf 120960977617098)) (node (lf 3424567) (lf 7305649320498383061004) (lf 3424567) (lf 3424567))) (node (node (lf 10805813393) (lf 1117018059967332363) (lf 10805813393) (lf 10805813393)) (node (lf 13624713411) (lf 94562832252972) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 9150639029324633423974) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 7674593213570546450452) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 7674755343157132083220) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 1116978477548142616) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284410613892) (lf 7527136367765052981292) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071986469458493610) (lf 1103475378200330276) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 95118293082253) (lf 954848892238331932) (lf 7453223284083444187168) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 125351037042712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 963882476215304244) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798647) (lf 747687707224096804) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004465171) (lf 128649974415371) (lf 7453340383171314171946) (lf 29139004465171)) (node (lf 34638307581975) (lf 864776895194464284) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 8412580091001303466042) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3391773) (lf 5903624713299868942348) (lf 3391773) (lf 3391773))) (node (node (lf 1279039888305635348) (lf 126452897726536) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356244535) (lf 1035927976698888232) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832771233) (lf 1117009263874179144) (lf 14832771233) (lf 14832771233)) (node (lf 3342663) (lf 7453376395475658784780) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 85763786211339) (lf 6789149499130388987926) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 864785690750451736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575865442438) (lf 9150503889449974857772) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1648378493358686254) (lf 675621317093015572) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 81605370723245044590002182) (lf 100064618266664) (lf 936836689732173856) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 1117012562409111576) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 1117012562409111604) (lf 13893198023) (lf 13893198023)) (node (lf 2007277) (lf 972868788104658982) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 1053942375476805639) (lf 7674737348549831868472) (lf 1237015)) (node (lf 9076653869361651925158) (lf 7822338307344378200092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 972895731106496662) (lf 918839882200711232) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326247) (lf 6272568601973985820684) (lf 3326247) (lf 3326247))) (node (node (lf 990879889489035404) (lf 963886874261880843) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819325087) (lf 116553870278696) (lf 12819325087) (lf 12819325087)) (node (lf 15772442787) (lf 8634031101774372962380) (lf 15772442787) (lf 15772442787)) (node (lf 3391829) (lf 6272586620770541846548) (lf 3391829) (lf 3391829)))) (node (node (node (lf 188423) (lf 112155286503435) (lf 7969876227838769135638) (lf 188423)) (node (lf 90068884532267569981440010) (lf 136347495333912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 100060390408244) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040730801) (lf 693636815114158102) (lf 16040730801) (lf 16040730801))) (node (node (lf 1187857) (lf 94567060275244) (lf 7453340379872779288612) (lf 1187857)) (node (lf 11879702701) (lf 6715389547731715719196) (lf 11879702701) (lf 11879702701)) (node (lf 1712273) (lf 8633941017687197483062) (lf 1712273) (lf 1712273)) (node (lf 3326211) (lf 909828288926007352) (lf 3326211) (lf 3326211))) (node (node (lf 48930482233367) (lf 1026922978950807610) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737953542185) (lf 9150566931048665137180) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564384981) (lf 8043735284817523802176) (lf 14564384981) (lf 14564384981)) (node (lf 3244337) (lf 693631314737446924) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 1117010364392734806) (lf 12819095707) (lf 12819095707)) (node (lf 106115624272048) (lf 1117009263874179112) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029808136231) (lf 9150621005030519259220) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 6493992585651732906004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 352267) (lf 774704900767711243) (lf 6789149501329412243482) (lf 352267)) (node (lf 1351106279510458404) (lf 1026922976333217816) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495237412451287052) (lf 954868679756480564) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007219) (lf 855768600723046426) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 100064886702132) (lf 7674674288259443916838) (lf 14027202705)) (node (lf 12282388627) (lf 1026906483658752028) (lf 12282388627) (lf 12282388627)) (node (lf 8043744303020015894674) (lf 8486457137089800208438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195157) (lf 1071964472581406788) (lf 3195157) (lf 3195157))) (node (node (lf 102814874558611) (lf 1035933476472012864) (lf 102814874558611) (lf 102814874558611)) (node (lf 16644571321) (lf 105557411659816) (lf 16644571321) (lf 16644571321)) (node (lf 120410617757850) (lf 9150611986836148224064) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391803) (lf 6789149493632830849036) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 1117019159478976523) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 1026915279751774252) (lf 14161600707) (lf 14161600707)) (node (lf 2040037) (lf 134701315588134) (lf 2040037) (lf 2040037)) (node (lf 3441003) (lf 7453277320681902964756) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 6789095455934860443670) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 102258474024984) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276964839556) (lf 8412580083304722071596) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906726117) (lf 666609719791747084) (lf 15906726117) (lf 15906726117))) (node (node (lf 112711552835717) (lf 981870490002604060) (lf 7231916398394055458848) (lf 112711552835717)) (node (lf 3288719399) (lf 1035940071326973976) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 963886874261880884) (lf 5436465223) (lf 5436465223)) (node (lf 16712130775) (lf 882795696045457444) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801155093) (lf 136348770959412) (lf 7305739412282139934768) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 8412580074508629049372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775720983) (lf 963872580610621498) (lf 52232775720983) (lf 52232775720983)) (node (lf 3522845) (lf 6493920523659648335884) (lf 3522845) (lf 3522845))) (node (node (lf 88521223397525) (lf 136347495497739) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732412989545260630046) (lf 954865381221548072) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14765654176) (lf 1053959967663112264) (lf 14765654176) (lf 14765654176)) (node (lf 3162443) (lf 909804096851623948) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 9328459800) (lf 7231916392896497319958) (lf 2483200005)) (node (lf 1035927981531652230) (lf 1026915279751708696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852103) (lf 9150539918246993887276) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943791) (lf 747678911131074580) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433745) (lf 9060286504) (lf 6789167521225479897124) (lf 1433745)) (node (lf 12819226791) (lf 85765396955164) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 1117019159478976564) (lf 1712209) (lf 1712209)) (node (lf 16577847487) (lf 891806193835098154) (lf 16577847487) (lf 16577847487))) (node (node (lf 84023517438318590189256710) (lf 1116992772206690358) (lf 7969903268128231079992) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 7896161312436369653788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 1026926274868215872) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195179) (lf 7453160222693544607756) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 1026937269984591883) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 128649974579240) (lf 1581121) (lf 1581121)) (node (lf 195719848542244) (lf 9150566957436944203852) (lf 195719848542244) (lf 195719848542244)) (node (lf 3539285) (lf 7453178241490100633620) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1237127) (lf 116557561364504) (lf 909809594409762838) (lf 1237127)) (node (lf 129205167038635) (lf 918834384642424856) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 981884780365135924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1712305) (lf 765694409152217110) (lf 1712305) (lf 1712305))) (node (node (lf 3288604689) (lf 954857684640038923) (lf 8781532974780047196196) (lf 3288604689)) (node (lf 11879686289) (lf 7822194192156302082076) (lf 11879686289) (lf 11879686289)) (node (lf 5704933443) (lf 963870381587365942) (lf 5704933443) (lf 5704933443)) (node (lf 3195149) (lf 1071957875511640120) (lf 3195149) (lf 3195149))) (node (node (lf 48932092846101) (lf 1116994970222805003) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279119913) (lf 9150620974244193681436) (lf 66524279119913) (lf 66524279119913)) (node (lf 136354006221012) (lf 9150539929242110165056) (lf 136354006221012) (lf 136354006221012)) (node (lf 3375413) (lf 7305631306099873546252) (lf 3375413) (lf 3375413))) (node (node (lf 35736342732825) (lf 1053962166686400523) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115221553312) (lf 1053959967663112232) (lf 106115221553312) (lf 106115221553312)) (node (lf 13208400242012120989734) (lf 8486529212276024311894) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391845) (lf 7453223277486374420500) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1400971) (lf 85771235524636) (lf 7453250302382673575962) (lf 1400971)) (node (lf 1351106279510409228) (lf 105557948629016) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724082829) (lf 1035933474257109044) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 936833394015862810) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 105562444922932) (lf 7453340380972290916390) (lf 1812111379)) (node (lf 29140480991253) (lf 6863008536317934354460) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531272257522516036) (lf 8486466144289054965814) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227927) (lf 108860778725446) (lf 3227927) (lf 3227927))) (node (node (lf 120409073868947) (lf 1116998268757737483) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629402) (lf 117653515960360) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853149) (lf 954875276826345544) (lf 14832853149) (lf 14832853149)) (node (lf 3522875) (lf 7969759128750899150860) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 1117021359777448042) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 6863008545114027376684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098570) (lf 134704671031384) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3285391) (lf 7305739396888977145876) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 6125039690877872898070) (lf 1597575)) (node (lf 125355869642914) (lf 116553870016536) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630687899719) (lf 918828887084433452) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941709) (lf 765688911594078220) (lf 1941709) (lf 1941709))) (node (node (lf 7527046280383705464964) (lf 1053928081825431563) (lf 7969786161343779700768) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 1035944469373550616) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 1053958868151468084) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 972867688593031204) (lf 2023607) (lf 2023607))) (node (node (lf 117108525670547) (lf 100064618414134) (lf 8781478938181588418608) (lf 117108525670547)) (node (lf 101717107957927) (lf 918820090991411228) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 1053944574500208698) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277089) (lf 7305577262904345001996) (lf 3277089) (lf 3277089))) (node (node (lf 88521223348365) (lf 981896878281670732) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575611) (lf 918839882200645672) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 1053962166686400584) (lf 6913040483) (lf 6913040483)) (node (lf 3457357) (lf 6051207677487115059220) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 9328558104) (lf 7969786155846221561878) (lf 13221568645)) (node (lf 31339370061863) (lf 4832264216) (lf 31339370061863) (lf 31339370061863)) (node (lf 1477229061658452036) (lf 9150548925446248644652) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16040943847) (lf 855765302188163092) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695883) (lf 125351036780555) (lf 6789194542823244169252) (lf 1695883)) (node (lf 35737416605737) (lf 85766739132444) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513254010252525584) (lf 8633913996089433210934) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1949886) (lf 855780695350951984) (lf 1949886) (lf 1949886))) (node (node (lf 963857191810515078) (lf 102263910105146) (lf 7969903274725300846660) (lf 963857191810515078)) (node (lf 31339772813337) (lf 8634031075386093895708) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603545) (lf 7822338327135587500096) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326251) (lf 6125012663782550487052) (lf 3326251) (lf 3326251))) (node (node (lf 6375596059) (lf 1117009263874179083) (lf 6375596059) (lf 6375596059)) (node (lf 35737953509409) (lf 1026932871938015272) (lf 35737953509409) (lf 35737953509409)) (node (lf 15369789637) (lf 9150639015030982262860) (lf 15369789637) (lf 15369789637)) (node (lf 3359067) (lf 6272613642368306118676) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79174032212100) (lf 119852807421963) (lf 6789122479731647971354) (lf 79174032212100)) (node (lf 8633913990596238000266) (lf 1026920777309929496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 1116992771199516724) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 882787999464062998) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 981879286095626284) (lf 7231889380094826070054) (lf 10805715085)) (node (lf 3691421747) (lf 819740897712701468) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 1053942375476953142) (lf 14698586323) (lf 14698586323)) (node (lf 3326221) (lf 936853185225162814) (lf 3326221) (lf 3326221))) (node (node (lf 10330573028833030774804) (lf 918839882200645643) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 66524816023577) (lf 864785690750451752) (lf 66524816023577) (lf 66524816023577)) (node (lf 1558297154224275482) (lf 8634040102376557953088) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506485) (lf 6125057699778824273932) (lf 3506485) (lf 3506485))) (node (node (lf 10625612834976808796176) (lf 1117012563684425818) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033746499) (lf 1117021358502264872) (lf 5033746499) (lf 5033746499)) (node (lf 16040911047) (lf 9150621008329054142554) (lf 16040911047) (lf 16040911047)) (node (lf 3539301) (lf 6789149498030877360148) (lf 3539301) (lf 3539301)))) (node (node (node (lf 42334217805837) (lf 837755301926486044) (lf 7969822186842263846938) (lf 42334217805837)) (node (lf 130303739125901) (lf 1026926274868150296) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 116553870278708) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 792721504474628128) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 116557561364532) (lf 7674755353052736733222) (lf 12013707411)) (node (lf 11363446580124630417428) (lf 7822239228152575868956) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531272257522401300) (lf 9150566945342316298294) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3408153) (lf 111059801981002) (lf 3408153) (lf 3408153))) (node (node (lf 8043618171440365453450) (lf 116557561364552) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276699) (lf 136347495333928) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 1035940071326974024) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 7231952416195958210572) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 819740897712504856) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 7896026213243641315372) (lf 46734412161093) (lf 46734412161093)) (node (lf 13355938164155175485482) (lf 1103475377126588436) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3359091) (lf 7453340371076686266388) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p32497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a6618781f500de014414c92991e92099c125873910161ca48f2823b253745d401e906ca5330c3c0e081f500de0a641b99292a4970a6402a90e120e240c47b8806f037a0dcc07c8267049a1cf43e7870b02ca061c0c4909324963f9294ac2c504c60872947c05105320c24820823f23c949460de8051061e4942371c6e31db91bde3d284be8dc74a3c75540af8e721cdc405881d0dee1b8c0578136a51f4a3c94a8e74a52f163435a443180b610c294ac2a3037a01b475c837303ea4a4e12785858e6e20743bc8396815f161405752918e12093a926c6330d7d1c269268708a51f0c3c731477b854601440de926523ca1ca4405877aa51b19cc35e4309a51a40c418490eca51b0c3c1839040a51703d40a38134a51307dc15c927980b249e2943c1c901994a1607391e6a3e747cc127515b80ee456a91dc0af24761f32373c6e7015d4a0e01c9174a50300e402a8750a4ff00f48ba516d807a45b293ec03922d91c1e0288706a417482c042527b827a005402f4067807e019a93cc5e1046549de0c181eca4eb174440087e2a4e70a748f24799903a1e62938c0770552033222cc07908b149be16b80cca4db0f340f64753815e1d4c09b445d80f21172935c1bd00da03e418792188017093c00581648dd71bac05746e18dc202ba400c81f1002199a934c0470245499e16a83d2a4cb0dcc1c9526387720b2a3bec7f70ef91c1e07c81bb00de0dcc187816524a247e438352618f9e1cf292fc3d306dd49760fc828ca4b703ec113478f8efe1e3a8ebd1d7245d482e90580aea4b3010c13e925783f2087292ac6e3015d494e24c9169815e13048b486e0a4a303e409a424986e60922927c06f04911d6640f87588edf207c3b7524d8fee1cea925c03b00bd460e02a9182a4931aac1b752478f561dfc36f524584960204921c73d0f9e1b72920c0e105020b6a909cb1b0d822d6259fc07301c20a049094aa19542044c08b8b3e95432a8408c8a0ca47f1cf400787cf0d951cce3fe8732a47b478c0ef523b8fee1b9a91cc0b5018247f23e0c81f0f8148de8fc87389023204c40846e98dd202ba3d7c81f0f5d48d617082fca4670b841bb518381ce47f239ac73523060b12918c1e907a548be17082faa3c3037c8f0522d895a0332904c0dd241148ae0b19216844f015c0e88226a4530f2407281eca42f0b8490b5227849647ce05791f30e6d489640d8734a44700f48c7522180aa03a4032521f90161ca290ec0550076018a90dc3b70595486602780af0ea604ea90bc2fb239e0dda3b6c8210ed947fe39b91ff058d1d663ac82fa8daf207436b52158b6e46c633391b10fa9484e021809aa40f01bc02881f5240e092c3939211903a1cda907c1e907ad48360d98187015e020c905c6e110361b52904c0730072026a372c6e5015d1e264058788a40f07d41165205833e07b2901c03d22d5480604082c50dae47fe40e874ca3fb00ec02e51fb807645d28fcc80b0ded1d4e37b880b0dc91b363668752a3c301cc0cf91e08de7206c37951f78fee1c228fac1bb02691c9640d8724a3e7207437151f180a208fc1df822b03b21c9440d8718a3df124c8f6c1d923c702bc8f1871882fb01d40be51eb816a0b6a8f4c71903b51d4606e805c8e5703ec09e46c983b21c7c364875105951be637c87f70e551bbe40e86eea36320843ff514ba29646c43f7472d8d9a1cb28f3c03900b91fb640f87ec844f0c9409e421f843e005c113418180ea06028f2c1f5045506060818180a3c7206c37051e18082026a8efc019005608728b0c03f22c1477603a81808ed718e435d46d38da61daa8e7d1cf0ed9476e34185510d59080e10082030cf947660b1818ea3af203c8eac81f0eb1474e34c867f06c61ab28e8c04304411d8e4108762a39f20843ab51cd89aa13e28e5c133062d200e4018666a393133432c51c78e221ec640987b08f7f1efc410870c8e031a4c35d46d18da21c028e2c5431ccd470e1e383c90cb21acc355859aa3831f1c3e98774a37f1eb48dec8210f7d46ee07582daa37319a435a51b7826641428dac1e90b3546ce33387c32363204c40147b98f5a20843dc51af870a0e1c178825aa35b468c33e51ab85fa46a6388875b90261d6a8d3c2d905a203328d2c6450d69468e01380290b6102462c1809103ce06aa8d0c2b304b1467e158825aa33b15fc3118409090d466e30c8575089e121a8ccc53b232f134c27b5195802a00a42075193870a0e2403b81f90566096a8c8c39f0709463e02a8062a31b03fc091453587da14d28c5c079095e0fb422e518981f6048a8c3c123004e088a8c2c2c70e4a460e40d874a80bf039402f51818fee1be22edc42b0bb6178c33e41fb83f607f433e517f80b612bc214517d81ca45ee0e481eca2f315ec24651778ce219dc298517581ca45aa3e5c81b0f9545ce2bd8490a2e3189c35a516f8cfe1a4c356516d80aa039c030516b80aa01828b4c81b0f4914d603c84af08a914be29a86730a5d459e2c786b488e701e41f38472a2cb12ac8b1c05b07ca10aa8b0c05501d2017a239c473095211528afc6270cda45762c186b4a2b70ad412e515983fe09628abc4470bf5455640787d7903e1f5a8a9c66d22a3189c8a7c57b0d6945362238560a29716843335149821605ea270c4e109c600b28a3c2e5071e0dd28a2c1ff056208e28a1c41f0875) (ReplayFast.packedGroup 6 0x20847b882670b0a0932410d2811d55207e39d877d072502be0e180ae903b035c8f8438b852a0e2a002c29f0009206e0359200902701ac905480b81a248322edc05b0bb5202614f927a849301bc12448078532498a151c2a324d5200e02391868ffb06d494547fb80aa479a030c05b00c11fe614e92068fef011c10e416580da0592115c051045502160358084811301ac044424b80de092a0b3c06d02cd05a60368168884b014c212408180d60202225c0710895108e0298422884f014c213422f80a208ba116c051045904ee027813a826f013c09b4139809e04e209ac04f026911260388448810701ac041408780d6021a127c06f049d0936037824c8fcb015c8fe47d99026200a3e9c8130fc91ef640987bc8ecf204c3b3479b90261f623cbc81f0f351c3e40f870e8d8b202c362472390161c8a378c80b0de11b8640d86e08f07206c3cb47818f061e023bbc7830eed1d863c187608e931e0c3a447178f061c5a381c7830e051f1e3e987c68f6b1f4c3da47a18fa61e823cac7d30f291c563e987148fe31ff43f847e78ffa1f9a3cfc7fd0f3d1e4e3fe87928fb71ff43ed46cf90421b3a3f5c8210fd51f8641087e08eff1dfc3fd47d18efe1f423d5c77f0f551f3e3e787f88f9b1fdc3e6471f8fee1c7a361c81d0d851e1640e87848ccf20243334805900e199a3ffc8050ccd1b3e3ff8666801f1b3c00746cb8d96003a363c6c7001d1b16362800e8d871b0c007527386e606f414f8392a48b0acc319839f04c148e60289272a3eb03e402791f4a453072c91451db8d2e476a8cfc077233d468603b91a0a31b011c8c6517f809645aa22ac07908a9028e03980a2813f01cc04f423180b208c222bc07908ad116e03c845a8473016411c423580b208d2119c059046508de02c823684c301dc130425980ee096212dc07704b5097603b825ca2b301dc8ac425f80ee097a285c6830a1510ae02d842a827b015c09e414380ae050a0a2c0570289019602a8064813b01cc04e409b80e6026a050c0730141050602b8140827f015c09f45cb8d02172a288c6830a211436341850c8a131a0c284450f8d06143a356c67f0d59452603a914882f701d40bd417980ea05e20bfc07502fd10b602d842c885f016c217442980b610a28a2c3ed22fd1d4607492028e7b00fc8ba473580b24512371c19f00c503ce24186b480bb1b8c02e90f72242420c887829700da07d407990a501ae1cd47c58267030e092c39e87cf0dba0204017918f1db91cd63a88edc87171cd412540f3a21e07d4841806d22420a5c3a28fff01e63e2c06982670062062492240f39dba017e02b805e80bb1b8c02e838b1d8a03cc73a8eab1d7207d4702c2991d124a8c71540f39d7239d43a281c90532015c0de83731c0a04f414c81f501e649ec8a8ce45031238aa702c06f1ee23f9413380f70312093438481648e8b0724395c0570e550e2e02e8ec500ba0e2c75c47378c321ad2394c75d072b1ff43a2438b80ba0e2c7558e7503ea01bc14c8373049e1cdc40e8779037a0a6474483b907291c2e0c28e8887170174371870b03ea072414c8057027a0054079810501f60e2c3948e7498d3120c8b3472981be01cc1b9927b0306027404d86270af61ad4341866b1c0a18445508c688e170174755406381be01cc04e915101350176371805700ba41e4872910700da06f41b982a303ea093c39e87cf0e161d447bd80630e0a426c0c3927b01ee48e47f7470580ae072409e406380da03cc07d816503123fba02ec6e305321c1402e907700da1ca484a80d707721d447ba818700c64a9e017803d217608ec135920080c7015c0315239a47204f294ec6270515017614c805700de07d4394875100ba3d24832826704961cdc40e874d253a08ec836803d00c54a8e0698267030e001202ec29903ea4a9c02b92a3047604f405a923900ba4a9401e927b01ee3f5a953c0f301f649ec952d2a5030e061479052a59eb206247e252a3853201bc0fa8373049e1cdc40e874d2546099c7ac80d724c54a8e14c806f06e6093c39b881d0e9a4a747ac80d3000a0624951803b1f8900160378373049e1cf43e786dd24f60014040529d85324a72951c1831eb206248c48fc4a54342840c28ff8a53b035c1dc82c4a523099c1328f68a4f701bc0de837325220592382c29921c241c403781bd06e61ca484980d70ea23dc41338187049a1cf43e786dd0e164a72005c06f0e3e1c6c3fb881d0e761c1400547518072015c3a8472980ae072493d46e38dc61ca487b91212106443c14b806d03ea4a3c85280d725023e2c133818704961cf43e786dd01024a7e017918ea51f4a0c7c5928f252749fc867528f852e01b40fa826704961cf43e786dd01a600cc0408189249747ec7ff405f8072017a394c72920f24394883903b00da06f41b982a303ea0c3c949472985324a049258729206a3dd41879265a30a479691190baa30b034c02881f1047609ac8c2822a8e530a6403781f523ca406479b81bd06e6034c133824f0e721cdc39e880b103a1f3c394874d0dba1c2c94792652042061c94ec081000a0592932c26701a649fc815823b058a0edc1b251e583ea01bc14c929923ca3d2483280d304ce0ee41258737103a1d3416451e5861e07040fa806f00a20a641b9824f0e721cdc405881d0e521de48f29265047e0edc1dc83652141)) (q (ReplayFast.packedGroup 6 0x11c1e492c124b64634069836506de092c7318183060a1aac39c921124c206ec07c8efd23f2487c36e9255027608bc04084930a2614642e680351de23b9c1f28430a44b0a549128f831ff2099c0698189006249a2912c2952582092c93086dd257a036c06992251c564b0e3a88f68a57b4abc8ba927f245200bc95e8f68a583099c948927f1c55489677d927f21b11be637c9207a40e08fc9418ecea40f08ec1e480df03964a040f68df5240e3a6a392c1f50e4a489495fc22b049e0c141b883b4a57b060c04052bb804e005410e44d78e5a135a8cec6b50c46087a384c6ab06d105960b28709049d0a1e021919d013a04b4143857f0d691fe6259916287d71b3c3ab4063904207d400280630ff23d6413380d307d51fe63fc80db01a638ac7c992bb0ea23e0c7b4824d23f63c8295dc1f5052a0f2493f929104961ce4954d21f04560c141b247f983ea4aa43fc8e2a80c7018c37c43fd83ea0a5413291ff04960d1410bd2010e71018e10b800501be0ff406d92811bea3bec3718e4525763b3c1268e9b0086018c0d1848389061ad295dc1cb0792164477e814b257531a615d86b887fb037c0028073042e20849408df50dc639142d28e9b0086018c0d192b704c6027c6348ecf0292055c7318efd01e6015c22f8df50396014414a806f1df60ff418292390e5e1cb43d592b91e02126c25f52b98576033424986e90b8706fc77f43fd827a050c083810507fa14a4311867d0b86121a634c45f1bea072c1e48c691df64ae495dce63230f0c948c352b980a20a5403781bb1dfe126437bc6e10ded4ade0fa83ea8b4b07d413283ea842f2084002821701a616947ac8e2b24fe034c0fa829525223da41258739243e08ac18292b11f064ab412687451e414ac691491fb2415169637c800510424a042d292b0a56b18b478052b398d202722d2c0431bea018c0d186b5050e1692958cdf503ea0a5474d826504961ce490f822b060a4ac43718e44a5633a6c1268ecf07920d92241c28707b3120c04f4217904207d410b83d91eb21fe613383ea8e473d6495287231f890f660fa8051052a01bc9548e2b04ce1fe412585cd0e7249848fc921f0dba08ac18292af0e8a398c0dd80f9026e1ba4289842109263bc421883d907ca1b2c01a8ee6a55f38ac8a887231c894aa6072920325514ab67c182f71e6d4aae25980cca55307d494883eaa54f01bc8ff838b04ce3da2391c0310101085e4108005042e1c8c37c51fda1420bdc810472383ea01bc0e580df23c2067c131838b076e07b210bc2170df34a0474443eb852a0faa0fec21d03fa18421e0c09f0b0606a210bc821000a4a0410b8e451d9e093474d83c104c6169602180df0136068c04f8df50d6a186451443c183ea01bc1e0838a842f391406f821704c6099474d80430136068c6fa80df23f9085e1e480f703ea0a5412587f91bea037c0e581ed0306068c10b91fd1d35085e0fa82950e72487c115868f0e461bc4930805100de085a26bc4a30dd10ff6013822485ef0c2c10cd2390df247d210bc0370d96085c10c811d0b4a0bdc1fe85b509ae46c2951c5c908254a6624086b4a31b200c8c681230b82040433e8327251f1aa41b5528b8e3e076a410c8211d554676020812d0246026c051802701c6467411248219042424c9408f71030e0a5484980d71ee2099c9359223216949ee5149263142149ae01981f324d30204921824aa4c7186c14651ff80de09940f9838a90430a544108f7104ce034c8ff8eaaa41b07b4905c57d035947fe07291fb1fca062401880810daa489412581f3240642d21f5d1ff04950fa61f583e90cf9481e0d191fd8d6a010c14391f18c3e027a8c3c227028604141c483b50576461634e86b8a2431d8c3ab510f850e1ad2126c29504ca00dc02ec1f305f2092c10b87230e71001602e8305049a00148904e058b8e087a164c03b22d50b0e0c48334800b461c12682c3000a443c75c8f75212a0ee483b818701a601b414b82c88e9b0a5c11d874c903704a42c081aa8e9b034c019826b10350b26953918e800b0b0c1268297230e07d48c292110e9a001484190651e920ee4068826705910016126805d060a07d414b9187230a1ce490f822b04761cec3be82c3000a381476e4005a3e2001491190ce800b034c1338005243a4a928f8cf591f160ee49395185849647c41338f488587017412682c3230e46147ba51e78b8e1ad23a5d1e7027d1c9e0728727240642ea393c0d3052e00cc0f8826b04561c9c39286d70e9602041628183076e45f28c2c3051d720a5c93f918521750b0e1268297230e017418281f523fa0b0c7a4826704961ce490f822b047641b493f8e74858707d414b91f10e721cec90f877d045608ec16192931db90b0e11d81f524e60edc15f82c3240e38ac74d80050306454407d9268a40f45f48ba8183007a00147b451fd849a461c02e830523fa420c80c92991ce9480690f9238a3fb07d414b91f10e761df48fe928f1db947f614b8373037a0e5a8f8c24f04960dcc1338f8aa30f093402e9187060a44868909079037a441c1b9829f03ea16128c3d281230e3ae2371c0410dc5461e1269281230e01723bcc24f24221de28f3c6a1065d461e76e830503ea0a5c73a8373037a16162c2824e866b03dc404432d865a19d419a424d80ba0c1483890f721c243941b9829f037a) (ReplayFast.packedGroup 6 0x8fc1df82c5078240d41829077212a061c03d813d01f6481a1fed2811ee90f0618591f4858b06cc06b86fb0de61b3438c82c503b2098c0c1818724123dd2126c063049a034c7ba92831d710936031824d1d710e2e2d38610849b03cc031910b20ee4a0c7ba9175005f00bc01d803d1fda42ec07b818904d607f617c808102361bc436c413b8c2a1842031c5c1052e03cc03781f500c6099c069824b0e72487c0fe813b20fa08fc1c58345247104ee2e081f5052e018c13380d300de03cc09d923d005e093411f83bf071509368c78ece83fb17040fa829700c6099c1258739243e034c03780f303fa41f411f838b24720edc1df83050616419480c87451f6e00c473a91e7030645f20fec5c103ea0a5c031826704961cec38f80d3027606cc0c381da80c7170407981fd1e9241f411f83c1049a018c06b83fd09ad093611f8e0b0dc63edc12684d79cea488c83643c18b8203cc0fe907d047e3d240fa84d703a6035c1df86c9036a406473a80dd0fca01bc1c58263241247fc836804301ba0f02364ce75047e07d406b806f077e0e2c13182970d92482226bc1fd1e9241949418e7483fb01bc2e0829700a203cc002813b01ae06cc93d8f83047e07f40ac814d02a63e5479b8f2103a203ec09e813f060a149c7cb923909ae3e3a0fece2b1f0608fc95681f501ae0efc95381b303a600f40fe818323124a920fec1fd1f0549ee09d85c101e60014940927a8d93060c364527b8366035c037829700a23b3c11f927b02b205340a98efd1cc639140e880fb027a04fc18285271dfe48e426b8ef0a4f7035c11f83bf23fe3a6c02181b305ee398c0fe8183030a462472241fd877e08fc06b82970d9103ce00280f303fa441c93d8ec51ef6439414e90792136061c068929fa4d64a4691190c0a4d709a4935527ba5623b12363c6e70f9a16220fec0f3000a170436381fd1cea0a5c83b8f4903ea49ec90e8fb6a4f7035c0c5803123cd486e170837483fb486c75c81fd24f6051c90e8feca4f74b0481a41fda4363ae40fe823b23c949a6233808283fb486c7ba81871d72074c7ba89f9034e00ec93d8a2904c609ac0fe90baa437486c934802f253e463c948529fa4d200bc0fa80d7052e051c0a7929f1c56391477e8267030e00d41258ee724c2141436e8129010e00a422f840ea4d307d414b923d1c5649a479b92c1844e4aa600a918ea4d30a5c0fa923d028e4874790521ba4360a5c0fa823b24d24a7c95452bd8afe142a934d23d1c56488c7b4521ba4d2486a948ce2b1cc600c492d8e44a437486c92d8f3704ce49ea934d29124d14aa606b8e2b04ce061c95c824aa52300bc10c830503ea01b406b92a905124a44508526984320c140fa806d01ae0a5c91e8e2b243607d401d92691ed24aa61b28a29076e0e2c13181fca4d3082c1328289142148f606b818723cd486e0e992a5240f069c4fc51e784ce49a2363c5c1052e03cc00286c720ee3d24832826701a639d493f922920da060c93546c78b8203cc002813b1eea42543638eb8a31b104c31191789043134c1f546c78792034c14b927f245242ec0c181f104d608ec019808125521b622e0d07110424382079d28101e63b122d2d1810d8d14a632886b481e74a040798eb889070f240e5918681e74a0400285a500a207d48c680e301e608ec74d8df51cea010c09d92070a52120c0d2c0e3034a120404e452981ae39d40d98e9b008637d414a806f1c8a479c0aa81471dfa398c19281d1044e050c0138107020a14a4293867d1dfe3bc42e084a3243608828f3c2951cea39140c280d71d36010c07192b90496098c04d809f090206a28c6c5a503ea01449408005257a02d406780df01e608ec74d8df51cea3bec7448043247a39148c6808f034a479c10f523d836637d40c2923d028e398c19282270286009c0148107020a1a7433e86b90bb2170431985b0a47b0a54037923d04960afc0ec8719244a1b820fec21f0c2e07f2031c06320c94af62d281f500a20a54037928101e608ec74d8e751df6010c09d81b301b6489437086e90e3249841258263057e026c0c181de81e74a040798e74a56f1aac2ab521b84c6489a8cec67f0d691be609b86f30dd916964109070850f1ddc33340f38276208400280f3016e02d406e80e31df6035c0d981f500a20a5403792250dd21cb493086cd0456093c182837124360ed2079c005104204ec37c92bd01ae06cc8ce8efb1bea01042d28e9b050e069407992b6a33b37d402081f500a20a5403792250dd24984125826304ca026c04f8e9b034a4672079c26301e6027a95ec04122d54ae60d9928ba5161cea91ed21124aa489624c8efe8df3035c0d981f500a20a5403786f9016e02d406e8e45030a03dc0b28371244a051c0aa8e631dfa0c940a183b50a4e0edc7788eff094648f2912c0b5016e035c0d992b9076a0edc91281d8a5730c1419282191cc5489605a80b7052a1c8438c86cd24361c9237cc1d303ea0a5437c92b90496098c132922498d331a41da52b980e6035c0d98051052a01bc908926124aa4a0472281471cc6015c0e892b91dfe129c78046f983ea0a5437c824b04ca098c0e99225a5023a6c02183c101351be606b81b30e761c7c9408e45030a076a09dc821000a018c11d86f902763a24911908e827708fc11d81f500a20a54037922523f637d474d8ecf1c56))) (q (q (ReplayFast.packedGroup 6 0x415c8bf87512096414c01a84670932202a889d16d211e43241e091118de647a284dd02b05ee432239dc07b21351c8e03d82ad078e0b2416d92a504c6092c39d92610e3e1b740ed8722a1c301ec7cb50799f520f047fc4f9787960ab493f872e815f0a740fa9079015e49f47ac81b321c21f949528f2101ee05941b891071f2e3e0a883c1d1055a0f1c19283b4a1c341e493e8f590366074402a82ad21c221960b3886522031854872c6330c1d43860c192a500764622057c29d03ea014484a927d1e6e02bc7c192ad1f2f08f48b68f68815f0ab403783c705b6098c12582c9254a02bc7cb50c1a08208f48154167853a01bc02880cd0926420c1db91ec815f1cec8fb80f9015e059a84ac1b30376408283cc055055a0f2c0e5907922da017c7b490951f0608f441b80cd0926420c0df8f96a12b45d400a8226a10f072c1da8705020a0e22841c29d03ea01bc02886e50dd2487c93092bea0f307f40c187fb0ffb4a0c79b47fb83960f2c156829d03ea06ec07c816506e20ed418291f50dea1c1e16d92110843098c12543bd80aa01bc0399209019a04e61318493244d002e031829d000a04e407380e101d639d476e8e891c5642541b98187001504e6031829d000a1c1c8418e750ff6419493e8f490272406483c818b0fca3eda09cd27d1e921fec83281b700a20c3c09c8fb703161ff43798719077a076209cc30f24fa3d243fd9065036e018601d8e0b053a07d4037805104d2092c39c921123f2487c92a8139045e108403090868ff70a743fd818325063d2483cd26b1c1745b483647fb853a07d49418f491c1640648be916d079a41b483e82690ff5382e18781c11c1647ec7db4e0b853a07d407a81350dea4844125826925351fee11e824b060e085a383c063053a00143fd907921821c1c76e8e0b1d111c1e14e926b0e0e45b48674707853a49ac0fa82c30e0e43843f2916d1fad43868b6902aa18301ec14e81f5030e4a9474490a506e6093c39c91f924a21f948105079853a07d47f790791dba0dcc0de82c30e0e093c7228e630e761d143be8305072d41e614e926b252607d4161916d23f63f5a7f7c07b053a07d40c181891ef63b748a88373049e1ce439d91f90efa4944184917b1cc53dee925829d03ea0dcc0de824f0e721cec8fc877d24a23dec8be83b7079a0c241c983071ff13dee8fd8fa88ff7018c14e87fb1ef642547f78edd1d120dcc0054f7b8ff6018c14e81f5000a41e476e8e2b06e62024383824f01ee398c39d8e4503921df40cf8f7aa0f31fec7f7c06303ea4a047c588090e0e03dc79b87e51e411fee0028063053a07d4037805103061fec84a8fef1bea3b747158e8906e640ec0c2824f050a3914908804124aa027477f849925323bea7f7c29d03ea49f483c8f8a8ff71fec031829d03ea01bc0288fef1dba38ac1b981bd00e6093c39c921123f2495492884931cc6015c9434fef80c60a740fa806f00a201549418f8b06e606f41278739242247e492a925109263cdc0e480cd070e211240ed0490782449a3fdc18300c600141578fef0ff63b74715837320760a141c3881c8ff71fec84dc2c9254942560de81b3214941e695283730fca093c79b873920ef47e4928503b8306482404d8e89008206147224fef800a3fbc81ac0c703d93fbe14e81f5076e0b341e68fef1f163e0c1b981bd060e207e40f824e9fdf2cfc9048e9b1dba3b3c11e83070ef5018e0318eaa9f2b195435a4f8f8caa459a7bdc1ed06130edc1e69273060a1d141844e0b86e606cc005c00b03b51b2636482da903b183c53941a381c22cfc0218281034603cc04f41fd8796072c0f64063a1c241c400292811ee2018c8498187103a07f236dc2eb0711046e36c86db0de21c7c08d834f03b12076068926b0542193488041fda2da42d2031cf7121c247ec7f280f703122074876806303fa035432b90fe903b47ec7f28f7101ce43841e6927f216a07cc16190f7055a1cbe16d8621051d1c9e1ce80cc8e43187c8ae46c9850a1ad22e0c3db08450ff601885c0858b18d406641fd806209a40fe40f38c3e1ad2031d27f21690016079800520f2018c762911921ca0b1488c90e507fa033c364909b02a60b247f746c9819e441c14e92810d910ff68729107053a4a047bd83fd2136061c94f43fda1ca0a741fe4063800a018c76246cd8e5e135e3bf862a882b012c2e48414858b08f49484063800a018c84d9107058a033c06887fb1ef50b168729079053a4a047bd82c5231d018e00290e501e64464031823d24fe4302031c0e5000a441c872829d01e6446426b80630d933dec06a912522c2448c01a91fb22d63fbc01e90c10b8309a402e44d7800a441c8729079053a018c7bd83fda2ea0b1601d803d1fde43040acc18924d5018e002910701e64464872907905ee017c81d402f806e0be408d400581e600142e08063005e056475c424d87d2104a0acd10b047e41dc036829700a2093484a80d70366054c0ac814d1fda444c81a80fb03a204fc09e8527060a445488884a30dd21cb411581f123c909369408f75221608fc83b824d206a1c9c18283450e8a3fb40c4874d24fe42ea126c29706164992017c5c101e6018c002824d1d72442c84a83bf20ee06cc06b823f052e0b141e0903503a20ff4017818703b21d3439090bb0d9a135c40e81ef2529135e83b9095052e) (ReplayFast.packedGroup 6 0x69402fc05f0d6902ae0e883cb240902a606783c714e602960e5920480bf0a141ec402f80be00bc044ce2b01aa0862017c2ad014e02a40558089254a2cfc1fd80a503a245b424180d11f063da401786ed0dde1c9438d83b703b9120e7ac90a107fa423a1fdc3c107f603447c1823d25850fee850823d0ea2423a1e0c3c101a203647c943c19eb2035485540a5a55a03448fe408981560f2c044920b22f902261e582ad03ea029405480cf00a20b6c131824b0e72498437891f90dba41e407b83c101aa062401887fb023a1b14044905307f6458482543c19e6e0f047c140ab855a07d405580a9019e01441e3873b1f2e0b6c9528b3f034e098c31080f704961ce439f92610de247e43bf84830d96034406c8f371f2647d432782290c563e62365c6dd014a3d6406a8031011242ac08e86cb07f645848534483a1ca2b2202fc0a9019e4a047228a731bea0ab41e581cb03463a6c02f8ecf047a1c9417b86ed1cc64084017405f83960f2c24187231cc500f60058005007a017c7bd91831faf38ac0688e889ef7017c005800524fa29ce74480d90433195c77d405f807a0014031800b0152033c02f91831bea3b74715837301aa3bec1c391670c2a29ca02fc10d00f6067c8438f7b0432017c8454b3f9f8a03447904217842e3ffc7c5912707fa433a10bc1f506e6085c030403d80c607d4002800b019e02a401e8095103b3b7419a8e44812b033c032403d807a429202ecfd7047a3fe201ec05d030607d47f79087012a017c7158f8b1f0645d411e803d015d017e59f805f1d3608f4767409583ea086404a81f5167e4824131824b0e7247e440e92512181421e0fa813904324a0c04acf8b012a3cda10cc1f51dba398c04ac37324a248dc127405d8432422c04a927f00b902560fa908d06e6093c39c921f24720c1c950405d8432422c0c18fef210e01748be83b7250202547c5508b83ea3b74767907786e6085e1838217049d01760fa909b21164ab401b920904c6092c02e8739224e41dc820421984324296952927d0e171c2c722508d9ffe06148524219830604e47f7908b25063e2c10c8f36a1173b747318219861e0862843cf7b1c89420e31d86b8a07713542ae400b800a002c80cceb91e03039c032402f81ee00ba705c5df0855219624c86e08ef7008409e462d80ae07440664421804e048a1dec69d0d79076632986b480c301847c14139839249b2057cf6905863f5a056c6190c2102560fa877b060e0c147c1874500c30b0c7fc400b80c6001400580af1cea039c03090190e7641f40ec8061203207440738055055a0a740fa8095015a04e43f282db04c6188412587390e7e487c3bf9239060a421c3168e0b0c7642320b3c6410d7104e61e590650372422a04ac0e703a2015415681392106124c066801322ea1f9404a413983a2039c02a82ad053a07d402883cb20ca1f947db809502ce060c0c583bd1e9102567db906500e63d240d3818b10d9018607382ad00c204e40da906507960b6c21080e7245245d404a8f968273018407382ad053a07d4037805110ca04e416d4e0b9f6e419406683b500e60e247a481a70cf2062c30888a090cb0f1c210d07d03b308f4705406180c2070c845406180c2108483281d901ce0ab414e81f505b6098c945824a884307640738055055a072c8418493019a004c8ba41d9876e0f2c1e3906520fa076418592010e3901860c184211e9201840e58f0080c301840c184211e922194780d0650316460c7db486581ce07b2030c18308423d2407383cb078e419483e818b061601847db4421853a07d40378051241204e6131908b0496484492a84a7093242343279088815f0a740378051015e039c07580ef1d123bec0d981390dd21f3c32692b48273126c3268f008237496c8838e4506e203dc0b240af855a0a740fa806f00a202bc08d8e6300ae07444058ecf21923a240d98139047a3a6c4328e2b030e10840ec83b705b6098c326865704963c0477d921109364952210c06f0e321084370486580e6490459f80cd076e060c8f74139815e432474481b30236398c0e88057055a04e4715818710c904e60d9829d03ea01bc028807302ce033409c903aa19302bc0fa829d0236398c4058ecf03a2015c6fa82ad079640842e18e2b24d63a6c16d82630506092c35a92610dba4abc0d081eca12b15f482bc6150d69170e1e58df5055a01cc0d180cd1d36124c11e85c3210540861e581d124ed202e0e883c7230d046e14e806f00a206ec08d8ecf0782460437384218c9a195c780849b1df5046e156829d03ea0f1c08d8e2b10163a240c3842090170f1c0e58723a4ee1fea08dc3c7055a0a740fa811b1d121c8c210d2b908411c8e1e3811b1d1206ec6fa829d03ea01bc028903b030a098c1428e45049601049089255244a3bec0d286b4823706ec156829d03ea01bc02887fb0306046c383c70724a9108621082da8237072c0398df5055a124c91280cd1df6004495940af855a0a7405790e10e461cec405926b20421f9408d81b322da423a08dc29d24d645b408d438b8c2a0e2a08dc29d00de014484790c91fae03dc018811b0102098c16d864d0cae0edc86d90d903b2126c8f15021a2da423c0d981d100aa0ab4432908e901701ec3f292a48e77089c00a916a8e47438414e81f500de014484a87230e7649ac88990212056)) (q (ReplayFast.packedGroup 6 0xe341bc839f12a10cd612b838286530b5432c432785c20dea184c1f904b50c1e038806f05090bde40887ee837b01c403786290c6606f2176c7f10d6a0b0e038806f0c3a18544f089e9050b16842fe42178c421ad20dec5fb13d106c626a8560834b01cc06f80cc83430f94214419f808a02720b2c45908ba0f9c8b941598dae1e1a0a8c29907720e4a09cc681044504d62d6860a823715f40d7410b8ae215ec0bd8015013903e601c809c81ef07340818178815f189c24740ab8d3a1aea052c0e700cd02560e6813c80c30704187813480bf13942b8856680bb03f40e3819702f100f606a803508ce0212005c17902fa042c2b34005800a002c80c402f898e18b2005c0ab000a00f40058e7520ca015406892851e91002e01e80ab005e002c002805d00c2033c8c18e8901a238ac02081a5230637d402f4061853a07d404a811a80bb00f4055802f00160014052805d015e018474440af819e1f92030c0d91df501761e0829d03ea4a0408d403d80ba00f48fd8e74807b017401e80ab019e00bc005800507b20f2c0e581ed034201848fd8df51f29018605580cf000a002c017805d007a0f640e583cb03da067c8fd8e2b01aa3bea02ec03d005e0a74002805d1cea3edc83e916d05ed017601e80ab019e00bc0058005015e16440a881c900ba0f2c0f6857d035a4a047228ecf02ae3bf202ec591053a06f48b69281042e01840d8805c815f02ac067802f000a029414281c901aa02bc15683cb03da15f407b8df50d9238aa07bc1c9019e0f2c0ac81ec815f02ac002800b005e0a1406a803d053a06f48b680af07f63da411e8216815f002c017803d250206f201ec0ab014e00bc14e81f5000a00f405780f70e8a496c8c183051dba0dcc2c240f7800a02ac067802f03ea02bc09c81831016019440e40af814a195c00240a58156001405281d301b20f0493e8efa814b02ac0528e8925020f02052c0af0156029c067802f053a07d40058005014a0f6415683cb039607b40c1819f03420ff407c816506e20ed434f83330d7219bc16140a5814e033c8c183cd1cc63bec06a8e2b014a0c1a057c0ab000a0c2405580a7019e00bc14e81f50016001414280d501ee02bc15683cb064e072c17643279cc64a0479b42ed83da060c07c816506e20ed434f83330d7219ec33c82ed05de0ca40a48e45064e3c82194cecf1f060c9e02a873d00e600e4066802d09660fda057c1bd22da0c9c8249041205608f40574327a5023c840a483fa81ef0a1406a80a7019e0f3419a80f7018e072c183916d25061cba183c29d03ea3b741b9830f0b0903de14280d5065203dc1e680a7019e0a740fa830703da0ab40c1857d02ca0dc41da83270d72120c7cb8e2a89074a0c6fa82c287fb414c06a8f3687f744d406a8f8287b347ec0de43358ffa398a194ce4525063c82184ce8924fa0f02183c0cf03ea0a1406a830682a305448089055029244da0a8c30902ae05447d443099ff2052c8204307879a07b40c1881d25063c8419a8f8a8587192435a424f8afe07f634186b4834701cc0d640ab805e0a740fa800b000a02ac0fe8e751d12046c73a8657034506ce2c086b4834706cc14e81f500a201bc77d81a31dba0b0c767814d1cc603ec0e8813d027e3bfc18285130932495437486e10dce484439687190f9a093c91c858706b6058c0ef42c39df6068c76e83c724b6398c0a792491df9068e0d981f500a2068a08dce89036639143858153028e046c40e41fd9e020012057c29d03ea41da055c02f0016001405580af23f637d47c740af853a07d40578e751c8a07f40c1881d0b223bf477f8157029606fc08dcecf0236398a0fec0eb058607f40de42c381d604e4731859102963bf2141c69f0d7106c68938157227902be075806481570014075802f053a07d402880ab23f639d46fa8efb036202bc0f68183033e0684715926b05063a6a0dececf053a07d476e908b06e606f4183835b103d0a0e35a82831c0902be1e58edd06e61de418440ab800a03ac01781f500a2002c14282c3015e39d472281b11d9e052473180570156060c40e85c3241502ae0d880eb03da3bfc1e581bf093202ac76e40af800a00bc161829d22da02bc7db907d05ef41b411e83fd25023d22057c005005e0b0c0578159a502482a057d16d01d64a040fe829d042e01740308f8b02b2433a030c1f500c208f405742c3853a0bdc73a916d25060b0c8368f49030649aa17bc3cd050a03ac14e81f500a201bc17b81b103da060c40e82ad1016398c0dd8eff09321c1a0d8c1b103963b740d1c1a31dfd0bde075916d25063e5c161818305ee3e2c93590ce85ef202405780f724d63c82161c0eb250645b41e681ed018e1cba142c1f51df6422480780eb25063e5c7c982c3227500be0178eaa84330c8419481dd87e20fbc33e41a3893202ae037829f06e647ca017c00501ce0b2401740a98af6121a017c005001645b485a81f301ce41c47f280f7005e424c0a98147030a43b481888090e7643da017c00522da42d47f2907103e6039c9408f71058643dc1e581cb2419002e0178eb9012a002a044c3e9081d018e255842a805f002c017803d812a39d2017c00b00c6001401e802f0152460c04440a9805e49f46fa80a91d9e02ac32b823d1df63a6c06c81a31d1102ae0548ecf1bea010406782f71cc602ac74480d91df6) (q (ReplayFast.packedGroup 6 0x176e03a8e4e817f004c058916b017e009443d88310aaa176c4498133238a22122edc67f0bb515be0ad80210026048c01182f50cfe0ce43bd80bf004a01dc03a87b910f621fc418887705ca0bf43ab87630aaa15bc44985db89ba1a5c2ed85328adf0b942b747b982b623fc0108013024602f4011823106721dec3dc880b2112211247fc07900ea15cc82a480b8f72056c0108013024602c48b5877b101615542bc8739128e04cc717480b8f72056c01080130246202c70547b982b600840098123016245ac19c877b00e601dc03a8919108623bc47f82e105fa1d7c38a87b90aaa39223dcc539029e1e140c781631255056e0108013024602c48b583390ef601cc03b807510ae056c48c884310f623bc49282e105fa1d7c38a87b511fe1ee48469077124e01e426a805f12551ee643d884300f201d40e9818f02c624ac2b8805f0ada249c26887b891ff3e8c7ce83c91f49215e4d888ff107e046442b48ff822a044c47f49b1906221dc08b888e82b7056c010801302460ce43bd807900ee01d442b8945111e23fc17282fd0eae1d8c705805f136215be34881331f460c5a0adc0210026048c05e8023046202c48b583390ef63eb443f883110ee0b9417e875f0f6a056c7198e2f0266053c44984f909aa15bc44b415b85ca0ce443b82fd0ebe1b4441880210026048c058916b02b53eb60108013024602f40118231016245ac19c877b1f5a211447882df05fa1d7c36887b5211e056e0e983c902b638fc1878e36a11f01e403980751f3a04cc4a3805f12961354846c4f9029e38ca7d6c0210026048c8438e0a9f3b3e6c78581871f39382e3bd8339017a008c11890891f5a02fc0128553230a382c2974fad85ca01dc03a908f05fa1d5c8468fa302660c3c4e381631f593e8e7d183731f35423e03a89071206058c0998f9aa11b0b943b1876d06ee058c4e3908b8d22472a844c2e500ea20fc43082fd02c61d5c7cd8fad0eda0c3c1bb508780f201d483cc5710ad541de26987b98a7e13e228fc691026614fc08a851f0f7213e2838c5a1048e419622385fca0bf13e482ec2fd20b71d843db481b80e6008400980751036069a82ac4df0ad91dee05d877aa0a701cc03a905b1f5a062c79f413980e6004c03b80230d6a04e4147504b8c420a32824c7f10ee540c63ed85b4a05708444b84faf80e601dc03a8f4120ba062c7d750218b4216da80cc16313b115be03c807509ca15ba808c07900ee43927d8c07300ea417c7a1818b1f613ffe1a5886c9fdf1a5c3564f4b831606147a54fe58c6619627aec1891eb93ede15881ff04652eee5e48bbb08022eba102c205040e19f27ccc0eb079a0b6a7cbc0e104f6027a7c9c1cf070205e27c7c0eb1f17072c0664f7b896610ba7b8c6150c152b260e58ac89eb3072c15683cb076939d602b8e749e9f13943644f378b4216ea77eca73019a01d41c44edd88c6118478e436d86da1a5c2a98eb986ca1ab2755c59f0b46340273ac05b0a5d0c6e25986b886270c4c32f831a9c0b156c2244b3f84ce2cfa6fac04702512cfe0409243249d2b2615683b494e701dc15980cc93df188404f49e9821247723a9c04f0ea52786169862713ab024c14641f3852a07cc132824a939b07340818144901312bc40449b9839e0e0415983b493470e048d0499187320bac1c149718b3e16da4a8c7e10fa9242e2cf921491c715e435a489d8af21422415c4e50ad104b607e8178824f04b400a8126903f471c0c9481d89be1422405c5550f0920261f6842a8ffb16d43fdc79b0fdd1f9618086630b75105e30d86b4881b103400c84168f0f1d8417d47858ae6137c285477f8cc616d23bcc7af0fae16d433084f68ea3137c287473b89ba143239cc4dd0a151cbe3f587408e4b10242e54723a39e48d238dc25707111c663d887708e17169c305470783d20f4236ec575089e159a365c5770d9305cc2b4458580da01c40d884d50f861ec427c43d98f0a1e9a1c9c4df0acd0bb6339856685870b3c93741bd837a0b0c3e487770d721afc349839313dd06f616187c50fe206f2161c06d00e20b0c26882ed0ac22752176c2c30ce61ae4319863b0c7a1af41ec882b00d201b4038806b00de13ac27284ed08622734176856b08ae13242cb81cb034a3d3c7a3851d027e3caa176c4ed0ce61ae431d863d0d7a15940e7846b019a05e426783810b2e06947ba42c387b220ac034806d00e216144dc82c3113a06c44ea856905da05b41bcc46b0d7d0bb61c682c3113a0f64415806900da01bc2b4817302da254423586b90cd20bb41bc446b8c7a18ec06685fb07ef133c2cb42c38b0a26e41ec882b00d201c403583f713aa15a416184b7098e133c264899113460ffc235879d0f6246644e6869d0d7a1ae40e786c58c7a0332161c3d90b2e074c36482c30d891b26036806b0cd21a0435c89e10c6606444f487130fe20c1a362c3d90d6917ee0f381e1019916161ec858487271b041c942c380da01c4035861f0586268c3fa87f30e2e1e842368191096e170e0e985968b0b1a0c035806f0d6a187431082c313c2238c3fa874904ea085448542ed87b20bb43b94483834a165a1fec11903250fee3a4827487ef0f640368071036215844dc84d109b6273434e854f0a5a164c8b2850887b301b403885710af227540d889b887270e4c4b843c184ae18321c9c06d00de) (ReplayFast.packedGroup 6 0x1a7c35d43978136457404f41698ab605a20e2c1c5054e0e5a39fc295167d1b361e4838289af037c0cc809a85830674096424b80a6173c03885f503ea092c366822c84970b0412584d70e7d0b0616089270c5522261ad835116fd102e20580470b951d160f584cb0b2d1796258860707ea115a195d185077a153c4d885951112164c3a2832b09ba1a0c296850922ca179433e4945899625062fd889a92331fc42fb49078fe21f12481c16522f123ee09f833691e31d8440c86a49117222c4788a09022e2cea478c11302322a72445ca4915de045464d482d905a214c08c883c90e723c44398117111523c608a811311f5237e7ea8fdb0a323e7a46ec5a10b4636e246cc07f0f0d232e3228700918318e445ec69b0d7122c620188a58b4216d2450c65d0cbe417a44dc57d0b2d225e34f889387461af2447c4e50ace202429b4885880216d243fc1cb14e521de3598871835606a4020809e90a3113c24748438f421f723fec5a10ffa17da41dc5a110631f543f585f69037189c04c828c8f0f06548e384fc8ef7084415f82768c270114051451f8b4204ee2db80bf8f0e1f7a010ce6f000b02fc002802112b2232c48c80bd0162004c011823111620d2c09d822912a645ac2f4894f0442084474a413b919601e4039801300ee008c86e8f6f21da099c13490e32162194c32b82210b92122c87790e908c22502010c005123202fc3bd807900e6008400980750bb622a443f8947027615544a28125108a134c08a81330a3e3e6c7d48f9d0ab616342b5894a827702fc8b74005817e1dec42185db0c2622a400288dd22de21c403c80730042004c03a8555024a236441d84d3022a04cc28f8f9b1f523e742ad858d0ad6237a002c0bf1152176c3bd8005112604ec45082470162004c03b883122d604cc72b413b9152224c0588079004a004c03b838b0276226c3568555111e20c4442916b082604cc2018e5e800b02fc45e88a90bb61dec40d855902c645bc03a80731e5601fc010801300ee155409289070b1a1644460800510c2269c4ce8851048e04cc80a486180f201cc0128013231a1222002c0b1002645ac03c802500ee01d42f9838b112e0014209899d10a204cc481481b817e22f445485db00f201dc03a8f391036091c00288a502761ab42aa807900ee0e2c3bd8073004a004c20988770af615c42c589c7133e218409988f090ef225c43b413b80f201dc338813a90ef1dec03980210026049443b89c7136a267c430807f022a04cc78548a580f201d483c89d89037008400988a50af21a4c356858d024a206a79cc38d13bf1a4c35e48a591520b941ba87710f621a4c43b86ad138e15544da88611017045483b46138bb6210c40580bf11d622947d6877b017a01e40398077004601d44d5807f1e72091c4fb908713be058c79582390b5a18fc3094f3980e601dc03a8f4102c6421c4ef4f358afe1a0c0794939871a1dae34d876a92570e3435d430ba18a40a418590b2924b08442de49218cae0f5a483c07500e63cac8298fb10616241c7cd490380e601d4478899f0ab6393a478c8f11e72118479a48f188c6119482648c1a10240741859072917b02f401182309177191435c4843901624e405f88bd108621ee2aa916e908724942ed887b02c602c4010801300ea210c092916b022a38c2454c5531fdd202e45485db101621ec45d88bda10e24aa45dc16300e601dc03a8f43126a091c7a0807f1f5a2482405c77b017e22a440588bc9113137434e85309017176c40585791111202e47f86830bb6202c35a857f1175202e47f86150c3e202a45ec8a90bb6230479f80bf0ef621dc47888bb9e86202e45d8f751016091c45e48bb80ee01d448188bb134e091c83a4f75817a01cc011807500fe08c4795489780f201dc1c58073004a004c44b4f3f817e222244bc6191f49222647888771112225c79f88a11e8718548084f3f80f201dc1238f42918302fc45485db00f201dc2b8857b1182091c79f889711123d0e2238fff22153cfe123807700ea22f4481907511770d2c45d48bd80f201cc03b807f1eea3dcc223834b117923062ed857b0ae21acc4604f2b9e863cac1858f3e91832304808880a918302fc80889a71f5e0d2c4605055880a412e40290198f6a13da809c0730042004c03a812903593efe3da880491ab187435a48d18b061232464c22920dd22a646480bf11a223541a588a891ab176c4388fad11aa3ebc0b1908711bd3ebe03c8073004a004c03a8f4320fa1194207907a9f5b15ec47848d1919202fc3bd88ff11be01d441d834d0bb621c40b19017026623742a7907f0a9a2342478c61f11e13e96209848e9f4716dc7a8c7db0eb939be039807705aa412a736c2df02260bf2705c2df05f926c62bc854f0e71249e3e786e8920f062c80949039112058c4cf48f180f201cc264848c91df084481040bf817e0daa43bc07900ea15aa40dc0771f5e206c0c381891f7d206e7d7807300ee3c540c28f509017406445047b98f6a205c35240bf817e176e0f4881a8adf168412385f882b7111c2ae40bf817a008c118802105ea1dec0ad856f017e176c421811311dd176e47f8013016245ac3dc884510c2058c40580b1002645ac2ed480b8162004c8b5807300ea39b470c830f031639bc1e48e688f7323fc03a811311e2241c0b185db0266052c48185511cf1))))) (q (q (q (ReplayFast.packedGroup 6 0xc406a8f3f1dca49a432986d51d860a5c370408180b2016c02a8ea900ae398406080b3003607b477b83cd079216440e18ec31db63bcc14b80db061e126415192191ce6209441483e302f1018602a805b003e004403084f109ea3b94207857b1e7e016c02a8df30d69018602a805b00ae39840a5810d045e01847148df301660044040809d0136189c35a805b00aa120424280a79de610e4772408180aa016c02b8e61029614e4086885310b2160439c406180aa016c02b8e6101ea018473981bb0df20712030c03100aa016c02b8e6101ea016475480c30182006c0bd91dd0306047437686f10de61b6403081371db6029c0da838101023a1c75b826304ce3e64761422f8a72016c02b87850a5e26b2098c05500b6015c7308131139507160188189023905a600f80110af241ca098c05500b637a4779824b00ae398407a8ecd1be637bc099814702623a1c2c68ef70d561ad4310849900b2016c02a8ea9053a05a414b82a51d86192477c41699cd2016402d80551d52030c026801d0dce1b948fb877d243e08bc75b825904b60dc430286031de23be40b481c51ce60e0476d4e698186016c02a801d00de01c475b8ef10c0a096a14ec0b300b6015400880d523e238a2117c1f5053a08bc2e6861d0be137be02a805b0a263b3495b857900aa016c6f48ef31be61ad430f884d1f5e3ea477284611de137a602a805b1be639a402a805b00ae39844e5cef70a2e3bd23c7c05b00aa1b8e7428e8b08663a1a213c4331d590f8671684331c4d0c4676084331d8d092e18889cb07c2016c02b8055009a37bc8608de92192092c7728e871cc2390c2c886b503863bcc37184991c5201ac06a84670ca63b0c14b86f6849743246f4805700aa109c72f8e850386164435a824b1dd1109e21385912141109e1ed8433094643246f48055009a3dd48558e8b0386147435a86e31c5a194c76390db0f1e109c2e786451e0d436e035829701a61baa867c5290b2d43064e581d30622428686490a12181432600d80110b1615e42be81251ee943066f486b4a157015c02a8e5f214b10cc7324f7580aa3dd47234de980aa006c0088683025237a2850c6b30ca2165a84dc05700aa37ac72f84331cd239926f7c3111396016c02c80551d523a9c2198ead0b16015402c8def0a51413613580848dfb161c3e886fc9cd3162c29443119396004400f83110822171420785031bf21ad2188c9cb209a0c4402a84c91c8d0c461f0909b094639a402a90a10622015c71781c308be013437b80d51c2e121446a50a180d601c470b847b1c8939a64e5801f002239a4209509ba136016c02a8e42845707c4115509ba09a272a849c05b00ae19dc3388536a11f1edc3b08302a11b3b34844c4351d95272e4e5801f003600442bd857d0af2103c84681252111423600d8011024a016c02a8e43086a3902844c0551c91272e4e58592a0f701546fb86b49397272c83d852893970f8473a805b00ae01547218e2f1c92147421a8e4100aa016471b805b1c86007c00884c90c96104472685e90b9e272a83fc215060641f67a885bca0e715ec207447d80b601547668ed3086e3b421f0c3e120e611f26fcc01f00221a0c340841288fb016c02a8f091dee10dc21a8f051dda37e400f801108fa141c2074df980aa016c77b8f09086e37e47825073a0e6162c02a8df99bf214a2839c3e100aa41cc7828433209a3bb275ad07b0d69092e24b805520fa3ad414e86451f52194c7778ee704963b0283ec0c3003a188430a825aa0f7006c0088683025141d677d84651c59218e34f8862a0e7015402d8ef6a09b141482650638d02188c8ae483d8c72179a1f1c6a110790f8602a8e4a8623015402c8e37054a0a5c726864d1c7500363728789084e00341f183e124320c44829c6a50d9e2032399c75d0e66090a826c01b002204a280ed1d5060540562bf8738a02311f42944f57803e004495142818b920a041104f479e8e418c0c48f569e8f062c0c28f4691ab1a0446a4fff8b8a1ad27d4c0c5003e3ea2734cfaf0a0607f2718c213245d386e70c8e331c2e061c7184e199c32386c0c48e689c33062c0c28e189fab1f5c7d8c2150b793ebe00f80110c3e17142084fa98c3e185422b482780aa01ac03888271c4611ec767482390461d4a7d2c2a5052e3b5c3268ebc9f3f167c2da4f9d85aa0f5a7cdc05700aa3b2c0a48e5e9eeb016c02a8f439c8610cc720499f80ae01544cf4f3f803e00442e284129e73189435a4f2b822e13fa6dcc1d91d8526d634b89b4967f0fac17d4b3b84763b2254ec0bf12e1282672c814b1c75276602c805700aa395402c8055029638da4e3c2df0426167c4b8868f236126d602d805709ba14ca4cfc99f136a053671e814d1c5d26d602b805502a6269e0a38e5a933f015c02a8e511c6605247404873873e0f4a416c873105923b62bb86b4915f045c91a875f0f6a41da455d05b2469218e02c8057075620f617583369067218c424841f10b106de4cf81b7115e22ac419833d107922ae19f8349115522be42088af06aa23b24cfc99f134e22cc1a888aa934f0d6c1aa88f2933f20f4419834f108d06de02c805707460cb20a8c1b702a1082633b867b04112676175838492a70f6c21a8422845b07c4152822c929f00fc8c744e18032007c012802b09c214324a5c4b30855251e1f38454924f) (ReplayFast.packedGroup 6 0xe43c7845f00da01ac01581f908ae12c44208f3d07021afa420c61d105a1be201cc6f9108200e407186b301be165a01cc6210f1e187422f809f008600e441680711d3521660b9856a90831be43c7845f10b202e407184570056006431088330df21e3c22f80a30c3a089442048598f1e117c31080a1013e005c00c804308ae032c254825b1081214e359884d82e6211e2b4867b07112106359806d00de1874416906b0332165a416c82d0426083c470483d80da01bc1934833816e02e412d802b08ad20b645f8215114d20a674d823b1d89209e33a8382904b085413a482383d2226a1f0c17307c11e3e30e878f0c3e26823c7c61f0f1d0fee183821507f61fd23c7c62100d601bc4698615042a269413a872f060d1bee37d87428e630bac197471d822e41da37ec213114d1bee3cd85b68df31884463861d1212185448783070fde1e6c2d085b7042222b237ac6290de70e8c49342ab855608da121c211048625c43eb87308de3009c00a82228ddf03ec00a80290ddb104c80a8410863f0c7c11a41f783ee08d236cc67b06650db61e4836c8d8f038c05046c38d3a13942964651808e04aa317c4051e6d07160e28f5d20d118162bc850a8c070e2413c91928a07140c635835914ed140e1a9835f147d10fe6428d8902322c9a213c40508062eb2203cdcf080a36f207cc0dd01f10f8e2b883e189be15a21eec3dd08c211221ecc5df12950c460ff919e861b039403242a385060ed2140c0eb03da0b6c125c57d042d07c60fb823883b7095c14541698ce219ac33b8203055608ca08ec0450135018621c846701aa125c1ed806112a61e243d484ba80c310e4233803501aa14fc20383d909750036032918f017200642144003801a000c030805700aa37ac733843507c6397a006c00d00ae015400180611bd608bc7d7909a801b000c03090ab1f5e018400182a32155000e08e824b00aa076c0a380030b22162c6f690ce8007092c0868061000604740b481db028e109c02d8057001a19b43348536801b01540308169001a3bb4026c4331e0900361258061000604740b481db087e051c3c7858d021a109c4d886b5001a1a8441681e90e110036030816903e201543298311052e140c1f0806b01a61914030816903e2070c12580f509460434001811d03b6051c213851324320c3484980550d5614e402d8059009a0a042f385cf001a27b2281c0b3002227ba21fc1470f1e163407944278d5601542ab86830af2143c26f84270f1e10fc2198eed0a3a03cc4e18433018a02cc02a801f0022266422a8ee708c6156c1f08e7108fb066404e443f818a030402a801f00363c14774851d138603cc4cc84551df6156c2328e7707c206640bd44278b22433a0edc11d0006076c355886683b705a408e80610496043402d80590d46076c41985570af2143c33986771079076e0b4811d0a72092c07a8061021a26c44298427101e1ebc21f8433092e0a9428980551dda070c37e81da887f047429c8427102a1e4c125810d1362214c001843f07fe21342bd86c1108e13241de83c90b2d109e352868b0d820ef442083a3108d0a9626a84f6854737e4152429d843a172a140cf0708663bba0f8c05900aa109c75341c5831606147a6411d80c20474125814b0a32016c02b852f10b105a66fc83e2823b047403080551cea0a74784411d80aa37dc030824b028e3a3408e8eeb08660714781411d82d23ebc83d400384960154001811d03e2052c76941f180ae015472d411d823a0154125810d0006267c0308f9b08661644768411d80aa37c41f1400380c2092c02b80550022007472d80f50a063b4421984971d9618140e1851d0c5e3af40018031006e388c1408e948007047400180550496015c72d80f50a063b44030849708663b2c30281c30a3a180c37a80591d4601341518f571d2a07c436183df1d9e11ec71180d51f4a1d4a151c10d1362216208ec0550a0611f4768806108663b2c6f8801f00220a8a001c6030dea1bbc02a80610a063b442198ecb0496015c72d80f500d6000c4138e2308be0472317c05500ae396c02c8ea3052e036c411460580aa3b52301c05500c2092c02b8e5b01ea076c76a45038a061bec3e7806100aa0164751864b1f4a3b5c25285cf0c5d140e02a80610c064224769859100aa092c02b8e5b01ea3a040da81370a26140a301c0551be24044125810d003e004420789b10a07015402b8e5b00c2216428e8ed487c73ebc152c1690d690a8e20784110a063ffa14ec51d10b108be2c586b483b7070c28e8136823b02cc00f8011013a103c0c1811c83b30ef42ab41c58ca2459a08ec4f1023904c62be86b4821715d42464081890214a2030c05b00aa092c766813100c23bd40408e8702163bcc2c5805500b637cc294410b80aa016c02b8e61036a03d40a3813723f21c746f980c10166004406c81db0306062c0c28e291ce6027404d810b22e1020e0c580d10105020602a805b00ae398407a80611dea02046f9857d0b223bcc77b81c5105236e402a805b00ae39840e1849900b23aa4026829701b61b1a0e2c05b00aa018477a859100ae398477b81c31de6126407a808103d215f46f9854f038a39cc036822f03b23b0c06d9219060a0db2117c05500b601647548297054a3b0c3268ef8838b015402d8ef3030601647548df3009a066471486b500d6)) (q (ReplayFast.packedGroup 6 0x1b22361c48321c21b0c3ce484388de210c2dd479d88824324621915f239e10148f1807f0ae21e728f1d1151891473e88a8dbe9887310c3608d49183615c48d9c40500fe1e72621c6c11ad91b0e24190e1023243248508df3088246cc6219159239610148e0875d0f6613fc27e85390cca134c3618301042a304a8e5c5a11a96330c607869305be085435c83010c52471648c875ca2b342846f99159080a47043ae87b309fe13f429c866509a61b0c17e8301067608545ff51c18fb622928acc5a121924284460844122b208548df867f22261a4c22b86b907e60fd4314867d0bee0b743f7875b060146fe6748dbd05be0cec34782fb0eba1d5c3f886cf0bee134c31491851b69456688a8c2e9887110446090a12192120c870811923662374621807f222a339608c913d1bc6340c2d1868f05be382c2b891589887311462191bf0d26168c8c648dd91ba36ec6728693231b46343ae51bf980637ac60b4ce599ca37ac6a251b3823223043608571230616848c984050f3a01fc5fc8de9233f3d4445251939986303c6f482151f45460e08c8ccb182e35146b582df0d1637a403f85a322b31d5c3af86cf0e2a4562870d0c9118211048c18bf399262fcc6588cb5080a01fc2cf90e0a30711048c49193233e10148d9807f230546ce88a8bf4a33f445464a5193a22a32ca8c6c7f10d7218a42fb51898d8231b463a8be5230f01fc202918388de210c4525181a226115a8bfc043014545f62d0821505be0d0409d517b842a0b7c8b6c341017e18ba8b2c2df06820bea426c5771099457e88a8de48f47134c27c479d823211bc3ce87a30f621c5c27e915987fa13440b08568a2a31f6c2db513d9a060cec6b7429d8056006414e5113819602e4889513b80fe11ba870c46f21c21e72893c21505be0c02891c2eb07320e1288cc6730ad144562b8919ca2270b6c734429d87ea0f9c14e5107881e172a433c0031105211e021809c8907211c4f08867220e209c1d78482a2171f743ef87610f6a43dc18049ed86a627b2241c0790ae23adc22b801f019a0b0c26784830519441e05b80cb059e115c1468019013943de33284fca1cb1ed427f4889867a2eaa433c57121b622243368866a1c31e6c2da50db8ae21ad2734c4a91cd1433e27681770ad143261cf88890d7a158c860c675232142ae2548456a1430eac83dc69f0d793e3e20291969be70fb4257845693c315dc4eac1731be5211e2ba837d109a025e1be8097018a209c1d7907b1f1d025e1be85750d6a1a043378383012e211c0ba844d00f20eb44ea80b313c211dc84dc1ed0b2d424e47990898d82244a83dc07909620aec4ea5073a10619d41c44827904e1af2835c383039e05ea4f0c011003a088c14740978aea113403c86b505aa2784336866f05160a342b48383012e05d41cd80cd003a088a4eac2c313aa0332834c64b0d711efe3df81b0a09b04642c2484180f200b409188409e9b1fbc3cd88a480bb01742ca49a5932a24dc19d800286fb26941be44cda3820dea1becf4d06fa19a48a7437d84a2031484186bd08ba0df41d783f307ea0f9c33e8efd0d62024c2668490a03b32e4808c6c118f13e96014801902513e6e00c82229f33416c27b4f9386a60d0466540c5803e031422e4f8fa29e3dd633486b89ebb15ec8ce4f578aa61a5c2964f4f8f6a1f727a6cf4d0d7e0acc130802b08ba0324262832905453d3625882b504c200ac22e4f3f86623cf60e6810302f53c2616f85a323653c1e40791d50f5e0bf433284f89df305841c24ef382664712777d01d101d3b5e34990829d8b13540d891bf09ed3ade8dc90829d37046408b8a029d0f0ebc4444e73869e0d4c5ef4e718eb61f0a3dfc7bf07f939a62588658934b39a44d24945856625145394e698132113403c8e711ce615d47344e7382da39cc13082b31d0b0ad435f4e77864e473c9174e73803a07e416182909ce315d40b98e69a2be15a2714c7d90fde17f26fbc403233126964d28df69b73164c24883f91b7137e620f900c9bef15d46f9c5691bdf19b435a4deb8676382a6f4c3411c1536e629c8aa109fd27be3bb837a8ff71fec2db49ed8682333a4e5c34106b20d5c50a49b5a11e13fa4d2c9b5134a270e05b80b504c2009c0bc49a5889a15d44d249b58aea0e0444449a580f22694444c8890d6926961598f93039e006c066499f8d021ad2444c6690d791cfe069873e8597036c16541db8c36076a019c033209906de19c81b690c315ec430485986be2222428c57510a1201e06a9268853f0ab47c74249853e09221f0c0d7100d0f762bb8858863f15cc1f0420184020c7a041c49507b900c601880829333072409f432b8d3a0caa385c5771e9d025608180948bbb185c38541698bba05a2416c55113691e3e15891588073185401c878f00d601c4310861d0df220b410f8f68905b1874310882c921f116422b84df10830f9c287478f8df2188401c878f08be01ac037861d108202e441984570056006448748d3907a2532364c45908ae00ac1f986c904bd2106420803900d601bc37c86210c3a087c469490f844a234e4168f6090831be4310878f08be210400b801904b6032c22b4841a2d62102453c6b30d721afc3398867870215a2420c6f90c421e3c22f88670056210422b80cb04b9219e37c86210c3a00e40358225105a3872420c6f90c42) (q (ReplayFast.packedGroup 6 0xd9c1c4824518863a1c3608df30b420a143f7879b114a16dc2028213173d37ce6b58ccb174a2c5c7c98df29d0f3a1c2d082850fde1e6c45285b7080a084c5e14e879bc6340c5a9913d17b637ce08c82291fbd310e1b38df318f631d46388c6d09a614f46214df38d8232cc65b8c5f192a2dfc1a18405045243a258ec61d16393076258845896bf08541098b5e88bb0e7c35f8827096218f460e845c86fb187c05f80c500f2025c1be8e871d6e0b0a150c4051d8904467e990b921aa43447b2902921a6435c0888117054203540e1851d0ea50c2e202830a9b730cfc5594bf3822e13e24a2c33d05f5025e2c1809689af12a45f94397818a01e422e81650032037c1cb84d7013619bc1c4838503c225126b7c161048a0e223bcc4050ef133962028c9ba3821ecc27b437d812e0df440d4c43880a13dc3d987db0f3e1fc4317846f050a082c03d8245051d3076015825a97e7132422c4befa2263d7422c4b1d853a444c22e4b078172032c16d484d81be026a410c57b0f3902fe05f86af0d66188430e861f1042428460c8c9b10660e7c460885315a2373c6798c371b9621346ab4ad18d8230446a88d53198a085416f88dd86822a72429cca10d8231ba410c0bf0c3e187431086b30d5e11044608c19193620cc1cf86c91042214c9098c431b7e37948d98c4890a72fcc5794821817e188430f86c90d663064419839f0d5e326c850861d10422fbc46e885316a62cd45838b1d042a18bc453cf5122a1214e36090e1162d1b2635988530d9212c445348dd9f52188403c8ad111ba2b72568c6210d8223745684bef8d663064419839f0d5e187c64d8fa900f2237457a86c115c523763598c1910a611ac4534821817e1acc60c8833073e1abc30f8c9b214223046f990cf0c3a18842208bef0232208460e88dd0b4208548d991bf2395237608c88dd00fe339260ec1190d82460c2d091b32325208608c8821188a30bc6038c1d080a467c6f548218d822084272869d027a14da5f7c61f0c3a18845f79189192a461c65948338c3e3ea431080790d7e209c258863d106603325f7cbef17e9326e34989df1dae1ae422b85e507e615a41bf867c97df2fbc5f48405231222941cf87d5104e1fac609c24505092d5682e84fe96a304648858f3693c743943ee499f880a2292408c69906c60cba241c4050b6902fe05f8575133e02fc2ba89e3219220448f68629090611045a88d511aaa2d546084b51817e278c40890a11182120c5a88c351b923734678821522a21d743ed902b17992d462ba91ed0c5246742208c1316a130660ba83af251a15a2609cb550d82372a5aac5a1042a45625a8c6c1186d2bbe3608cf293c7204405f857523da18a4460848308822fac64f8c9d0b4617dc3f7879b13c6267c64d49e3918232748158b74902302fc2ba899f1021208608c8c1d18322fe46098de90d16168c16f8820902302fc2ba89d52192428446084831022278c5798adb16a22c6c5aa884d1609278e2ba91ed0c522754864844113c62bbc2d085f70fde1e6c8f888b115a52bbe4ea8b170d8246745a949e3918211045778acd15e216842fb87ef0f3640ac55b4811817e15d48f6863d13aa432485088c1089a120c2208811023235bc4f18db9183635c4667821505be0c043ae87db12e136e68508575233a1b046848c490992164c2cb833b042a14e40e9918093c704648508d6d13c634043608deb1bca1d7c4ef84c90b2e1ed41d781a51b7135be2ba91ed0c5242848ce8d6ea24f0b7c34786ce9adf046446091ef1ade16842fb87ef0eb61e6c8e28c1d224e33428e2c1191bd247c45fc4d6f9ade35ac66585a3238a37a28f7c11911821b048f785a10bee1fbc3ad879b1bd6301c8f8c215204147be6f1913d1a06168c8e28e0aa3db46e435c48118aea4324408919d2039424e20c85d0902315d48ce90c90aea4284460844d00f2110426485930b2e14e48498c7b18ea23cc63b8c4d0b4247bc34386290bee1fbc40886a523cf0d3451e5093a192230403c844123ce1b048498cb3196e16848f786290bee1fbc3cd91eca3df1afc14f8658a3db40ac5bf51e98d0e316a8f3c6c117e925f6001897ca3cb0b7c17d51e39ea20c0a8e7c117140946362d08fa2a303046418189b50ebe0fe438a849122f701ec0ca4a2f86aa28ba8afd05d0e3945663fd85f6a22b05840c74b338992165a3ffc7b70e06057a3cec4c90b251b0e34986b8817f120c86486c3017e4284460879d0ffe30d46e68cf11b923554426c2150b3e3e8c8a847ffa19242843ff8d511822331410a82df16661d7417d833d17411ffe85086c10ffe213410a8b330eba454488a8cf2a2a30b7c19d82fa966716848a8484da22a30da418c2df0676085417d47ffa22a372a3cec48321921b0c05f8c6f0d82445465046c3853a460205fc4830f3a432485088c10d8621343ff8b3315b62d545828b511636101410a859f05be0cec05f85ba8fff1e7486490a10882457c3ff8b17163a2b4458885a10d26085435c862f0c5220c23ffc441214243243ce915f231a16848bd9159080a045c8e089fb042a18bc3ea87eb0bee18a435c86850d261a745838b4b05be134c3ff518d8f3a44545a9517b8b422b5457e8b35042a0b7c19d8693231a0bea8afc6c1162e2b44870cb1122f62be2426c79d21922b8c360911515e91e762bb884d1d6e) (ReplayFast.packedGroup 6 0xd0459f52378d22412a914c347068a2a8a913c4410509489682d84fc9b5f18f48d38daf0199486616f833f227948567a7862ea4273d4479b413b8d261ab419c813aa41b3d3c79b520b99863504636869109b60b7c1f5919e99370fe464d4fbf9f7e13f2373c6e70f9a161a0b7c02702dd481e348920585be0faa900c2df067e47fe08b82fca3fb0b7c34887d8a3f7154439c51f7939a050401382f3114d40a6814835106760d3c50a51f58b4217e28f9c21504ea1ca418151f18e921f7a8f7c67f0e41479e1088a12a397100c15251c5842a147a37fd1d50dfd470611485d2a37f11342b551b3805613ba8d5c44708d1467e53c8c0f19860cfc8c9c21523c9003e3e8800e9827111c20282a51d8a1ecc0b087f118260e228a0c405054a44fe7a785bc9f1b0ffc8a0913f08c63e3282fc2df09aa417a8c4c1a9035601040945187820e05028c1c44107f2121a8afc16121a9435e09490d6928b0b7c1078944a2b317dc8aac6290d85264e0018992a27b045c8af4e87873e3a1a889c3ff2331439631486b89d6f07e475b50e18f3e1eca86bc1a9035a037c04f50d589aa4532869c0170056103a868d0d1068e479a868cb6b06ba3132677c68b0d0e33ba281c50319162a4c1a88d3ca19f0d4c1ab8a18a1930d3c51550c1911228e451e8347149d212600188489f47000c47c402380ea008c45348899e123e8c44450b989621b0a859c68b0d12315284dc1cb035141761c2838700ee4172839c07500ee0e1a0b7c16f114d2bbe60e816f183a2bbc0b5813ea0bb0bc4179802c834701d40d15029a0520cfc1aa8b82a053294c19e8a18a0331a2c3448cc69d0f0e1c1c280770cea3a1a7ead0c11be53e8e1a98fa29f530e7c1e84fa386760d44532488991123342784c34106b20d4c5294eb78552096a743c39f235e0e1c739c2b50d752bbe17583ab0d3e2bbc19b4df3873e1af26e6c3e708ad37262c088d49b5f07941e94d718c3a46726b7c20f05f535ae26885089ac712cc21448fb87060e14188816b02de23ea621c161183b0bac1d5838490830bac1d5838289af188c2e5445d9faa203a1d4c61f2339031603f8832812f025c34183a9018a15e426b85971e6a116422d802b005200641f983e71082143c0cb86b50c4211725f7cc411ad220c467f4bcd8cc60c0258ec0290032048a577c3110705229e1c483850566096a429c68b11e20bea22ec0cb04b641ca1d4c0970d06137c2b9856902ea0ea422e86b490670b7c089833f2356064a301d1550d491576024841088bb0e7c41943a9812e15cc34180f3012e137c2b9831f219e15a40ba83a908ae00ac00f801910810ea605c84a921350ca67d18302862f0bac1d48382861715cc0fe40bf8a72142a04bc0970c3e02fc185429d8d82355204bc0bf08b60c5c04b81118c3a0a7204bc111012e36bc18b8c35193e02fc22d83e707ea0fcc00c802b08b2032c6e48225042a0ca46e8855d0bda33c46e682391b1a2f3420086028653025c08886c108ba355218bc0bf0222025c22c84b1095218841948d550d823b5c6e8409788ba025c4298317017e187c5f7409790a6187c18b867f012e1ad2429c317017e201676b84588c0708a4859455d8cfe0bac34c867c862f117418b45178c3a116422d84a909620ca414e437d8c420ca218bc111017e214c46090a10c06355c6a98cc50682168c16f8517163a0df418b45178222428466282df1182354c2d18341017e0c5c1be8ad0862f1a2c6a7844108b212c484186bf0d3a0e346a684db100a199c36787c70da620342ae83170a2e1a92301c0bf0c06214c8508111017e30741be8aef0d82372c61b8215114e408260ed0a10882116484186750d0a1a743608dc71b9633cc6e185a105be136c40287d90f8e1fbc2b08d6f05092e7e1098e1090a7214c088c0bf08ba180c5cf8110872f1f6c8154111817e044430f830b86fa135c2bd85971d6e0e5a088c11108ba428446080bf08b2116c06580c90952420c01580290cea19a4342869d0616096c74385930a72407460e86c113da306c6b68d711ace333c10a859f09aa0b7c59f4c1d9bb6379c6848de51b7e134c2cf82df20a90c2e22c80c908b600a40a280cb005608e41f380190c421ad41b382230afa04ac80e8c1d1ada2ea46678d4904260c2a60ec6c11ce637946df8b59080a04647fa411188ba02fc5cf81110c071a0430e8b1d06fa1ad422c845b0afa03248418e6900520fd41f3867502f6180c2e54b9f817e117476b84590c3e0df45f7445d817e0e7c22e86bf06fa3072088c0bf09ae044430f857b06fa165c88983968927100c45890190fb9044605f84d7214223048c5844108b2116c06580b90192124c2589083005600a400c83e7230a19d43428145173e027c112825b18863a1c2cb85930a72444c01c838902c205ec0cb8df31ac616845af85b702221f5420291bd0362350a6b1cd6b1ac63c246654df38d823ea46f9840502223b1410a8c409f5337746f18d031e13135478481b09d0f15f47434f6589a637526f9c5a10d8246fc10a8c2e9887420c33a8c430d66164c1c4853902c23d943608df29ecb32cc65782a11929310e84186750192310c743c17b071137ce63a8c73054231b2621c57d1d6d2e7e05f84590962428446080cb08b600ac11c90830cd219d48c283e7003200a406484410c421ad42be817b0256)))) (q (q (ReplayFast.packedGroup 6 0x1ad40908379075a19ec33a82f10a16498435d825b0c8e06a41c343ad8afa1a0c35a837911960e1447d86bd0ce6142c284819706d222242cd91611da50de6341857d0d6a0de433a81f486f315f41bc850b075a065c2ca43ad875e0eb42be88a7003a25942c943798afa1a0c35a867303eb164c32386b88353065c2cd412186f219d435e83790cea06b42aa857d06562bbc489837f0242068c4f981a882430de41d782f10cea498412d81ad0d0615542be832b15de22241b489130d6a0dc40908505044a060c46091bf0d7208e403988eb122e192410a81f486f306b42aa857d06562bbc489802311ce1cfc2be83788e7f239c01181ad0aaa15f41958aef12260eb44b2873f11360eb42be832b13e617ec339869b0d6e025c25a850f12370f94216473f8aaa15f41958aef1226239c1d689651236226a0fad0b1217e3d8c85b90c503ea00d439f4965898e133c77e491b875a008c4f981970b2217ec34d86b7114e025c25a802b0859214e2d085f68c5f111c6da42d1800626520d6c1ad053b07a42be829d0cde19d44de86b4853b176c0f4839f053a0e0c1e9866905a236bc00e825a87bb134c5e8429d83d215f41cf83d31f2a208a0d6c1ad053a0bac429829d05d619bc16e81ad0b420f7436087211882246c4b284d51ab22fe466182150c5d259660a8cc91a8608548b6491b98e6313463684d50d1641521eec5a1053a0bac33d81ad0d82259463786cb15a22fbc1d7876a853b06b447d829d07ba214e3608c791836333c10a89ed05be214a1eec6c111f60f7448d8be5182a2fe426a8d58923723ec47383dd004633a426a8c1319fe356448d8c07198535662d08d6a99ff31b44798c0699d331cc8be8cc898930b7c8e2429d835a312414e48fb8d3e0eac1de88fa989306b401183dd11ce16843608bee980f1c8433491be97df31bc6a78c1112c208545f78d4d0d12136c59f8aef19892fbe34e91be939f203c352476789aa134c6ac41ad8afa06b43378675139e1ad43b381e91379276e2029206937b0e7c1e986490d751d9e2be866f0d6a1c8417582f30cea0b7433d86cb24c226f4742876717de46141de8647075e226c0f389da8ecf31246df8de11a1235d4202876697df16845f784d519d230fc6178cff180d33a626a85a1042a0cec2028ce91a9648146da4e85992a32e462f8caf080a168426a904b0d1e230465b49bd937a27046508e8524860ef24edc57d13b604f429b891325552fbe6ea84d317dd3a166e18c371ba233cc6ab8dc709b649924e7c9cf0afa46741798e8523120dfc4654e858afa0bcc4ed867513e6277c008837f21ad33fe2029236988319ec36549f383c246fa4edc0130252068a4e7c66f0e410db61b683bc8ecf20c482d82a4835b008c3b389cf035a27cc620470b873e0ef20d6c767035a273c67f870b0046461447389db09aa304c2498d8293b715f44ed846a99ff1d9c4e78023137a31062be918511ce11aa4e7c57d233a19148c244bfa48e12fa0d6c1ad0ecd26961228f4c8677483415241ad8046239c1de869d21420db40d689f3237d06b601188e70d3a3a148c28629077a0e7c850836d1f2e1c2c19d89130996226c26a81ad092630b2489c9a5122506b60d68199139d06b60b7857d114e0e2400b8245025247d40d687ef0fea01ec3d88749104a472a19dcc41195e33fc6d0821506760b7c20192129f2f26f48df436d8afa154c454836d0b2933468f88276939f187c26488bb812e45e23b3c8e702de008c2be876703d20e7c1e983830552096c00b801d11763e5c09481ae9177132c411476791761a4c34f924b139e39cc3b38f991b8630dc6e88d5724ca33ca3b3c6932496273c66887668f7b40ac8f8877a8ecf1a4c739869f02de239c0a2869b1b8630dc6e88d571b6233cc6e7844724521d9c0b0914d0f861e6c8158bce8ecf1a6c3498dcf0d3e33cc6e8868507ba0e144538389071a1adc015824508b60a1455187ef02661d9c3de852120b2173c18949cf8d26273a672c4d319c9492e334872091cf0ebc0b583849177239c45d89cf1ce6492c9288aef1f3349a46248d751b7e34242028f99106149a62d08c131a9630bc6da920519d149466e18c371ba2355c2d0920515de33ca925c8e71176273c6688ca0a40f100c6c14cd1992a304c80e49cf87ba37846e38c411baa36dc2d084d3080a13dc3d987db0b7608445ec49378806249245dc57d11764672473c02323de481c739925119a2492c0b58aef237e27cc4738937139e49962d09204a4c30eb431e86baa40b1a449028830a497008c453801d2495334601192071ce649446ab8d751ac216845778cd10d220b7c82584031a794946489924fa49605ac8df520787ba37846e38dd50b42134c6578aef17df33fc9038beea4970e14921c3af237f15f423586b89d0b0eb47428382934b26944ba4e7389aa136c6e149d58006256a364c3ad1ce60e0a265c4cb098603321eec0230afa05cc1c288a718320f744ea83ad003a1b2404891bf0199241e483914ca3a307e48e8523d8cca35ba6d7c39f1d0e1aec0b58daea427484c17d50c1a34e0f5a6b5c68b247935a61fc8d6a867735a419d8cfe91132224860885918f5472e8e58c8a9b5f18ec6d75241a36225c27a7d247097518be202862f1e9e0a9232dc65b0b6d3d367a691f4a47b0b7c1a09052a47320343524b3f85be) (ReplayFast.packedGroup 6 0x165c44d857b22f22c146738ccf022a058c27c87b70f6a1c5c40b819300fe30141be863b05aa1e041d383d281134584531829f0cfe1a4c8be85390aaa154c66f8cf119f2134c7e28ccf0b2e226c6f989df0ae215ec6828b05197e0e341d38cfd19ce1eb43db811502c605f41ff91bd0eda1c5c0d8819306ee118c16e8fb9210a012404450a78f661f6c4924fc5a2c20a7c2cb917d0aa633e42aa8cf109a6337c29c916114c60a7c2b8857d0af6341467e8b0519ce20143db811503ae0ffc38b818f032a42b42ad8fc5214e42be0249195024942b68578463215945f68b0829f0b3145e62bc857d19e22c1429f81d7225145b634986b90576277a8b0c64b0d86342435f84cf098e24d4498911d21e144de32786bea22b046491a4d058af613dc1ff8ce68f03430419c86a48e0703b491643c5a3b246a491a429f9a0a33c4381829f03a624d449886b90d7a420c15d838d039634042fd80cd199e2c140768a630b260f141ad8b90878b04543608d090cfe154c10b8cf9180a41dc3db8781078a0afc5c84d058e060a7c49a89310d721af484182bb039634040668ccf01da164c2aa91149a0307ac88e47038d2634248788d0103c607ac49a89310d7e1b1631d86c4853f0a7c68287030c761afa381cd01053f333c381829f21061a4c88a4703999e277c88a429f8d66163c2bc8cf11a0a333c49a8931053e298c32c86b70e06152466f47038af215f42c6913719f21c0c88ac6c11a111c0e2bc8cf10ae233f426a857d160a045427c87b70e06074c88a88a8a26f33c4582811503a614fc83b87b70e061b0468486ad222b0ce40af4eab8c7a1afa682c57d160a15e4678857119fa074c49a893103d6078c88e80cd14c60ef435f82b519f2209c29f9129197d34060f48b0514c6074c1cf8cbf226e19cc334869b0d3a1a4c6828cf91a1215146808cf1022a44a483b8cfd0f6e15c42b48717222934062bc86b519be151420f861f11aa339c6808eab080216d43ee8795087944de498893503d6420c88e512989aa045427c91c723b144761d383a5019943c63608ccea19726441cc827907a53e1e306878f0bcd1d3688e90cb1f0e1d34878448f80e601e4247510980ea01e42b651058d820b4286bc5450a9a2612861c54b0a8e2a2a7bbc1e9023536be26a84fc982706bc0d580fd1be916ae0248128875b16ac7bb42cf851e0a44167826086bb0eb46d78c1306b942f61a68a18a16f18dc867865884df091c13749a79d02269c71e504198da0ffc6354f998c3a1a040984f7d8c6218327bbc61d1f313dce88290b704d63dca7b5c07920812fbe5f791091efa09a48614bef97de09941358f7697df3dac13390bc82e305c45f750d18222115a867c2a9055e1832864c2a904b1428e1238374a0b3073409f5055818e47aa403c035100d317e1a4835518bd412e30e85a70c9a1832821c1cf23b937561238e768c5f37543178ddaa0830f9c016501d87ce39a422a501988b616a41f385ca9f33005c01591069ecb3d947244009826e00243704f9781ea04da7cac2d505213d967338e8d828e3a327a6c36b1f393c2616a828b07a63bf615982609d0b0fcc22a432f86660cbc0e8813e9ce70adc1194daf982628f41b08b6e8e971d2c1964d759ce63d946e34d6182da15a26acce6908b1355e0018a85116d1d4e07a81b50ea52a165428e949a93083c9174d438666041e083867c99ff184431b825899d3032421545238a4619f2542ca851d7931ee00188b697570ae41194a8584763a8a453c603114d234604c88d090b344a488e83b921450eb61d68a8510b24322542cbab06aa2a121aec85906ba284a624cc4906860d145154c4994ca0d6c5c94c4186be0d1c1ae8a14983740a45b58b6f068a284a60ac57d233903fe07f81010cf902be2c180ae98270d648674c07811e06aa5f7c4ed0ad122264f9888895df136c2b04ad18c36169c12b8aab8c6618324f9cf0921a127b634088ec8e4f0e6c39349bd8c3604c24cac08f05a60a32489c9951226152429d8a7c932b3534698854314f5229e4538d568c07180c29e86030a9629f2489ca770a7e34ca47dc4eb08ad0a762a48a4c835b0a740d685490a7e3662453cd610a7e2a123cec0230a7215f43ce473f8a8e153454d47218d8234ca301cd310a82353222ec53b0a92291214ecdc31546150c6c741ad952614ec555416fa0fa0bea0a2ca6506aa2e4a090c33d067e28aa011c29d035a1a0c2be80230cea04840fa86b48243008c175867b024206b4341854f23ee1c8436581451e121b0480c816f1a76306c6a4840108ba1a920b7c6c1203247dc35183690b42025c4538913241641043018d33198204cc53b4145a1a21a8c1b486c1203a31cc6268a3d18e2244c04b81332081008e39f8023035a1a0c390831f02de0484351857d0656239c47d81451e120da482186c1132a025c4538913226d26566678a830266357a489c5a1088e482a301c60311091cfe0d6854f00461a0c390812111f63c2436090190d4a203c3eb91d5233e1cfc69d8c1b08023ec239fc5a1110a1cfa453cce918291cfe6068c491981008e0d681210046239c47d857d065642cc35190d10d4a203c3eb86c1203a33fc63585a11109192600188ce86f309141bc464782e615b21d6cc7b10b2293a1bcc4410bf90bc66238215196d06a610a821316d104860d686830afa)) (q (ReplayFast.packedGroup 6 0xac2b1821704b53cb611d8f111e07488c70b462b8c56117c2f984569dd71c8c919408f811e06ba43bc61f10ed352e77584331e050d7e950835f06b20d446a5435f98da0d7c64a4e578b3e175271cc0b522d52b3671c814b1cad28ce519826904ca3cc2519cf2d04ce409a4fdc9fb14662b5c08b8acc9467044c08a8bea93f728cc4fd8119145935862bb8d60a547160c24352a1953229041a98a78a00b3b74802500fa542403c2328f22a543119c2308f20a53f125c21b84c0a5370064215529982f215a294ac67f06de0d747084f758c9a3dd2949c04102554a46024812aa517284c50f811913f11ac63588592a50f34dc942c6c11b4d37c633f836f06ba37c2941ca0b167a045c5784109821205e2164c0e9059149e65b78b5f174949ae8158b9c829b269c0a68e3302923942934c5a1167f1a2c59f4fcf80fe04640ca4fbd89a614f427c4fbb89aa045427c41c5838a3eea7dac26904ce3f3a7a3c62722b93ac603f84709c43075c0898fbc9c3f3d1c7da4e1d9c3e3ac470e82651c413ac613382691d2502ee05e80bb000a0ed236dc07700ea1b6a748d0730041387e70f8e9104d63ac217fc73305fd4946015802905e9430e310919c84f709ec1568389039e0332745c44d0acd01e603b80790715385612b81db1c1b0a3c171c0e10139043e171810f05f9381e1a58b7c9bdb0d2c55b46638cc62a8a5cfc6c114792ac651c89ad94b204644ff47598cfe1a0c2ab466386aa2f3a27ac66305f5068e3ac876482af1b4c3f440678cfe068c0ab814b02aa019c7068e071bda0dbc1b583251e020f4a033c30d034605540ab810d0cfe37c41b789ad00cd079e0b9912280cf068c033854b0a9a1a0c0f3811318fd079e3418b2080cf05540ab81e7021a1a0433f8683135a019c1b784f51c1a37c45e78ca11b9649fc5cf41e7a4f249a2033c67f135a0dbc70a8e0d1be2079c03349ad83d23ddc9408dec834719fc0d18a2b149e26b41ae833d112e29924d6c67f0a721a0c55184f5149e0464507867f149e1a045588a2b04261ac435789ad24fa3a2a4d6c6810d063854708804b04461c0e01584128347068c29c8683218626b43818a9aa187430c29c925103461c0a4d6c68324a226b2381c6b1077a46142c98595057649ac381527d83d216528d8d1b10b6949ee1de91850b2616541d283a70e0549e633f854b022e045457a447f88fe067a93bc59f224d49ce08c8b2ca4df1b04301526d8d8a4612935c6690cda072429852698cfe1a0c6508aa302262d02932cb41022e2bd20d1c10d0d621a0c0d152518cd219b402b805b0a65215e33f8ab3022e32da0d1c1a310ad492e5228a0702322a6a921c2e1246f091c1bd51c18d1e4702916c1c71fa948a616f868f04520cf46b785d30fc21d5a0d9c6830365484e109833d05be147a906c39f079d482e1c68374925718a449552078082028a08fc041005a047c05152058afe102428451f789ca3a128f5c22905ca0c52745d19d06dd035e06b80db1d15472e02780531cc146862b8857d02f5467e359828ca3130124284415b89b6056a8bec0490245122e2d6848aa2f303f408085688153132405441358c6204d2830c2b504c112ae255842e9f93447435e4fc38afe14427aac59301da16527a2cf45031206147aa4f459e8a062c8304fb59f6a3c7a7e0c01922d53eee7928fbb030e3f227d9cfb3030e3f027dacfc3030e3ed28b0cbdb16fe08545b450ad841e08446594c03a15a31641078c02a15b084c1088be09cb339640a78ec883fb15e40fe5085804a104282ec1cf0702002a0ffc1ff24f1416610291a09f8b104401481229e831a2c3448cd687d300541f4415385ca0dda0a6c15302992f065e0807f16cd12be037806d1e810fa60148410856300ac01482f507d108c60ff82b10461040e0819058807700ec0944431895e0fb421849358c2e24d27d4c6210515169618c8137009e16927cbc5710ad13df607d81409d8b0ae411b4d0583a2050a67eccfd19860d4c6284cfd868e0d046364ce78232382a667c2df068244f209bc3150632070409b47ff8ffe13fa65fc67b0cea14c2602c619233918d673486350c151c962d087db0fe21c942db4a6380ae4174081802c92a7071c0bc44bd81b612f23aac20304690b1e06d82c7097a1eac3aa449d8946254a12ec49d07be108a103c25d04b2081c30549358b4e1832499c2290bad1e463d787908d9719cc365492f8c12115a428c69d00b6015c2728536903b0b84367478192a21752392d1f5041609141454647848a47d21e0c61b07810b2e14d82ca83ab051c0ea448b8c2a3df2057c099015d12262bb8646888b188c392403381a600ca221c61910a10cae2b8882a82e315dc0b842e98ae62072173c0fb13310b362bc832a853f122c359848883ab06d47cb408985a60b34066400f853e45844988cfd01123424531800f03aa15e42be8cf1160a152c26a811509f21ed440b86c1199e1c2c7d48cf906721a2435241d5853e45842cb400f853e45840078cf10af2165a03ec8f12469003e65f829f22c224c467e80891a12298c499892f0a9613543c08cf9077a0e342cb889b0af62c146738115225207540b18cdf09f20ffc3d687b71d8a46f43b68717088611142af83770326162417482e700fa003a498c5710b2d1e0665f84d3011234243448a630a96458414f89351262) (q (ReplayFast.packedGroup 6 0xadc11b47398b3e14f462e45518aa21ce2656c621036532a61c78b7c993f1a4420f859f04521752649c68f23d5322631c86f298f3188416a8edd1f293176792919692671a4420f893296fb0b948454af38aaa142a526c69f183a0bac1d58f3e922315f48da490d8afa49f240bc59f23810c8e25683228fff15248034759877a0c8c8c2429d921a32243ff8c93102e1d6465c8ed713be45b436185ef0c96164c2cc85790ae2072c64f840d100a069414e8f8c902f244440b8c9e922314e44608cb50ffe324c64483ff0eb232e42a98ca92226107c3d987930879205e2aa88168fff1ffc40bc75919711ffe59981d3104214e4264857b0c3e24344888555149a327c76b89df22da32c40e585fb18f20694579849116fa04541fc835b0ffd1d668088759122224340fa8cb1192632244608cb50d0e225c62e85790ae2327c656854707fe0a943da88171c0e1a923acc911121a07d464488c1196a225c62e8f2903d6078c3ac8a4d24da164c2a68ca90956050c20f91b69e53243448885971e4f131c267911d0c961afa3acc1eb0eb132c62bd882116661d143acc1e324da1d6435a41f599121874658861f1926100435988c1196a167c44287dd0f2a3c9c2c981f5096e1a74654854122853c9e30e8cb10c3e324c64488c1196a167c44287db102a1a1c29c86a50d8231e444b8e0718b92cce2bd8b329e4b40c43d94f238b3e1742790c11909fd3c7e02582258e06089278ec119031d3c6e2db8f511e2d385e8868f8904ce447a702c1671f912a2e34f832e8e7f2a2c2a0873e95172a2c2a2854b1b092a2e544853d151514162828e16946738145198f2e9e334aec32841dda4a2077278bc2e106013c561988333056e0542789ce65046e0adc3804f11856e08e2787c447120e17da785c59f09051ce626e87390a12012420883e50a593c0e30c915c9dcf185c95a480185ca20025e6cbcd0b6d13d610a87d723aa13d42db4edd843e088c310925c90b3449486c823b21fd1d3642c874c9627044c08b8b128887167c346866682df0b840b743b98b4e02b431192b5088607e4021827d077139ee88e83bc9ccb178476246438d36190c35c4bbf8ace05fa468cee908c63b9a213c42711a22efa70bc0491f4a104a702c07b14664094135903299a301ec1338f7298d307742144bbb816e40d24d3cc8518fa101463f48d19776109c1ff8bb4884f109c5dd48b9a50622e408a8119149522e654f8113193921de06f80a090cb18cc379481198d21af23e7c49f1c09055e8f5815723811f362fc904906e91e3630d919c8f17071c0bd46ff808202720aec113067e057437f8e0a8653084c19442f785ee1a922b1c2130ac60c0a3bec44f22011d3e30f8633089e4aba38fce7b1cfe08ec73e47098c4221da37bccd10b6d1b9630d8257051d18de8d086b48c57187c8a746118c661aea162c6370589158e7a885b88a47189c14841499cca391c0a48ed08a3319cc33d83308a2b1a0479c44bd85aa0f3a23bcd4b1de905a633f869923a6204419883cf02d2148c081442585c208549218247104a06241804423823222ac27f426d84da1ca417d43e18a7a3e3a1edc2df22790efe30d82570c2102b622780ac8773026c05b80e32336096a1b8c62711a10c8e15d8f8a8597049c4d3429381b22192116c477014107fe2ef8f7a8013002470b4151840608ca004c0091e52054478f83d9036b00648c7415180123ca47808f1703fe488479187cd061a3c3c0a88f0b036a013c24b894f24463c747888433045a1b943c483e11e2608ec953422d80de22e478a823b255900267808f1703fe488479187cd061a3c3c0a88f0b036a013c24d82931e3e08b4792814f253e1464004422d9e3e488479182cb1e263cb411642938c520a4c0388f21117a2022149cf2724423c8c3e6849b02a23c2c0278f011e2e07fc1868f0f036a1bac3e886f708be0a4c7909145255614d2149d22105263c8a0a8c15124423c8a0a8c30d1e1e45a42b1830d02a23c7c25b92a90a2a04fc0efc5270b31054681383db0866125c0ff87cd02a20c8c78c415180a60c3478792a90a2a04fc09e82270a260c1478d842307721e2c3c4871f0efa1b940ef815100da060c1b8432388660c3478783bf06720af4191824125490c8e1eb8b9c85970c347878edd1e42125c7808065129e463c1f08f17016e02e478e801700321e343c4829b086608cc3e787a9097a1734315422d9e3e0c3478783231e263c0c2e78f11045a487c3a782cb076e0efc9248f1886470c8c3a7878907c3125c032894f231e02dc78e801708660f6c11985cd08490c8e1868f0f05960f841db83bf1e363c6419187088983033c26052b58b4e172a959c3e507b14ac63049060a5534aa470b52af8d7219c430552538372494a956cf130bc23eda153c49b054e1b92955c5130ab2161a953c7cd00a2253c78e84331e4e22e492952a5a4463c423e6c0d90f99170621985c0840b081413047cd9e1e0c3470b45159c2e02d4032449d8a2a12742c487cd0f154a862bc850e9e1b005c1194107820a041a004c7a90f4a47e400443719e1a0dc40bc4edda5423c0476e8f16a2d306e47934edd892a0364029807103fe3c9c0dc91688527253c76e41ff85260a5414b829b1e2a3c4c0ff8f28a54310cc813c94f1e390a060e582808ac73c0478b42b5856a12c4304845708b2) (ReplayFast.packedGroup 6 0x23046d148cf918217c245ecda10d8234d23fec4470ff9223e6c786c11a61214634e885091071b04685486b820a089a433c40510c7111c8aa87fc90a3111c20290e50ff90dde1c683769093009c8d9482d8ce6059c742482b991631fc64389a7190a1ce464047518d822c3a287c11922020022051c0a30c26010428747098146184c0218ee6815b15d422780ad20ba15aa324cd8f13b6369a303c5710cee19c42b386070d7118de2b886330c2a47b229bca3f042a2a3a299cae5042a2c9a1edc6930ae615541a9c003210e2a8a174d2731b1d0ad66f986690ce60e7c35f88271faa05dc0ba85710ace18dc30f82b485a3155c34e882b012a223a140c63f117906de30f917282fb0e040be410787960a02059c0fb027d016e083813e80b3234471340578af2155a00ec57111a9006e08a8fa0800706dc001401180fe09da001c01d0166006c008800300b20b4402b89831f4621242a282e906a625f42bc805b1d6a048c31086150c3a07a4324899313161c2410a802302c2375449e43538006333c457891f10c624f202dc0030d06016c44180b3002207f4315862112f202748b4864880b70074059801100b50ba600e80b30022043408b811312fa219c341805b9eee092c02d42dba48a499a02dc62b013d015e02c82d10006007402d8057118239d4428870b0d3a0ef48c282cd131e14e44c3893d071a0e8c31486330a6e25f4343884909aa247c4c9866d05ca168c3e686cf0cce091c3d686d3119e3eec8f5824b10d5016602c82db000600741b182e9130625f448f8fa307b62122174c0570d2e016c16d85530a661344008801d003604a41b1800312fa247c7d1884918f60b7c08b82fd0ebe1ed42f684f9131e08a44ec42db800600742aa91d3123e17b44c782db18f617bc4c589c71f450b6e416867f0006260c26d89870ae61ad47d7855505d1030e29f9196803b0d4c924801c818315c482b40558ae61d4200fce550476394a00ec0551be200741258960803b25bc4b583530672007c06180b300ae015416d8649057e396473f80c112d6007c1a983390c920afc05980c305b6000c02a8011003a08844c582111d25030606080b303da15f41a98d7106dd25be1a98339109125861a983391f46212400f80c10166015400d801112c125ae1a9833918f5259e08b88f892c307b4433812302263e2247cd0f705f9230e3ed84828a47026429148b7822e37aa1a9c01f116e441400f88b72112007c45b834f06a6230a45bc01f12d623e445b834f00b325ac47c805912d622dc02d8011003a17b42f7898f0446262c4b382130c9a25824b5c1b70005259e02c80551aad08fe11f8e9292c3431c85885cf219923ce2028738916715e42c9401f93aa007c47983571165256e0b08f96803f25d434991d712ea22a44b3895b00b6015400f80110d5a15542f785ed12c2104c4b5896f0806107c7725205821a14428ebc33913a9301e0f28c06884b1f543ef876d0e921d8421251d189be45228dbc6911b3146d625886b8a35f1a1c3458b8ea35b34144ef5121a2420c628d4c31b0a653f1e1d983bc9eb73d6c0c481871f8d3d6e00481851eb5446e2b8857909dd3e1688d8f8501b63de288dc0d301aa446a8cdc74904dd45a603f80089ec709947b1515d9e4204647924f4980d601c47a44085892a118c25d92470109450e2bc8510a24b136c6a7511f89da13ac016510d86960d1c5d24f2f8ae2139434b8f2f0a61441e2a98592a203194494885caa1ff12140cf492f877e12c41e045af899e196212ac61b0b5e095430645c184ae498a0acc4b1125d00f62e08159007904260e7837f021116e62cf82130b7143668eb86a4a16f025c1c9508589ca14c27dacfb50011069e0d381af0aee410a82dc257126940d620289e3090540ce246811d090d3efe08c84d3080a3efa3c8c4db02c63c3a21dc53b23321e4421d5031817203240f648858b3e2212222d2050cee1112718c34f1c61409e82d91cc87cb31cc571816318c10c6e34e83e5063610aa812c01321093ce606a8f38a0230fe47734f958b4647027c7c1cb10213e360a78e2e9f1701cc1444f8983ae38ca095c029003204aa797c59503923cba7aacd310a9a29ea79fc1631e3b44548d48f1c9897312c57b811919793ce62318f38913b137444e4f39892a204a797cf5503da1652551c6b901db1af42c980ed0b2922ae45591cc81a303444094a0f941e499408a81131941283e5518a0f0232293a796c38f02a53c5633c8f149e5304248d6817896f32de463a8a7f06aa2e922f2c5e50acd3c9682d83009e133c244474b799e4a2de41a88a249e4b0d6c1a78a489e1303dc4154ee98c6646125dfcbbf0ad90c8e83991ae81db03b419146358c2a18d23cec5b30f39008e2d9802295e715e457945c1892e170213ec27d23a13a2e2b88e8a8153187c0544edd85aa3ea2555c61515553b5e3108f948e8b15ec3a243938ae60e4a746c69d2105381e30a8134895f01ac2574181839a060223fc0e308fd350e3108f0888d715f423542ef85de350a67fc61519fd0b3e31082ce9a9718748834cb982963a32624c615216d06b639f81ac988331046244121868204821f7c3e507de143a65ac0df033d11f606f847c8db315ec2cd447b808a0f9c23d841088ef19cc36c40a7814e352c21b84351dd1029e0538476996315e42aa859298bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42a480382e7209e04cc433d0a119c11de669d88671a691ce638e8351211d17d608c8115147d15de00186930aa62a8a23bc405150d0db6850836c867745c4781879c82a7054c2b885f5067615dc0a990870d8618cc34990830cfe1ce435e88c111e620aa19dc1530ae215dc0a987790aee054c2fa897d00061a4c841867f06a61af48b688c111e63e5c41584eb09da187c2648b33067626640e581a50d56124423b8f0d082523ce0e7817909da3ca2415cf9711f615aa2bbc1530caa17d40a980030aee1a4c8419087127e1af48df916d1316073c6b08941067615ac27590aa8ef323044c745f582a617d43bc8575118220844c785568ef3054c2fa89870aae20822fac1530bea223c001897f0ef117d600185f502a6421c3bcc57111823c9c3bc47cd8d8e028407086588bcf04d42d691450bcd19560018577210e208c4c486b50caa133c263911d246117d60a987cd0ae223044c785f5250e20ac17089930d8223cc69749939b0636646d58b2d0d1a167c7df498f8d3a3c22176c2ed0d711f364be85f502a6421c46092871312092c4c387cd1317000c34f86bd076646fa4c3c003210e139434e89869313000c843866d0cd2261e6b091be8f9b260c3e68d2f1a7a23ce69988f31a711f363608d9919c236b4269838f0f99260e60686c1185925f60a9893f8c661ae4303924d0ce61a7c55589b91f2d22f62cf868d24810c961928d049127002c2b547cd8b42091c3e64779912e0b442c9474f8ef2273a2facd1b0bea054c4498d131a2a000c2ba8693210613241a9916d13be1d3c59991070a72347c0e58d17034a134c64d81b69127345434985710d860d4c31985390aa6347c6728d16900b189c8ce4739800615d4349916d13be1d141d38fc9099642e483c8823001517d60a988830bea15d4460889705a220822fac1531a36220c68980031a2a1014690893f0ae2230444b8d1d0e72345c168927a8a6f19fc315415382a619fc31585f486771a4c4ef8f8f1665054e2fa833b117a054c6c38d151b12363c610897b164231fc0b182150a6e0d5c5d7453785c22a7490b89391b15054e19d85f502a6000c29c857b1f5a49ec0d642e98b3a091455541538bea0cec45e897d130613240a98d9b184a2c94641821502320b848ae8f1707f21d7c0db871503b301ec0ca81d31665054e19d85f5130622f44be81531b4e30b464582e9042a224a0a9c4d5067617d445e897d1306261c0a9889703b235ac1a0859f115604644608b2883b32fec4028afa82a715ec2648ae5112e313c29b912902a6074c1c681d90b35261e642843f11560d5c5da49838bea25ec19d497d9a363464604897b1616318c402c215023220148e6497b8992208a4bcc3590682295245ec5f5067613241be86390be10cee19d888e8a473d1c3348f750a46206c0fc88bd04c2418415986ba917b3d1c334872f8c661ae22e1ce070be10cee44185f512f225ec94385c3067622f22e1c57b0992170a19dc57b0992259c264861f0e5e1b046358d3b06763032397cc8b185a36b419dc215048e0cec1fc9173254601ec22088250e5e0a1240fcfbb022a207a4bdc57b0992187c31986590c66165c92686b90d3e2b224bcc5f50af6132444181650b8725ac2e188bc92df36b43608d3a92d715ec26489678a72164a2e1c37112c204648e687b70e2e170c8ec49618ea22cb21b8cc8b0d8231aa0b2c4c90c3e3d1c04c83711eea39a47f281649107220c690491f8b06301229bca31147e281429b81191127409c78b4719822e0cfc455415382c63eec38c8152900b1ecc3db87db0ec22f323ecd1451f0d1f4e4bd90208f9b0b941ba87cd0ee218a43ec9185236d19763138099051d17d646786930cba25d42fa8d811af6344c6bb8d7d0fa6224c66947d389aa259c4b585a10fa61a3c4b086290e020e344b745f5919e19744ba85f51b12363444b8baf19aa484c63f45f5919e19744ba88050d2610344bc8893000625f44c18d9f0b421a4c5d98989080a19fc66c85ed1b3a247c1148f9f09a2134c3ea87551b221f8487c8e8d1cf6470405b85f5040a437a4c1c40510ce2edc4c18cdf06c6474c1d18539097a45041088c2a9307135448f898292f3366c68d8da509aa111c46088971b46336c3e9c5a312f11976467865d1af6344c6bb8d7d1a5e25d43e98d8092f7466c3ef49678bda35fa3e9c5a109aa19fc36189df118218a41c68d7f0fa6334c0018bad13be0ecc361897b08d62c7c543816303ae0d6c78e8c7c8fa70b9434786670f9a1ddc1238f2d183e092c0b18b1e8cbb233c4b38d871b1225d46c6898b1a2a261c26d8d850cba134422385a10d8618a442987ef0fa6424c7ab4987930e262e2f68d8a930f1684223897919aa000c2d0897f0d86277c31483b31e1e058c2358b2092f30b9434787d90fde45624b3c8cf12f225d44be89671a6a367c2028bb3114a1f7c3b08e311905259e20288671a76259c4c1c5ed1b51259e5db8a9106b63e7c3ee87df0f6a1d844b3829c92fb34644338d1e92f317b468d8d371b3613546d189751b4a168c3618003088e263433f86291e1e17dc0b187f513be2c9c3bb824b08d6309c1d98247228e336a4bac6330d8525be2d087d90ee225842fa837492d70b8463e49618fb21b3c3f787d523ea4084122824704163b7460f493d85ca1a2c3ec491f8b3e0b9434791b091a3) (ReplayFast.packedGroup 6 0xd044608c290b3e110c893853924710a1612384df1f2e0e4c0b0844106f64124142431f8b42091c18f47218b3e414a1a2c4db06891b6e0a9868303b215e410b84cd1812318c10a88c1112e347465d8bb305be2a72333c3a3122507d60a9868303b215e410b82cd099a25ec32a81b320ae225c33381f505c21b6c6128a8d1b22336410a835923262a743ab8d9d0ec61f0a36dc2e11e821b6c10a87210682464c54e875d0eae1fc43b188010b4241c459f84db1af120065488d971b521f0e49c908a8e43335c6698cdf09b6452c83846db85c23d045188c23183e30ac5fd835909b6168422391fd100238a43e187650ac20dcc84541f599022f9c63e8c8303ea313c26d90710b4224f43f746679a2e302468c8c631a3e32ec26d821524d113366428d1b099a2c9c0a982cd1b261a2454789a706b201f2266c153059a364c34485791a36321417081d90d0625ec32a8cad1afa366c613905709b6369412384471c52168c46843bb888e136c0b184cd0ac107660ec83bb1525110e34482e10b3e110a281c9391b290eee0ec86c114ed0dd649f90b684df489c1c941d982a60b342bc826f0d064a1c281821706ea34f461689411916075c08983030ebe1c540ca807f1b06264c0ec43758d8234cc6068c6b0a8a1a2410a811311e20c0a1b8c5450d1201f6089807c868b241c838431f93de199a137c26f12c2054c1668683250e0dc4341824b068a0b344e382df0e42151469e8c2d10621d5c3b18ca9211634841c6831f0ed626645858daa86e3092c1a2802311061c841b88983232608543ab876319522df469e838d0ed62fca1a2c34d068a34f2137c96102a60b34341928704de008c1ba86db13150dd6670854519ad09be564928702a61a0c125869f0e5e25bc3b5888306ea140c4c18371042a48bc3ae839517e634f46d683bb04dd2fce17086c1153a34e24b7c38d06eb220c281898306e20b8410a922f0eae1db41ba824712dd2b265648cc0979b044c78d4bb582c2058c1f18da0826b04d434d87d894ab313c1ac8a54976729a41ac8c6296c31f543f591f49617136c93b4ac98d823382076c0ed0d7101762bc84df0f0a01747cb438f9a4234f41c78ce08e431c846cc4aa38392050a539c2e123892816502846308c23dfa502d12d08ce3e0a02cc05913b741d423084671c5527661aa8349189d02ee1d180bb11f5275682186bc931f263c5b849cfa3ba06aa4e3cc8b147e151464049a79b4e2a3c2a28d929333368454685451b21264e1fc907e8887110c8d8876107f2481491a498f842a2d824c6c69301da1b0a4a0c9411915261e9288c6892830854616411b928211ac06680e3023505960e7909a82a705940a9839f13be261a4c4c5f5239d10fe16c843e930f054c0b28965873e244e3b585f0911f3a34489443f8d8a1afa0b2c88f02a610fc0b28baf18fe19fc6c4815312ea36342d089650ae21b0c46090a1042e18a46c58cd5245230824b2c16512ea36344b28d8692ff0384050496582a605946c48d7718fe34c42f68d8b175e0d3c10989650a3e1f549098665237a3354621914c911f059444749659f3e25c410989a68007000c88f40ed800603b23acc0030eb125760018e049283000c4a042c580060b12489c0031cf509ee001827a823f000c08f40898006022247dc003223923ce0018d008d8b000c36248c380063daa393c0030e4d22ee00191be8997000c265487f800625923bcc00321811ce6001887e8d97000c93845fb800629ca161c0030585069600181a488d7000c2fd436d800611aa173c003234d033600180cc805b000c01640ab8c520e34055416582a605941738d370d96154c8c2836d11863cbc31987791a5d1b2e1738d3309a634dc0b2867f02a629dc4898023161e045427c87b30fb61b2c2bd91710bda30349358d388d970b9c53b81531a6e059433f891300462c3c08a8d3309a613e43d987db1a5e10147cf85ed1a710b9e0b2815311e605940a982e7087f000c264861f0d26420c93086c31176277a0ecc4c903b206da173c6cb0bea054c0b282e7024e10fc20688fb150e31f46bc873904262eb247dc405214217d43498eb90a7213fc3db87610d8623047bd88fb190237ac66b48fb93be341480090090a3a3e9a365c43f02a6059417388f316462b9450281170e72084c55f443f82a60594173843f190a0b9c5938a8f06a2075c47986cb1b2523ce349855321423ae2365d077227a1edc16e82df0e2e336c0c783ab1df10b9e349867f02620b9c011853911960eac75c42e786da1a4c4c68d93190a2a3c0018351227a0b74927416582a60b9c69b8d3d02ca2c3c3658c6b0232230c6998fbd0f6e1d846f490a11981230e00184c90c3e1a7474683bd230a498445dcb33075e18cc0d288ba8d9729dc69784050a96045427f87b30fb623047cf8d3882cb25740b28c6b0d9634d426a8d2f1a7a29dc460854b17e634e43d9859f1185008e2be824b20ae008a173c15311e6049c3608a93165a283c0eb82e70a0623ea173c50302a610343248ff505ce0da44bec3ab077923ee3158e0121420da2479d28502a615f480988c10d9605943608a93191636ac6d08649022e167c26a84fd0f5a449c4c58ce082cb000c365862b02ca19bc334866b0f3a239c93090830c222aac066838101211b2e001857d0d9630648df42e7952604546cc8557035a)) (q (ReplayFast.packedGroup 6 0x20725c1c5710b292d7e33084fc8e9f14f43a74b0b80ee01cc14749ed8c4a27b2266c4cd23c206da548cb37167a107c5904a55821219f23b3c76714a916d62d085b51ad21b3a057c6c115222c2c0574a918d822d7c05782cd15212d7e36080af0a9a15141668d3295232a4453b4a538d822c2a057c0af21e202bc52986c11505294e3608a5316be1a2c352880f23aa02bc58d8b270539294e36080af16be1a2c352880f23aa294c6b68dc9053a2df46aa4a53815e2ea45af868b0d4a203c8ea829d05f7084c8f240af815e0bec3608a5285f71b040578c0518222be45c1836117f2313417d8113041e0c0c3b085e91032333434386a4982302bc4f98f9905f71b045c18c4d05f6332a602c6c1015e30146268b8306c20bec665868115f2044c6088cc511421a9440782170f5e15c47dd8cc898232e0c1b082fb199618940fe4c058d8202bc5c18361180a2ed46654c059706313417dc21320421f7c3ed8761102a0bec32f86a4815f30140578b5f0d821a2c352880f0f5e47546088ae3147a30646378fbb003a31ca60cc61d03f9304630e81fd1c16303674d8b1314f5302611a8017231d2d7e3518c4116bd30167cc80ae97770aac7628658976b1a041254b5f869642f2057c6c10d1627cc352880f23aa1f5c0578bb520422d7c5dd8c6f116231aa5afc68b0d4a203c3eb91d506f62d7a5dacbb514fd2eee1098e0b16262862057c9f3015e2eec6a889f30d161a9440787d723aa32b45af40af8d161a9440787d723aa2d7c31087ed0b424084452820b07f202bc0fe8427042601744588c6e96bf2d7c5d28c17128a31d25afd02116be49e41088be4923324643d94bf39a7e111c6a74bbf9a1a091c6084bbb8d164434352880f23aa29fc5be8c74976b31d45938b16931317d44c48ae497672eec0d24b7d85be47fa4c9c571132507d630f81f496571a7407640bb873e02ea19dc583067519d62a98f2e86370c6c48d44a38932128a084c67502112c9e19f8e6c82fb073c0be41b7899206da1b1c06d1e9105a61b1816882af1a3c0ab45518d2e1542194c357065109ee039827a94c70af4668429383720a4a251c1b90b111276251849c8cbb186c70a411f80e6047a1bcd07314c502be32e8379015d2c8e3608c6c96173d542a5854714ed2a462a68a908ae715cc22b80c9025a0f8a084c67b02123e5a564c40308022a52548c54114f9181635185390c0a06b252ad1251a9928c67c786bc93df07a42be8f7701fa06aa4eac2e5246d138e0a08f7d09c618124e5d13707a5229e25686b8911f1b04453456d82ea15b20f2ce8d111e02d40f28778938f1a2c8f4499993962dac1a6c34d1425264e0f18596805b011c01645e58ae21792441c8830515260e08c8b5492df1b0463b45e58ce217924b2c6c11aa5258606f828c92830e344a0495b8c4e093a4a0c36b0e0d042608486bc927b1a0449cc623229d20464ea816d1021249e1de874511f5242e03f8907823200221a3cf9318b20d1c63a45e58cee179435c48dd926a0e2c3208454824b03fc09241af8086011c0d743b1876218f449348d18ae21452465c6a306b900be267802e913b3edc5d5860c8cab040c32a4883908e0a32307c69f07661af2110c02b0032088204fc015013d146628c8150840f081c307457389be15cc5df80fd0ad920c633b856690031a0c33e47d98d06137c33e47c387620332001c5750216159c046800287ef03348d083f68e43133c36dc4c701991b668c4850a8ccf199c5218545192d199e29e854b14890d4e2b8835288a3159c745882308a2114c855433785d630741d58103066d195607d81c485df0bbc197464589a6046479284f88b5b135491292348a67074c26645038a9e2272266c4c90db1110e220805e884b02642c181aa87d71a0c2bc855522de467429486452386232a1ddc615049d0dee3418579042d054e1ad834f147d01760a9805d050b1b0c3258cb083b315e42aa898c80bb07644b2805c80fb168403e41f585b2472209ac5a10ee21dcc3cd83950fe216ec41284650bf9017602e8d211b4e07640a986830af2199c10b8ce1185a0b9409a81f5165909be19f8a9283eb2ed41668d990af21a0c31590571b0636b412383bb06f636843b987f104dd04d602e8d2103b2199c67082e502a60b346cc86910d0615e410b8da70caa368454990571916250426d833f1b5a48bc2d083ea80bb07644b2805c80fb10942db405d899a07640fa86db026a199c0a9807d00ba0b94174828505ca08541a082fb153a1d5c3b688c11b52367492184df12b50a1614e828519050c7e30a86330d3616b43ec8e0685d315e4341905680bb0b347a08c4f19b2085402e853914aa436203ec2cd1e821a0c2bc821717ce2b4c6128bfb0682017429c807d146104d60ec8667099a07d436d81530d0615e410b82cd1e82110c3e1813505d2058c18f84db1902365c10a83411ba90c7e0b182e511820c7c14e8da9042a2372174cae5164614cc59584db24d104d636d84cd02a60b340fa85790d06085c22187c305ca3d0409a816305d2136c640821506822a74281921685d3058c0a982cd11820ba41a68341147d0ba61728721042a2cfc1748e768e43271c3908c86826b18543198ae5164614cc1a084db167e2a742ce813516511f0e7a08c4f19ae0b8410a84db1182242c66e44439e822f9c6118bfb09b6) (ReplayFast.packedGroup 6 0x203c8ea8b27021e0b7c4068763102a1f9c499820d186630d446b85a50452168c3148319224e17548c2851b18610b6e15385e9183204dc67786a5102a1f9c5ba8c9d053a08a42d18f950baa18a48c28c97083e31fa09bc2db0a7a151c25c8c19026e0eb412985391b46335a16dc2db183204dc2f483ad046a094c351844305aa3b5c07c85d71b222ae22ebc11909b1110e16d81370bd2110c26c811915fa0ffc57d44d991423c1c35244b985b6306409b85e904a63b9c1fc90af0c82184c221854715f6334c4858bfa8887110c40786a50cbe1a1c4c18b02888747543d78f2109ee2ae491e8ace85b704dc16d8547189d0b6e09b8c51054e0a7456f82530bd2316c34386a5101e1fb42d1861d0d020b6c5f08edd21b609148328c5685b717a462d86870d4a203c3d78797189e0ffc8cc82a5227631542218c56854f30641d685d704a504de60c82db075a094c09b8ae70bae2adc2f48af10d16094c14e8ac10d4a203c40a87af0fce3e54572862907fe46648c28aea826f30641d682530bae306416d868b075a094c56086a5101e1ebc09b8b7316e20ffc27f8115142504de12982db18320eb4560868b0d4a203c3d788150fce20343b18797053a17a430e8681054e3e54314813706fa39bc2679167098e336209bcf950c52461409b8be917ce444c5f642a79922321c1ff88b909fd04de30e82290b463e542ea862900a6461409b83f90b9619c435d908301760b642d74137a32e13dc27f8c8f1902240433284d9022a3ac418c8315026e12e40e091f9054d2b0629c85470a7a368c640464185aa3b5c23f8d4285b7094c60c83ad05b6175e2d3861d0c66175c6bd860b05aa43240888637073e190216dc68b0bd230641d6823504a6369c352880f102a47543f382db230a18a46738e0b16fa2a8445c8f9513f10b6e34586a5101e475467387af075a18743408ac112662b4c16a86b51dae3b749408b3b045e163416d865895832b045629113157d369e12985391b4b1a8c0d68da38e16461431e8d9f04c23b726cfc3bd230a1c2c74680051b0e02ec2678598967f168c59f4d9d823248946734d9b81ce0a426c8c36b150924ce34588f11289175e31989348b4b08a44068763102a1f9c2eb8933083616926c6c99906960d861b0835714713626651816315d5361e0f18cb09b0b07ac1624d7b8b4e18d430b80790c6616bc47d924c8ae72c742b946678a72421c2b88b2b0ccd11e6870913a84a702bc773847904a5237632e80450dc9094e057893f1af602bc77388dd04ae02bc6bd8ee711ba02bc12989a78c66269c1f385dc934f18cc4d385dc9af702bc77384791af52b5e5748ad7128a2bfa23cc6810c66177423c90569af702bc7738633127e35ea6c0cb070cb135ee2ee861708e61964583894688e7192c23985dc9ae3151c1524d6da192412a6b5cdb100fe30da3e1c64b014d080e42482028d37193434d43b387661f0a6b4c30d2442166a6b2d1491e7a14c26b0c4ad0d7d2da65658bc300fe2da26abc3d31a9f193435f4ad59d5208ec761469b8c9603c436245e78c661a6c2f34ad395ae2b5456c911315a52d865b090209557095c555872e8157324c05588169a8718547f247818d1e08a43c0902a871711041c543dd89aa0f726a0c3a702f1006e1148133003531a66348ec69a7b471c40546f78b3e1bda2dbc41f0b6d34ee6e18dcf083e363a324c9590c91237646e83e7071534e67a28fb300110ae62dd8f370b3e379a11cc2391e220ae2555c671155534de83485969a6b072c35e4d2f844e1af268fc65d00821b9268ecfb51f99190632084548c1b183c362448f858a1832209c0250826123a4d3c45505471afc06482a28a9b1a8c2a689a6963335946a98a811f762c62303c6070dba02b49464d1b9aa2152c53f4d199b5a360c2238da0998735840664a8f819608e223ac22f08ea159a23bca8908ee2a3a2e8c6c1198516de2cf85d112a216da620cdd11882349a65fce0d051525664ac8dcb07fe100c6dd49598802100c6d848eb91d6091c4ac494b997e10b2103c42b12962024065820699ff185467f860a8c83190435f41678d3a059a68ac2890522186c102472b8e5614c2689ca5704522a5a664ccc91d5d342e46a85f0903f01fc40f4cd599aa3b6264dcc9b19a5333e6858cce941708a45054d0b8dc6051c680cf431c8d339680790052005337e71a823b1c6d1cae064872a99b700a420941a7834e0f4a66cc8fb1395335676d84331dbd33461188e651269333e72f90a51cc1333675484351d4d332675684391d4d330687e90fb0866440a026ceed009a3bda59dceaf16763a7a65dcd43073e499a658c1eb0d8908962e4822499533ab421b8ea8993708a46bf4c8584223a5a641c2791d6d31f674c8e9d08663a5a63dcc7b1d5920ee41d902098f73a9c2198ea898d33b042198ec298573b346158ed0849f188c1274c638a3a44ca62ccf7b0d85310e5c48133178920ae2b8882a93c7100c4f188b09883091c61b4c2b88663b2a614c403227e37da42ece73066510ee1ff843a90971a7c1a94541a1ae21742a0884a984b30946a8454d8a9a15045534c279a82151453c4c258a7a356a60fc60f0d3e15c485086b9112612c422b882b183b00a40bc48538fae1fb4452918310a5304634386891ab93016675854119a92fe65fc880c85730ae435d4bf98b46))) (q (q (ReplayFast.packedGroup 6 0x2dbc1188aab18ee07dc1f2817f11910ca6314883a84f7022c351860b043d05be13d834704f605bc045820b06520d1416f868b23ca147c3b08819059a0d34352432984160b34580868906522c1481087db102a1a942a289fe82df05bc1a3c34106b227fa0b7c08b041605bc1a38af882df05bc1a3d1e50eba1f6c35085bc82df2bfc202816f0b7a2bdc3ee870b0f6a0f84580427b95be37b456f868b0116082c13d829d20421f6c40a86a5068e1a0c2bc8217043d0d1e57486670e9e2bb44288aea84f72b7c345827b068b022c194c319043d09ee574874f1dd22baa045c13700e6022c13d86c11a8909ee360808b026e01cc63a8329068a04dc13d80730116356c58b8a7f06e242846874329826e01cc0458b1718ea09ec6ad80af068e0d8460b832908860dc453f41cd8cee07321b0c073026e022c13d8b17068e098c03f80af0d462c5c30a86330f9a332c63a8d5b14fe0da4089813300123df479943299aa230942eb427b8d820ca20edc1db04f63dd4060427b84f6197433c801906c10ca616683288887110c6874329826e01cc0458b1718ea0ca41a2c35717490ca66a881191a361362162c60f0d3e0b1435c408b81161a8c09b835c85b7101427e408b85b61a0c04581370af21b045888c6d059a29e4613865b042e303a16dc08b026e1b045888d3f18da175c2a58a7884f71b9432e871b066a076c13d8015039e05ec8d0892f08a620c20e2c21104e902fe1d582da8117022c850874a81171b041a2808b0e6204dc2f385a100e615e4166832905c2147c1098abd038a22943ea87df0fb61d8440a9235021a044c05f868914f902fe40e86a509a202fa194c5a11612299c08983291729179e58d8d11059a2a0c1b88d5e868b1b0404587310e9604dc1a282e10bce147c1098abd0e9a22943ef8761222a2e823a6c4051741179e6aa8b1b183e101408c85ad1acd0d166888b091a1a168420281190ac62e52045c6c10e620a742d0874b026e23dc5718c610d3e022c637834517ca183c16685e70762420c161862118e231cc06687910c5216ba1a2cc61059a179c6388c7307ca0d12045c29d133e1f548de8c1f0115179e34184df0bca2952245c69f0e5d08c630a848b0462179a3a5c137015e1cc603986a3050217c2247c2df23610ace30a80c70566123a32dc21506b2044c27a8303101e1d7435287db0cb511de56484768c7f18fc8c246d99cde18841be85af098e23ec35f450b8a161b647e285088e430e941d387208d4316cc0e243f78b3e1e0217dc33d05f501d603a83f6800702c400140d981b2494a09ac21502690cde34f833686eb0ad41ba4107855a041a13dc0e104f5197e60e90aa8c83446435c461784ae209a09bc897026e1a8c039860b9cde182c6c38f4c8c1739bc16a862106fa16bc26388fb122506961cf825124ce48b40d2863b1ac20df209bc897026d169616f82e117010c7e3199185063e17c209bc6a3026e00142d286430ed60e9c47985db86d61de22d2c073059d146e29e84d320a504de1cf9073112e146c21f80c906d604da28dc36b241912e629e85d688e7176c2be84511985110e12b865d11ba347c00a801900aa0d8433c906b0e350d861df892f08a90c663418318869b28342a28b488633186c47142cf8d4617c20e2c40100b904de74883d103c60b9a087c237056e0f3a039c5e91f3201ca06ad0871175021606a808480e73064039408b98da0f9486a8c7280e704dc465813700e649bc087834d214204dc04580730d82307c6088d551a1a354c637876717f21a92045c13700e649bc09b807301161a2426986a5101e1ebc360831881171b0463885d7162901ce3518137038a0d341b783ad0c4a043c34090db07623f1c8c28a4d04c20b3c65f807301150d360e28625026e1a0477385a711ba436c2398c49134d022e04586c4838b04dc351835d069a04dc351888f026e071430e834d021e1b04608869f183e420c3529019101e1ebc58c8767024e0c642178a7b1a9a34c46aa8c6f17e62c4c20f900a869b04dc351835d0c3a0714340813721b640641d6810f14a6049c36083b112fa096c1a68c0d09b235545f98bbf1fd90d3651e8c6f15c62f946368c7307ca207a18cc4f709f2410408c8b0f07fe2c4216dc69f0c210736416860a838b07140e683ab021d073677390d305b5071609b810f0d463b9c8ca90d3215e1c242d3861706de22741ae82db065a0bac398874b0d4241540e481cd0aae06b40e2874c85b7169c30b86811ada33fc060901c854f2b5474c420d8cee3c5204fc09f0419094e0f4857d10e108360f4857d13de273a09bc897021f3e640878999026e0d840874137821e0d041a5834c821f306412985e9075a08d409b8cef021e314c5c48ce3054e0b6c10682d51dae145465d80f90b1a2cea16dc5391b463012106cbfd041e33c435290d9101e32f48ea87c11d0e0ad46b7816119da19948a6410f821e0a9c29c8c19075a3694129410f983204dc1d68253021e3b5c07c82db0bd2094c1068ac285b7094c0878edd048a3b5c07c82db054e17a460c813719de1a9440787ed23aa0eb430e86811c162c9c5508a95041a2f2c2d190db0bfa111c5e3420d85aa08d43518d90821f0b6c15385e9183204dc67786a5101e47540878ad71585043e352880f23aa47947058037041a24cc0878c20841b2c9c50f410f8d4a) (ReplayFast.packedGroup 6 0x18660a08143002a38e2305c1cb13bd179e7b285e71972055472845e79f1a38ca030c5e7207240f47988061206d179e0a7909d1ea6425c03090988ba3254c7cb45c1941627fa2c1c6210102195c14845459dc238fc0a58e5c8a67005466d4523a502366c03242ad855a1c0200dc05919a62eb458f8d771afe006c6bc451b885e10b405c8fc0894f42347694103820610b2252c4a7094a44c228ccf7b0d7113667fd8ff508663fda249c8eb13ed11e620f807f1f211146255842f1ef63602220cd391c3e10cc7ad90671eb63d2c7dc43ef9ce62eac38043dd92c2220a1d1c57510090d466d5853b1b9d0d3e88983ff08f108fe2338194846736ac6ec8dcf222636f206ac0d5177102a611f8897015217bc5bc4151846621240a8432d91861232194cd7306b62aca175cdcf02322d5a12acc3702322b72054c0a9047f225c1ae415383a645ea06acc8b06aa2a4a054c32d0ae2430c05483390d321ab42aa823f0bce054c19685391152148c12a851b0c1e035212ac403124a1f743da82111e4230a42e8423f867216cc17541cd839a3452054c32d0ae2430c19c869911521ab42aa85ed065a14e405483510b0615142018f9f0fba1e542e0841f087902a634c88a90d5a15542f6867f02d202a4056c1310ca6483a054c53907460d3c11f85b307f2109c20180a904aa02b44c78bb708820ca211fc3a3047e045432e84fe847f284c50b82e1047d0e8e50f8b7517962e5c5b18ac30b3e08545e6434f956a2afc55b8ac513f2100c08b84d308a23ec2196c3390d321ab429c88a90cfe17b41ee832d0c160e8c26c8403092613dc1f789750f660a743ed834e89b30ce41f7815382a614621a7c355069e16e454043ef8c424a5c7ce43a3867222a42d986990d5a182c29c805d05d6100c29190a709ed0cb619c85b30d321ab42aa83dd0bce0bae34c85ed115219fc30783b107462194175832c87bb0ce434c85ed0d5a155429c88a90cfe16cc30c83dd00ba100c24984f70f661f6c2998975112e092c1f784d9175114ce29989710cb519763d987db1f3e196e5bd8fb116cd186619c86990d5a15544548351178e2dd45d78bc5179605a420f84db0d1a167c5cb82e10dea49d2305c4d509a6328c1aa8aa48bcf179c1aa834f14f50d461a88b748a8b15145d3435197420d4450f45e798de0d6c52145c18b822dda2e8ca4506b631c22e0ca2106a22e8a2c1ca1b173a0d445b84545944e0d445bd45338a66084410a8b7716ea0d845bd45338a66084c5f58bf106c22fb2299cb6516ce0d845b145238a460d6c1a78a2c8a4728bc5f2451b8a360d6c1a789fc8a37280c1aa8ae28a3331ac1aa8a76865b1a6433f851906590fbe5098a1f13f2286c514811913c50f860048fb504d63faa11fc331143e27e48ae8a12847b08f411f4241943a101450f423f847e3a3a11ec241047a3a82198c3e11422084c5164103963a0fba056c44f0aea1b742b586730cee19ec08180ad06610bae02d91a3027d05a6175839902d2448a27dc44d112513661a8829c85df1a6433f86770cf60bba268c7d712e112e690a82da86c3100c1b04491a57a1044286407d842a01f2228c4510fb90d8620f868d232e1ecc3f383610d710cd6175833488a31ed427d444385d60eac19a443f9b6a107c6de43e1842a479a1b8c0ef0db50d863148f2286b303a4248434d8cde04c2017c4cf056600ba1a3c57b22123a2c066431f80ee3e2a173c139015e011c2c182e701320c7c2e08f75042d0c7e1738523008d0b9e09c80af008e0b9c30c81310cde160c8dc8fad11ce22ea173c6a3027202bc2d9831e859f19cc22841bb8376405c0e19080837706ec0df9044850f0dac25e4139808e07a4599813884a700ac7cd4231932a1c9a0e6d10f1825027e129809f23b904e635185b30c16087c09b40479b1a011c0578ee9046216cc167404782723cd402341a59dba069476b41398272011c31586691be504e60238139050e011c00283470b420b9c1a681cd0d160b7c90991c516c6175c28d85390a96367c51a41cd808e07348e2821505c2408462591e2839b30045fb81cd17fa3cfc29c8532869b0d3416f9213238a2ad21a6cacf14e62bda143c3470b42011c002834d06b242cc1b882e706c22fac6328c9719320b940b184db050d0d862d083e105ca2f8c633853d0d4a203c1b08b6c87c3146c6338bed1946362426a8287850e27521b8d0b317c2314c62a853d0d4a203c5b583618fae23ba1acd0b315c22b7c5748aeb05ca146a1a6ce8d124d0d1e1a380470273189c2bd813905aa2ccc6c386d8868f011c79a8347008e0d341ac800f06c22b6c61a870b0bae14f461e43618d1613d4407896b0d490d660238fad06890d360238fad068a0a721a3c047099215ec1a3829d1542003c3458e0b0ec220644b386a4868f011c002834589922ccc6a181e3079610fa173c4c904aa361c498427b84a2033212ac4c913263eb42bd861f03ea1964819844d05cd088e22783bf0cee1b720e6cacf0bae2ff2023c5b3008d05be0f18d84808f011c13d8cfd015e05bc045820b0ba20b7c3608a9d0502351a0b7c04704f62c8a023c6c104f627cc13d816f01160d14057821f0502186c10586331dd224fc12a81cd0446011c02592a1068e0b7c54e8d53097235721a3ccc50972331a1a2c27b015e022c3518c4d1dd224fc10f86f106ce)) (q (ReplayFast.packedGroup 6 0x962cc88210b2615f402c808b24fe22cc01287c303fe12cc3ac416f86de3b4a012c013004a103c1ec87c2828b22cc2c9857d039101662c9857d116620842cc86b103b6016493f816f028a07260e48ae50bea31fa0e4c9891642044c544414583b601643588599104222cc2c986b324fe05bc2be81c9028a35da0b7c21902dd05162cc85930d66076c02c857d116620840a281c98bde193420686f104a6087c1ee865104fa056467241458b32164c0ed927f00b215f445988210d6205140e482198b9210320e4c16f0bde35f20b7c1c90f8505162d98145080601720a2c5b3081a049c93f8e4080b3076c10585930ae215f445988210b3201642d98649028a08644d58b351b6e36c426a811909fa2d443db8dbf0ec205bc1af830284330514459882100b216cc32481db0416164c2be8a0f0432087416d8661221616ea10ecd8f043a1f7c3b08303060202a416f8cf2843b3cdc4428dd10c62373a10cc7b30f6e1f6c3b087e4828b01640ed820b0b2615c44598821195e32546508c8b0432135416d84b90f660a743ed8631110a32da02cc1db0b2615c42be86b3116620842cc81d3028a32cc57a8caf192a328464584d507fe086446c8bf524fe19342e483dd0f86496429a8058843322cc2c9857d141d051645981db0416164c2b8857d10420864507821d07f2076c10585930ae215f445988210b32074c0a28b411b1e36c433183030ebe1c540ca807b24fe1f0c1ec8535025633920a2c8211166164c10e81db041615f42cc81d3028a360c596812704de0c0c3af8715032a01ec233900f1ff607c41e4836e828b208445985930ae2087411f81db07fe05143db91cd0a922a6211fcdc71b6e0ffc6d0421d83b6164c2b8857d116608746e38b4f1b4204640a287b709fe1524557421d9166076c2c9857d10421664507820b0ae215f435981d3028a1edc6d78b411b62198c1e283031a4e1d7c38a819500f635ac93f864d0b9208746ac8058828b082c3b08303060202a416f8144843319245a98ddd1b96135408c84fd0f6e1d84181830101520b7c68141db8b2615c42be86b3116620842cc81d30c5208fc10c864904aa2d4c6dd8cb31bba372c26a81190f0e13f446c807b0f661edc622828f0fe21c5c12291d922ae34a40ed8de484ab166441088b30b2615f411f82190c9215c43148255122e32bc64a87fd053a05bc1ae836f0db109562cc88211166164c2be823f0432192420685710d66074c314825506ba0fd4109836f21890fd65e18bcf15962f6408c85ad09aa1e1c16d8b9b00f62da43d986e5051e1fc43238bde84ab164c2be88b30b3207ac0938a0f00ca390210cc05d0d6216640e48821116610341fa41c983fe0f647f786970052139c29881c9043204f211fc5ef104222cc1d685e91756164c2b8857d0d661664314864d047e15a465a90af0ff21cf414886dd0b5209545bf8af517ea2cec56a807f086e38b212ac255179e2b2c5b4890684ab1b7459d8ad5041e32a421b825504763fc22d4cbc3192a083c61745698c52166441088b30b261acc2be8571075a17a45d5864d047e172c2d483d907eb0c34053423f83a6322c06a8bb91b062cb46c78da11e7e046426a8d210ad23b9c2e583f51b5a167422385f710b21fbc3fa875b0f621c5c11f88f88ad32cb46c181d307f232d446c829118590d1e30386270af619b433485690d721af40e782bb068e132c04989c3126203ac14647318e620cf41a48a448e632ddc19f8a208e4f146c21680290282399a1f0c3e11a39108600b84208e3732a475746d9824e10340458649141e3fd20d4d1610db242b40d48bf48db32f6c8568c4484df02a44bc80a904de33822c1d18d06010dfe16f8229224225120d1c57d0aed055e64087311a66055c44b8cd682af2ec40ab8c2306fe365438d8229041e1ccc4a241578e6234cc16a81570c661b620abc7271b261cc4699874b1b322ec4312874d1a2e0c1438d868106fe36544c28d970b46055c14382d505be0e341d38c930d8a068c32c820b0b0604da0abc2df060a0a1c1c68157192618a40d181f5041604da3a6c37f1b2a1a3c38d87271b2618742f78bb11b321d3461189450ec2206435281fd03591d363938d930bde1cc4699839f060a0a1a398c7310e971c9c2f78d928e631b046cc47278b66017238dcbb101520cf466b46dd9d3e125e74e84371d310d0e51c8a13068628f21facee7012d0fce1b78c2a84f3193413c8934871f0dac5c98b7f16d228ac19f8e22843b187482d82570c9a0a3210dc0a9205107c6926821d07ce0fd430e85cb0e36086c10e83f3005241ec35f80970c9612c4830864d08b227b40f880f92406467c05a929883e318742f782c711120d9c05780970dba07c4615838e858f0f7493341f184c61b7466a861d0b9617a40fb8edb1dbe3a9475f81f1092e0a5c64d82c6843b087422b471ba1a2087625886be83e3117c36e8edb00a63b6400c802b0c3a172c2f48ee320f61afc31e8097043a07c432584b120c219347528edf19aa11647598ebf052e119c4f6806f01b2389474186f581be211a36ec5e9101108ae14b823b045508f611e8a848db704e405746a191aa087a1dfc71b0cf20efa333c66f0711029611d8ecd014a445a32ec9870851129e1b48889094d196e05b80b50769135e8bb84d686ff17a402e42f586fe0bd20fdc84903f5) (q (ReplayFast.packedGroup 6 0x4817804f03861b8437587a50fa212ec22f846708c643a487685350ab2161c28981a0800300040c7d09101ca3a8a042d2b321e9001e95990e8800301ac05190ef21e6126407480b7031e144c0ed8783052600040038ea301ce438c8a290ed08c60214225826304d6099c2f990b1061243720edc0e9014643bc06787a50976118c8a290ec831f43cc0dc806b014643bc24c80e9019e076c37086e70f4a156425d845f08c6063a0edc1d301d2028c0ef8980831f14d487640e9831e028c87781db256607fc2ef85131d46202487980e701ba039450290e31ede424407486d50f96128a0edc18f017243d40ed90e922c6178c35c41d5831644440ea41db814643bc24d80cf1d46039c06e90e31ede119c25f80e8831f028c8778ea321d610cc4a790e882b70f9c0ac8457082243742f985c903e642c2074c033244642c2051c0e91d45019e17082152042091c3e9851f0faa0af419c876d24160f3a02ac02907d2015422a401d95862dd40898a1e8023019c0518b57196e095465b8c4703b600746b9818f1b9e32dc62380a316ae056c181875d0ebe1f6c1ca8715002236f41198539043908ce2bc8cb7188e08cc2668510802301fc00883c3032908ce1fc84091f62378a10ec6d1003a35cc0518b5702b62acc0eb815e831f00746b98cb7188e028c5ab818f043a075c559421d81462d5c0ad83030ebe1c547e78dbd0c3e15ec264896b2301063e65b81db188d030e1d5869f12fa210419b86110621028e00e8cb70afa35cc46a8de300ce311c10a815b17ba087c15f836f252a42fc329813080cf019c1c683bd1bb232dc0518d0705be18840fe8dcf02b644f455940a380ce0e3483d406786f6373c06180a31a5632dc10e8b570afa092c28a806681870dec6e7818f0c42056c4f88629018608cc5ab86330c7642841d78cb71bce341c16186c50232339c267875d0ebe00943da85390e4a47346f188d11bbd08ce061862113e20d34473836c81870dec69582330afa092c28a8cb700cf378c7ba8dcf02b62acc42b92350eae1d7c3b687b5243609147d4881b041636f420380c300cd08ce1bd8dcf16ae32dc10e8d2a831f18840c781fd1b9d063e6d5818f16ae13c465b8119043a34ac11981271c0508ce08c862102b6436c3158ddf1b7a13541ff8d9d1b5e341c3d68335133a46f48af8de6843b0464278815b222a1d5c3af876d0f6a48cc0b081631bbe0cac6ec83510f45063e2be86bf02b600748d2836f1c25056e5ee801d0651028e310801d03fa373c05180b9098e19647ba862b21b604c46de8ddf16ae13545559083196e0d746f3869f012e0bac2238d0706ce367489a8ff907f21bfc50240a393e2028c16180d1875e1afa051c62103fa373c00e8d7313e219642d784b7099236ac6de83ff230a32dc11987b30f6e1e7c3b0847100f60a341488251041603348a8860f1a0d00760518d2b073e007444b82868147056c00e85f116ae189444b8d07196e03446e7895b0616377c0b182b905aa0c9c051923281a300742f88cb70c4a1a0406890db1bbd03460ad8b57112e341c00e8bdd067a339c3af87150eae1db48de811905ca098c4f581631e7e13542d6818f0362157c91981930372127c1c880d082b700745da85f081470e3412282c6803b09bc44b8d07196e0b7c00e8de305e2056c6f380a305d6160a051cf35003a378c0ad8de70b420bc4623826f16ae36f403f80a31bbe111c42184011b55028e137815b056a028a0adc01d1bc60bc444b8d07196e056c6de857b0e6e2f7410f833d06d638420adc01d1bc60bc444b8d07196e0b7c13782e908be373c17584070602442c3af85bb018b1ed45af401d996e09bc5ab8c470d0218740ad8de70b4e007435a893d0af236f438482eb00fe002488082f301fa464200ec01d1bbe09bc5ab88971a0e32dc6238d2b02c60314137815b1bce0b6c6ec88971a0e32dc6dc821c82b7311c30e82db1bb209bc5ab801d1bbe1a0465b88971a0e27ac0de86b5127a15e46de8dcf05d601fc223834f17ba2514107875d0eae1d7c1ca879f237a1c5413b827508da056c0ca829501b10b6e340893904de2d5c44b8d07196e2acc00e8ddf188e36f403f883302c61c2c69540c59b7a031455942b995661dc43ad8b268147311c5ab8dbd00fe15c465b84df01462acc2b98113001109be65b897b1f3209bc6ec8de3112e341c16f8c4715660cfc8c987570ec62504845426f9f32378c1788c4706be09bc3ae87db057236f46238f991bc60bc4289835f06ee373c1378067212909be44b826f1a0d019e3ae875f0fb61ed42dd866105b6019c27b43778a9e24321afc3f90a06101a137c94517b909560898ab2831f0ddc0c7421d96ae08741fc84091b9e0d44211421d96ae3b9c1dc820b1bbe48bc0b184db0eae39dc8de8245071615820edc20f17b9063e0c7819303a601fc9338c468337066c10b41af83d215f476b81af18f105be054873114b5034601a80d0828b44e4631904680b314b429784e90e0900962c9857d1042166402c808b24fe00940a281db1c9218cc0ed864d02de00940a285991042164c2be805901161bd42b886b3116635646728d770a962a1a0edc5930afa22cc093416f9042164c2be8059011622cc10c40258b2615f44108059011622cc10c8821116616642c9857d00b2022c93f86a3004a07ac1ae8a5302dd) (ReplayFast.packedGroup 6 0x11a202bc5ef005a07c406b81250cae461402b412581ae17a430e8659230a12aa06bc5e9101230642f78085127a00b4340864d0c9607fc0f983d90b32226c28985250a4e00641f884e70cfa049406081f503f200040a68ecf1d7a38f47408e5b00e2035c14b875283f30dac18e925e83eb07d477f84991df507d624a849f1e0907ce2f49289075a2eaa0f8cc190bde021401681f10b32192c77a81ada30a06b20f8c61d0d0208bc60c85ef127a0214016889b024e07c40398a0f1c8507c62f78127018217240f88ff7185607220f8c36b112e0dba0efce4b0a3a38ba0edc321028107560e488b9083e492a0d3cfd71d123bfc7228ef11c56398c0dc81470a3a07520c3d0771e560ffc0ab412b96b22d3c2238b348223225c1b540f1899e0b640784085927a00b4017861d250217bc9108f0100ca463c911894f243a165c44d8d59016e005c03985790522096c042410781523632016c02d0d02044408386be82231934016c61d0222196401688d482231a0430e9166818304840c3402f8d0218ac01740578b32015c2cb402f805e00642d381db0c6a1a0431985dd01821152017d18f005d01e66c18c2d165a01fc6c7861d034e143c645402f83b6350c01785a70c3a192c49a85dd24ae04440fe8d4a805f077c2f781db0b4e18d477480790c3a1a0412581f3099e192c49a85dd20b607c439c802f018207f41178e8508aa04ac2f38187152607245468a3f151229a430288aa83e7076c6a141df8bde3ba40ef805711a9077e0ed861d03be23542c780250cb1077e46a85ef03b617a477485a70c6a10bc03c861d0ae2077c31985dd0b5e407416284a683bf17bc0ed83d707a6077c31985a70c6a187449a85af0bf5077e1d0836a83b7077c0ed82d50c9a07cc49a801721920e7c0f841f383be0b5408885a70c3a1a040f988e31a9507ce326893504f2495a0edc1df03e618742d390cf0cae19341e091bb160e24c40ed41f383be169c30e90cf0d02193406082a303b5077e32685dc83b7169c30e8455128e044413c85ca83870e741e941a9847a0e3a0d3c01500524aec6a541758c960092001c1a70aea1a842ba88d50005042e6018b6b16ba08545c6407786b6306a001c0770efa025c0858575000605d42b5410b8c3e15d40e140038006132c03b877d0aea187c0d383a90d6a0c5c0ed839b06ba0d9c05781a91c21037619880dc800701dc30f81a7021615d4246903301c2196431c800310822eea001c1a70c3e01dc0858575206615d42b382090005076e35a866f0705070e00988ff0825042e0b98667026102361ae80af06ce06a474a407780ee113c04b40778c3e15d435a80770c3e15d4336866f0cd215b404681c30215023633685750ada19a43378077011a070e36484ca811b19b424481a70aea19fc30f9033090e02dc04685c30d061c0c12d41a7834e15d430f8def0acd069e1118096824302a46c68c5f015236345bf8121172506862718f3a833b04540898c52831f02a44ec8b8481d302a4074418781523634527812114c9027e35c809f02fb19cc239410f8af615da07ec62916c1010602080fd033a048a075c537149e2e7c44b80eb02fa063c52782e7149217a40c38a4b1472284c1b58229021e00020c3c17d031e293c1738a490bd2292c51c8369015e33440c38a12831f28e441f861f0bda292c34780eb147e05f42f78a131e262924114859f00020d940c786290c9618cc2e9829d0fc61f5c42988b10afe290a0c7c61f0cb21c040fa84c511f503ae0be864d01d628e40c785ed0e02292c5098f13045200041e38364831f03ac51c817d149e0b9c52485e914260aac1b58a4b030f08a40004181973e293a075c3b10d3e20fc2bd84c90c1e420c06680eb0b2d05f6054817d1b1a293a0bec57b01520ce433f85ed1152291410b817d0bde29220beca2d1472292c50983f7083e28fa0adca43149646145228a3f02b31a4c22e8360825317bc4454101960e4154365403fa3ee00fa074d0290685039e911852281bb28dc524820f144903662bd857d011502c623580a38d720aec35e40878252069a042ca0f19ca0f8461740838c12456a027c41708ad00fe29a852c806716fc07f4031824e048c0808508805b163401240019d460004032400788ce3d3c4034001a1e6000487580dd1ede063c003806b00a6028c877849901d2033c05c81b9005a0a4c92a87a5242212ec751845f08c6119c07390ed21d2438c01f815a805b001c05190ef093203a475180e721c60a6414a90e721ba013c3d487a70f121e6436b802d21da0f7c231825d0f9e112428e906f0ab240bc1c08180805b028c87780cf016e18240168033216207e418492b104c60e040428086805b117c233815907ce43a2003d0f5010601ac02980a321de03a414d80d9031d00060d090f3014643bc24c80010dbe1eac0274001a1e6000400390ed07da02c475180e701ca438c848829b052a43d486e81590c12117c8c58033006215d48588fdf22f207e40164085830e41ba003c0a321de126404287a70f321b5c0038083a1c6039c7514007814643bc14c829b052a439c87a90dd01ba3dbc0038083100e15642ad818302fa41ba042c0e9014643bc06784bb08c611847b790e901c2438c14d8084800300040d0cf6f01bb0374751404f81d2028c26090ee8003028c87790f3093203a406780b900d6))))) (q (q (q (ReplayFast.packedGroup 6 0x4a3c06890871046013c0b68079074a0ad444b80cf0236022490782c103d203541b540d7a4a2115a06ac5710cfe0f6c0e640d1921a421c411804f02da033c044920f09be139495b40cf8ae20b3c45340c3856a15c41a39170815715c415a804f010a159c22b802902f2254c05a8cd91325021633984ed1a821af2027c5711f2e15ac320866d09d6454c258804e80f348c46b08088806337243418fff0a72144428480310cee1874205405781d600be0028a4900ae00bc52740738af21542017c02f00e628fc51e81810cfe01e4516824b015625d414e40798d26173452088850fba1e843ea87eb080201e45238085053a122c3198eb90aaa056a042c693107e41c43fe8447147618a489d80d1117627f203cc693210619fc49f8353010a20ac03c853902e2008c40840ab876e03ac2f68a41147e292c200808510c6291a042c67507b629140ac8a4280f3001414e8a3d1492098c50980dd057e1f4c0618a3a80af2e7c017c5b301d600bc520404d90ca04e2017ca4908be00bc0268a4f027204dc42086f310ca082c122862916c20a72026c02f142629240b4804d147100be524805700f2037401783eb148501e602b8a3b149228fc20085bd0faa1fac03c8a430bda00bc516815b0c52192c3268d430ade0a7203cca49147e10042de87d50fc21d8c02b8a3b1426225c51c8073193e29148ed8339015500be349802f00e717b452540579492293c029c897027101360268401147d01361cf87010c52013431c8a4a809b205c4a88f9e805f167c20284830faa1f840268a3b073e1aec3148053005e28e2029c4431082269414e404d912e1f842cf8a390d1e0b9436784d3148a4614314802f902e284a016caa31a0a0f4a007c64b0d85002e32f800a800b1a0430e90db1f3224f4026807300ae1064042802d005e01e400791df22fe116c02988971aae0e9c00280f101761a6c26384b480a700bc016804d00f23e6449e8073001e4aec0bf8c191e3245fc04280af1c36033a007c02f005a013403c80530bde0a7449e80730416306400780af06ba41ec067838d01aa175c692922b1b89003e49e804d00e6014c017829d005a082c44b8f9d001e0ce434591e501aa23c2029c0d5009a30642f480d70d0e014c0928cef235e271c1ab85d6824b02a444b896f0bae259206bc02f005a013403c8f99127a01cc1058c190d82014c06b80a9112e1a9440791d50f8204946368c7318de0f9486a4125a45e175c68640d7805e00b4026807900ae106449e861d015e145c0108d57074e035c3908659096a0f1c3bc40d7805e0134057802d1aae0e9c03c80210bde18ec2ed4079a14202bc439839f1a9d014e49e804d00e617241058057183217a40428f9900f2033c06b8547024a2cc45638b0315e20ffc1ab868b0f72014a092c5e9009a24f4039820b1f32021460c80570b9201e406780d7005e02bc28b81f70b46049455b8aed15ce2b7c22383ff045243e2092c057083e00bc02680af1f3224f4039820b0bde030434385470d4a43640928b0d0e162d0a092c80f0f5e203426a82a5224e0ffc57e40d7964a2ca45728afb09aa2cfa067cf990bde24f402680730b92015c042869f112e1ae43258751112e02a420c83f280f310645908b2f15862cf459c8a9115d21a1c2d18447230a0d5c31487c30bee14e417b4053965235c45a6404d80ae30642f485ef010a24f4016804d1b6e360c6d8843f230a033c64a864b030604642cc85390182049c4558e3d1a4642841b5404d8bde17a40088057005e035c1228079083e014c6ed80cf009a0a72029c5ef0bd2004402b80d7048a01e420f8053019e069c5a540cf8bde3064042893d005a00bc8c28e8d0c96116444d812b141e049c72240538bde17a400885a300ae035c1228079083e306406a804d195e3284655844709aa0ffc8c284f70c522462026c5ef0182060c02b85ef0bd2004406b824500f2107420f806f183224f40298419010a00b430e81250c9a07cc32581ad11060a2c06785c90dc601346348c7b0372162414b923a835b17bc2f48c1900ae24f4092818308320214016802f035a42843078c4109261a6c08c92070c2634020d6c183141e049c1b58e3c824b004420f86b9230a1a7c69d8d7519f60ffc6ce40d58bde306401685390b32192c0d640798bde17a4008802f183224f4016861d1b4236b46c785a3191603547cc8b2d0232049429c8599099e192c32b86b9110619c43638078824b322c26a91cd11561eb4690912710cd035e60c893d0bde17a40088057005a00bc06b8da11b5a363c68c8c8b0b4613542fe87ef0fe61ec43d087c70ac240ec0df8125093a473408c8b2d034f15f46854125a3560a9425b85390b31035e2f78c190bd2004402b8085005a00bc20f80d71bc237446ed829d07fe13548c283bd0c96166444d853916b22a8406081271b3a38f44558d0906de0e6469640d78bde17a40088057083e306449e802d005e168c06b862f088e461411f86290c9617e42cc889b0fde14e43d8812481af17bc2f480110b46015c20f8c19127a021401785fd0fde1fcc3d887a101ae10cc1ff846d1b8601ec8c28e8d0c9611644ed40d780ae306449e85ef01ae17a4008841f08320214016802f08d211bc25b807b1136049415289c11b86461474683bd0d36116409381d1034d04966e38b4f1e4232ba06bc437086a) (ReplayFast.packedGroup 6 0x31626e852c80c3018484f903f028e3fca061c6ab02ea461205ec94f243a1cea05dc621043d02c6810829c80ab01540cc903080cf0014537806714ea1b040298a668157003c0124067800a29bc05880850046211402b80ab01d2084c53580671852068c53640b1804602c42f68a70816300145378057042625c43ef876105f6225c52840ab8156001453740ab8d0616cc0558a750d82299c2bc82cd0272085c53686f319120374344862914e216dc04240ab908a076203ac5792185019e5358a010806046410983030ac603143af401d803a045408b8ab680bf222c200840308ee2cbc0898c8c809308f4011403380922c7409180330ab9008e05580b1004614e403a86ad0672017c0028a2500ce090450f8a1d00ae20dc2cf8f0b0faa1f743ef87b50ec223e4279928b224e285430788ba80eb017c0028a2500ce090450f80570d0a1a5434b8699144e288450a859f09a6123a033c2850155008e055806700460a149454023815619fc0028a250bda289c0118c1500ea285a055ca2b000a289436080531431019e0028a2500be015c0338a1f048213fc3db8761015628ac06086c1136a48d450c820b01ba069450b40ab80be02ec02f8005144a019c1208a1f09fe1ecc3ed80570efe2d52033c067015626c451040ab81560ce402f8057050a28ac1b78689026e1a941058eee8157019c02f88c1000a02ac2f885551ff9019e03380c100be02ee2f680ab818228740028a25144e167c81a8285143d019e0338a2b01560a1409340b18bda289a055c0671456017c02b800501560374181875d0fe2284433f8a1d000a289400380230d26288c50b872f20e228a2055c067145619fc1254067800a017c3608a19026e087c3788df5195a200a02fc0671432017c3608a2a80bf15ec33f9171000a087c06e857b106e15dc510869300ce289430f84c90bda289c228808500be125c1b086dd0aaa287a033c0ab1456019c508807d8c4e3d72033c0ab14561a4c0338df3142d019e0558a2b00ce015c1708005144a08544fc88370af6001c2bb8a231442136c45e807d144e0a0451440ab800a28940338897008d019e0028a2500ce247c515886505cd019e0028a2501561e7450b8a111452019c02b40ab800a02640d740a38a760d8203ac6211422185451482470c3e28742cf85b300ae037409a82e10d261fec03a4055838e0152046c6710119028605e82b2813f038c116408f820a076a046c66b041902260258224810f24442be867f0a510216002805c80f30f2462e8e7d1d5e05540a78e3724b6395203bc08f180e04340b08eea80eb15bc49590a280bf4a04032894f06b10046200821320fa0bea005c21309a1001e460800b000e192c498400b8ae21ae4339856705061b0c003893100be00445c1800b05a224fc599890e80bf15c425484ad05d900460038b8312620b242b880110ce619a4349869f0ace12a423a91b90c6e115c002800b0c4208840464011800e24c435c84ad01461af42b891790022073c03a4011800e24c435c84ad001624fc599882a800f421c2b880070022065c7cb856b0ce646d405840118ae2001c8bc800b0022017c51886730ba1017e0038375024d0046003860f214204b41f18126800f001c85090870d3e017c058810920f60044005807901ee254c013807680f315c41418f970cda469203bc36f10b9017e003863b0505004600382830c66001c42590870ae215dc1ed867f05061a7c002898b0c1a042460f80df036e1aac1268533065e005c1f740078ae2001c33f91a50d85001e005893f015e00142b8801100be072c03c91850d7201dc33986690ace3e5c04b84310cb63d641da80cb056e07b402a835d06d2060c00084a50c5614a42e78dcd121e3e148978f8122562564003407980be072c005893f015e421c15d836d0d8a0ed4072835d06d20dd45078e3c80ef072c005893f015e15c48c286b90ce619a42b38f97012e10c44e689b90cb63d641da80cb06d207b402a835d0496051470b8c3e80bf002c49f90870ae21af435f86730cd218ec31e85671f2e11ac04b8953005203cc22b405583322eca027d029183601dc1a48c4c8017421c03c800b03c623cc0f58eab0199002e03c804f056a15c45c1893100be021436191850d72190435f8673074e02ec2b38179025a1d14013800b134624d402a8556810b02142678930810b013c03c80bb13be021408883d4810b193c498405f9262017c91886bd0d7e0abc077817c80bf24c403c804f112e02ec077920f00be1b0c1b5405f80be421c1d28079074e046c02780bb0e8a179444b82b50d6e021404381b30fb2180406b408792622e0c2b88fa50aae0b4431f90aa810b15c4498804f00f202ec07181ab00be15943a285e501de05c444b82b50cfe0f6c043867d002e0bd202fc931009e01e405d8b8301de483c1c9805f256d01e602782b50ae2032c05c80c900f224c425484c3095a027c44940798c86032405c804f112e0ad42b881e909f6224c05084b1217246d435f86730ba20f241e58027002a3c448ba92bb011606a2027c2b5210e15c428a804f00f202140618567011203242548453096205e449886bf004e005423e83cb1dfa1bc414440898ae20ad40278079010a159c84380c30156105c33486bd0d722574479860905a624c4071926280f3013c44b9087104605b40678089241e)) (q (ReplayFast.packedGroup 6 0x5c9408125003e015c4d6868f05be08a419c802907a60e3418a8765001604a2014c697021a034c45c85ef00b2033c4454027a2de005c9408125021a474c0138b3b006a27ec018801f005100c619c803300621c7a01ac73b202a184a018c8b9006227ea019c84d002a1c12018c095025e055402b820f1cd606144ff868f06fd009e8b7928100f604348e9867f057a0f34070897f0136047480a88b90392009c01a8081014d009e086901513f6179c26b80dd0dee222a00bd16f018e3b5c092810d0d2e474c033802701a600c400f8065231e0c3405b801710e60962018c9fb0053015c064875d128a26b2013d16f23a600c433f91d322de1a5c0928067004e02540829190804f04340198d2f004e005401484e900ea096412f918f13f607240658b3b085619f415385a7086a222c3778c8480cf1a5c8b791d300ce025406a80330062043434b8015231e01d470e89fa80eb13a4014801500ea1cea019c67b020a4944019852c81ab0e24435838680cf043434b916f0672034c4fd8bef1466052c02b80d700ce039416e80d51add039634b916f0cfe1b340e1838922ee19f4272914881af352406ac75d01931f6c06440d389ba46a439d40c9917240ac094402ba3a63c4c015406381364a7404e402b802200ac8b78063018f0f1c1de406380c614ba02cc69723a6016205dc5c70175018e34b91d322de14b427480318e0a089c1e9402b80221a5c04391d300a200c40154051963a049c21584dd0e5500ae0088697005614ac8e9916f00a2018c014812c80c745bc8e98705044e499a028c035012a202433f8051027a1c1411380c7019210ac1f881dd07a60c8c3268f7080a319fc01380292576041406a867d078e17bc3298379040e16c201ac015003200ce674813c8057021c18d802b00a245bc8e9867f0066179c1e483cd0a8a035406b82991c9238bc18781c1006a010c42686f50af6443a01ac8091c8a390400480d3006a119407291df00c60a7c723843919a5039613188131e721284723864b1c9900ce043831b101200ac8b7833923a6015c2e08033079a035410583030ebe1c540a9803d018b018c2f782528067021c01580110d2e00cc2738530806719fc8e9916f06721a5c18d85c1006610ac4a580c90a6242148a48389070a0f1c06a92591c3500ce404803300f60774031803d99ca0a7c689403380ae019c91a875f0e2a42140c98163155a08a452e402b80221a5c043867f005600cc07d917c8067253c71b402b810e00ac01980f7010900de062812680673c04940921d244648847ee8009007a09ac7e5402b805600c6032918f01724a6a015c0851992018c58e8e368023474c0ab80110056296c1148f130062146c48d81228063474c0158a5b002208a401b8f1302ae00c407b921d2442039a018d16f067200ac02b808723a6296c01b8e0b0eba1f6c008822907f216e45538f1322de253c0198e37024e141c01840338cfe3fa409386a9081200ca01bc02b010e281c02b810d02322a6c01b8079885a246c2704037a2de021c0ab802b140e043402b8119153600dc00891d314b608a407280790792277a072d1d302ae3c4c38d407982ae281c086805702322a6c01b80791c3211fc8a14079940e043402b8119153601e40e789de80f31e140bd9149002a00a42f7849080eb20042df8490806f253c94080650a36488428680b501ca4744220402b82ae004404391d300ea03bc114802b129e019428d8619244202dc0728237198205540a5901e805704340ab916f23a619fc03c81030e6a080411a81f7046e0aac0798383004e00ac0f780c702f205042a291cb0d521d5488d919d02563bd47338ec91d763a7c73c841b01ea01bc1328037247e0922095c10d02962b345048e4f1ca609941b986211815040e7578155029639f45518e5481df31540898b0081cf3f9c7f484391fc101d60ab808701ce2bac095801123a6039c62a8229020645bc8e9801118aa08a4043833900ea2fb41218005194901d603a812681cf055c008808722de0ce48e980ef160208a416f82ff0426083c5a28ad90c4a039c09a81fd024d04d6724854903fa2cda077c15701de04ae4a7928100ca48748c7851b244202d40f58015088246846b440ef82ae004404391d301de049c724854919d608a4081cf131c6d03be008916f0672474c077810317fe083c18180050eba0e5c67a41038af245bc19c91d30f1a33e409583030eba1f6c8108102825715e48e982130207145467a40efa2de15e4008833921860b7c11482ff000a03ba008c1570206329c8e98cf7002236ca081d16f0672021c8e98cf702ae04d433f857f02060514095857f194e2d1c554811306720fe42048dd720fe201461d4145929e48742884135994e2aa45a38b270ebe1ed4368811302ae049c6e0854920be39240af81871ba648840e98db30aea166a008c5ef0022375a00fc01f167503be10980ee807b3f9c0048fe3007a3f82096c3d900c60df2095c529014d03ee07d917701fd04968e98f12824712ac664411b8266107c2a1872720a23df480641119fa63f6c21c8fd882133d447cf40f7999a3aba079c42d085e00ac54740f1822a015a077c20f187103b6077873f0af21b6c29c869f0a8203b2077c0050a9903ae69a859681af2824764401f81aa28240a5801e81ab337c71d40d1855e0ab2067c4191cad) (q (ReplayFast.packedGroup 6 0x5c0548339003202b455c401b802e02a45b540178672006400b830d1e020f5a00bc019002e07a400c801710460ce44908018802f030419c801922de02a400d8017029a154c68283d0802f02a41a480c1067245bc00d83550aa615545518c55002e077c72181ff0d85006e060833922de155409340198152013a008c69d02ce185c1d78d65007e0efa005c0dd111627ec108801c80130fac486800b0a2645bc8e98009064a2a8c4e58598801317b48b781270a6e002400585130672474c008800d228a10bc079891b085a12ac05c8019013a007c00d8057010a332411489ad0079006e0938513003600ac7798016803f049c45c8027005600b2008d16f024e14dc004800b0672474c00f88b9004e00b42a1802b1f564a046b492231e0204cc35988df18b60a44008402d990e362c90c8cdc8057150c72440279172015c0428a9714c22a7c16f83ff0a762d5200fc5370012002c8e98027096e488400f8085005a107c869802b046a08a4754401f804e4884093867f0bce459c05d916f024e009c910800923a6007a016d221096e14dc004800b23a6021420f802b04523c4c07b402b94ae10ec52c4027a2de14dc004800b23a6009c4a790d3046a021420f8219054e0f342cc401f9e26007a013c085014e0c342cc4011841e27ec7f9823b1c9230247f440098016008c0168009004e00440158501218500ae004802712b624342bc85150a1500460188009121a002c28991d30056461c95e8010805700240138031121a008c005851323a600ac09980371f56256c01981891e7632d48a140338266406c0e391d115e500ae8e9800b0012008c0188b6b022600ac5c6802712b62e1c0428401200e253c724402b8a26010a013c03100122434011800b0a26474c019803500562dac0898027008717ac5c7808500f237e2015d1d322de002c289890d001200c40198035004604cc0158fab022600dc1e6903f00863cec43b884d008a3f0a021c07f04d62dcc816824f043d00de7d590230bce062c94081a0806b461c0a08aa30caa143495e86128057008c099851316b6044c015403380620024011800b006604cc01a8b5b02ba074c01b4035a3a645bc00580230012144c7be890d08421fdc0198133205a00d401bc5790b2900d61e691e11e7609ac81f4033a3a624340058023001200c42898f7d08422c743fb80330216487474f4033821a144c2f58445010a10b408f8033170e2d7423c8b8e8067144c099811b17823cea018c0090af22434436898c8057138c7d540098046243400e81270016144c8e9803100122dac55b81331f5605040a18aa3006500268e9916f0016144c4868031006a008c00e8339001215ec402802b1572202c3db8761060624f4085402ba432008a004d1d322de002c289890d006200d4011801d024e0ce438e88af0f5a1d8c0048ab9157604cc16f908b1f560e3401540098016474c8b78513121a00c401a80230e3a1edc3b08717003a049c19c8e0b06062e1c1058011006e002403f8ed716b900de03d9281032a074c2f340118016144c8e981411546004432a4035804600740938ac318862e245ba815d1f56074c0a08143006719542ca8015016a15ec04e40318046002c016c543010900ae4e6808f070900a63468691171d009e10f8fab1fb604cc085400b8016009c016802b0052418c5e940298016008c0138029178a00b40158031123e2f5c5bb91d317160b7c33f833b0b422e6438c8bd107462d9410a813a8057002c013802300522f1401580318a92055a015c02d0af6009c005802b17a600a40938b7700462f1408b8805043e2d9410a8fda805700b42bd802a805b002c8b7802716ee008c0148bc523a62e2c19c8bbd05be055c08b83ff0a922d52014c0290b02002c8b7802716ee474c5c582df067219fc82b8bd7218623545b291c517a500a6013815722de009c00585ef17a6474c5c585ed17aa1a3c19c802316ee2b140898e0b0eba1f6c3ab82df110a2ef42bf85b507762f5a013c00b004e021c014402b8c464672014c8210bde00a48b780230672474c039801d0bda2e245e48427179604247054029804613c408b81270bde021420684270ffd009e00580870d2e474c01380370bda0142013c085004e008c4d88b75003a152472440278046474c940894f244202147808065243a463c91180bd061a02d405c8015003200742f68ed7027a0024088842b16b609ac030400b8bda002a00fc5e7079a007a008c141005a0054171400b810e474c008802b021a04940059223004e00a439d88b90392005c1148cc9018a03da014c5c9009631e410f40278016043402180270b92094c3764027801602ec9118125021a474c39d88b90392005c1148cc901c6211c240919c802f2ac40ce8aff022e2b7a005c02705aa005c086869723a600a400591fb0e7643fc05a813d020a01d2005c029024a005c9408b3b004e474c45c81c900162ac42a4819d15fd002e097869722de4a0459d833923a619fc114868f00621c7c1e98155071a089c02b831309d204143b287690cfa002c3f3859d111617542df841901ed00c606f8705002a018c04e827f1eb900a6013869722de005c9408125021a0ce48e980d3003e22e402b89ad04520b7c34780290fc61fa400586d311160c5431291770a2a0e342e583d3090a32d2014d16f0d2e043406988b923a6) (ReplayFast.packedGroup 6 0xc1c02689d7026e06c479a89ba804f0044036807113a606c44db8f35004e022a015c1b1129100a6036807111fa06c4482401b853a20f44aa401981b22caa001c01b002201b40388003110200144b688f5005202bc48e82e712be00ac4668cad12c600647748603054100ae035806f104a1ca48c94029891623d4002896d00062204036807112e600cc18388cd0fe632b43e389630362006200dc011015224741a588b4800701b403788f5005600c401b8e771276000c05f89728007000c46688f5006600b2001c02911ea01bc015806d006e39dc49d800312d2006c4ad8962806f23d4002896d042622d2018c1830022011c016c00512d900ae00880a906822472014c8f50022060c002896d008e02a4045820b00da01bc73b893b075602fc34f86bb01fa25ca008c037005200ac45a8011119a00142f6896d037a00c48f8902a8053004401688c7005a004441c802d00220014470802900da01ac0eb801702260634388875b0dfa0c0a016c0370bde00b401e8215041e22fa016c02d007a16cc022403d915a01ac02181bd0f7a2422016c037000a17b4008821f00e201ac03781bd005a3d847b48fb71ebe00f47b685cf10123d9a01ec0830c12025a016c011043e00a4016802b00da01c40379209007e41b485d804100aa3edc71090b5106a00f4414403f802200b4904809f08f6202463e805c805300b443a8011005a21bc01b806b00de00142f68899037a209410a859f0df5006e036807100d61efa008c039002200dc33f88e2802300dc003802d00d201b4038806f00361c44389870d0eb61fc48de876d005206c42b088fd0cc2136c41e86c3135e250c3148553021e00442ff89ba8053001c016802b112a25a448289b3107a04644a48deb214224a200dc007005a01b403580290036225448283fd136500a6016802b00da01ac44088f507fa258a00dc02d00da01ac01481910036075c42a402990ea22344178017007e045c43c8585005214fc43e897d112101160028908808717b401bc051005625dc01688a300da01ac02287c90e2e06440eb8868805b01b403880430afa00b43a091bd0fd6001c4ee81b1137e1a0c002905713ce0c1c4fa402d808600b4474802b12ee01ac00289e70ef62312016c007008601644d4803700e201ac4ee804f0f8a1e7c3f8802d13ea2b444f3846f0802265a016c043060e00b202cc037008601ac037809920c6279c02c89dd009e1f143f8830713ea095c6fd824a80b302640348173012210941b184af03c2113413d40378086255c02180370eea1f1c0278051800e2772027c043008b01b403881b1137e0b3457789d0807f01b403881b11ce222da01ec0e1020100d60d889b6805700ac021802b001214e401e80350df2015c43a919d022a15c42c28904806b00d400485530a7200fc03e804f008900fe036806b10de20e401f88da809f19fc01c90db009e20bc826885e809f01b403581170b0a061c44a87b70e2e0ff2022c06d00d6221c427899b007f34f41fe403d805600242aa806d00d623f442a888d002e00f201ac0090aaa01b4035803511fa215400b8043111a00f60898029128605a44198922806b00242a985390cfe00d401e86f9026221d201ec0090a72154c01a803d008620ba01ec0090a72154c01a806b00de005c08b802923e600f43db8761240200fc021c039182900fe43e816910f100f60048539022e16142a9867f030e41dc4e289c91122266c31188ec806b006c388875b0f6200d408c84f90cca134c17e801710b500d602b880b1201006e036806b07fa006a015c02d007a00ac4fa83070fe600d40fe89be807b00b4462802b13ea0c1c3fa874900621884474403180d601bc0e2402b922a00e401888e9007a00ac451806d00e201ac35a90db0af227743df89be807b01ac03786830d0224544df89e7006a1d1c41240318056228c035806f0632186c4df80350eea00dc4ab82570062436c3338dfb122a05dc94981191bfd00c6451806d00e201ac4ee81b10f921c5c0184037907a245201ac02b114601b4035871500630ff448a402b806200d44fa89bd0cd62454015838d0afa07a40348f9d05aa0ce431a803712ae00a403b810d0142059406640378c36095c1184035922a00c4015857d03d200144f383070fea1ddc41e8957073a0e6c10b866f10fe226a018c03113ea23a448a802d006701ac03783fa806323144748f9913ce00ac2be82110062483c19c806d00de415c48a821f1c1e39dc704838112ad00c67cc89e711d20844035806f057a09c43a1879b0c2a265c0fe8937137d00ae0158914805b00144f3402b83d2499c01589570e0e0ce491882bd03d201a4035806f11d22314107826d05ba0e141c1816b05520dc444d402ba4620af4035806f107a1dcc1ca802b04e623a2015c1e924cd00a6391883c804f00e40d9401f80720c2a00dc0f1032500660038968802f006419f8121002e006c2f68b7a80370ce400c833f024222a400b8b7722de15545ba84d3010a14e43488133083e14843dd87af1016444c55b91ef16e500660548017018200642f68b8e80330304013801f003203042e6801b002e02a419c818f115245bc29c8b810b4a2e245c586450052107c40584d304161ecc3d68793103a168c2cf8b91171a404421e4027867221ea00fc01b04360ce4060916f0d4e37ca00cc0c10cfe)))) (q (q (ReplayFast.packedGroup 5 0xc400386930aaa154c01e857b0afa16342c586bd2106049c3598b0b01a21a4c06683b30c5a0ebc024802f003e0a3a017c085250243fc017401f8e5e007a018c621006a00c40194035806a45bc004831f004a1a4c07186bd0d8612b41d98364806b00d42bc857d0af616342c5916d0bda005c04281270aa603e400386930a32011c014819f232a02d409f86ab005a0b2c11e928a805f333c0148c7d1a020be40174035806a013c00b80852502155418f85770d2617bc20685ed0a3200a42c88d36809f0c7c4c640318d660a42012c0250d8500860188020803f00c400f404d806207ea024c0310cb9011e0188150808b00c402d404380620ac2020c03120b100fe01880fe807b00c410b40398062443a01bc0310cf900d6313803380621ad2006ce3d001a253c91084d8806319a48348f750d5e196431c86810cfe17c2001c72d000500b63558e3c8057049c862805f1fa10086101823880371a4c6f986c3112e182c0108cb080333dcc00d8f631ef1005e00c80170045000e00186e88033041c00b8057005617bc19e83550152297c10d821300ba0ce48b7833d06aa15540548019073e294417083390bda2984010916f0a721a4c52c8403014645740b781e513fd00ae19e835501522992014c6ab185500463499083166625d40088fad0c1645b406640278c1e0d9200fc2051092098200dcf7314c609a485f4019802e02a419c87011cca17bc3268019097a0f5410f830d0091006600b80e88023133c31080931205000e00886c1002201b403780030036001400c80290056009c496801f0d161a9407689090e1639dc4a6402b8022014c0014029800600440268011000a009c496868b003e185400d81fd1dd226dc4e4853d0d49006601480050022000c0138139125a1a2c00f820b003601a43528539003203b2014c0110006082c0348345026d009e44b8002803f0044496834b117d006e001880f000a009c00f87ed0ede1c3c01483070056004409c876f0fda0c1c432801a8057004409c806d00d6079c026889f053a0ff44dd402980da01ac484802b136e0ff444c803913c1009e40787c1002201b40388027005a00a40188139006a274a018c07100d621944c89123073209f4641821f0de20f4c04b81c71bfa066c0bd402d901e1f043f68011005a00cc0188138806701b403789d313ca3cd44d0914d0cc24192018c0a9004e082c3f6876f0fae0c1c058801b09ea448c47286f1219632b43c5402d901e009c10591d510ca004409c892d22ca2422013c7ed0f82009a015c8d3121100a63e0876f00da01c4014802d107a00aa016c7c10ede250c41e8028804f00440368071004e) (ReplayFast.packedGroup 4 0x30ac90e830d001a165c44d800b0af600aa000c01f0d560004307916d0d86007c2a98555000e1a4c2ec808d004e02cc00185bf0031000e00086790c1e007c2a985550d260ccc54580b30a660062000c01f0aa61a4c36181ff2142183c054916d001e155400480070026009400a86ab01520c144a780890c9a472c76a8e95004e0ccc000823d13d2008c0dd81491d7a126406d8297000608aa013c5e1008d0056349801f0aaa154c00786c30152009435e81ff010a001c014802700320c7401b918f002a13ba00cc01f0152003c04285530d261af436181ff00524a0400490a10aaa13649118f01005e00644fd830d113500be3c782ef0081009e00f80a9001e02142a986c303fe06d40144025810a3e9401f8d630b5600ec014401f81561b0a004c6c30c960024012401d803a4a2a004c0092446003c2a9801f18b217ac0048553003e316432182530851007e004801f007215ec04285550012005c10c8028803f002400385530d2615540268085003e009c00b8028804f103402585330af6189c196401f8012021400b85c90051004e2a98693235a183c022400980620b5c0044011802e021401486ab1c7a3a5400082cb2516075405240098062001c349801f001245bc32b80270bde17b484180c300220b0c8128519010a004c8b580a6803f)) (q (ReplayFast.packedGroup 2 0x165c4308d870d85001e00f8003129e154c00091ad0d26003c2aa80070bd6246c010800d1be6208c0218127127a006c20a8010801b001c00f85550d2600042a985eb0042000c4a780170d86003c1b2864d0b9217142df823d004a38f460a801c800717bc00f80170d86003c04285530aaa002410f86ab03fe) (q (ReplayFast.packedGroup 1 0x600f80010d861a4c00785550012005c001894f000e3c7c282840d0af62184075800d06ca00b474a836d001500360078003003e1554003840d0af6) (ReplayFast.packedGroup 0 0x8005119d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32497 : (runProg 6 (evenMask 217) (s32497,get4 s32497 0) p32497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h4 h64 h76 h84 h90 h94 h100 h111 h112 h116 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s32497 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,Z7145,(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z4737 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,Z5214,Z1724,Z1724⟩,⟨Z2748,Z6130,Z2748,Z2748⟩⟩,⟨⟨Z268,Z4071,(R Z7359 u111 111),Z268⟩,⟨Z1114,(R Z4833 u76 76),Z1114,Z1114⟩,⟨Z1965,(R (R Z5354 u90 90) u100 100),Z1965,Z1965⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6783 u4 4),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4279 u90 90),Z7622,(R u65 Z422 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z4957,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2169,Z5495,Z2169,Z2169⟩,⟨Z3437,(R Z6873 u4 4),Z3437,Z3437⟩⟩,⟨⟨Z651,(R Z4477 u100 100),Z651,Z651⟩,⟨Z1487,(R Z5088 u84 84),Z1487,Z1487⟩,⟨(R u126 Z2393 126),(R Z5659 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3619,Z6994,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,Z7196,(R u65 Z28 65)⟩,⟨(R Z913 u84 84),(R (R Z4759 u76 76) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1782,(R Z5248 u100 100),Z1782,Z1782⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6720 u4 4),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z297,Z4108,Z7447,Z297⟩,⟨(R u7 Z1145 7),(R Z4864 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),(R Z5380 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),(R Z6807 u4 4),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z484,Z4328,Z7699,Z484⟩,⟨Z1370,(R Z4992 u100 100),Z1370,Z1370⟩,⟨Z2213,(R Z5530 u100 100),Z2213,Z2213⟩,⟨Z3473,Z6895,Z3473,Z3473⟩⟩,⟨⟨Z691,Z4531,Z691,Z691⟩,⟨Z1585,(R Z5117 u84 84),Z1585,Z1585⟩,⟨(R u57 Z2512 57),(R Z5685 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,Z7040,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3990 u76 76),Z7251,(R u65 Z66 65)⟩,⟨Z981,(R (R Z4788 u76 76) u90 90),Z981,Z981⟩,⟨Z1871,Z5290,Z1871,Z1871⟩,⟨(R u127 Z2865 127),(R Z6740 u4 4),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4176 u84 84),Z7516,(R u71 Z327 71)⟩,⟨Z1194,(R Z4910 u84 84),Z1194,Z1194⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5431 u100 100),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6831 u4 4),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4380,Z7808,(R Z543 u76 76)⟩,⟨Z1398,Z5019,Z1398,Z1398⟩,⟨Z2250,Z5599,Z2250,Z2250⟩,⟨Z3527,Z6920,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z722 7),Z4584,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u64 Z1624 64),(R Z5143 u84 84),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u116 Z2590 116),Z5756,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3735,Z7074,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4020 u76 76),Z7299,(R (R Z190 u84 84) u100 100)⟩,⟨Z1075,(R Z4808 u76 76),Z1075,Z1075⟩,⟨Z1925,(R Z5327 u90 90),Z1925,Z1925⟩,⟨(R u57 Z2945 57),(R Z6757 u4 4),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4231,Z7572,(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z4938 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R Z5452 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,(R Z6852 u4 4),Z3382,Z3382⟩⟩,⟨⟨Z599,Z4430,Z599,Z599⟩,⟨Z1414,(R (R Z5061 u84 84) u100 100),Z1414,Z1414⟩,⟨(R (R Z2320 u46 46) u61 61),Z5623,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3570,Z6947,Z3570,Z3570⟩⟩,⟨⟨(R u112 Z788 112),Z4675,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u1 Z1674 1),(R Z5193 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2646 116),Z5833,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3784,Z7099,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R Z7149 u111 111),(R u1 Z12 1)⟩,⟨Z859,(R Z4745 u76 76),Z859,Z859⟩,⟨Z1755,(R Z5223 u100 100),Z1755,Z1755⟩,⟨Z2761,Z6238,Z2761,Z2761⟩⟩,⟨⟨Z272,Z4080,Z7383,Z272⟩,⟨(R Z1123 u94 94),(R (R Z4839 u76 76) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1972,(R (R Z5359 u90 90) u100 100),Z1972,Z1972⟩,⟨(R u57 Z3021 57),(R Z6787 u4 4),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4291 u90 90),Z7639,(R u65 Z430 65)⟩,⟨Z1347,Z4966,Z1347,Z1347⟩,⟨Z2183,Z5504,Z2183,Z2183⟩,⟨Z3446,(R (R Z6878 u4 4) u111 111),Z3446,Z3446⟩⟩,⟨⟨Z657,(R Z4484 u100 100),Z657,Z657⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5092 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z5666 u100 100),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3645,Z7000,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3939,Z7207,(R u65 Z32 65)⟩,⟨Z926,(R (R Z4764 u76 76) u84 84),Z926,Z926⟩,⟨(R Z1813 u100 100),(R Z5253 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2825,(R Z6724 u4 4),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R Z4124 u84 84),Z7464,(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z4871 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),(R Z5386 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z3106 116),(R Z6811 u4 4),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4339,Z7737,(R (R Z490 u76 76) u90 90)⟩,⟨Z1377,(R Z4997 u100 100),Z1377,Z1377⟩,⟨Z2225,Z5575,Z2225,Z2225⟩,⟨Z3501,Z6900,Z3501,Z3501⟩⟩,⟨⟨(R Z701 u94 94),Z4547,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1590,(R Z5123 u84 84),Z1590,Z1590⟩,⟨(R u121 Z2541 121),(R Z5698 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3691,Z7047,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4002 u76 76) u100 100),Z7259,(R u65 Z70 65)⟩,⟨Z1044,(R (R Z4793 u76 76) u90 90),Z1044,Z1044⟩,⟨Z1893,Z5308,Z1893,Z1893⟩,⟨(R u120 Z2908 120),(R Z6744 u4 4),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4196,Z7525,(R u71 Z331 71)⟩,⟨(R Z1206 u56 56),(R Z4917 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 (R u112 Z2070 112) 120),Z5435,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨Z3324,(R Z6835 u4 4),Z3324,Z3324⟩⟩,⟨⟨Z549,Z4391,Z549,Z549⟩,⟨Z1402,Z5025,Z1402,Z1402⟩,⟨Z2257,Z5604,Z2257,Z2257⟩,⟨Z3534,Z6926,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z736 71),Z4599,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,(R Z5151 u84 84),Z1638,Z1638⟩,⟨(R u116 Z2602 116),Z5775,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3741,Z7078,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z194,(R Z4043 u76 76),Z7303,Z194⟩,⟨Z1082,(R (R Z4814 u76 76) u100 100),Z1082,Z1082⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5336 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),(R Z6764 u4 4),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4247,Z7589,(R u71 Z367 71)⟩,⟨(R u57 Z1254 57),(R Z4942 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2125 121),Z5462,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3388,(R Z6858 u4 4),Z3388,Z3388⟩⟩,⟨⟨Z625,Z4439,Z625,Z625⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5071 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2344 u111 111) u125 125),Z5630,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3577,Z6953,Z3577,Z3577⟩⟩,⟨⟨(R u112 Z800 112),Z4695,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u65 Z1694 65),(R Z5197 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z5958 u4 4),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3792,Z7103,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,Z7159,(R u65 Z19 65)⟩,⟨Z877,(R (R Z4751 u76 76) u84 84),Z877,Z877⟩,⟨(R Z1761 u100 100),Z5237,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2770 u125 125),Z6362,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z288,Z4087,Z7413,Z288⟩,⟨(R Z1128 u94 94),(R (R Z4845 u76 76) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1976,(R Z5368 u90 90),Z1976,Z1976⟩,⟨(R u57 Z3034 57),(R Z6794 u4 4),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z450,(R Z4300 u90 90),Z7667,Z450⟩,⟨Z1361,Z4980,Z1361,Z1361⟩,⟨Z2188,Z5517,Z2188,Z2188⟩,⟨Z3454,Z6887,Z3454,Z3454⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4495 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1564,(R Z5098 u84 84),Z1564,Z1564⟩,⟨(R u112 Z2498 112),(R Z5672 u100 100),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3653,Z7018,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3976 u76 76),Z7221,(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R (R Z4772 u76 76) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1817,Z5268,Z1817,Z1817⟩,⟨(R u120 Z2852 120),(R Z6732 u4 4),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4136 u84 84),Z7491,(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z4892 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R Z5404 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3205 126),(R Z6818 u4 4),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z500,Z4354,(R Z7751 u111 111),Z500⟩,⟨Z1390,Z5007,Z1390,Z1390⟩,⟨(R Z2238 u111 111),(R Z5588 u100 100),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3509,Z6906,Z3509,Z3509⟩⟩,⟨⟨Z705,Z4556,Z705,Z705⟩,⟨(R u127 Z1597 127),(R (R Z5129 u84 84) u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2556,Z5715,Z2556,Z2556⟩,⟨Z3710,Z7058,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4008 u76 76),Z7274,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R Z4799 u76 76),Z1051,Z1051⟩,⟨Z1908,(R Z5316 u90 90),Z1908,Z1908⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6749 u4 4),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4208 u100 100),Z7539,(R u7 Z336 7)⟩,⟨(R u120 Z1217 120),Z4924,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2083,Z5441,Z2083,Z2083⟩,⟨Z3337,(R Z6843 u4 4),Z3337,Z3337⟩⟩,⟨⟨Z556,Z4403,Z556,Z556⟩,⟨Z1406,Z5043,Z1406,Z1406⟩,⟨Z2271,Z5611,Z2271,Z2271⟩,⟨Z3548,Z6934,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),Z4615,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5157 u84 84),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2634 u52 52),Z5784,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3757,Z7085,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4056,Z7326,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1099 u54 54),(R Z4821 u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5343 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),(R Z6771 u4 4),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z386,(R Z4260 u90 90),Z7593,Z386⟩,⟨(R u121 Z1279 121),(R Z4947 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z5469,Z2136,Z2136⟩,⟨Z3415,(R Z6863 u4 4),Z3415,Z3415⟩⟩,⟨⟨Z632,Z4451,Z632,Z632⟩,⟨Z1447,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1447,Z1447⟩,⟨(R u126 (R u112 Z2377 112) 126),Z5643,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3593,Z6965,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),Z4704,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R Z5203 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z5990 u4 4),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3806,Z7123,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,Z7182,(R u65 Z23 65)⟩,⟨Z887,(R (R Z4755 u76 76) u84 84),Z887,Z887⟩,⟨Z1765,Z5242,Z1765,Z1765⟩,⟨(R u126 Z2806 126),(R Z6715 u4 4),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z293,Z4099,Z7437,Z293⟩,⟨(R u7 Z1137 7),(R Z4857 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R Z5374 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),(R Z6799 u4 4),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z459,Z4316,Z7691,Z459⟩,⟨Z1365,Z4986,Z1365,Z1365⟩,⟨Z2198,(R Z5524 u100 100),Z2198,Z2198⟩,⟨Z3469,Z6891,Z3469,Z3469⟩⟩,⟨⟨Z680,Z4518,Z680,Z680⟩,⟨Z1580,(R Z5106 u84 84),Z1580,Z1580⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),(R Z5678 u100 100),(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,⟨Z3663,Z7026,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3983 u76 76),Z7241,(R u65 Z62 65)⟩,⟨Z969,(R (R Z4784 u76 76) u90 90),Z969,Z969⟩,⟨Z1829,Z5279,Z1829,Z1829⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z6736 u4 4),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4143 u84 84) u100 100),Z7504,(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z4906 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2043,(R Z5413 u90 90),Z2043,Z2043⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z6823 u4 4),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z518,Z4364,(R Z7767 u111 111),Z518⟩,⟨Z1394,Z5013,Z1394,Z1394⟩,⟨Z2242,(R Z5593 u100 100),Z2242,Z2242⟩,⟨Z3521,Z6912,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),Z4571,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R (R Z5136 u84 84) u100 100),Z1614,Z1614⟩,⟨(R (R Z2584 u52 52) u58 58),Z5738,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3716,Z7063,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4014 u76 76),Z7282,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R Z4803 u76 76),Z1070,Z1070⟩,⟨Z1921,(R Z5321 u90 90),Z1921,Z1921⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6753 u4 4),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4216,Z7552,(R u7 Z343 7)⟩,⟨(R u120 Z1228 120),Z4928,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2093 57),(R Z5446 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3375,(R Z6848 u4 4),Z3375,Z3375⟩⟩,⟨⟨Z565,Z4416,Z565,Z565⟩,⟨Z1410,Z5052,Z1410,Z1410⟩,⟨Z2295,Z5617,Z2295,Z2295⟩,⟨Z3564,Z6940,Z3564,Z3564⟩⟩,⟨⟨Z779,Z4636,Z779,Z779⟩,⟨Z1659,(R Z5170 u84 84),Z1659,Z1659⟩,⟨(R u116 Z2640 116),Z5809,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3778,Z7090,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4063,Z7347,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z4827 u76 76),Z1103,Z1103⟩,⟨Z1955,(R Z5348 u90 90),Z1955,Z1955⟩,⟨(R u121 Z2962 121),(R Z6775 u4 4),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4266 u90 90) u100 100),Z7606,(R u1 Z398 1)⟩,⟨Z1302,Z4953,Z1302,Z1302⟩,⟨(R (R Z2159 u46 46) u58 58),Z5477,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3427,(R Z6868 u4 4),Z3427,Z3427⟩⟩,⟨⟨Z646,(R Z4470 u100 100),Z646,Z646⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5082 u84 84) u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z5654 u100 100),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3608,Z6982,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4733 u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5209,Z1712,Z1712⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6018 u4 4) u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3824,Z7131,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,Z7146,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z4738 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,Z5216,Z1726,Z1726⟩,⟨Z2749,Z6134,Z2749,Z2749⟩⟩,⟨⟨Z269,(R Z4074 u100 100),Z7364,Z269⟩,⟨Z1115,(R Z4834 u76 76),Z1115,Z1115⟩,⟨Z1966,(R (R Z5355 u90 90) u100 100),Z1966,Z1966⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6784 u4 4),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4280 u90 90),Z7623,(R u65 Z424 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z4961,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2173,Z5497,Z2173,Z2173⟩,⟨Z3439,(R Z6874 u4 4),Z3439,Z3439⟩⟩,⟨⟨Z652,(R Z4478 u100 100),Z652,Z652⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5089 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2394 126),(R Z5661 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3620,Z6995,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3895 u76 76),Z7198,(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4760 u76 76) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1787,(R Z5249 u100 100),Z1787,Z1787⟩,⟨(R u126 Z2815 126),(R Z6721 u4 4),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z298,Z4115,Z7449,Z298⟩,⟨(R u7 Z1146 7),(R Z4866 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R Z5382 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,(R Z6808 u4 4),Z3071,Z3071⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4331,Z7706,(R (R Z487 u76 76) u90 90)⟩,⟨Z1372,(R Z4993 u100 100),Z1372,Z1372⟩,⟨Z2219,Z5540,Z2219,Z2219⟩,⟨Z3491,Z6896,Z3491,Z3491⟩⟩,⟨⟨Z693,Z4535,Z693,Z693⟩,⟨(R u127 Z1586 127),(R Z5118 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u57 Z2518 57),(R Z5693 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3679,Z7041,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3992 u76 76),Z7253,(R u65 Z67 65)⟩,⟨(R (R Z994 u4 4) u52 52),(R (R Z4789 u76 76) u90 90),(R (R Z994 u4 4) u52 52),(R (R Z994 u4 4) u52 52)⟩,⟨Z1873,Z5298,Z1873,Z1873⟩,⟨(R u127 Z2868 127),(R Z6741 u4 4),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4182 u84 84),Z7518,(R u71 Z328 71)⟩,⟨Z1199,(R Z4911 u84 84),Z1199,Z1199⟩,⟨(R u112 Z2058 112),Z5432,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3319,(R Z6832 u4 4),Z3319,Z3319⟩⟩,⟨⟨(R Z544 u76 76),Z4383,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1399,Z5021,Z1399,Z1399⟩,⟨Z2251,Z5600,Z2251,Z2251⟩,⟨Z3530,Z6922,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z723 7),Z4590,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u64 Z1626 64),(R Z5146 u84 84),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2596,Z5759,Z2596,Z2596⟩,⟨Z3737,Z7075,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4030 u76 76),Z7300,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1076,(R Z4809 u76 76),Z1076,Z1076⟩,⟨Z1928,(R (R Z5328 u90 90) u100 100),Z1928,Z1928⟩,⟨(R u57 Z2946 57),(R Z6758 u4 4),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4235,Z7578,(R u71 Z364 71)⟩,⟨(R u57 Z1245 57),(R Z4939 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),Z5454,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,(R (R Z6853 u4 4) u111 111),Z3384,Z3384⟩⟩,⟨⟨Z609,Z4431,Z609,Z609⟩,⟨Z1427,(R Z5063 u84 84),Z1427,Z1427⟩,⟨Z2330,Z5626,Z2330,Z2330⟩,⟨Z3572,Z6949,Z3572,Z3572⟩⟩,⟨⟨(R u112 Z794 112),Z4678,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u1 Z1675 1),(R Z5194 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2647 116),Z5855,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3786,Z7100,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,Z7152,(R u1 Z15 1)⟩,⟨Z864,(R Z4746 u76 76),Z864,Z864⟩,⟨Z1758,Z5226,Z1758,Z1758⟩,⟨(R Z2766 u125 125),Z6270,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z285,Z4082,(R Z7385 u111 111),Z285⟩,⟨(R Z1124 u94 94),(R (R Z4840 u76 76) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1973,(R (R Z5361 u90 90) u100 100),Z1973,Z1973⟩,⟨(R u57 Z3022 57),(R Z6788 u4 4),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4295 u90 90),Z7646,(R u65 Z431 65)⟩,⟨Z1349,(R Z4967 u100 100),Z1349,Z1349⟩,⟨Z2185,(R Z5509 u100 100),Z2185,Z2185⟩,⟨Z3447,Z6884,Z3447,Z3447⟩⟩,⟨⟨Z663,(R Z4490 u100 100),Z663,Z663⟩,⟨(R Z1499 u125 125),(R Z5093 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u112 Z2491 112),(R Z5667 u100 100),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3647,Z7003,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3955,Z7209,(R u65 Z33 65)⟩,⟨Z938,(R (R Z4766 u76 76) u84 84),Z938,Z938⟩,⟨(R Z1814 u100 100),(R Z5254 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2848 u56 56),(R Z6725 u4 4),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4126 u84 84) u90 90),Z7474,(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),(R Z4874 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),(R Z5388 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z3117 116),(R Z6812 u4 4),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z491 u90 90),Z4340,Z7741,(R Z491 u90 90)⟩,⟨Z1379,(R Z4998 u100 100),Z1379,Z1379⟩,⟨Z2230,Z5579,Z2230,Z2230⟩,⟨Z3503,Z6901,Z3503,Z3503⟩⟩,⟨⟨(R Z702 u94 94),Z4548,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u127 Z1592 127),(R Z5125 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2542 121),(R Z5700 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3696,Z7049,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4004 u76 76) u100 100),Z7266,(R u65 Z71 65)⟩,⟨Z1046,(R (R Z4794 u76 76) u90 90),Z1046,Z1046⟩,⟨Z1894,(R Z5313 u90 90),Z1894,Z1894⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z6745 u4 4) u111 111),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4200,Z7527,(R u71 Z332 71)⟩,⟨(R Z1207 u56 56),(R Z4919 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u112 Z2071 112),Z5437,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3325,(R Z6840 u4 4),Z3325,Z3325⟩⟩,⟨⟨Z550,Z4392,Z550,Z550⟩,⟨Z1403,Z5027,Z1403,Z1403⟩,⟨Z2258,Z5606,Z2258,Z2258⟩,⟨Z3545,Z6927,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z739 71),Z4602,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,(R Z5152 u84 84),Z1640,Z1640⟩,⟨Z2611,Z5777,Z2611,Z2611⟩,⟨Z3750,Z7082,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4050 u84 84),Z7308,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z4816 u76 76),Z1088,Z1088⟩,⟨(R Z1946 u46 46),(R (R Z5340 u90 90) u100 100),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2951 121),(R Z6765 u4 4),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4248,Z7590,(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),(R Z4943 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z5464,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,(R Z6859 u4 4),Z3390,Z3390⟩⟩,⟨⟨Z628,Z4446,Z628,Z628⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5073 u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2345 u111 111) u125 125),Z5638,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3579,Z6955,Z3579,Z3579⟩⟩,⟨⟨(R u112 Z804 112),Z4701,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u65 Z1695 65),(R Z5198 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2694 116),(R Z5962 u4 4),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3801,Z7107,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7173,(R u65 Z20 65)⟩,⟨Z879,(R (R (R Z4752 u76 76) u84 84) u90 90),Z879,Z879⟩,⟨(R Z1762 u100 100),Z5238,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2771 u125 125),Z6534,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z289,Z4088,Z7417,Z289⟩,⟨Z1129,(R (R Z4847 u76 76) u100 100),Z1129,Z1129⟩,⟨Z1977,(R Z5369 u90 90),Z1977,Z1977⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6795 u4 4),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z452,(R Z4306 u90 90),Z7674,Z452⟩,⟨Z1362,Z4981,Z1362,Z1362⟩,⟨Z2189,(R Z5521 u100 100),Z2189,Z2189⟩,⟨Z3455,Z6888,Z3455,Z3455⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4498 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1574,(R Z5100 u84 84),Z1574,Z1574⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),(R Z5674 u100 100),(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,⟨Z3656,Z7022,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3978 u76 76) u84 84),Z7227,(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z4774 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1819,Z5272,Z1819,Z1819⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z6733 u4 4),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4138 u84 84),Z7493,(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z4896 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R Z5406 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3207 126),(R Z6820 u4 4),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z503,Z4355,Z7753,Z503⟩,⟨Z1391,Z5008,Z1391,Z1391⟩,⟨Z2239,(R Z5589 u100 100),Z2239,Z2239⟩,⟨Z3512,Z6907,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z707 7),Z4559,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1598 127),(R (R Z5130 u84 84) u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2560,Z5720,Z2560,Z2560⟩,⟨Z3712,Z7060,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4010 u76 76),Z7278,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,(R Z4800 u76 76),Z1053,Z1053⟩,⟨Z1911,(R Z5317 u90 90),Z1911,Z1911⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6750 u4 4),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4211,Z7541,(R u7 Z337 7)⟩,⟨Z1222,(R Z4925 u100 100),Z1222,Z1222⟩,⟨(R u57 Z2086 57),(R Z5443 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3339,(R Z6844 u4 4),Z3339,Z3339⟩⟩,⟨⟨Z558,Z4404,Z558,Z558⟩,⟨Z1407,Z5045,Z1407,Z1407⟩,⟨(R u112 Z2274 112),Z5612,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3550,Z6935,Z3550,Z3550⟩⟩,⟨⟨Z758,Z4627,Z758,Z758⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5159 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2635 u52 52),Z5791,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3763,Z7087,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4058 u90 90),(R Z7329 u111 111),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4822 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1951,(R Z5344 u90 90),Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R Z6772 u4 4),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4262 u90 90),(R Z7594 u111 111),Z387⟩,⟨(R u121 Z1280 121),(R Z4948 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,Z5471,Z2140,Z2140⟩,⟨Z3422,(R Z6864 u4 4),Z3422,Z3422⟩⟩,⟨⟨Z635,Z4455,Z635,Z635⟩,⟨Z1461,(R (R Z5077 u84 84) u90 90),Z1461,Z1461⟩,⟨(R u126 Z2380 126),Z5645,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3594,Z6972,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z817 1),Z4714,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R Z5204 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,(R Z6002 u4 4),Z2719,Z2719⟩,⟨Z3808,Z7124,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,Z7184,(R u65 Z25 65)⟩,⟨Z897,(R (R (R Z4756 u76 76) u84 84) u100 100),Z897,Z897⟩,⟨Z1768,Z5243,Z1768,Z1768⟩,⟨(R u126 Z2807 126),(R Z6716 u4 4),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z294,Z4100,Z7438,Z294⟩,⟨(R u7 Z1139 7),(R Z4859 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),(R Z5376 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6800 u4 4),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z461,Z4318,Z7692,Z461⟩,⟨Z1366,Z4987,Z1366,Z1366⟩,⟨Z2204,(R Z5526 u100 100),Z2204,Z2204⟩,⟨Z3470,Z6892,Z3470,Z3470⟩⟩,⟨⟨Z682,Z4519,Z682,Z682⟩,⟨Z1581,(R Z5113 u84 84),Z1581,Z1581⟩,⟨(R (R u112 Z2506 112) u128 128),(R Z5681 u100 100),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3672,Z7037,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3984 u76 76),Z7242,(R u65 Z63 65)⟩,⟨Z971,(R (R Z4785 u76 76) u90 90),Z971,Z971⟩,⟨(R Z1839 u52 52),Z5280,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6737 u4 4),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4148 u84 84),Z7506,(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z4907 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2052 u48 48),(R Z5419 u100 100),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z6825 u4 4),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z519,Z4371,Z7782,Z519⟩,⟨Z1395,Z5015,Z1395,Z1395⟩,⟨Z2244,(R Z5594 u100 100),Z2244,Z2244⟩,⟨Z3522,Z6913,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),Z4575,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u64 Z1615 64),(R Z5138 u84 84),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5741,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3718,Z7064,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4015 u76 76),Z7294,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,(R Z4804 u76 76),Z1072,Z1072⟩,⟨Z1922,(R Z5322 u90 90),Z1922,Z1922⟩,⟨(R u57 Z2939 57),(R Z6754 u4 4),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4219,Z7556,(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),Z4933,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2095 57),(R Z5448 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3376,(R Z6849 u4 4),Z3376,Z3376⟩⟩,⟨⟨(R Z567 u4 4),(R Z4422 u100 100),(R Z567 u4 4),(R Z567 u4 4)⟩,⟨Z1411,(R (R Z5057 u84 84) u90 90),Z1411,Z1411⟩,⟨Z2310,Z5619,Z2310,Z2310⟩,⟨Z3566,Z6941,Z3566,Z3566⟩⟩,⟨⟨(R Z780 u48 48),Z4642,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u1 Z1663 1),(R Z5181 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2642 116),Z5812,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3780,Z7091,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z247,Z4064,Z7354,Z247⟩,⟨Z1105,(R Z4828 u76 76),Z1105,Z1105⟩,⟨Z1957,(R Z5350 u90 90),Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z6779 u4 4),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4274 u90 90),Z7608,(R u65 Z415 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z4954 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2160 u58 58),Z5479,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3428,(R Z6869 u4 4),Z3428,Z3428⟩⟩,⟨⟨Z647,(R Z4472 u100 100),Z647,Z647⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5083 u84 84) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z5655 u100 100),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3609,Z6986,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z845 65),(R Z4734 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1717,(R Z5210 u100 100),Z1717,Z1717⟩,⟨(R (R Z2743 u54 54) u61 61),Z6054,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3825,Z7132,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,Z7147,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z4739 u76 76) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,Z5218,Z1729,Z1729⟩,⟨Z2755,Z6146,Z2755,Z2755⟩⟩,⟨⟨Z270,(R Z4076 u100 100),Z7372,Z270⟩,⟨Z1118,(R Z4836 u76 76),Z1118,Z1118⟩,⟨Z1968,(R (R Z5357 u90 90) u100 100),Z1968,Z1968⟩,⟨Z3018,(R Z6785 u4 4),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),(R Z4283 u90 90),Z7633,(R u65 Z427 65)⟩,⟨Z1341,Z4962,Z1341,Z1341⟩,⟨Z2177,Z5499,Z2177,Z2177⟩,⟨Z3443,(R (R Z6875 u4 4) u111 111),Z3443,Z3443⟩⟩,⟨⟨Z653,(R Z4480 u100 100),Z653,Z653⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5090 u84 84) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2412,(R Z5663 u100 100),Z2412,Z2412⟩,⟨Z3633,Z6996,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3915,Z7203,(R u65 Z30 65)⟩,⟨(R Z915 u90 90),(R (R Z4762 u76 76) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1788,(R Z5250 u100 100),Z1788,Z1788⟩,⟨(R u126 Z2816 126),(R Z6722 u4 4),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4116,Z7455,(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R Z4868 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R Z5384 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6809 u4 4),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R Z488 u76 76),Z4332,Z7718,(R Z488 u76 76)⟩,⟨Z1373,(R Z4994 u100 100),Z1373,Z1373⟩,⟨Z2223,Z5547,Z2223,Z2223⟩,⟨Z3498,Z6897,Z3498,Z3498⟩⟩,⟨⟨Z696,Z4539,Z696,Z696⟩,⟨(R u127 Z1588 127),(R Z5121 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2521 57),(R Z5694 u100 100),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3689,Z7044,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3996 u76 76),(R Z7254 u111 111),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z4790 u76 76) u90 90),Z1023,Z1023⟩,⟨Z1876,Z5301,Z1876,Z1876⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6742 u4 4),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4183 u84 84),Z7523,(R u71 Z329 71)⟩,⟨Z1203,(R Z4912 u84 84),Z1203,Z1203⟩,⟨(R u120 Z2059 120),Z5433,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3321,(R Z6833 u4 4),Z3321,Z3321⟩⟩,⟨⟨Z545,Z4384,Z545,Z545⟩,⟨Z1400,Z5023,Z1400,Z1400⟩,⟨Z2252,Z5602,Z2252,Z2252⟩,⟨Z3531,Z6924,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z725 7),Z4591,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1627 u30 30),(R Z5148 u84 84),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u116 Z2598 116),Z5764,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3738,Z7076,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4036 u76 76),Z7301,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1077,(R Z4811 u76 76),Z1077,Z1077⟩,⟨Z1931,(R Z5330 u90 90),Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z6759 u4 4),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4239,Z7582,(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R (R Z4940 u90 90) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z5458,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3385,(R Z6856 u4 4),Z3385,Z3385⟩⟩,⟨⟨Z620,Z4432,Z620,Z620⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5064 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2339,Z5627,Z2339,Z2339⟩,⟨Z3574,Z6951,Z3574,Z3574⟩⟩,⟨⟨Z798,Z4679,Z798,Z798⟩,⟨(R u65 Z1689 65),(R Z5195 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,Z5858,Z2651,Z2651⟩,⟨Z3787,Z7101,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,Z7154,(R u1 Z16 1)⟩,⟨Z866,(R Z4747 u76 76),Z866,Z866⟩,⟨(R Z1759 u100 100),(R Z5235 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2767 u125 125),Z6310,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z286,Z4083,Z7387,Z286⟩,⟨(R Z1126 u94 94),(R (R Z4841 u76 76) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1974,(R Z5363 u90 90),Z1974,Z1974⟩,⟨(R u57 Z3032 57),(R Z6789 u4 4),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z440,(R Z4298 u90 90),Z7651,Z440⟩,⟨Z1355,Z4971,Z1355,Z1355⟩,⟨Z2186,Z5511,Z2186,Z2186⟩,⟨Z3451,Z6885,Z3451,Z3451⟩⟩,⟨⟨(R Z673 u30 30),(R Z4492 u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1553,(R Z5096 u84 84),Z1553,Z1553⟩,⟨(R u112 Z2493 112),(R Z5668 u100 100),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3649,Z7012,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3974 u76 76),Z7211,(R u65 Z34 65)⟩,⟨Z940,(R (R Z4768 u76 76) u90 90),Z940,Z940⟩,⟨(R Z1815 u100 100),(R Z5256 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6726 u4 4),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4127 u84 84) u90 90),(R Z7476 u111 111),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z4878 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),(R Z5393 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3120 u128 128),(R Z6813 u4 4),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4347,Z7742,(R (R Z492 u76 76) u90 90)⟩,⟨Z1388,(R Z5000 u100 100),Z1388,Z1388⟩,⟨(R Z2236 u111 111),Z5582,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3505,Z6903,Z3505,Z3505⟩⟩,⟨⟨(R Z703 u94 94),Z4554,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u127 Z1594 127),(R (R Z5127 u84 84) u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2544 121),(R Z5703 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3707,Z7055,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,(R Z4006 u76 76),Z7267,Z88⟩,⟨Z1047,(R (R Z4795 u76 76) u90 90),Z1047,Z1047⟩,⟨Z1899,(R Z5314 u90 90),Z1899,Z1899⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6747 u4 4),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4203,Z7530,(R u71 Z333 71)⟩,⟨Z1210,(R Z4921 u90 90),Z1210,Z1210⟩,⟨(R u120 Z2072 120),Z5438,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3326,(R Z6841 u4 4),Z3326,Z3326⟩⟩,⟨⟨Z552,Z4399,Z552,Z552⟩,⟨Z1404,Z5031,Z1404,Z1404⟩,⟨Z2262,Z5608,Z2262,Z2262⟩,⟨Z3546,Z6928,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z742 71),Z4603,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,(R Z5153 u84 84),Z1649,Z1649⟩,⟨Z2613,Z5779,Z2613,Z2613⟩,⟨Z3754,Z7083,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4052 u84 84),Z7314,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),(R Z4817 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5341 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),(R Z6766 u4 4),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4254 u90 90),Z7591,(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),(R Z4944 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z5465,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3412,(R (R Z6860 u4 4) u111 111),Z3412,Z3412⟩⟩,⟨⟨Z629,Z4447,Z629,Z629⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5074 u84 84) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2346 u125 125),Z5639,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3589,Z6958,Z3589,Z3589⟩⟩,⟨⟨(R Z805 u76 76),Z4702,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5199 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z5970 u4 4),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3803,Z7112,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,Z7176,(R u65 Z21 65)⟩,⟨Z882,(R (R Z4753 u76 76) u84 84),Z882,Z882⟩,⟨Z1763,Z5239,Z1763,Z1763⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6538,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z290,Z4091,Z7428,Z290⟩,⟨(R u7 Z1132 7),(R Z4849 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z5371 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R Z6796 u4 4),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z453,(R Z4307 u90 90),(R Z7675 u111 111),Z453⟩,⟨Z1363,Z4982,Z1363,Z1363⟩,⟨Z2194,(R Z5522 u100 100),Z2194,Z2194⟩,⟨Z3456,Z6889,Z3456,Z3456⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4506 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1577 u63 63),(R Z5102 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R Z5675 u100 100),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3658,Z7023,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3979 u76 76) u84 84),Z7232,(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R Z4775 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1820,Z5273,Z1820,Z1820⟩,⟨(R u120 Z2854 120),(R Z6734 u4 4),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4139 u84 84),Z7495,(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R Z4904 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2024 u111 111),(R Z5408 u90 90),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6821 u4 4),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z514,Z4356,Z7754,Z514⟩,⟨Z1392,Z5010,Z1392,Z1392⟩,⟨(R Z2240 u111 111),(R Z5590 u100 100),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3517,Z6909,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),Z4560,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1600,(R (R Z5132 u84 84) u100 100),Z1600,Z1600⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5723,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3713,Z7061,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4011 u76 76),Z7279,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,(R (R Z4801 u76 76) u100 100),Z1056,Z1056⟩,⟨Z1919,(R Z5318 u90 90),Z1919,Z1919⟩,⟨(R u120 Z2920 120),(R Z6751 u4 4),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4212,(R Z7543 u111 111),(R u7 Z338 7)⟩,⟨(R u120 Z1223 120),Z4926,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2089 57),(R Z5444 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,(R (R Z6845 u4 4) u111 111),Z3372,Z3372⟩⟩,⟨⟨Z559,Z4407,Z559,Z559⟩,⟨Z1408,Z5047,Z1408,Z1408⟩,⟨(R u112 Z2280 112),Z5613,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3551,Z6938,Z3551,Z3551⟩⟩,⟨⟨Z759,Z4631,Z759,Z759⟩,⟨(R Z1657 u128 128),(R Z5160 u84 84),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2637 u52 52),Z5794,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3775,Z7088,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4059 u90 90),Z7333,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4824 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1953,(R Z5346 u90 90),Z1953,Z1953⟩,⟨(R u121 Z2957 121),(R Z6773 u4 4),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4263 u90 90),Z7596,(R u1 Z389 1)⟩,⟨(R Z1282 u90 90),(R Z4950 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2151,Z5475,Z2151,Z2151⟩,⟨Z3424,(R Z6865 u4 4),Z3424,Z3424⟩⟩,⟨⟨Z641,Z4462,Z641,Z641⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5078 u84 84) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z5648,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3595,Z6976,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z823 1),Z4715,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R Z5206 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z6006 u4 4),Z2735,Z2735⟩,⟨Z3809,Z7129,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7185 u111 111),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4757 u76 76) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1771,Z5245,Z1771,Z1771⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6717 u4 4),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z295,Z4103,Z7439,Z295⟩,⟨(R u7 Z1141 7),(R Z4862 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R Z5377 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6801 u4 4),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z462,Z4319,Z7693,Z462⟩,⟨Z1368,Z4989,Z1368,Z1368⟩,⟨Z2207,(R Z5527 u100 100),Z2207,Z2207⟩,⟨Z3471,Z6893,Z3471,Z3471⟩⟩,⟨⟨Z683,Z4520,Z683,Z683⟩,⟨Z1582,(R (R Z5115 u84 84) u100 100),Z1582,Z1582⟩,⟨Z2507,(R Z5682 u100 100),Z2507,Z2507⟩,⟨Z3674,Z7038,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3986 u76 76) u90 90),Z7243,(R u65 Z64 65)⟩,⟨Z972,(R (R Z4786 u76 76) u90 90),Z972,Z972⟩,⟨(R (R Z1842 u4 4) u52 52),Z5281,(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z6738 u4 4),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4160 u84 84),Z7508,(R u71 Z325 71)⟩,⟨Z1182,(R Z4908 u84 84),Z1182,Z1182⟩,⟨(R Z2053 u56 56),Z5421,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z6829 u4 4),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4374 u100 100),Z7783,(R Z540 u76 76)⟩,⟨Z1396,Z5016,Z1396,Z1396⟩,⟨Z2245,(R Z5596 u100 100),Z2245,Z2245⟩,⟨Z3524,Z6918,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),Z4582,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u64 Z1616 64),(R Z5139 u84 84),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5745,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3719,Z7068,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4016 u76 76),Z7295,(R (R Z188 u76 76) u84 84)⟩,⟨Z1073,(R Z4805 u76 76),Z1073,Z1073⟩,⟨Z1923,(R Z5323 u90 90),Z1923,Z1923⟩,⟨(R u57 Z2940 57),(R Z6755 u4 4),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4220,Z7568,(R u71 Z361 71)⟩,⟨Z1235,Z4935,Z1235,Z1235⟩,⟨(R u121 Z2112 121),(R Z5449 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3378,(R Z6850 u4 4),Z3378,Z3378⟩⟩,⟨⟨Z569,(R Z4424 u100 100),Z569,Z569⟩,⟨Z1412,(R Z5058 u84 84),Z1412,Z1412⟩,⟨(R (R Z2316 u46 46) u61 61),Z5620,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3568,Z6942,Z3568,Z3568⟩⟩,⟨⟨(R Z781 u48 48),Z4643,(R Z781 u48 48),(R Z781 u48 48)⟩,⟨(R u1 Z1666 1),(R Z5185 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2643 116),Z5826,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3782,Z7096,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z265,Z4067,Z7356,Z265⟩,⟨Z1108,(R Z4829 u76 76),Z1108,Z1108⟩,⟨Z1961,(R (R Z5352 u90 90) u100 100),Z1961,Z1961⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6780 u4 4),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4275 u90 90),Z7614,(R u65 Z418 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z4955,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5484,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3430,(R Z6870 u4 4),Z3430,Z3430⟩⟩,⟨⟨Z649,(R Z4474 u100 100),Z649,Z649⟩,⟨Z1484,(R (R Z5084 u84 84) u90 90),Z1484,Z1484⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z5657 u100 100),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3610,Z6988,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4735 u76 76) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1720,Z5212,Z1720,Z1720⟩,⟨(R (R Z2744 u54 54) u61 61),Z6078,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3830,Z7133,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3840,Z7148,(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R Z4742 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1734,Z5220,Z1734,Z1734⟩,⟨Z2757,Z6174,Z2757,Z2757⟩⟩,⟨⟨Z271,Z4079,Z7377,Z271⟩,⟨Z1121,(R (R Z4838 u76 76) u100 100),Z1121,Z1121⟩,⟨Z1971,(R (R Z5358 u90 90) u100 100),Z1971,Z1971⟩,⟨(R u57 Z3020 57),(R Z6786 u4 4),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4284 u90 90),Z7637,(R u65 Z428 65)⟩,⟨Z1346,Z4964,Z1346,Z1346⟩,⟨Z2180,Z5501,Z2180,Z2180⟩,⟨Z3445,(R Z6877 u4 4),Z3445,Z3445⟩⟩,⟨⟨Z654,(R Z4482 u100 100),Z654,Z654⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5091 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2423 u48 48),(R Z5664 u100 100),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3644,Z6997,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3931,Z7204,(R u65 Z31 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4763 u76 76) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1791,(R Z5252 u100 100),Z1791,Z1791⟩,⟨(R u126 Z2818 126),(R Z6723 u4 4),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4123 u84 84),Z7462,(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z4870 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R Z5385 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z3105 116),(R Z6810 u4 4),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4336,Z7735,(R (R Z489 u76 76) u90 90)⟩,⟨Z1374,(R Z4996 u100 100),Z1374,Z1374⟩,⟨Z2224,Z5549,Z2224,Z2224⟩,⟨Z3500,(R Z6898 u111 111),Z3500,Z3500⟩⟩,⟨⟨(R Z699 u94 94),Z4540,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u127 Z1589 127),(R Z5122 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2538 121),(R Z5696 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3690,Z7045,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3998 u76 76),Z7256,(R u65 Z69 65)⟩,⟨Z1032,(R (R Z4791 u76 76) u90 90),Z1032,Z1032⟩,⟨Z1879,Z5305,Z1879,Z1879⟩,⟨(R u120 Z2907 120),(R Z6743 u4 4),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4191 u90 90),Z7524,(R u71 Z330 71)⟩,⟨(R Z1205 u56 56),(R Z4916 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z5434,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨Z3323,(R Z6834 u4 4),Z3323,Z3323⟩⟩,⟨⟨Z547,Z4388,Z547,Z547⟩,⟨Z1401,Z5024,Z1401,Z1401⟩,⟨Z2256,Z5603,Z2256,Z2256⟩,⟨Z3533,Z6925,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z733 71),Z4592,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,(R Z5149 u84 84),Z1637,Z1637⟩,⟨(R u116 Z2599 116),Z5766,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3739,Z7077,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4042 u76 76),Z7302,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1079,(R Z4813 u76 76),Z1079,Z1079⟩,⟨Z1937,(R Z5331 u90 90),Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6760 u4 4),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4246,Z7588,(R u71 Z366 71)⟩,⟨(R u57 Z1253 57),(R Z4941 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2123 121),Z5460,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,(R Z6857 u4 4),Z3386,Z3386⟩⟩,⟨⟨Z621,Z4434,Z621,Z621⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5068 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2342 u111 111) u125 125),Z5628,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3575,Z6952,Z3575,Z3575⟩⟩,⟨⟨(R u112 Z799 112),Z4687,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u65 Z1692 65),(R (R Z5196 u90 90) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z5864,Z2665,Z2665⟩,⟨Z3789,Z7102,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,Z7158,(R u1 Z18 1)⟩,⟨Z875,(R Z4749 u76 76),Z875,Z875⟩,⟨(R Z1760 u100 100),Z5236,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2769 u125 125),Z6354,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z287,Z4084,Z7405,Z287⟩,⟨(R Z1127 u94 94),(R (R Z4843 u76 76) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1975,(R Z5364 u90 90),Z1975,Z1975⟩,⟨(R u57 Z3033 57),(R Z6793 u4 4),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z446,(R Z4299 u90 90),Z7654,Z446⟩,⟨Z1358,(R Z4979 u100 100),Z1358,Z1358⟩,⟨Z2187,Z5515,Z2187,Z2187⟩,⟨Z3452,Z6886,Z3452,Z3452⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4494 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1554,(R Z5097 u84 84),Z1554,Z1554⟩,⟨(R u112 Z2495 112),(R Z5670 u100 100),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3651,Z7016,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,(R Z3975 u76 76),Z7217,Z35⟩,⟨Z943,(R Z4771 u76 76),Z943,Z943⟩,⟨(R Z1816 u100 100),Z5266,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6731 u4 4),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4130 u84 84),(R Z7480 u111 111),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z4881 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R Z5395 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3204 126),(R Z6814 u4 4),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,Z4353,Z7749,Z493⟩,⟨Z1389,Z5002,Z1389,Z1389⟩,⟨(R Z2237 u111 111),(R Z5587 u100 100),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3506,Z6905,Z3506,Z3506⟩⟩,⟨⟨(R Z704 u94 94),Z4555,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u127 Z1595 127),(R (R Z5128 u84 84) u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2551 121),Z5713,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3708,Z7056,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4007 u76 76),Z7268,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R (R Z4797 u76 76) u90 90),Z1049,Z1049⟩,⟨Z1905,(R (R Z5315 u90 90) u100 100),Z1905,Z1905⟩,⟨(R u120 Z2914 120),(R Z6748 u4 4),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z334,(R Z4206 u100 100),Z7533,Z334⟩,⟨(R u120 Z1212 120),Z4922,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z5439,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨Z3327,(R Z6842 u4 4),Z3327,Z3327⟩⟩,⟨⟨Z553,Z4400,Z553,Z553⟩,⟨Z1405,Z5034,Z1405,Z1405⟩,⟨(R u112 Z2269 112),Z5609,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3547,(R Z6929 u111 111),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),Z4614,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5155 u84 84),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2632,Z5781,Z2632,Z2632⟩,⟨Z3756,Z7084,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4055,Z7322,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4820 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5342 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),(R Z6770 u4 4),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4256 u90 90),Z7592,(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R Z4946 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2131,Z5468,Z2131,Z2131⟩,⟨Z3413,(R Z6862 u4 4),Z3413,Z3413⟩⟩,⟨⟨Z631,Z4450,Z631,Z631⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5075 u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2347 u111 111) u125 125),Z5641,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3591,Z6961,Z3591,Z3591⟩⟩,⟨⟨Z811,Z4703,Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z5202 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z5978 u4 4),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3805,Z7122,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,Z7178,(R u65 Z22 65)⟩,⟨Z885,(R (R Z4754 u76 76) u84 84),Z885,Z885⟩,⟨(R Z1764 u100 100),Z5241,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2803 126),(R Z6713 u4 4),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z292,Z4092,Z7436,Z292⟩,⟨(R u7 Z1135 7),(R Z4854 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),(R Z5373 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3047 121),(R Z6798 u4 4),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z456,(R Z4308 u90 90),Z7690,Z456⟩,⟨Z1364,Z4985,Z1364,Z1364⟩,⟨Z2196,(R Z5523 u100 100),Z2196,Z2196⟩,⟨Z3458,Z6890,Z3458,Z3458⟩⟩,⟨⟨Z679,(R Z4507 u100 100),Z679,Z679⟩,⟨(R Z1579 u63 63),(R Z5105 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),(R Z5676 u100 100),(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,⟨Z3661,(R Z7024 u111 111),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3980 u76 76) u84 84),Z7240,(R u1 Z43 1)⟩,⟨(R Z968 u84 84),(R Z4778 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1823,Z5275,Z1823,Z1823⟩,⟨(R u120 Z2855 120),(R Z6735 u4 4),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4142 u84 84) u100 100),Z7502,(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R Z4905 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,(R Z5410 u90 90),Z2030,Z2030⟩,⟨(R u127 Z3255 127),(R Z6822 u4 4),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z515,Z4362,Z7755,Z515⟩,⟨Z1393,Z5012,Z1393,Z1393⟩,⟨(R Z2241 u111 111),(R Z5592 u100 100),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3519,Z6911,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),Z4567,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R (R Z5134 u84 84) u100 100),Z1606,Z1606⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5730,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3715,Z7062,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4012 u76 76),(R Z7280 u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,(R Z4802 u76 76),Z1058,Z1058⟩,⟨Z1920,(R Z5319 u90 90),Z1920,Z1920⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6752 u4 4),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4215,Z7545,(R u7 Z342 7)⟩,⟨(R u120 Z1224 120),Z4927,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2091 57),(R Z5445 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3373,(R Z6847 u4 4),Z3373,Z3373⟩⟩,⟨⟨Z562,Z4415,Z562,Z562⟩,⟨Z1409,Z5049,Z1409,Z1409⟩,⟨(R (R Z2292 u76 76) u100 100),Z5615,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3563,Z6939,Z3563,Z3563⟩⟩,⟨⟨Z770,Z4635,Z770,Z770⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5161 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2638 u52 52),Z5802,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3776,Z7089,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4060 u90 90),Z7337,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4826 u76 76) u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1954,(R Z5347 u90 90),Z1954,Z1954⟩,⟨(R u121 Z2961 121),(R Z6774 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4264 u90 90),Z7599,(R u1 Z392 1)⟩,⟨Z1296,Z4952,Z1296,Z1296⟩,⟨(R (R Z2157 u46 46) u58 58),Z5476,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3425,(R (R Z6866 u4 4) u111 111),Z3425,Z3425⟩⟩,⟨⟨Z644,Z4463,Z644,Z644⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5079 u84 84) u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),(R Z5653 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3596,Z6978,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),Z4716,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5208,Z1706,Z1706⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6014 u4 4),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3823,Z7130,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,Z7189,(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4758 u76 76) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1773,(R Z5247 u100 100),Z1773,Z1773⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6719 u4 4),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z296,Z4107,Z7440,Z296⟩,⟨(R u7 Z1143 7),(R Z4863 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R Z5378 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6802 u4 4),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z473,(R Z4322 u100 100),Z7696,Z473⟩,⟨Z1369,(R Z4991 u100 100),Z1369,Z1369⟩,⟨Z2212,(R Z5528 u100 100),Z2212,Z2212⟩,⟨Z3472,Z6894,Z3472,Z3472⟩⟩,⟨⟨Z689,Z4524,Z689,Z689⟩,⟨(R u127 Z1583 127),(R Z5116 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u57 Z2509 57),(R Z5683 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3675,Z7039,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3988 u76 76) u90 90),Z7244,(R u65 Z65 65)⟩,⟨Z975,(R (R (R Z4787 u76 76) u90 90) u100 100),Z975,Z975⟩,⟨(R (R Z1844 u4 4) u52 52),Z5283,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u127 Z2862 127),(R Z6739 u4 4),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4167 u84 84),Z7512,(R u71 Z326 71)⟩,⟨Z1193,(R (R Z4909 u84 84) u100 100),Z1193,Z1193⟩,⟨(R (R Z2054 u48 48) u56 56),Z5427,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z6830 u4 4),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4376 u100 100),Z7804,(R Z541 u76 76)⟩,⟨Z1397,Z5017,Z1397,Z1397⟩,⟨Z2246,Z5598,Z2246,Z2246⟩,⟨Z3525,Z6919,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z720 7),Z4583,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1623,(R Z5142 u84 84),Z1623,Z1623⟩,⟨(R u116 Z2589 116),Z5748,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3733,Z7070,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4019 u76 76),Z7297,(R (R Z189 u76 76) u100 100)⟩,⟨Z1074,(R Z4807 u76 76),Z1074,Z1074⟩,⟨Z1924,(R Z5325 u90 90),Z1924,Z1924⟩,⟨(R u57 Z2941 57),(R Z6756 u4 4),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4224,Z7570,(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R Z4937 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),(R Z5450 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3380,(R Z6851 u4 4),Z3380,Z3380⟩⟩,⟨⟨(R Z572 u4 4),Z4427,(R Z572 u4 4),(R Z572 u4 4)⟩,⟨Z1413,(R Z5060 u84 84),Z1413,Z1413⟩,⟨(R (R Z2318 u46 46) u61 61),Z5621,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3569,Z6946,Z3569,Z3569⟩⟩,⟨⟨(R Z782 u48 48),Z4644,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u1 Z1672 1),(R Z5188 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2645 116),Z5830,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3783,Z7097,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z267,Z4068,Z7358,Z267⟩,⟨Z1112,(R Z4832 u76 76),Z1112,Z1112⟩,⟨Z1963,(R (R Z5353 u90 90) u100 100),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6782 u4 4),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4276 u90 90),Z7618,(R u65 Z421 65)⟩,⟨(R Z1312 u58 58),Z4956,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5486,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3433,(R (R Z6871 u4 4) u111 111),Z3433,Z3433⟩⟩,⟨⟨Z650,(R Z4476 u100 100),Z650,Z650⟩,⟨Z1485,(R (R Z5086 u84 84) u90 90),Z1485,Z1485⟩,⟨(R u126 Z2391 126),(R Z5658 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3613,Z6993,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z849 65),(R Z4736 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,Z5213,Z1723,Z1723⟩,⟨(R Z2745 u61 61),Z6122,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3833,Z7139,Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32497 ok32497)
