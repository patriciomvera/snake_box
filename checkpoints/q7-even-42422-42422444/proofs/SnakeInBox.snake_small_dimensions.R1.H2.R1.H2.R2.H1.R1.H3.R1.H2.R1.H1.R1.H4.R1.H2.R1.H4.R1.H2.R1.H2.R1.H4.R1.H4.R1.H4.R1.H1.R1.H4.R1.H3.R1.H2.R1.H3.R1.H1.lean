import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s37078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 57349) (lf 57349)) (node (lf 10805829787) (lf 1035927978913873974) (lf 10805829787) (lf 10805829787)) (node (lf 16711622837) (lf 9150539929242110165056) (lf 16711622837) (lf 16711622837)) (node (lf 1558295504352788506) (lf 8781316788803793485836) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1187977) (lf 3309881) (lf 1187977) (lf 1187977)) (node (lf 10847144907794593103878) (lf 119853210615819) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940561512599404548) (lf 1103483072902791176) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 130307766132933) (lf 6789122476433113088020) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10805715085) (lf 3506533) (lf 10805715085) (lf 10805715085)) (node (lf 1351106279510458404) (lf 1117004865827602456) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 120410416439491) (lf 1103496269055787046) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411765419) (lf 7674593216869081333786) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 18143619768329) (lf 9060614168) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 7822284277342989189172) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 7305586267904576503816) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7674755353052736733222) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1335429) (lf 3293467) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 1116994970222805003) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356244535) (lf 9150611993433217990732) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 7453223273088327909388) (lf 14832738461) (lf 14832738461))) (node (node (lf 81000834017453136398098442) (lf 3227973) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15637733541) (lf 136347495694347) (lf 15637733541) (lf 15637733541)) (node (lf 8412670172895966150788) (lf 134699570151436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726957799) (lf 7674737328758622568468) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 1062944631225090188) (lf 9150359765465805717532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510062301387) (lf 1103490772705525816) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129856897071) (lf 891800691847708704) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 85232590957989897477251082) (lf 1116978478555529244) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1098979476296319140) (lf 98963563479092) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8043744303020015894674) (lf 7305631303900850290696) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121032761) (lf 8560181056392919564330) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 105560632983563) (lf 11476967587) (lf 11476967587)) (node (lf 4362592289) (lf 1117009263874408532) (lf 4362592289) (lf 4362592289)) (node (lf 14967038111) (lf 7453313345080875483148) (lf 14967038111) (lf 14967038111))) (node (node (lf 647175) (lf 3490125) (lf 647175) (lf 647175)) (node (lf 15637880969) (lf 136348770959472) (lf 15637880969) (lf 15637880969)) (node (lf 1630405) (lf 1103478675795738646) (lf 1630405) (lf 1630405)) (node (lf 9076870067985174806694) (lf 8560027923010472411158) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 819749696624312364) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 1103509465611436106) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 8560081973902582349860) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143888236565) (lf 864790093561856052) (lf 18143888236565) (lf 18143888236565)) (node (lf 101717107957911) (lf 9150449851752004452406) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907527) (lf 765686707604766728) (lf 65427317907527) (lf 65427317907527)) (node (lf 991329) (lf 8560172056890246201400) (lf 991329) (lf 991329)))) (node (node (node (lf 13221666949) (lf 3178801) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 116557293027412) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15235326147) (lf 1117019159478976608) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 6789077440436839301140) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433759) (lf 3359067) (lf 1433759) (lf 1433759)) (node (lf 90068884478223274941366282) (lf 100063074762776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638077577) (lf 1103496268653133856) (lf 15638077577) (lf 15638077577)) (node (lf 16712016101) (lf 1044917583901868054) (lf 16712016101) (lf 16712016101))) (node (node (lf 47832446984211) (lf 105562176487448) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751783085) (lf 1053936877919010860) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972619) (lf 5903624711100845686792) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 7674638259462424887334) (lf 2007267) (lf 2007267))) (node (node (lf 720662262378037388) (lf 98963563118603) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35737953558553) (lf 1116992771199991862) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804653068487) (lf 8781695088973470040072) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 936859778536783934) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548869) (lf 3277077) (lf 548869) (lf 548869)) (node (lf 14966579355) (lf 100064887177270) (lf 14966579355) (lf 14966579355)) (node (lf 34638576115755) (lf 981890279399964736) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066907) (lf 7453160222693544607756) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 352267) (lf 3473723) (lf 352267) (lf 352267)) (node (lf 11745419427) (lf 125353386082400) (lf 11745419427) (lf 11745419427)) (node (lf 14295802051) (lf 1103492968507588616) (lf 14295802051) (lf 14295802051)) (node (lf 9003074085041039229124) (lf 8560009907512451268628) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879456905) (lf 3228009) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 117654187327512) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 1103496269324222506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1062978719843958954) (lf 7305703371390492999706) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 31338296188949) (lf 136347495104523) (lf 31338296188949) (lf 31338296188949)) (node (lf 12282388627) (lf 864790092018352180) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 5903651732698609958920) (lf 5839151171) (lf 5839151171)) (node (lf 7986667575) (lf 7453277332776530870314) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335431) (lf 3440925) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 954868683179196480) (lf 106113677893777) (lf 106113677893777)) (node (lf 34638576148527) (lf 963886874932985940) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034719) (lf 7453232280287582666764) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 112710479093893) (lf 3211591) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416508041) (lf 1117018059967332363) (lf 12416508041) (lf 12416508041)) (node (lf 12027664488512300269574) (lf 1103469879568367636) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143526599) (lf 6125039690877872898070) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161207443) (lf 3391859) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 7896071240443822080028) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849485) (lf 1103509464403476536) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503521126143398363182) (lf 8781541979780278698016) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 102814874558611) (lf 954857684640038923) (lf 102814874558611) (lf 102814874558611)) (node (lf 1098979476296204436) (lf 9150611980239078457396) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 186922681647124) (lf 7231862342004387381256) (lf 186922681647124) (lf 186922681647124)) (node (lf 1121531563521933496) (lf 8560118009296671146032) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 954875276826345483) (lf 12013854883) (lf 12013854883)) (node (lf 12953518256) (lf 117655261151318) (lf 12953518256) (lf 12953518256)) (node (lf 6510338081) (lf 909804095509348364) (lf 6510338081) (lf 6510338081))) (node (node (lf 81605370723245044590002182) (lf 3260753) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1044936279761125512) (lf 94564442800152) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15638077639) (lf 1103496267982045206) (lf 15638077639) (lf 15638077639)) (node (lf 66528037642343) (lf 7674593214670058078230) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117108525670533) (lf 136348770959367) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450033) (lf 837764096207568940) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 1103512766159634536) (lf 7449747535) (lf 7449747535)) (node (lf 7584161873) (lf 891802890870964260) (lf 7584161873) (lf 7584161873))) (node (node (lf 1279039888305635348) (lf 918833289358835764) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 100617327796375) (lf 963870382258569270) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248573974) (lf 8781415865796572561416) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 794689) (lf 8560181064089500958776) (lf 794689) (lf 794689)))) (node (node (node (lf 319495) (lf 3309873) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 1117009263874179083) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 9150639028225121796196) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 7453160227091591118868) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187857) (lf 3490139) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 918839882200645656) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829174317131) (lf 1103478676735262756) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925227) (lf 8191246163922941165590) (lf 1925227) (lf 1925227))) (node (node (lf 84023517546408279781031942) (lf 112159514787864) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751766673) (lf 9150620983040286703660) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040845519) (lf 7305577260705321746440) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 7453313359374526644262) (lf 2023635) (lf 2023635))) (node (node (lf 990879889489035404) (lf 1116991672963498036) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 66524816023605) (lf 963872581281824826) (lf 66524816023605) (lf 66524816023605)) (node (lf 1761493) (lf 6051198665889813790732) (lf 1761493) (lf 1761493)) (node (lf 3293449) (lf 7674755370644922777670) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548875) (lf 3293463) (lf 548875) (lf 548875)) (node (lf 18143888220177) (lf 864793387331960843) (lf 18143888220177) (lf 18143888220177)) (node (lf 1414164371814629402) (lf 9150611986836148224064) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999920078253801626) (lf 7305604284502109274124) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1400971) (lf 3211583) (lf 1400971) (lf 1400971)) (node (lf 15503581351) (lf 128651921014880) (lf 15503581351) (lf 15503581351)) (node (lf 14295867589) (lf 1103512759717183496) (lf 14295867589) (lf 14295867589)) (node (lf 9003074085041038983332) (lf 7674593213570546450452) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14027202705) (lf 3391851) (lf 14027202705) (lf 14027202705)) (node (lf 130303739125925) (lf 136347495694360) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 1103489672657010736) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 7674737332057157451802) (lf 15906726061) (lf 15906726061))) (node (node (lf 10330428896601853558792) (lf 837755301926486044) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1482805) (lf 8412670159695316156468) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 693629113566707720) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 7305739408983605051434) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597579) (lf 3244321) (lf 1597579) (lf 1597579)) (node (lf 105563922088080) (lf 963875879145439243) (lf 105563922088080) (lf 105563922088080)) (node (lf 11732417495893935505438) (lf 1053958868151566420) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913153249393488019486) (lf 8781415867995595816972) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 7527046280383705464964) (lf 3342663) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879620745) (lf 1117019160754192486) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821735768159698950) (lf 1103478675661520916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 7674566193072293806102) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 85769423945756) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323533) (lf 1103490773510832196) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407411994799) (lf 8781587015776552484896) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120409073901723) (lf 1053936877918584843) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772698647) (lf 9150639001836842729524) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916741) (lf 6789149491433807593480) (lf 14295916741) (lf 14295916741)) (node (lf 16376496348) (lf 7674728336952530599984) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 9463472261) (lf 3260715) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 112157702848519) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115221553312) (lf 119854284406874) (lf 106115221553312) (lf 106115221553312)) (node (lf 6913040483) (lf 8560181039900245147660) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433745) (lf 3391829) (lf 1433745) (lf 1433745)) (node (lf 32438747504683) (lf 918833285130780696) (lf 32438747504683) (lf 32438747504683)) (node (lf 15637995657) (lf 1103496268250480666) (lf 15637995657) (lf 15637995657)) (node (lf 1621361844068098150) (lf 7674611229068567592982) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 954848892909928580) (lf 94567328481304) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 62125695672337) (lf 918828889500385324) (lf 62125695672337) (lf 62125695672337)) (node (lf 6375989319) (lf 6272523563778688778248) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 8560181053094384680996) (lf 974947) (lf 974947))) (node (node (lf 88521223397525) (lf 963869282075574283) (lf 88521223397525) (lf 88521223397525)) (node (lf 1107986675685277846) (lf 9150566945342316298294) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14967038151) (lf 7674638242969750470664) (lf 14967038151) (lf 14967038151)) (node (lf 3252619) (lf 8560226100085774745656) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 3424565) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 1026938372113596502) (lf 15369347237) (lf 15369347237)) (node (lf 46734412128323) (lf 1103458883646619656) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876069) (lf 5903651739295679725588) (lf 1876069) (lf 1876069))) (node (node (lf 5435957261) (lf 3277151) (lf 5435957261) (lf 5435957261)) (node (lf 8633913991695816810634) (lf 1026926274868150296) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99739700883462732043010058) (lf 1103490771363348516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098538) (lf 8191291199919214952470) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 819742003734659206) (lf 117657073008664) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691421747) (lf 7896026217641687826484) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 5682272789415183171592) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 8781478932684030279718) (lf 1728691) (lf 1728691))) (node (node (lf 4228128799) (lf 864791193341919286) (lf 4228128799) (lf 4228128799)) (node (lf 11511308769138242404376) (lf 1116994970223116346) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 16644751572) (lf 6789068428839538032652) (lf 16644751572) (lf 16644751572)) (node (lf 3244301) (lf 8781650087062056714310) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162395) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 963872584167505978) (lf 53330676293661) (lf 53330676293661)) (node (lf 12550815898) (lf 112157703012428) (lf 12550815898) (lf 12550815898)) (node (lf 14832853197) (lf 6272613637970259607564) (lf 14832853197) (lf 14832853197))) (node (node (lf 42334217805837) (lf 3350935) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 7516979211) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369543813) (lf 1103473177566429196) (lf 15369543813) (lf 15369543813)) (node (lf 57731273252903) (lf 7674674278363839266836) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812111379) (lf 3539307) (lf 1812111379) (lf 1812111379)) (node (lf 130303739076749) (lf 126451354222616) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1103509463866605616) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 7674593220167616217120) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 32437539397651) (lf 981870486713761803) (lf 32437539397651) (lf 32437539397651)) (node (lf 1387139475112755220) (lf 9150548929844295155764) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430134467) (lf 6272613635771236352008) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 936842186350641194) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 105559559241739) (lf 2885984291) (lf 2885984291)) (node (lf 35738356228145) (lf 1026937270790029396) (lf 35738356228145) (lf 35738356228145)) (node (lf 122610245099679) (lf 7674638245168773726220) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 253969) (lf 3260747) (lf 253969) (lf 253969)) (node (lf 15637717129) (lf 1117021359777448042) (lf 15637717129) (lf 15637717129)) (node (lf 15503909063) (lf 1103496267847827476) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266394278) (lf 7231862349700968775702) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 1116978477548830748) (lf 7449600047) (lf 7449600047)) (node (lf 8707800064226900869260) (lf 1103496271203270726) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 7453250307880231714852) (lf 16040911023) (lf 16040911023))) (node (node (lf 8043618172539944263818) (lf 1116987274916986924) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 65425170161687) (lf 7822284278442500816950) (lf 65425170161687) (lf 65425170161687)) (node (lf 14295802005) (lf 7674593206973476683784) (lf 14295802005) (lf 14295802005)) (node (lf 2015454) (lf 7674755358550294872112) (lf 2015454) (lf 2015454)))) (node (node (node (lf 10000375941) (lf 3440941) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338053) (lf 1117004865827602443) (lf 29140078338053) (lf 29140078338053)) (node (lf 5033746499) (lf 1117012562409291866) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 5682272796012252938260) (lf 6913024067) (lf 6913024067))) (node (node (lf 1695883) (lf 3359063) (lf 1695883) (lf 1695883)) (node (lf 32438747488291) (lf 1116991671687872536) (lf 32438747488291) (lf 32438747488291)) (node (lf 1613961) (lf 1103478676466827296) (lf 1613961) (lf 1613961)) (node (lf 15638257893) (lf 7231952421693516349462) (lf 15638257893) (lf 15638257893))) (node (node (lf 954862087519248516) (lf 100064886702104) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 91882494649641645491191824) (lf 963864884700430380) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14027448519) (lf 7453115184498247565320) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 7674611237864660615206) (lf 811059) (lf 811059))) (node (node (lf 88521223348365) (lf 98962489376779) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515577) (lf 1116992771199860790) (lf 1515577) (lf 1515577)) (node (lf 16577650839) (lf 909801896486092808) (lf 16577650839) (lf 16577650839)) (node (lf 3326211) (lf 936856480001851454) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9739988966106397196292) (lf 3359031) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436549) (lf 117655261069323) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412128261) (lf 1103472077786349576) (lf 46734412128261) (lf 46734412128261)) (node (lf 1603338648727339044) (lf 7305604288900155785236) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 3288604689) (lf 3375461) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 963882476215304216) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416455883) (lf 1103478676869480486) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407546245291) (lf 7305631313796454940698) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7896026205551422750854) (lf 9328918552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405347) (lf 9150404814656219037748) (lf 3691405347) (lf 3691405347)) (node (lf 12396716473473078755344) (lf 6272568599774962565128) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2007253) (lf 1044926379994890278) (lf 2007253) (lf 2007253))) (node (node (lf 6375596059) (lf 981884780365135883) (lf 6375596059) (lf 6375596059)) (node (lf 12953526455) (lf 7896161332227578953792) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 7453151215494289850380) (lf 50033349713947) (lf 50033349713947)) (lf 3162383))))) (node (node (node (node (node (lf 90117) (lf 3326223) (lf 90117) (lf 90117)) (node (lf 10805829783) (lf 1035927979182309430) (lf 10805829783) (lf 10805829783)) (node (lf 16711688377) (lf 8043744292016778559552) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350219) (lf 6051207673089068548108) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1138699) (lf 3359035) (lf 1138699) (lf 1138699)) (node (lf 10847144912192639614982) (lf 119854284357643) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11953940565910645915652) (lf 134699301715976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307766132901) (lf 720657308400746516) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11879456909) (lf 3539301) (lf 11879456909) (lf 11879456909)) (node (lf 1351106279510458380) (lf 1026937269984591896) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129207314800843) (lf 1103509463195516966) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207851638955) (lf 7453250302382673575962) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 31338296188951) (lf 7516389387) (lf 31338296188951) (lf 31338296188951)) (node (lf 12148170899) (lf 8043645206227906461748) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 7453160220494521352200) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 8560226090190170095654) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597573) (lf 3326235) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 1116994971498381370) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356244527) (lf 1035940071998275660) (lf 35738356244527) (lf 35738356244527)) (node (lf 995415378645057692) (lf 8560027917512914272268) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 95118293082253) (lf 3293509) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589991) (lf 136348770959456) (lf 12416589991) (lf 12416589991)) (node (lf 1630279) (lf 1103496267310956556) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 8781541973183208931348) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161191059) (lf 3309935) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693858444) (lf 8412526031313100505116) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323595) (lf 1103492971728814136) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076833839) (lf 7674728328156437577760) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 85232590957989897410068490) (lf 1116978477548142603) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1098979476296319124) (lf 1116991671688233012) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1744981) (lf 8560009900915381501960) (lf 1744981) (lf 1744981)) (node (lf 1693419988264484920) (lf 8781541985277836836906) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 1116998269764829248) (lf 12013838499) (lf 12013838499)) (node (lf 35737953509409) (lf 981902372954128470) (lf 35737953509409) (lf 35737953509409)) (node (lf 1004422578034032798) (lf 7674674273965792755724) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 385055) (lf 3178833) (lf 385055) (lf 385055)) (node (lf 828759099600830600) (lf 864776894657298456) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15637995717) (lf 1103483073842315286) (lf 15637995717) (lf 15637995717)) (node (lf 1908841) (lf 8781388851895389683734) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 9150404810258172526636) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 1103509466014089296) (lf 5436465227) (lf 5436465227)) (node (lf 7584211025) (lf 7305739405685070168100) (lf 7584211025) (lf 7584211025))) (node (node (lf 18143888236557) (lf 864790088797028363) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107859607) (lf 9150503894947532996662) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 7305676339897124077576) (lf 52232641372183) (lf 52232641372183)) (node (lf 991297) (lf 8781532985775163473976) (lf 991297) (lf 991297)))) (node (node (node (lf 13221798021) (lf 3211569) (lf 13221798021) (lf 13221798021)) (node (lf 11611185315) (lf 116554675683339) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 128650377511008) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 675621312126959636) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695903) (lf 3391835) (lf 1695903) (lf 1695903)) (node (lf 90068884532267569981440010) (lf 1116992771199516696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1908873) (lf 1103509462792863776) (lf 1908873) (lf 1908873)) (node (lf 16712016101) (lf 7674728322658879438870) (lf 16712016101) (lf 16712016101))) (node (node (lf 84022336846697872777953286) (lf 105557411430411) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953460911) (lf 94565516967980) (lf 12953460911) (lf 12953460911)) (node (lf 16040714443) (lf 6124985639985762959368) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 828753595062485030) (lf 2007251) (lf 2007251))) (node (node (lf 990879889489084564) (lf 1116991671687872519) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 66524816023607) (lf 864793389479493690) (lf 66524816023607) (lf 66524816023607)) (node (lf 122609976533143) (lf 5534689831825006821388) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 7453376426261984362564) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3162391) (lf 155655) (lf 155655)) (node (lf 14966579351) (lf 1116992772206690358) (lf 14966579351) (lf 14966579351)) (node (lf 34638576050203) (lf 9150566950839874437184) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 7674521151578461880332) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 614411) (lf 3506491) (lf 614411) (lf 614411)) (node (lf 12282290339) (lf 125351037239307) (lf 12282290339) (lf 12282290339)) (node (lf 15369543875) (lf 1103496267042521096) (lf 15369543875) (lf 15369543875)) (node (lf 9003074085041039229092) (lf 7453223277486374420500) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14026940553) (lf 3309929) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 117655261069336) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478226456714) (lf 1103509463463952426) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071985919098699946) (lf 8560117997202043240474) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 31337759285257) (lf 136348770959384) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550824099) (lf 9150449850652492824628) (lf 12550824099) (lf 12550824099)) (node (lf 5839151123) (lf 6125012661583527231496) (lf 5839151123) (lf 5839151123)) (node (lf 2040055) (lf 7674638261661448142890) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1597575) (lf 3473693) (lf 1597575) (lf 1597575)) (node (lf 864779649745649808) (lf 954868679756480523) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 96111964126363120197550110) (lf 9150548947436481200212) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909938767) (lf 7453250294686092181516) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 112711552966797) (lf 3227975) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637880999) (lf 1117018061242564708) (lf 15637880999) (lf 15637880999)) (node (lf 12027736546106338197510) (lf 1103472078591655956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 6789122477532624715798) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12013756563) (lf 3424627) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 8412670146501176623132) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871693) (lf 1103512762938409016) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503516619794991923246) (lf 7674755349754201849888) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 120407060603027) (lf 963864884028997643) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 1035926877858742324) (lf 1499191) (lf 1499191)) (node (lf 1531270608053633044) (lf 7305649318299359805448) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 891809487940730928) (lf 2007277) (lf 2007277)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 963882476215304203) (lf 15235080355) (lf 15235080355)) (node (lf 12953518240) (lf 1117010363385905238) (lf 12953518240) (lf 12953518240)) (node (lf 6510223393) (lf 8560172032700990390284) (lf 6510223393) (lf 6510223393))) (node (node (lf 1187979) (lf 3293521) (lf 1187979) (lf 1187979)) (node (lf 1044936280432230536) (lf 1116987273641295896) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14027382921) (lf 1103509462121775126) (lf 14027382921) (lf 14027382921)) (node (lf 66528037642341) (lf 8560036930209727168534) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117110136348821) (lf 85763786211339) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622125) (lf 9150422824656682041388) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 5460866824533992112136) (lf 5302214727) (lf 5302214727)) (node (lf 7584161841) (lf 7674728330355460833316) (lf 7584161841) (lf 7584161841))) (node (node (lf 1279039888305635340) (lf 954862082686615563) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 135801968320663) (lf 8486466144289054965814) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038163) (lf 792708305369038856) (lf 14967038163) (lf 14967038163)) (node (lf 3162371) (lf 8781541992974418231352) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3326257) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 981902372551442443) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235375299) (lf 1117018059967430756) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 7674521155976508391444) (lf 15772442819) (lf 15772442819))) (node (node (lf 1140957193) (lf 3539291) (lf 1140957193) (lf 1140957193)) (node (lf 129205167022243) (lf 963875879145439256) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829040083011) (lf 1103483074781839396) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076604459) (lf 8781541974282720559126) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 100615985488019) (lf 116557292929048) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953460881) (lf 1116987273641852972) (lf 12953460881) (lf 12953460881)) (node (lf 8781650092566125297862) (lf 7453151213295266594824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023603) (lf 7674674288259443916838) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 837769595577647158) (lf 1302559) (lf 1302559)) (node (lf 66524279119897) (lf 9150548933142830039098) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711868629) (lf 6124985642184786214924) (lf 16711868629) (lf 16711868629)) (node (lf 3326217) (lf 8191264204709729747014) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3326231) (lf 286739) (lf 286739)) (node (lf 35736342732825) (lf 864793392365174842) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414162721943142426) (lf 1116998268758130752) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 990912328639266970) (lf 7453178237092054122508) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1663115) (lf 3244351) (lf 1663115) (lf 1663115)) (node (lf 15503646887) (lf 128649974775819) (lf 15503646887) (lf 15503646887)) (node (lf 15369609413) (lf 1103463281961631756) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 7674611227969055965204) (lf 1892455) (lf 1892455))) (node (node (lf 7674638256168252833928) (lf 3441003) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130303739125901) (lf 1035953265466703896) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921925) (lf 1103490772168654896) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 8781541976481743814682) (lf 15906676941) (lf 15906676941))) (node (node (lf 10330428900450345582600) (lf 864776894657298443) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1387139475112869924) (lf 954862084565925940) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14295916739) (lf 7305604282303086018568) (lf 14295916739) (lf 14295916739)) (node (lf 2023639) (lf 7674674290458467172394) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335443) (lf 3277089) (lf 1335443) (lf 1335443)) (node (lf 105563922071696) (lf 963875882702389312) (lf 105563922071696) (lf 105563922071696)) (node (lf 11732417495893667069982) (lf 116555749523540) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12913148743045081579550) (lf 792710504392294412) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 7527046286980976582794) (lf 3162443) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15637815461) (lf 128650377510923) (lf 15637815461) (lf 15637815461)) (node (lf 14430036163) (lf 1103483073708097556) (lf 14430036163) (lf 14430036163)) (node (lf 131407143297191) (lf 8560009908611962896406) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46732801122323) (lf 3375481) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 1116978477548699676) (lf 7449468971) (lf 7449468971)) (node (lf 130305886822541) (lf 1103496271069052996) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943823) (lf 6789149506826970382372) (lf 16040943823) (lf 16040943823))) (node (node (lf 120409073868947) (lf 94565516541963) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307680295) (lf 1116991671688364084) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916693) (lf 747672309095251976) (lf 14295916693) (lf 14295916693)) (node (lf 16577847519) (lf 7453376415266868084784) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 112157702848523) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1117012562409160794) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 8781541968785162420236) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695889) (lf 3424597) (lf 1695889) (lf 1695889)) (node (lf 32438613270563) (lf 98962489376792) (lf 32438613270563) (lf 32438613270563)) (node (lf 1712325) (lf 1103509462390210586) (lf 1712325) (lf 1712325)) (node (lf 1621361844068098148) (lf 792716001950433302) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 954862087519248530) (lf 98965106622488) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11215908654132681342992) (lf 9150503889449974857772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731143) (lf 6493884492663606050824) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 8781541981979301953572) (lf 974931) (lf 974931))) (node (node (lf 88521223397517) (lf 963869285632622644) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076626847213796245654) (lf 1026920777310273590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038103) (lf 7305739390291907379208) (lf 14967038103) (lf 14967038103)) (node (lf 3260675) (lf 8781587028970692018232) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1630343) (lf 3473717) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 1035945571099918422) (lf 12148056197) (lf 12148056197)) (node (lf 55530505150531) (lf 1103463281693196296) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139264581) (lf 6125012668180596998164) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 2214731785) (lf 3318163) (lf 2214731785) (lf 2214731785)) (node (lf 8633913990596238000266) (lf 1035933474257109016) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291179273090748661770) (lf 1103496268921569316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545428901930) (lf 8560226081394077073430) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 963857191810515078) (lf 119852807421963) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959857203) (lf 819754094670823476) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632502292496) (lf 5903633718300100444168) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1108019663920054450) (lf 891803990382592038) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6375612447) (lf 918834388870463542) (lf 6375612447) (lf 6375612447)) (node (lf 106115288719541) (lf 9150611983537613340730) (lf 106115288719541) (lf 106115288719541)) (node (lf 1794139) (lf 666609714825691148) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 8191291228506517274698) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3195163) (lf 1106053) (lf 1106053)) (node (lf 35736342700049) (lf 981886979388424203) (lf 35736342700049) (lf 35736342700049)) (node (lf 12550750362) (lf 1117004865827766348) (lf 12550750362) (lf 12550750362)) (node (lf 14832853149) (lf 720652910354235404) (lf 14832853149) (lf 14832853149))) (node (node (lf 80999653353768227677749252) (lf 3547567) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637157) (lf 9329049696) (lf 11879637157) (lf 11879637157)) (node (lf 125908377247941) (lf 1103475376589717516) (lf 125908377247941) (lf 125908377247941)) (node (lf 56631493189671) (lf 7453367392674450538516) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1812127763) (lf 3162479) (lf 1812127763) (lf 1812127763)) (node (lf 792728653582860428) (lf 1117021358502264856) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495239061920104460) (lf 1103512762401538096) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1957999) (lf 7305676353091263610912) (lf 1957999) (lf 1957999))) (node (node (lf 50031738724379) (lf 85768349646859) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973740181) (lf 981883682330198068) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 6493974564656153624584) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 7674728333653995716650) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 1026926274868150283) (lf 2886000675) (lf 2886000675)) (node (lf 35738356228129) (lf 9150611997831264501844) (lf 35738356228129) (lf 35738356228129)) (node (lf 14967070927) (lf 8560081960708442816524) (lf 14967070927) (lf 14967070927))) (node (node (lf 385041) (lf 3342667) (lf 385041) (lf 385041)) (node (lf 12416589961) (lf 136347495825415) (lf 12416589961) (lf 12416589961)) (node (lf 127008023109831) (lf 1103503964429336596) (lf 127008023109831) (lf 127008023109831)) (node (lf 8781695141208057757862) (lf 7305649325995941199894) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 46732801187861) (lf 3473785) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 810742498443296812) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132620) (lf 1103509465343000646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1076488969238724782) (lf 8191120070829955956772) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 8043618171440365453450) (lf 819754097288069172) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 93696104730989123407855638) (lf 8043645207327418089526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 8191102041038283653128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1949918) (lf 1044936275599540280) (lf 1949918) (lf 1949918)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 1117004867103031372) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 125351842578528) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 5903633724897170210836) (lf 6913024035) (lf 6913024035))) (node (node (lf 1302663) (lf 3408215) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 864791188308672536) (lf 58827831894059) (lf 58827831894059)) (node (lf 15637979273) (lf 1103483074513403936) (lf 15637979273) (lf 15637979273)) (node (lf 16712016103) (lf 7674674279463350894614) (lf 16712016103) (lf 16712016103))) (node (node (lf 1237015) (lf 102258473893899) (lf 1237015) (lf 1237015)) (node (lf 11216124835161333678096) (lf 9150548925446248644652) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966989007) (lf 7674476113383164837896) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 8781415882289246978086) (lf 679987) (lf 679987))) (node (node (lf 121506840682645) (lf 98965375418420) (lf 121506840682645) (lf 121506840682645)) (node (lf 35737953558581) (lf 1026920778115612726) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976631495) (lf 7305793433487435923464) (lf 122609976631495) (lf 122609976631495)) (node (lf 3350935) (lf 909835981346619454) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188959098322862084) (lf 3408183) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8412526040113556504708) (lf 117657073221718) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505150469) (lf 1103473177297993736) (lf 55530505150469) (lf 55530505150469)) (node (lf 1603336999258325028) (lf 7453178241490100633620) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 5436088337) (lf 3391845) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 112156629106712) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206509478091) (lf 1103483074916057126) (lf 129206509478091) (lf 129206509478091)) (node (lf 130307900137643) (lf 6272631660065350516762) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 18143619768341) (lf 125353654517784) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840803) (lf 837768493180338228) (lf 3959840803) (lf 3959840803)) (node (lf 14027448525) (lf 6493929528659879837704) (lf 14027448525) (lf 14027448525)) (node (lf 2007221) (lf 7674728331454972461094) (lf 2007221) (lf 2007221))) (node (node (lf 4228112407) (lf 100064618610742) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184567) (lf 8043735284817523802176) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275530) (lf 7674512144379207122956) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211535))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 155653) (lf 155653)) (node (lf 14966595743) (lf 100064618741814) (lf 14966595743) (lf 14966595743)) (node (lf 1116998273120780468) (lf 963875879816708160) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610379350171) (lf 6789077436038792790028) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 106507) (lf 3391803) (lf 106507) (lf 106507)) (node (lf 10847144912193109417990) (lf 1117012563415990362) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953940565911115702276) (lf 1103489669972656136) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 128108474179749) (lf 7305631310497920057364) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14026940557) (lf 3408231) (lf 14026940557) (lf 14026940557)) (node (lf 1351104630041640972) (lf 116555749425176) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129207314768067) (lf 1103478677137915946) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071986469458690250) (lf 7674611231267590848538) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 31337759301641) (lf 9329049624) (lf 31337759301641) (lf 31337759301641)) (node (lf 12550856883) (lf 864790090944610356) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 8559964864919107715080) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 792726997066711082) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1138823) (lf 3375389) (lf 1138823) (lf 1138823)) (node (lf 87046201075363972919787536) (lf 918839882200645639) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356244511) (lf 9150621000632472748108) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826911) (lf 6789149493632830849036) (lf 1826911) (lf 1826911))) (node (node (lf 112710479126669) (lf 3342661) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879637129) (lf 125351842578443) (lf 11879637129) (lf 11879637129)) (node (lf 56630687883331) (lf 1103509461450686476) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777063) (lf 7674755343157132083220) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 9150395794262824747036) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 1103496270263746616) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143666995278) (lf 7453376406470775062560) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 102815008792731) (lf 864785690750451723) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002839869819446395028) (lf 8486529193584326639668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 6272631650169745866760) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130745) (lf 8560199070791429079082) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1409392645) (lf 3260711) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 1116998268757737483) (lf 15235063971) (lf 15235063971)) (node (lf 4362477601) (lf 9150566962934502342742) (lf 4362477601) (lf 4362477601)) (node (lf 6510338129) (lf 8560117989505461846028) (lf 6510338129) (lf 6510338129))) (node (node (lf 647199) (lf 3211601) (lf 647199) (lf 647199)) (node (lf 1044936280432230564) (lf 1026906483658555416) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13356277897) (lf 1103489670912180246) (lf 13356277897) (lf 13356277897)) (node (lf 62129454243941) (lf 6789149499130388987926) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 837764095133827116) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 1103512764549021776) (lf 5436465223) (lf 5436465223)) (node (lf 7584210993) (lf 7674674287159932289060) (lf 7584210993) (lf 7584210993))) (node (node (lf 15944730714125) (lf 864790093830291508) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802102669479) (lf 954863183003811894) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672278) (lf 7453250292487068925960) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 925793) (lf 7453376419664914595896) (lf 925793) (lf 925793)))) (node (node (node (lf 73735) (lf 3244337) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 1035944471588290644) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 1117021358502264928) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 7231799298206673846292) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695919) (lf 3440987) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 102261024309272) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044949476048404616) (lf 1103473179177041956) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1908965) (lf 7453376400973216923670) (lf 1908965) (lf 1908965))) (node (node (lf 84023517438318590189256710) (lf 105562444922904) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460909) (lf 1116987273641721900) (lf 12953460909) (lf 12953460909)) (node (lf 14966972615) (lf 6789068426640514777096) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 7231952430489609371686) (lf 2007219) (lf 2007219))) (node (node (lf 990879889489084556) (lf 1116991672695062580) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 66524279136281) (lf 864793390553235514) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116066455) (lf 5682263784414951669772) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 8781541999571487998020) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3227927) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 1116992772475125814) (lf 1318945) (lf 1318945)) (node (lf 32439015923739) (lf 105560633245760) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253867210) (lf 6125012663782550487052) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 1155211) (lf 3522875) (lf 1155211) (lf 1155211)) (node (lf 15503515811) (lf 126452897726560) (lf 15503515811) (lf 15503515811)) (node (lf 117111747289283) (lf 1103503963624030216) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003056068993060733092) (lf 7674584206371291693076) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11879587985) (lf 3342697) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577771) (lf 1117012562409111576) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634058123378647646346) (lf 1103483075587145776) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726117) (lf 7674728324857902694426) (lf 15906726117) (lf 15906726117))) (node (node (lf 31338296188937) (lf 810733698323546123) (lf 31338296188937) (lf 31338296188937)) (node (lf 12550824083) (lf 9150503893848021368884) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 6272586614173472079880) (lf 6107586627) (lf 6107586627)) (node (lf 16712130791) (lf 8560081977201117233194) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1204363) (lf 3490077) (lf 1204363) (lf 1204363)) (node (lf 88521290514576) (lf 954868683447631936) (lf 88521290514576) (lf 88521290514576)) (node (lf 11732417495893935570990) (lf 981901273442500692) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 105784551419033653416149022) (lf 8191120057635816423436) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 6346382602072256233604) (lf 3260743) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15637733513) (lf 126451354222603) (lf 15637733513) (lf 15637733513)) (node (lf 12027736550504384708614) (lf 1103473178103300116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 127008828350631) (lf 720658407912374294) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161240211) (lf 3506547) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 9150539909450900865052) (lf 7449485359) (lf 7449485359)) (node (lf 114912724033677) (lf 134704133701694) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943847) (lf 8191291205416773091360) (lf 16040943847) (lf 16040943847))) (node (node (lf 120409073885339) (lf 94564442800139) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638441930791) (lf 9150620987438333214772) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531270608053633044) (lf 6272640657369000624136) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 909823886718648368) (lf 2007261) (lf 2007261)))) (node (node (node (lf 4630683653) (lf 3195179) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 963882479772155980) (lf 12013887651) (lf 12013887651)) (node (lf 12953452704) (lf 9150611998930776129622) (lf 12953452704) (lf 12953452704)) (node (lf 1585320401457250336) (lf 7453376395475658784780) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1187975) (lf 3342673) (lf 1187975) (lf 1187975)) (node (lf 1044936280432214152) (lf 819754091852234776) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1908935) (lf 1103478676064174106) (lf 1908935) (lf 1908935)) (node (lf 1621357445551800420) (lf 6789167513528898502678) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 117110136283269) (lf 85771235328024) (lf 117110136283269) (lf 117110136283269)) (node (lf 62126769446959) (lf 7527136367765052981292) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989323) (lf 5903588682303826657288) (lf 6375989323) (lf 6375989323)) (node (lf 62129454063665) (lf 7453376408669798318116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1279038238836817932) (lf 954862086377865268) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 828762948696850582) (lf 963870383332311094) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14430134471) (lf 7305703361494888349704) (lf 14430134471) (lf 14430134471)) (node (lf 3187075) (lf 7674755362948341383224) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122439) (lf 3375413) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 117656804655190) (lf 12148121765) (lf 12148121765)) (node (lf 8338874188302428700867) (lf 1117019159479058534) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 8191029990041315360788) (lf 15772442787) (lf 15772442787))) (node (node (lf 2214731789) (lf 3162463) (lf 2214731789) (lf 2214731789)) (node (lf 6862972516324592599178) (lf 981890277923356696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979623499) (lf 134701180764196) (lf 58829979623499) (lf 58829979623499)) (node (lf 58830516477995) (lf 7674755344256643710998) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 118209782145171) (lf 116553869885451) (lf 118209782145171) (lf 118209782145171)) (node (lf 864788446912544912) (lf 7084369478396991160372) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 8191183122324250886182) (lf 1859795) (lf 1859795))) (node (node (lf 2214846491) (lf 864791193073483830) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023577) (lf 1035930175722487866) (lf 66524816023577) (lf 66524816023577)) (node (lf 2040023) (lf 6272559594774731063308) (lf 2040023) (lf 2040023)) (node (lf 3178765) (lf 8781560015069509140550) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548883) (lf 3408153) (lf 548883) (lf 548883)) (node (lf 53328528777241) (lf 954865381221548043) (lf 53328528777241) (lf 53328528777241)) (node (lf 102816351084699) (lf 9150539935839179931724) (lf 102816351084699) (lf 102816351084699)) (node (lf 999919527894007962) (lf 7674539165976971395084) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1155085) (lf 3277119) (lf 1155085) (lf 1155085)) (node (lf 127005875298467) (lf 128652189450336) (lf 127005875298467) (lf 127005875298467)) (node (lf 15369674949) (lf 1103464381473275916) (lf 15369674949) (lf 15369674949)) (node (lf 61029942616135) (lf 7231952420594004721684) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1204243) (lf 3457387) (lf 1204243) (lf 1204243)) (node (lf 97318390243469) (lf 125351842578456) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 1103496269726875696) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676909) (lf 8781587012478017601562) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269787) (lf 918820095219302428) (lf 1269787) (lf 1269787)) (node (lf 1387139475112869908) (lf 9150539922645040398388) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916691) (lf 7453178234893030866952) (lf 14295916691) (lf 14295916691)) (node (lf 2023607) (lf 8560118005998136262698) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1597587) (lf 3326241) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 981890277923356683) (lf 1335331) (lf 1335331)) (node (lf 11732412989545260630046) (lf 1117009263874277460) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245099727) (lf 7305703363693911605260) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 7527046286980775231620) (lf 3195211) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416491657) (lf 1117021359509012586) (lf 12416491657) (lf 12416491657)) (node (lf 15503777987) (lf 134700107022356) (lf 15503777987) (lf 15503777987)) (node (lf 135805189808295) (lf 6125057705276382412822) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 9150611967044938924060) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132676) (lf 1103509465208782916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943791) (lf 747687702258040868) (lf 16040943791) (lf 16040943791))) (node (node (lf 6862900449933387776138) (lf 1116987274648551468) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638307581975) (lf 837769592691966006) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 7305658325498614562824) (lf 117112149942421) (lf 117112149942421)) (node (lf 16510730462) (lf 7674737344151785357360) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 11074084997) (lf 3375405) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 112159515082828) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 9150621008329054142554) (lf 4765294659) (lf 4765294659)) (node (lf 6778806307) (lf 8560199054298754662412) (lf 6778806307) (lf 6778806307))) (node (node (lf 1302667) (lf 3490133) (lf 1302667) (lf 1302667)) (node (lf 58826892337187) (lf 1026919677798285336) (lf 58826892337187) (lf 58826892337187)) (node (lf 15638077637) (lf 1103472079396962336) (lf 15638077637) (lf 15638077637)) (node (lf 136904835916005) (lf 7305703369191469744150) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 954862087049461892) (lf 98965375057944) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11216124835161333678124) (lf 954857685445673004) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449862223) (lf 630578718783406088) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 6789167522324991524902) (lf 974899) (lf 974899))) (node (node (lf 121506840682651) (lf 981883680853491723) (lf 121506840682651) (lf 121506840682651)) (node (lf 1107986675685179542) (lf 1035927976699232310) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16577650887) (lf 8560117987306438590472) (lf 16577650887) (lf 16577650887)) (node (lf 3293443) (lf 8560289150480558047288) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3506485) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 1035945571368353878) (lf 15369412773) (lf 15369412773)) (node (lf 55531042021443) (lf 1103464381204840456) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 6272586620770541846548) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473609) (lf 3375457) (lf 3288473609) (lf 3288473609)) (node (lf 8633913991695749628042) (lf 105560632983576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291233317385788735498) (lf 1103509463061299236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630361895557480490) (lf 8781587010278994346006) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 963870385950048390) (lf 9060483096) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3557187619) (lf 8412535051706494795828) (lf 3557187619) (lf 3557187619)) (node (lf 12396716465226540220432) (lf 6051207670890045292552) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2040053) (lf 909818389160509478) (lf 2040053) (lf 2040053))) (node (node (lf 2080595991) (lf 954863185621057590) (lf 2080595991) (lf 2080595991)) (node (lf 12416639157) (lf 1116994970223247418) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905947) (lf 7231790286609372577804) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 8781587038866296668234) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3244315) (lf 1138821) (lf 1138821)) (node (lf 53330676293657) (lf 102263910301754) (lf 53330676293657) (lf 53330676293657)) (node (lf 102816283967642) (lf 8486529206778466173004) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832804045) (lf 7305631306099873546252) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000833945388945089052676) (lf 3178821) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508069) (lf 136347495694343) (lf 12416508069) (lf 12416508069)) (node (lf 117111747289221) (lf 1103478675124649996) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 7674728321559367811092) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10134659219) (lf 3244399) (lf 10134659219) (lf 10134659219)) (node (lf 1062946280693907620) (lf 136347495825432) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1495237412451287052) (lf 134702522941496) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929895) (lf 7305703374689027883040) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 85231410240267290920763402) (lf 1026906486276390940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 99517816152213) (lf 9150566944242804670516) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569923) (lf 6789122469836043321352) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 7453376411968333201450) (lf 2039929) (lf 2039929)))) (node (node (node (lf 872488965) (lf 3309861) (lf 872488965) (lf 872488965)) (node (lf 87650737709102135901454371) (lf 1053947873035026443) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 35738356162593) (lf 1035944470044786772) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 7231952416195958210572) (lf 14967070879) (lf 14967070879))) (node (node (lf 647185) (lf 3375437) (lf 647185) (lf 647185)) (node (lf 15637881009) (lf 136348502524016) (lf 15637881009) (lf 15637881009)) (node (lf 8486466157489704943750) (lf 1103509461987557396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076843046387410583718) (lf 7453223278585886048278) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 83417800140907063963435012) (lf 3539321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 9150395803058917769260) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 1103512763877933126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211049) (lf 8560054952304818077732) (lf 7584211049) (lf 7584211049))) (node (node (lf 8043618172539877081226) (lf 819754091852234763) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 93696104703966975552176150) (lf 864791190456238134) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 8781397851398063046664) (lf 1761367) (lf 1761367)) (node (lf 16510730462) (lf 7453367412465659838520) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 13221601413) (lf 3506477) (lf 13221601413) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 963886874261880843) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624713411) (lf 1117018059967332448) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 6124994653782087483412) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433735) (lf 3424599) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 100062001020952) (lf 58827831861283) (lf 58827831861283)) (node (lf 1908945) (lf 1103489671583268896) (lf 1908945) (lf 1908945)) (node (lf 16712016103) (lf 8560117995003019984918) (lf 16712016103) (lf 16712016103))) (node (node (lf 47830836387863) (lf 102263909990424) (lf 47830836387863) (lf 47830836387863)) (node (lf 11216124835161333661712) (lf 9150566939844758159404) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040730831) (lf 5534689829625983565832) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 6789194543922755797030) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 121506840682637) (lf 1026919677798285323) (lf 121506840682637) (lf 121506840682637)) (node (lf 31339772813337) (lf 9150611981338590085174) (lf 31339772813337) (lf 31339772813337)) (node (lf 122609976631447) (lf 8560199052099731406856) (lf 122609976631447) (lf 122609976631447)) (node (lf 3416479) (lf 936857579513495614) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188963496369373188) (lf 3473719) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1368103) (lf 1117010364392734806) (lf 1368103) (lf 1368103)) (node (lf 55531042021381) (lf 1103475376321282056) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603338648727093284) (lf 6125039689778361270292) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 5436219409) (lf 3424613) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 1026932871938015256) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 134701314981926) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962059) (lf 6789149501329412243482) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 13745439023113) (lf 126452897726488) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282405043) (lf 837768494254080052) (lf 12282405043) (lf 12282405043)) (node (lf 14027432081) (lf 6789077433839769534472) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 7453376409769309945894) (lf 2023543) (lf 2023543))) (node (node (lf 6375596055) (lf 100062001020939) (lf 6375596055) (lf 6375596055)) (node (lf 16711622839) (lf 954868680561950784) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 8191020978444014092300) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244303))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 100063074762763) (lf 10671579287) (lf 10671579287)) (node (lf 1531963) (lf 963875880890449984) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 7305586270103599759372) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 221195) (lf 3440955) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 1117012562409111563) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758931139) (lf 1103490769484300296) (lf 13758931139) (lf 13758931139)) (node (lf 130307497435301) (lf 7453205263087864905748) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10805715081) (lf 3178857) (lf 10805715081) (lf 10805715081)) (node (lf 1351106279510409228) (lf 1117009263874179096) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8043708269824413548682) (lf 1103483075184492586) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071986469458690218) (lf 792718200973688858) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 18143619751945) (lf 136348502523928) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282388643) (lf 8412580087702768582708) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 8781325793804024987656) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 7305703380186586021930) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1204359) (lf 3391773) (lf 1204359) (lf 1204359)) (node (lf 106113677910173) (lf 918839882200645643) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356211759) (lf 1117004865827897420) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034775) (lf 747674508118507532) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 112711552868493) (lf 3162439) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637815463) (lf 1117018060974129252) (lf 15637815463) (lf 15637815463)) (node (lf 56630687948871) (lf 1103464382010146836) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 8781587009179482718228) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013723795) (lf 3359091) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 7084369465202851627036) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 1103503966845255736) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666798638) (lf 7674737335355692335136) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 120407194837147) (lf 918828887084204043) (lf 120407194837147) (lf 120407194837147)) (node (lf 1098977826827436180) (lf 1026919678603984948) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 186922681647172) (lf 738665109840494600) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712016057) (lf 7305739412282139934768) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 1116998270033264704) (lf 11476983971) (lf 11476983971)) (node (lf 106115288670369) (lf 1053959967663194198) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332689952801) (lf 891789696731430924) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 647215) (lf 3244369) (lf 647215) (lf 647215)) (node (lf 1044931881714614408) (lf 1116978477548142616) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1712327) (lf 1103490770423824406) (lf 1712327) (lf 1712327)) (node (lf 66527500755045) (lf 747680005676646422) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516339626117) (lf 9060483083) (lf 99516339626117) (lf 99516339626117)) (node (lf 1071953480082866342) (lf 8633913990591875072044) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 6376005711) (lf 1103509466953613406) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 8560118002699601379364) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888187405) (lf 918833285130780683) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802102669463) (lf 9150539923744552026166) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104419007622332438) (lf 8560054936911655288840) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 925761) (lf 7674737348549831868472) (lf 925761) (lf 925761)))) (node (node (node (lf 188423) (lf 3260721) (lf 188423) (lf 188423)) (node (lf 15369281699) (lf 116555749425163) (lf 15369281699) (lf 15369281699)) (node (lf 15235342531) (lf 136347495825504) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 7305586274501646270484) (lf 15504007363) (lf 15504007363))) (node (node (lf 7600842271574581133446) (lf 3473755) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129204361732267) (lf 1116994970222805016) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 1103475378200330276) (lf 1663051) (lf 1663051)) (node (lf 2040041) (lf 7674737329858134196246) (lf 2040041) (lf 2040041))) (node (node (lf 84023517546408279848181766) (lf 112155286503435) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879686289) (lf 9150611975841031946284) (lf 11879686289) (lf 11879686289)) (node (lf 16040714439) (lf 666607515802435592) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 7305739406784581795878) (lf 2023651) (lf 2023651))) (node (node (lf 990878240020267148) (lf 1116991671687872523) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953542169) (lf 8043744288718243676218) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 5903624713299868942348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260681) (lf 7674755369545411149892) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286731) (lf 3277079) (lf 286731) (lf 286731)) (node (lf 18144022470681) (lf 864793392096739386) (lf 18144022470681) (lf 18144022470681)) (node (lf 1414164371814629418) (lf 1116998268757999680) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 999920078253867162) (lf 6272586616372495335436) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1269899) (lf 3162431) (lf 1269899) (lf 1269899)) (node (lf 12282355879) (lf 126450683084811) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182403) (lf 1103509461182251016) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 6789149498030877360148) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14027071633) (lf 3359083) (lf 14027071633) (lf 14027071633)) (node (lf 95119232770189) (lf 7516979224) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478159274122) (lf 134701986070576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726093) (lf 7453376403172240179226) (lf 15906726093) (lf 15906726093))) (node (node (lf 10330428900450345598996) (lf 810733704162213916) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 6863008549520194945170) (lf 954862083492184116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430150867) (lf 6493947543058389352456) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 8781442906086034505770) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335435) (lf 3178785) (lf 1335435) (lf 1335435)) (node (lf 105563922088092) (lf 963875882433953856) (lf 105563922088092) (lf 105563922088092)) (node (lf 11732417495893935570974) (lf 9150566961834990714964) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 12913153249393756454942) (lf 8560054939110678544396) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 7526974222789667537028) (lf 3293511) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416589989) (lf 1117019160485757030) (lf 12416589989) (lf 12416589989)) (node (lf 12027736550504854511622) (lf 1103475377126588436) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 135805726941383) (lf 7305631311597431685142) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7748434236364146507923) (lf 3539315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 9150548916650155622428) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301325) (lf 134705744511038) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407411994831) (lf 8560226086891635212320) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 102815008776339) (lf 1026915282369413164) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930775) (lf 1053941276368257076) (lf 34638441930775) (lf 34638441930775)) (node (lf 186922681532436) (lf 6494001586253917896712) (lf 186922681532436) (lf 186922681532436)) (node (lf 1941725) (lf 936845484885524528) (lf 1941725) (lf 1941725)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 1053954470104891403) (lf 15235113123) (lf 15235113123)) (node (lf 106115221553312) (lf 1117010363386036310) (lf 106115221553312) (lf 106115221553312)) (node (lf 1859683) (lf 7674737324360576057356) (lf 1859683) (lf 1859683))) (node (node (lf 1302673) (lf 3375445) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 864790088797028376) (lf 1400875) (lf 1400875)) (node (lf 1630345) (lf 1103483074110750746) (lf 1630345) (lf 1630345)) (node (lf 1621361843598311524) (lf 7305676347593705472022) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 810733704834072708) (lf 94560952975371) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 62126769446957) (lf 918828888426643500) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731147) (lf 6124949611188743929864) (lf 7449731147) (lf 7449731147)) (node (lf 7583965233) (lf 7674737337554715590692) (lf 7583965233) (lf 7583965233))) (node (node (lf 1279039888305586188) (lf 963869285364187188) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1107986675685277862) (lf 9150548930943806783542) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14430134423) (lf 7453277314084833198088) (lf 14430134423) (lf 14430134423)) (node (lf 3195139) (lf 8560199078488010473528) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1237127) (lf 3391797) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 117654187327499) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 1117021358502314090) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 8559964871516177481748) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 3288473613) (lf 3244383) (lf 3288473613) (lf 3288473613)) (node (lf 8633859947400709554314) (lf 105559559241752) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033081278531) (lf 1103489671851704356) (lf 50033081278531) (lf 50033081278531)) (node (lf 1630363545429098570) (lf 8191264178321450680342) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 118209782210711) (lf 116557561364504) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466419) (lf 7822239241346715402292) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 8559955857719852957704) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859763) (lf 8560118003799113007142) (lf 1859763) (lf 1859763))) (node (node (lf 2214846487) (lf 864791188308672523) (lf 2214846487) (lf 2214846487)) (node (lf 11511056563710617616408) (lf 102262098362426) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2040021) (lf 6493920523659648335884) (lf 2040021) (lf 2040021)) (node (lf 3195149) (lf 8781587036667273412678) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548899) (lf 3490073) (lf 548899) (lf 548899)) (node (lf 53328528777233) (lf 954865384912748602) (lf 53328528777233) (lf 53328528777233)) (node (lf 12550815914) (lf 9150548943038434689100) (lf 12550815914) (lf 12550815914)) (node (lf 14832853205) (lf 8781343810401557757964) (lf 14832853205) (lf 14832853205))) (node (node (lf 42333143932933) (lf 3309887) (lf 42333143932933) (lf 42333143932933)) (node (lf 127005875364007) (lf 9060614240) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295801989) (lf 1103472078054785036) (lf 14295801989) (lf 14295801989)) (node (lf 61029942616103) (lf 7305739396888977145876) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1543675923) (lf 3506539) (lf 1543675923) (lf 1543675923)) (node (lf 130304007577741) (lf 1117018059967332376) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 1103503966308384816) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 6789149504627947126816) (lf 15906480301) (lf 15906480301))) (node (node (lf 32437673631771) (lf 954848892238331932) (lf 32437673631771) (lf 32437673631771)) (node (lf 1387137825643986964) (lf 963869282746941492) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698602707) (lf 6125039683181291503624) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 891806189405847594) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597603) (lf 3522851) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 105562176749632) (lf 2617548835) (lf 2617548835)) (node (lf 1581121) (lf 8486529211176512684116) (lf 1581121) (lf 1581121)) (node (lf 14967070935) (lf 7453277316283856453644) (lf 14967070935) (lf 14967070935))) (node (node (lf 139275) (lf 3244363) (lf 139275) (lf 139275)) (node (lf 15637880997) (lf 1117021358502264843) (lf 15637880997) (lf 15637880997)) (node (lf 15503843527) (lf 1103490770289606676) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266394310) (lf 6789140491931134230550) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 46731190542357) (lf 3424633) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 9150620974244193681436) (lf 7449468967) (lf 7449468967)) (node (lf 8117504253868195217548) (lf 1103492972668338246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 7674593222366639472676) (lf 16040911055) (lf 16040911055))) (node (node (lf 8043492070650799079562) (lf 1116987273641295883) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 65425170161703) (lf 9150422830154240180278) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832803989) (lf 7453232278088559411208) (lf 14832803989) (lf 14832803989)) (node (lf 2015470) (lf 8781541988576371720240) (lf 2015470) (lf 2015470)))) (node (node (node (lf 13221568645) (lf 3391789) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 1117004866834595916) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033730115) (lf 9150639022727563657306) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 8191291194421656813580) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433739) (lf 3539285) (lf 1433739) (lf 1433739)) (node (lf 58827831877675) (lf 98963563118616) (lf 58827831877675) (lf 58827831877675)) (node (lf 1908933) (lf 1103473178908606496) (lf 1908933) (lf 1908933)) (node (lf 15638257893) (lf 7674638250666331865110) (lf 15638257893) (lf 15638257893))) (node (node (lf 7822230220957683957892) (lf 100064618266648) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124826914795126800) (lf 9150539918246993887276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448523) (lf 7305541231908302716936) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 765703200279183398) (lf 811091) (lf 811091))) (node (node (lf 86322065875085) (lf 98965106982964) (lf 86322065875085) (lf 86322065875085)) (node (lf 1107986125593821334) (lf 100063075106870) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14430036119) (lf 891787497708175368) (lf 14430036119) (lf 14430036119)) (node (lf 3318163) (lf 8781695115361749106744) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 3522869) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 117656804786262) (lf 15369281669) (lf 15369281669)) (node (lf 55531042086981) (lf 1103469878763061256) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339076) (lf 693635710636474388) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 5435957257) (lf 3514795) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 1116998268757737496) (lf 1417261) (lf 1417261)) (node (lf 113813212455107) (lf 1103512761596231716) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407546245323) (lf 6272613645666841002010) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 963870386419851398) (lf 6442647563) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3959873587) (lf 819754095744565300) (lf 3959873587) (lf 3959873587)) (node (lf 12396716473473078771728) (lf 6124994647185017716744) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007269) (lf 936839987327385638) (lf 2007269) (lf 2007269))) (node (node (lf 4228112411) (lf 954863182198259723) (lf 4228112411) (lf 4228112411)) (node (lf 136901614297269) (lf 9150503900445091135552) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232909840411) (lf 7305577262904345001996) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 102262098051083) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 102816283967642) (lf 1026932872743518284) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832803997) (lf 7453205258689818394636) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11208532105) (lf 136348502524000) (lf 11208532105) (lf 11208532105)) (node (lf 125908377182341) (lf 1103483073171226636) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798886) (lf 7453376399873705295892) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403094675) (lf 3260783) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693907596) (lf 774704904257503260) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724082885) (lf 1103489673193881656) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929871) (lf 7305739403486046912544) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 85232590831888008332066826) (lf 85769423388683) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101716973625493) (lf 1053941275965521972) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569875) (lf 720650711330979848) (lf 14698569875) (lf 14698569875)) (node (lf 8121147497) (lf 7674737340853250474026) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 105560632983559) (lf 11208532131) (lf 11208532131)) (node (lf 4362592305) (lf 9150621005030519259220) (lf 4362592305) (lf 4362592305)) (node (lf 14967038159) (lf 7305739392490930634764) (lf 14967038159) (lf 14967038159))) (node (node (lf 385035) (lf 3457357) (lf 385035) (lf 385035)) (node (lf 15637815433) (lf 136347495825419) (lf 15637815433) (lf 15637815433)) (node (lf 14027382981) (lf 1103472078725873686) (lf 14027382981) (lf 14027382981)) (node (lf 9076870068535266164902) (lf 7674584207470803320854) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 7896026213243641315372) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898083468) (lf 1103496271471706186) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856913489) (lf 8781415881189735350308) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1286173) (lf 819754097556504628) (lf 1286173) (lf 1286173)) (node (lf 101717107957927) (lf 864791191529979958) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641470535) (lf 6494019600652427411464) (lf 52232641470535) (lf 52232641470535)) (node (lf 991345) (lf 7674728341350577111096) (lf 991345) (lf 991345)))) (node (node (node (lf 11074183301) (lf 3522861) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 981901273039798283) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161584323) (lf 126451354222688) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 6272568606372032331796) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695879) (lf 3490135) (lf 1695879) (lf 1695879)) (node (lf 90067113590792198824411146) (lf 1026920777309929496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712265) (lf 1103490771094913056) (lf 1712265) (lf 1712265)) (node (lf 1908967) (lf 891795194289569814) (lf 1908967) (lf 1908967))) (node (node (lf 47832447000599) (lf 105557411430407) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702701) (lf 1035922479141093420) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 5682263782215928414216) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 7305703377987562766374) (lf 2023669) (lf 2023669))) (node (node (lf 121506572181645) (lf 98965107114036) (lf 121506572181645) (lf 121506572181645)) (node (lf 66524279136309) (lf 9150639002936354357302) (lf 66524279136309) (lf 66524279136309)) (node (lf 118211661586583) (lf 8191291192222633558024) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 1071965570347876414) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188963496839159814) (lf 3277113) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10846928735012479320070) (lf 1117010363385823243) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953868503918561476612) (lf 1103478674856214536) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 130307497681061) (lf 6272613642368306118676) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 9731940489) (lf 3457381) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 112157702848536) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314784459) (lf 1103489671985922086) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 747682204699901978) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 31337759301653) (lf 126453166161944) (lf 31337759301653) (lf 31337759301653)) (node (lf 12550840499) (lf 7527136372163099492404) (lf 12550840499) (lf 12550840499)) (node (lf 114912791199888) (lf 675614715057192968) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121147495) (lf 8781541983078813581350) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375858207) (lf 1026920779927552054) (lf 6375858207) (lf 6375858207)) (node (lf 12953526453) (lf 954868681635692608) (lf 12953526453) (lf 12953526453)) (node (lf 1558297154224209946) (lf 8559955859918876213260) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p37078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ea40cc93f1031452e04280ef05fe011c04d5149806a12828a3c08f041244fa8a2c20301cd450e01b84a0a19b15a4891506ba19a0b8a804c09120110326064874720d50a0603482808fff1ffc064514182221564073513f822244f62ad80e6a277425404f513986c6039a86bd0d7112520264908808a26f019484851358e8e15d2892c073224944ce21e821ea2630224860512f914e1f82482c929120944b63228576a21b1164886509ba1360322895c32f20e144a645488b5928222d2893c0910676039a285c0930a1544962eb81728ff3019406487f9127e1f8403d800720e54276086822c9157032484e81648ffb03243fc87fd127e24c43f088ab00f20024254511f81921fe43fe893f12621f84455911f0951143e049850ea24701c419e80e6a23707dc043911aa243019488fc00900f544761da907ea237046c1da90c0805700ac2875119807a027a88bc0f50a961f4288ac54300ca116425547e580ca12aa21fc7e51262219421f5113918615d221fc43f06b500ae01580e69007200c064511181921fe449f87e100f5443e032818102c9443637584f4a217191c8095109a18a231a3e8c0650fa1441e17c8352a1bf060486f51058ff20322835d06b06b541ce8398280a1df43bc0644929928624a43ae501d80be407287cc06521f1440e205842aa203431443250ffa0d201fa87ec0f321f7019403f50f9808201da87bc18101e60ca483f50f580ca010c03c50f3887a0d6a878c6470aed41fe03290a911e6211c13f8013000e41fa854c0650fd22044854509ba1360a12877c7ff112b248444a50838192420c11250858032032484287ce90a723cc42950ed80de082c2e98172914324c445048b1913222c2875c8f31041425684a80c88ff71fec064508788160324843819ca02703242bb90130ff1201601f806501e6070403c8805027943a6863821ea1cf0194075809b00f2439686287f085bf102c16f50e38b0e189c2fe50e181120b7a442c9431109437e03280f303de087c0b190a11061437646688990fed436e42988f30fe942f60468103062a42f249bc939126d200640080c891a3250c46850d986e60e5286bc931108641c286ac29b079d434e1b98392a1a31144833c10120cd201640289410fc5433e2ae80e6907f03fc41f50cd81924214426484b927e212a865c23b0d3a0a1a864c9311085431e41890c592621f92861c181043d430603380c9213a05a2441c945110542fe42690a506ad1fbe4a087eea0db41b41ab50778cf223e63ae907711f142f602d80aca1772504426509ba136210a857c069215d42e60f681c3216f032404e90958ff224fc3f6483f811a014405647db80a2014c0f347d7916203243ed88028f9b20fc42387cd0fae1f844579094a16b1ff406447d181921fe43fe87cd0fa21f844559095a12a01ea859c931115542c642388f3115d42be11d8280a15b11642e184b0a157043c118480d80ce03d40c280c90ff21ff43e687d10fc22034854c077000a058a84bd0970191429e04d83530fde42964a08862a147024c2ab80e6a133426406450a19262203284fc0f9088641ba84ec80d213724c43fe50998ffe40940b1509790020d64434c7d710d1425600484aaa0cf02340ec9066901724fc405509380ce01040798181212301dc834c0c920d21f8240fc921103d41ee83d883ea11f07d40b1508d88860d4a845c93f107d206e4a0881a914f24fc45350898192421e40d908592821fea841d069105d06e604781b8a10304740b8480f901e2484422507f82c601dc83ec80b20f724fc3f050799282201283bc945124d407e049901ea0eb1f5c423491192862442839c84701921f5c40041bd811e06f2838c23b04fd06f609281bca0df0d4c836c0c920d72184834c93f0ff1419e02c80aca0cb16e40aa506384ea307a82cc08f0379092e82c8882849309241258772a07b188481e5061814a14fa82fc19b0391417649a886f928621ba82dc245007121e64a28878a0b3251443650578b0a16a21ddc15f077524ae495875ca0ab20a4469c93911a5238647089451049238e3c587b6902f057c3eec5fd11c61f7446d85c48fbf1f7c40b5053919e41464a288e0a09f17f4826c75d11ca24e4495504b919e23664a288d8a093106420d838b05dd411e1ca904590ea1f7c46a85a8a0870e54820c82910e324e4438503f849e0d0c177503d845202940f2503b8f12057c2e250398ec2402a81bc34105dd40d630e8713093614d2819c47f0032227449f87caa063090c120841c98471594611502f8bc6176c097502d889208ba808c39d0242053a612c4632021308e2e890189843024c2af84630a1d307e3bd83ff0741307660e8c1f0d8a1b2c6124c1f984e1b1c6114c1d9842307c3648c1ca057001c000832905020d5c41f893f10c1223e49f888ea053034c071822ca04f22b4812c921101d408e1bf83a0a043036406f8038848b090c1228772a03f1584287501d873e053a2d0c1230b41406e2ad9019840a190a80bc793189523b649f88ec846704740a8422f8466033c11750158ae6229c809c93f11854046049855f0a0d403e102822ca01b09e41358038a01718843d8500986860bc2803c24705d9401627686f291f7250c47d500389da1802800c6b31ff53ffe09681b69ffb164c2ca80389ff7091c1a082989ff3189c7fbc5870bf5) (ReplayFast.packedGroup 6 0x165c3065203840e04940da4fff8c123ffa900c64323ff1e4c3db51fd875e058a8fdc20702e147e621e81f100ed47de0fd83b502c547d608f820103a206d28a8c0f10092146404f50bf8e1a45427f9c2f9047242fa336d1ef03b208ba335c66d0cd53fa67f985470aa23fa27f9cff30a8a3faa8f9c0350242048c25e91f18d521abc3b950eb865e08ec20590eb05c547be223810d20ce076402c8317062a02bc8d691ed8c3a47ae3bc87b0a3d31ec418b836ca3cf187c3d8446787820f1c232c46708ca1dca8f2c089066220f44018017210f22c4254506b81120cc4843483d81120cc4205906a8fab20f43ea51e3a0f60a028f0c04100f9477e0aa861f03c945d618b9174a3bb245447285faa3b710ec03b51d98bae05d28ebc23721f2475683d827ea347468c14151d386fa0e828e8d1530601473e2b284bca39b070c10f51cb8a8e23da8e4c02d02e1471e3e28ac0a38b00f428c80792387439404e51c1841605c28dfc33f06d946f632f8688a3770d9441f514580de45128dcc0e1045546de328867aa36b03ac01e8078a3670ccc85a51b1881607dc0ce51afa18a01f28d6c15102b204841d051ab88aa12a28d4c5bd02e5469e1408017095546961d58284a34742c425750c7a18e0882207c373081d468628c809ca33f1f2410f519d8fc201ea297c10503be14bc057519b8eea1ec28ccc5c302d1444e47b9112a32f00cc13d519591e61c9a8c9c5d302ed202640487d2a3231c2432f866d04f5463e22d84bca31b1f8487d518b8b7a1a4c25e5189880e06728c3c24504f5461603d9183a0f644aa8c0c04100f545fe34282caa2fb1dec3ba8404a2f71f6443650f38d3243cc85751798d3245de22a84aaa2eb14c405851738f261ed28b8c3e915ad45be2b380e6a17f0c9c85f82e0a2db230c2b9503989261c4c81c8688a2d7431403c516983da070401f8076a2cf041429680b0a2cb431487d51638e220c7a8b0d10d10c9457e83e807888c3026c88687f088bf118422f87728633016c18c85330161457618c87b0a28307e447b513b80f241f4847513590f221b288dc0f5064e010417c823905c2443442750a781de011c17f90a6a2330f540b950e7a1ce1f8280ec11d2039445e0c0908ea21f4414142510da18a01ea882d0750fd201ea1eac79b079d0f361e6876b07a943de14290f3a16212aa878c86121cf223c219407f80ca01fa853c085214d432e042913aa0e701a4839509b80d2426a85cc0ed217142b607e9134a127022c88b47cd80d61f32816c1ef2125210e034884285bf022416f494581ee15ca4a1c54721e1250619590f2927f022c88649398aaa18ca498c335223524be03590ca925b1534856480582322012495c08521cd249e310902c924b01cc8a0492383de443a490c1ef21ed1f962a287e49237021488c407b80ca01ea03ec06500f901e60328078833b021c0ce427f80d209fa04fc085013d0b8604482e0833f021c0cf41a3810e068a256c06b095912ae03584aa8137021404d44f3811613ca254c06b095112c603584b0895f01ac25741a1810e0682141c06905050a1e0348286850b01a4142416980ce05a20b2c06702c9059e033816682c7019c0b144f1811613c204ec0850139028604280a085c7022417144f5811613d248ac9391255237649c88dc91fb24e447e48579286215a413c943104d24264988908907724c441d48079262201a47bc93f22091f2e49f87ca916724fc48d489b927e22ca11ec89b0479223644d888c90ef226c43b485f9136217a474c8f711d1237e47b88de91ab23dc46a48c191ee2302416c8f71059243e4928914917f249445f48ff924a23fa3ecc9450fb124364a2890e9133226448648cd91322332452c899114923ce4798922921723cc485488191e6220241ec8f3107923c649088f090ff248443f4833924220ca3e7c9410f9d227e4a0889e9073250441c475d925e1d7241bc92d0eb91f66493875c847b20dc11e40198fb200623eac7d500311f4e3e980188f9f1f3c00c47cb8f96006203bc0f300ca01da8adc40b03ee0cc4215515780ca07b407a8187007e070403b512b80d244aa847c11b00ce423a874c1ed22ad40fe048903ea06f024481b501180be4042283c0930a0d02d604680b481630234058468b8eee1a2a1d2c77b07490e9e3bd83a6a00301c4800450981261422286c0930a190a66038829885eb024417a42ed81220bb2177c09105dd0bc604882f0a00f024480342f381220bca0b8c06f02e105de037817682f301bc0bc40af811a02ba056c08d015902ce04680b282eb01bc0ba417380de05ca344c7770d111a463bb86908d1b1ddc346468f8eee1a3a2ddc7790b750e8e3bd83a287531dec1d443a18ef60e823d4c7750f513ffe0478ffe836f023c0db41b5811e06d20ddc08f0375408e3bd90229ff701c47fd4077a1d201da8acc203210301bc8405157810e04640e0819c8cd719ac01c51558e1e1ec28a9c87310b7249442d51518cbe1c228a7c7130f61440e037820302e1387e70f81c3038237e270fce1f038a3a1a852c32b01f210f41a9484da14a2132877c7170a6901fe07a807ea1d721344a088910861435e31590ef086912f603984bc912f23cc44b507f866a01a40fb90d72205211e8758846a0e30ec483f4843866a07dc2059071086a210c4988892a29b1da43dc48bb9132)) (q (ReplayFast.packedGroup 6 0x2729bbd36d00e601c40378181030e397473386991cdd4db69b68974a6eb06040c38e6a945f29b410e8a2e941f186c3d84961945e25844e08a0f26e704e49ae9371a5c643629b7c07100de0e141eb496b92d6298410e8a28a6db1f244b0504b8b8a412c2d3536b80e201bc1be83d2a6d329b43e48a2ea6cf27ec3e489eca6cb197435e48f591b223d29b1c07100de0f329b0c1351cb14d7e2c1935d209640ea9aec13924e1098611b88a9115e20e483a890b04c20a0c1ef86cea6b71f9c45684a9001201e29acc7010e061ada90bc1f1242d4d5e3558772a6ab0ca48395071830a41c29a9c7cd05014d4659182f4a69f081c892534d846e4d2e19b8280a69315cc9a3d10d118d4d1645088b6a687149c9a0c45d0a0d4a6e3ca87b69043102c17d8821033a0014009929a9043208440f88530fe60b7c003809aa67f10e41ad533d8bee068a99dc1ff067210d294dc32725354ce60fa811b02d14cde03381fd10014cd608081d301594cce2358772a663182c612532f865e0a1a996c0610b7212822efc1290bbe05e2995c1d702b140f60fd81689723158c37e846b0a112cae8028b03921e239a474c90d10d91d4e3bf87810f061df43a987510f821efc3e18b03122e23a454d8a9718be2f5c6248c0d2632189431b86410c7e1edc62887390e5a17f42fd80e718c606542768c19207a2cc40cd8bef16470e1420c4b0395362a5c62f8bd71892303498c86370c8218fc3db8c510e361ce439680e718c61bbc37884ed059e30640538b6305ae49dc5f7467390da21dc3ec893d0ce61e8a562cb2316062b1409c8b2a960704d409d8b0296472b54591813717214ca60378173005a039a993c3770336413a992c5fd11c323840e553238f221ed2990c58f263f1e6c3b9531d8ca619da98dc7530eaa411a98cc7950f714c2e32e930aa4d7194c93586eea62f1c7432b86eea62b1c5c055831ea627122c24c8038a293007c8a4531180ba02d2933c6530cf2240e9338902a61f0234048836504da0c6a8f1d1e300f54c3646788d90b894c1696793051ded4c2e36b8688a613024c047861b0c214c1e3c687a8a60b4bec981c78b0dce1ea2980c83711aa169a97fc6210a754bf610681c8a5f7100c9678ef6a5f31c6c3db52f78cf24bd647f8872a5e709c418d52f186e204d41ca52ef86e20e52976c72911e62002975c86f21a539d632986789c33024473a8e190386071473f4e199cea02340488ded03823862974c65305ae1bc2970c4ed0bf52736049808f0c2e4b824cbc997139a255409d896e939b04dc09a89cc932f25344c78139132d396672c8de30386396a1ddc78907754b9e2c28139208d4b961ca92e390ee235a8efc08d005a007404791df03c14b862c88612a5bf1ebc0f251c981aa472296ec6250f714b6e046809106ca0c7a8e3c2d708261bc448788889def471c5514e75811a02440478e0f1dee071c73a52d9921e1bc290ec54b24394b5e31b8614952b1f0454a52cf8f821efc54d4e1ba59e3a0c0e28e1aa5ab024c04785970c254b4e01e807921ca246a968c7c113b528763e48a1c9c2b071c0e08e14a59f07040e18df28faf1f5c25452cda1ea41f40b152cb80ba02c2964c24d049e1dca963c089064e2002962c1110afd4b0e03482370f954b06284850f0c3249ba95fc08b0a9a23da95ec33503fe42d26a6c0ef01f2353212ec23704b94aee02c92b982060c2c05852b7821a4ad610280e6a5670cec18492b184820bb2957c59724a94ab6329867aa5573fec16352a98a2a144c6fa520ba41612a2953c10f020237ea952c545243212ba7f9c6eb1fe54a8e01e851501394a8634e84aea53f17dc278529b85f64a6a94ec05f02a94a6e04d90db21c14a663598298a52f207c3f9809ca52b07d408d819ca52717ac0aa5291a21215d28b5d16b0fe14a3e08b811b1bc94a36298857ea5171f3c3f148ab80ce22aa944c06300714a1e3cc8772814f0da438b80a7063d4a161938353109a4382941c32704720be417052818aa61a54255527f8e8e0d6a93ec207024a05e293dc31724f3040c05841db8896076c3d85277870a105a93ac621015607a2939c6510cf149c62c185a8a0ef194483b526f8b2e183a0acc11f0369054e0ac801f02a549b6082857ea4d719dc47e8912a4d30414058526790ee0e4a932c37f0839498e46888fb0cee1d5c2d352618b2216ea92fc27507510e961be83a4a4bb126c347525b8496436292cc65f0e09495e30d9255835a183a929c087011648a42c2925191ca234c2d4524f8902493644f88c4a49705242dd52498cc6198401c52478b221832556c14b074d2a3e5568a8ea48b04ec0e65243841a072a920c85f060948fe1748706a47b197c345523b86e6104a556c7c5155948e612082eea46f022c0429230a46b022c044922ca4670d9422452318ae2146a917c087010a08640e5522d8ca61bd2915c4030f5148a62c28600a44f01a445790b320ea42d40078280a44b023408080e6920b1864309469f920a1a7a911c05d015d48862058434a43f1fbc4544e3981ee03ac07a8e38a43b116490dc4ab243344bc03d513d840a043c89e492d80ce170c496902702d1485e195843d08554856021921381ea01ea908c6650e09483e195843d1002225c215520d808612ac905d12f00f1482602880aea40f0cfc2ae873aa40b049488146358c6a) (q (ReplayFast.packedGroup 6 0x1b743a2808b0112217c91a86f3262e1bd438d8a8f0c9e253c3c8871513561b543d486b90d6e130414e868c90bf1b7448b88c10f7e48dc3a2885f1542022c04289171182147491b89a7951611dc2f78a6290bf1c544d647458116021404487450de6246448b885f11824f2c1814745810a02244d387450605269e045808510ba23043a1851a8dbb1b743898a530f7e1f1c52c8a270dc639a236ec6dd154a253e3e28a8a8dbb021404486dd129e294c3878ab3136648d412d92411231253e38b8a528dbb1b744a787110e2e293c91a891311a6269c3df8a58934f17b452585ef14924d744b346dd810a022412d830510b22154438890d246a26c43ac865107262a3c3df83d90dba269a4d8c089010a096c1828855121a48d442c88fd0cf21b0c36286cb151e269c3c687a90f8e100c51e49a7956e1c3c52c494f934e1c3c4d892351226234c4a789ab8f7e26da4d4c385079d253e2f789a90bda26ac9ae894e947b28f43878a26a79b100c36ec6dd1d5527669e489d8a7971d3c28d53c98f8a27823fec7fd0006004490553c791ee004425453c58ede1af29e1c65f0e1a1a2a9e0c18114854efe1bf8418a77b041405953bb85f242929dcc56306861c0439d535394ca4d4a997c23b265d4ede31b926ea76b017c0ab492b807a24aa9d9c237066a09fa904c0ff24114ec62c8860ea75f19a401c53ad88ae144c2785037848e40da9d5c335075a426a9c5c18d27154ea602786750901476e0f891daa74f08fc14c53a585d20c72809c32b01fa1d3480953a3810e046c0fa9084a74342cc254534b8d3a4d2a9cfc62103d120ee3f8883b04bd4e7630e85baa737074c05753998b0a169a9cbc84105014e562f98642a71b0af49c653938c1606da9c8c1ef01f222aa963d0e110a64b1a714c085011638a29c7c1fd0b86059212ec2ff046e0ca4853938f086e1fc441d90c904ba09fc1c883ab08094e3e17f809aa71b0abc345538b81e601e277ccef9146d4e1e0e39386a713022411d87cea70f03b404e53858d124e0e3b685baa70301cc03887970d7924861da8920a6ff1f8403c537d85fe027a49dc93b26d14dee1d5909aa6df08dc13f536d80e601bc3b687670bcd4da63a987a2a61b144448d521b847641ca857c32f215d447639687b6a1731ddc389900a9df31f0c54f4a97953e1efc54b4eaf915a42cc81290b5001a0592756c65d0d153aa604390b89ccb22d44204a43866a447235fc86f07311aee35f87670d7528be38b87b093eb004425849ed9f220bec7d349cf939e3be40e28e1c939f071c0e08e10936b202c0b144ff89fe1c124b5c7c1130d258611b935491eb116427848df936a279412d8aa68f9b1f043e48a4282ff036c066823102fd16ae37385ed0b551e9e1fe87a68b5717bc2d5936d0c9a057c46f818501b64a4c0668231004e006c3e688f526fa27d247ac7c913da1e3c1fb936f12c11f36013801b26fa27ea326d29326d116ae46f80db252603349b682310c9a15b4039806d11ea1f340c385ef09ca25ac2378a2f0f12160c98685aa8f9b03dc039807100de3acc7578ea90a8a1a643e68a65139e0a02532c017000e486a47ac64d11be03dc06d9293019a4db4118807300e201bc47a8eb31d5e3aa42a286990f9a0a144e7c3351d5923d606d80cd139d237e06d9293019a4db4118864d0ada01cc037806d11ea35cc3c58a2f0f5217bc272896b08de160c9bd806f00da36140398d8100e235dc34c83ab0f1229942e286bd11be193c41b83b31afd23d606d9293019a4db4118807100da23d40af8a2f1cca365a47ac0db252603349b68231004e006c9bf878b0f5210041fe89bb0bde27d40aa88f4a6ff036c94980cd26da273e11880270036273c2f7937d87ee05541fe817ea6f70ff44e7536da5264db29bcc04300f24dde2409375913e1f8a0bfc06f00da05fa9b5c7e1114e12a29b3d21f01394a4e3738e68a41b2334825c57314e71f142ba4a6594022994539858302be412a8bdc78f07f61ea2755c78b0f5139b638a87b09cd31e2c91543f78f1e0fdc9b54e6188aa48326bed17b0725358e4819272831344041ab417f831605fc0c48d65030635720c4c06f00da0624514c17b1af905fe037818b00da35cc6b0817f1b39062e0c5818d0302061c730418b83163a040c28e5a831705f40c58eaa93830a1c40781688f4f1e3c3d4464d8f164c0c3d3922b0c9a4db2014c01b00521c4c38b827a8c9b1934514930307fa1e2c3d3922b0802273c4e0821d13ae358c2f78e689ac701c4037806d004e006c6bb817b02be358c9498a6c93834c0c200878b0f4e48ac4e083fd0c9a273c514807100da009c00d85ef02aa25ac09c8d631cd301bc0368027003605544b581391aba0ed46b349cf93f608744f6464d9452036c066878b26061e9c915823107fa100473485ed0bde19344e74e6980da01c46cb806f1ae6255c732c3b51b3d28a6981878b0f4e48ac9b693030f4e10043c5922b07fa17bc73289cf0bda19324e7ca610f9228a2326c0270036055406d80cd0462193447ac1391cd119364e789d71376160c32688f5207539a6038806f1cb639f474183b526cd3996013801b260610042f7815501b603343c587a7245608c406f807300de03cc2f6937726da06040c393751cce39b4269857f0c8639942888043243a01ec73487e30c1614943f78de31cb2) (ReplayFast.packedGroup 6 0x502e01982eea8131d7c3b086b6a80f170c6fe53eb921622ba480d3eb120150163c783fb079d500e1b887870fb150061b88392a7ff1e649f752fd905a4bf29fed03713514b96972935ca7f7240c33d53f987b21b0c3d453f786e20f7c1c9533388d24cca9fac39527d621d29f9c79913514fc602d80aea7df0a4c35e53ed84e20c729f5c8d50b5d19be235866ea7d31dac20c53e78aae14229f2c7970d6d4f8e231855f0a1126b64d687b8a7c304ec9295055a0aa49c29efc7930ee54f7628785570a7d492e30e849d24954f6e1fc83cca7b3047c0a753d7a7aa1f143df8c34a7ab30cc3e08c40981b30343e387c327a71f246334c0da7a61f043df8c0ca7a7304c3e28c0ea7a300d40118154a79f00cc82c53cb82620e529d6c57d01cd4e961b28322a71311ac28753878f2a1ef29bec24b081d1b063c886c0a6b711ac22e8688a69f124c98553498cba1b6435b533f840e04940db533d926a21bc46883950eb616a2829cff920a649c2990c2710d214af61b2827106454abe3c391a0a54b0b2c18482c8a543244c4388398a5331afc49a459b8b361dca946c5852452414c2d3527f81fa444a939c75f0f61497e15b8448a4b348ec12590d2a4ab245448986f4a4434884920c7c70f922e82910cb8523fb1f145c451fb89261a3a8f9c3db25dd476e59c813b188147164388394a343245448951758402039a8b4c7bf18c54576123834105e942b63dd87b90f224ee2846c78b0f7141ae106844c9ac71b146b1503f81ee4d22410c32b1041401e0fb906a907b07dc41e4fff831a476a79dc0f726b53ce6195933e9e0703f493f4efb80d24af272bc0f72549395607c908c925b07f44964e498662488271bc56723e538b62a490ac9c571c449d24e29808e4df2710c0692711385e0fc933c9c271de49904e11820a4a32707c5532541383607891a09c1307ec8fe4d5981e247126a6c18722d10b7e19882de928703ec4a1494181f2250249fc54b127d24e60ff8938925f0ccc4974805830e201242fc61710bd2a2e2a193ac950708249c94a79808a4e1a531c20302e52926092934e947b03d46a649b18d8a49ca4d3c3452531246e30d92ae922f04948fd48c187fe497a42ec10522e920ae075891a8e8b0dfc20b46f98e1a496236ec2091ffd14be02c852e8a371bfc81f43178682401a188c9d90f5e022c04280890dba1d1418887110e1a26cc552825b060a215442e88831182294c28e8a1f08de11dc533851b062e38ac71086f905d609ec02f85bb0ed21eda18bc51b06221d143868aa513b21b74042808b01121c444d9825b060a21544418a53143e41443748511010e20ac7818f39062e016c31280b50bfe06b4541482b86221d1437c88e31361146e18887450e1a2a944ec86dd010a022c04487111366096c182885d1182146c42a90510dd2021c37d882b1c1e245c312860b0bfe2a0a48bc085011238b432289a690570c4437d87450e1a2a944ec80850116022438889b304b60c1442a888314a6287c82886e9010e0c5c31285ff1506182c77d90310dc3016c13d43178116021436e808913660c1442e88c10a3621544418a53143e20b48288511010e269c18b8a8b150619142ff4317810e0214044899f016a072c02d86471e750c463a289d9010e022c04280890dc22acc18b882b1c56384c18890371c5239243dc87950f26281c93e83b51c110c460428089011638ac36e80b7000602fc17b871506220c345528e211c6e48d41ab891710ca2304862851d0cea395403d84e31ab120ae18b89d90e8a1b8455986dd0a221ebc043808b14c626cc38c8a3d105622244738a53143e38344cf8a4915162a0c30092290b0e299c2f48a789c1b021c04281cb039a04ec0988a671526155c54c86490c96395a549c50b0a12164422e85ba9493021c0429037152603942b1855f05de0bc401b824f0a1a06b43078e0d1c2e38443b48a489527142c284803708d249541794a278d3a4d4a18bc9d90e8a1b8451383170202040c54c87c9089a290218bcab3062e1b7428887af010e022c96580b3016201644d98719147a22244738a53143e2a4c5418601245216042dd8a669f131f9c419864904412a4e0d68610862f1b743d787ab016e000c05f808b010a022417b871522ba0c5c1898aa51e723e2491a891706ae2304432851d218a19d403d8fa509c63712513c9d90e8a1b8455986dd0a22021c044924101a6142c2848023144e293c54980b4a4832acc36e8511010e022453180b301620084011850d0a1203941778a93951626cc38c8a1f147a0dcc444841295171ebc0d6860f0ee21072531cab3144f289c36e4a53810e022491d4a4f81a2034c17780370a111b863a28ab313b21d143704a4b8ad20d0c0734a498d3a1b0454746e18dba289c28886e10e3128f604580850112216c45f890f060a147437a825308de193c32b868d0db22a3a370ca3d157e18942f78a670dc217b454c898314f21f249af8a4122f6281a51ec7c11531289e04580850e2a2a9491a89171182147423b8a670bde26c654c87c1157d1d164ec87450f8a269a4d6c76b082d26ae12d8304934f1b743d7808b010a022454987110e1a26b4545825b060a216442a885d10e24144460851d08de11dc53189ab0b76269c0988aa112ee0fac1cc49ab810e022c2c085910c022a024a7c6e72455217e0d693b08e8b)))) (q (q (ReplayFast.packedGroup 6 0x205e3c48816985730ac61794ad160d16b697185aca927524c43654d1a86e039aa67c371299b0f749725135a26a0e52a65c5870fb94ab697a92aca9931004a08402b812600aaa63c37107ba04e41ca541786e253142c09416a98b0dc43c48914a32f017c8cb54c388de19eaa60c6530de152fe12d830522a60e62a5ec25b24cd52ee4378814a973100498154b78ac2190aa5ac5632666143a9d6c57b275952ce58186eea2df01cc8b752e786e20f749735491a92250caa58c25b280152be0d68418a95b161c46ec62711ba438a232c46509791776a1785dd06fe418ca55d42f181930ce3e38c32a08f0dc42c29046a953078c0f294a780b20552a17d445035a17b4a1754a582724fd2a51c74505de528607283432935527e0d2949d8ad2190aa4dd1ff0c861eeaa4cc12902e9525e071857ea85b50b47fc44b38b3212cc23654958ac2142aa49d0510bf9524647288d32731523e3d7948da50e01740f3503b8b0e189c81d548b92161b3aa44c29d0d79521e3b587a88933126434652e582724b922eec5dd290b06b4a22548389d21bbaa40c5610a1117762ee948128db51b45d154818bba217e3e0946890131c6c3da437986f2202409e45dd8bba217c629944b8f8a316242fc7c10f7e31422eec85f2172512c2ee87c518de4f5c613858509da517447288d3163a471609c90568bbb177442f8c3518362e046328bd909da0dc4a2e8b1111ca0f7409c91c4a8971f043df8c632172512c2c28c1909da517447288d30b5251fe09c8b0ea8ef1e5ca3b547d8482517aa3dc65d0d194f9625c93e4a8f31e64a3bc4b90d7951762fd945d0c01512e42f93d68fa7207c3e945dd964606940d485dca86716142fe528783c6079c08080b08bbb49dc81b83850f2a512c98c929b286618fc2ee83430e761ddc32e9286a8eb09dc348491b8c6e246a5dcc3e9177151ce5c283e316e551c624994318dca1a225c0cc530b0a30d2566caf7159a2b3c1f18ad896df2e545c083e316dd303ea188c0ea7bb468420b4bc1811e106257bd3dd17822bdaa37c1730799514e3e089e490bf217c3c5946f139a06b4a29546f90be17aca17c78b0f72238c2b4864301aa50ba42fc85f06fe052c13a83a690bf217ca35d46b0f8251b63e28bb2a8d72e8ca34c7bf174151760ca945ca8cf195c38e86f096e31e0c3c08b70a8c701b403980cd01be518aa32c44b055e1132a31c57f09c9518620c841b01224682a2ec6252159217e24a885ea8b7023c048841aa8b3468401c945783521062a24cb2303522c8ca2581a502e550ee0698642a3430e2c1c68038a29b023c04681e690bf468430f885f229a163c3c985eb0c7e16eca1d85d102860524606879323fe51240e8841b0122514aa24c44d08960cfca2e873b057a0a8c35e514d8bde217ca24885f0c3e16ec606914d288b106c20c809128ad45360d281d10c861134225855b0aca0aec37284e490bf17bc42f90ada7d21ee25e0c3e91781217e42f8e138f261ee242fc61f229a16ec0a18e13034a05c485c885f0f821f148568c59163a31bc6138be1189e189c0af84ed1ddd2f061ed83e715c52bde57b8bc0a847078c0f3810104612bde1ee8af6a7bb0f7c1f583e915b54e1e9ee853c9c271ddc1c287951646105c0d2938705de198c96493191c26508a9c3c385082e512c0728343270e174c321485f90be46864e69458981f2f641ed8c0e90bf187c8d094450b76050c876944b10be0f64a2d84490896074420c841b0716517e19d82eea8b7516ca2f485f90be468430f94450b7604c40a190ed289642e4312839128c2314c6328c6717b2306c2768371072a21cc436890f20a24c5c2fd8c610eae1e4497c86eea8c3238c2f585692032190c8ef942f841250baa22d4492343217c3bb914d288a42e43dc908d135a1eec3be8791202e314c6328bd918360b3c38d91a118c1517e5eb87c717795176330865d20421ceaa2dc3db07ba2bba42fd2cf10be51660d6841928af412420d876b28a1217e30f87bf0ea6318c85c8c1910be189462884ed289216ec098814321da2c3ca2583eb17ae0dc41ca887310da243c82885fb0bfe1d5c0ca86f528ab0b3c20d54498b1e512242fc85f0f724c644d687bb18a21e4c3c88bd7059e1c6c6248c5f23430dc480285870cae4682a29d049083651461a187b6a89f1e043c18bc8a89b11b401c544b870a1e54a1083d6a8931dc43b484190412190ca23c5690f6d508e2ca87710ed22c8c20b8209206e508aa22c385270e1e54a21c4172883146c3b9543f88ba1422a1ec3df07d62b72a1dc7770716198c3b954398daa4c1aa1bc229089950d63cc82930cba1b6435c53cb8b021d6c9e585baa8670e14a11543187be0fa45de542f81c241229a7c713269d4ff693b879b07f24ff246ec8e511ba40ea286c45d0a1950b646e88e4a15b42b44d649038eaa240aa15c1d1036d50a60b885e6a84f08540e454258132410aa11c17307ad302e62987c91815508681b841695bf0f7c1f58ade9c270e14709541f907e14faa0ec76f082d506e1b883dd0725505e43888fd072e505c33d504386e204d41ee90430399506633182670d15505e23781310b7547ae30b91eaa82b0dbc1ca54138c2e1644031805f0b75107e1c2841ea8231b0c75550618c424182946c4772519503e47988aea81b04e42d4526388ee498a9f9c29327e5) (ReplayFast.packedGroup 6 0x30c60d58c30a8a30cec178531f8b2e4c7aa27c20702e538360248e0c85e70904179544b86fe0e8aa24c45d007150be08b8164a82f15347f453fd88d2141a88cd1190799403630d859f035640349d7d4810c25403630d8c450c1e14240d59020834f069c3074141a01a4ab40a053998f32438c3b95381867a1ae20a0c14107454c0601f8078a5ff243437852e787a64b8e0948772a58f1e6c2cd52ad87020e0c01c50e3870e438a8b3c05d22cd49f61e08772a3a317642e78772a2d3165c62250e3871200e2623cc472845310e0d586128b4f169c9cc85831885413e05592fea0071dc41e747fd80d61ff23c7c78f18a935f609081230ee5315e38887b08dab1b543c686bc98ab0e241e74c47840a078a622c61b0c192ed61b98371176920f611d883c9863167c3074c2f835a106a616c79d181917fe0ca85ff0c4a26b25dccbb90f3a0f7c5b74c2b805a2a12614c5230f612db636386cb17552b363ce8acd07da0f945b64c1f835a184a5efc2ff12552f2660983e716392e2e289903e96072bdc5814b758ca61bba015c56300552c0e5668b8b07c22de246ec65311b92b7e1b894bc953f16142c18c02950b00740aa914c92372dac12d8bb290b322d446248178b0e205a3eec8f9136117760d2841888fb514420b437986f2177423e942f179231722c7cb032005123656f8b7507ca2b5223ec7c106f250bc2ee87dc86f350bc246885912360de430f848d08fa0e143b5836f0ee2521454f87bf2956163c542943d0b7611bc5e8825b16c52f469568392953f246c246847d06fe51a248dc47d285e12341bf8ba316ca096c1c28bd9153e2a8c3b7876b06de5214a5594450f72163c8ff81a50c7e246c588822918ce0f740738d630e723182246c7c1091a50bc3e28c6e950b1dbc3b594450f721edc04781a503a218fc48dc44d08960cfc39d836b057a4e04073448d8f82194c23e876b285e0de4542891b0f8a51143dc91ff011e0654312871b18b212343778b030bfd12363b587b909ce13b4613838d07161dbc3b8924b157a00e424685d108d9246e48d8a8588fa52143b5858fa88a1ee4a4f87b688fb11f42c7942f10b345a4632458f86f21de42c78bd10f7e11f4a248b63150a2f4423e943d17a211f4a278a8504b61efc3298379295652bc30f8419082e0694167903729420bbc1208bdf11fa21641808349089a07442dd84d91817135c1634bdf8b0211d45eb4bd186f21de42c78a8508fa50bc5b2825b295e314c3298c4b0b0e51245ec878906e21d7443b839307ba2c42481c9030cf12e763cb87730ccf199c9d748dd8f0623725aec669051a1af2542c379150a1efc23e8ba1029610640d281ad18560e9a565c48d0b752a1623e942f174611f4a17837902960e9c30f8a9f28ae2f0460f447d8f820de423e87790b1d2026312880891fb23f44388399072604c43ac94c30b7511f6a248a85285e30a420c819515961f140ca8c4f21c6239423e8bdf295a2c6a23ec5870ca611f2565cb79173252b456c4a8586f21de4542858f8b1e1e4ca2191fe950b302c614942f06f252bc62b8653188a2a145ae861f17822e7412d84192892069493e841717a20b3c81b94a106e2505c1778acb1226090411486f1161a039c38d815f0f761edc75a85650f223aec34e8c54973b50bca578b9c981750bca578c0a98530de40a583a307fe30a2615d4a30482105a614d42f02960e9c30f945717821f3460fc27304ca307c7fe84890b75307e132827300712ec647494c095970b3c225844d07b20d248e8839286f317741bc8acb17622f263df8c5a97631f04565c379285e177441bcc5d0fbb1f14635437986f21e4c48d8acb0fba20dca5594450f7206543128bb127fa45a432987bf18a21d4c5d08bd70b0a0dc48274bc5a1ba15ca5d8d445034a246c61747dd86f2246c5658793285e31945518b6518a62e04a5594450f7247fc3ee81950c4a18fc5d193fd0bfa096c5ec88e506e221c41c983d907ba2f22565c7c106f220dc5d8942f178a2cf448d8b5d0f2651143dc81950c4a50cc47288d3238a2b2a5e2d4ab106e0de45e28585285e2ec43c994450f724ff48ff808f032a189431f85fd11ca21c446987c51766096c8e28bc907b20e4c1b88be097931124225833f130e4ada5e2d42f1236512a5d8c91b06fe52aca2281a5183d2e5e44d87ec971f1d4433c4b598c7e1ed25aac327258d278e07e8747065a41b241bd42f27ad1f761bf877b288a1ee40ca87b70e8a189438d9443059e1604a608b030bf90de6a2281ad28920de43ee8837289e534c4f18c4716b22e5c5e48c430ca6096c1b883df0b0a35f24f1c379106e1efc63183790fba20dc3df94d31742160ca24944f0ca62f5c46ec37107be1f64980867312660e4c33a87a2906f1f74a559445035a0de4a24942f18ca312c5c08bd90ca61e249718ba306e220dc46a935d16211f76a2281ad06f25124a178c31186a2d546148c2d178a194ca27858729a62e3c12d847586e20f7c6be4379a89251140d68195285e06fc3e087c508ea534c1bc8c4f288a06b40ca87dd18ae2f7c9738b1a8fbb160c3298c5921c6239423ed4c517c111d63e08c2b178d0de65cc8b9d13ce278c5d88b790b06189c87186530f122374a4887dd11ca11d423e816111a624541bc9270a9a752ac971d445034a06b4617c37f183f1d14a518241183d)) (q (ReplayFast.packedGroup 6 0x40440a781b3083154c63e485768d231c4c348552f8a4a0164934552d823e048c307552b8c3e16eaa94c3ad2a49549e048834329e150c63869430aa4b0cd414250038ed2400aa91c699228543de34c833521ed42c685890aeaa431c041774a278aa6289a9bbc04308ae145c9bb951e969b0bf428b8b4caa3f03ac03d551d8e7615a43dc551b86860bd2742ce851bed39ce7398deaaa330a949fd4e859d0a070c73c4e739ce6070c73e5517955626e412d89e8933b26744d782fd1c3120ee02382ff107638a2a8ac83310cd544e01e809aaa23046c0b2550f8236067aa86d2c905d9542e2b0860b268154262f9862eaa0f17cc2b09340aa0b07bc0c08076aa070bec1938352a9bb44041a950838656420aa43c4590a9612aaa31c12902f1514e2ab943e88230ddc2084b4987be2b5a59dcb3b21b22d22a27c20b02ed508e0318039091e3ad29fdc3c3089d032619680c8a50b08e417c9284a7630cbc81c539782f6060c6f8506f81120c9c17c906ea6db0c9c1ad5363914a1fda985c7150d114b0e083820304614a2ea11820303c549b6092944ea47b014c0aa519d820e08c28ccc55f08c612f2130c69904c212aa8a1d227095644d60089111802e41ca06dc70d01b5380e32e8e02a093155439550399c424e5a5a9c11d02e92d4609d92ee92071d444814b4d969a2d445a94ff587f20f3a77cc0f5031201ea76cc37107be4b92760c063228609ea5a8c7bf16a13af62a185749d6b018c13d4b4f8272057c1b88789072a21b43c588d925ba17125a6cb4f2822100c3e48b4c9ccf100413a94870741179e48b85e69cbb15842834e5b8f32199435c4e038db21a2a6d1c275155d35d620d844d040253c255ad3cd08061b8c8bd8ffb05892abe1f991d2954f03f42a3906e952f018ca244a7d8a4a49b252bc54d0a8e15547fa4a0b8bee3bf24f2c69d0d2e3f224ddc4190eca106c048900b0e1e1c5c82449a1840206d24c3c4590a9601ac04581f510061fec45d90bb0fde13c4870819b014125ae032911092af03f41ab8575119a21aa4a9c03f02320704079819f29ba01e246fc51327511c1e048834101cd19362a584590951037e0fe919881bb1c34372923c81b7197c38340298c2e4ec200dc01b07b200a406d93631375036e00d802912a60f641f2930313c900a61ec802912ae036c1ee9303130d036e9818a0a80530f649b1401b82fe006c01487c114f900a6326801b9342006c96e85aa803705fc4b5817f28a61f342f88ef902be1de44d0817f06e228dc00d861f0f62368c01480db152e40e4a3140db89ba01bc36f86e5155e237c55e87170e22037452b8ab50ae21c7477a402982be006c30f87790f620dc401486df0dca2abc5538d63157900a672d80df00da01cc2728e1101b601c4037946300523ad46ba8ec11d763af470180430d3203ac90e4e5b80de3ae476c8029056e518a6d1c46f09ae12545538da3152e4fea6d1c07300e2193c32886bd155d2a5e038806d04a6237c4fdc365058d1f360bf8da30c4a16ac3e68da30c4a27ec2d58a969b4726843dc4a9782fe1f045054a91892a1c549854a8d8fce01e2544c8a1090129b63b594ae934305fc3e08a6c92af0f7c1f589568a471c0428440dd81be0374388873a81b701cc03684e50a46518a00dc98702fe036c066806f004e006c4d0814f045a085409a8e5a94db1e2c530c17f0f8a2af251bc7c102ff05fc54b49fb87f24d8a4ebc17d02f6368a4bac041258646724a3d28b00f51b561b89135077905fe038806f004e006c0bf86d50bde25d453093030802275c0aa81391cb91b5637387a70daa27ea0bfc17f13f61b6e37387a682ff05fc36ac5ed14da057c4ba417f92ea1b9c0bf89d704371004755417f872217bc4eb8027003629840aa81390b5618944a380db019a01cc038806f00da39bc6ae8e670d321544546878d0daa1af436d93cd1512193c332936d0e3628dc118817f152229b472d83fd0b7e07cc10d89fb0ff25314197891329815406039807100de1e64a6d876f07ad1b5632e807300e21b5236dc07300e21b6c35d523fa47e0ba4a0e523f8e2248faa0bc45526f13cee2a28f3a9e070cb47814e4983ee3922905c17b241549763129416983f186c60f4ef98f9a3be2907c71324b938a60778e289863186c61842698e2a09a212ec0eb04b947960fb91e4a133019c84c4eaf83e2483a29cc0671d5d14de29c87af0a6d53fe1d693b2a9fb0cac40088691e71482e0f7942e86d3060479d902512460054002920a86c30da41b080e6a9f711341b49444a9f309b41d054f78f221ce43db54f58d12506498954f382764362a78c10f219d417e82f904121b153be3db834308fa106c09581b6a9db0cfc95b54eb811a024c29e54e982da0f4aa73c3d129cb0a741eb54e38a9a17dc47a54e18ed21dac09754df81fe02c2a39c661091e1a22581c0ef10412bde60794728c6b186c31a4acd96062bdc5664bb997722dbaa6ec81b0fc51ac635887728c6b311430986350412039aa6dc7990d7953662c8859520b109a633182690d15535e1009058a9ab07a40f2811f2539534e030815488db1664236414184f20502a55c3c70ee5528e16b83009b3b3d1c72282fd1f2928a60c58d9d14523592a4fc8e90de1521643b893d0f45515e24785930b75166e3cb859aa79f4f3c17654498126512298fd0e3263d) (q (ReplayFast.packedGroup 6 0x2676046808f03c2024c7458e9b0cea26746fc4985811a4aa431949519bd219d46fa46338126023429b80911d1a3a4c6fd8b4d1d39107e048808f083d0876319821d12a256944bfc6c30f4d254636187a7156118ce10e895101ae00bc14c8093012218cc4bf8dad1b6e26146de854b08b21a54199872b1aa224724bfc0d5012600b404886991562280c4f585bd02f225fc0af8d791b06361c197854b08b21bac395940f250127ae34c89fe8c6718cc34c8ab113d627fe2f68a7493d71a6450180d5012600b404885bd02f225fc0af8d791b06152c22c90b1095518ce06b802f05320354016863302e235da319c0d7005e0a640498db708b2152c0468d4f011e362c0488dad00d6036406a8083023607d43198dbb1b660cc420589eb0b7a190c2f981a31046207c45d87ff09ea03bc07886e91b5e481c6dc49eb812236b40478d8b1b66102c19881f50236024c6db854b011a353c03580d50196020c32688a9115a42cc40d8895216a067421880ed037e10dc1158d968c67023c6c581f5012636dc22c854b0b8617dc31993a111dd26166d686eb1b7925760e1822090431e644c2421d8d262544361879112f629ec4108ab9043a26149828a0d1556291ca2d83db12b9261614986bd0ede0f3a10ec97b15722aac34980d50196024404783d925f6291ca2d895d07560a4c4c58aa3046208746cc8d891b3e210c6cb495d944601ac049808d010602440478a0d06e247242108d551bb236446bf8dc10a96116408d82dd095622a43e78049008e2f42410c6c31d564bec84686c31d560244047841b01aa00b41fe81710c4a0e44349809301060244047882105460abc4ae89eb1b1a37146e089851b5a36940fb854b046e0cd483949eb8126023404789eb1aaa37646c88d7f1b66369c22c811b065e08ec023903893d7024c047840b1b1636546b8854b08b20ed487b495d92ba27ac2f685ef14324d7c50b482181aa00b40b8869300d6024c041808f13fe354c4108dcb1b9e363c6bd833103ee102c2a58459216a25744f590b302be12c2410c69313fe354c06a802d02e2032c046801d011e17bc118815503c2265c6ae8d5f1ac2352c6b381f5038620826a9c06b0126020c048808f1b1a37146e08dbf0a9611640fb832b216a354685984aa94f71b0c53d8eab0802100c06a80cb005a27142f683fd0462276c0bc89d312aa26fc10e815f1ae529ee55c89e9260a1a4c5238d5107ea29ea6a8c08f277e288c0358093011a020c0488a0d239210846aa8dd91b2235fc6e0854b08b2046c16b82dd095626e4454826d0f9e011c6d34a7b86fa035c06586c3052653e41b682ca94e3291c51ec7c715812826048808f24c927fe06a808d13fe354c51e80fd2156356a4ffc0ef01e203b46e890ab1b35261606a80cb011a02446a880ed046236624bdc7910cca55424a8c97b12a226124d7c40b1bad26160478d930122370c0128031003a375ca30840b14452546361878d0f5202446e1808d279a10044d782a3053a26146e6831b1b560be44a849af8d26023c6c980911b8600740178db5047642bc42090bb13fe36ac13d82f7135d27fe0488dc30476023c6c9808d1aae0bf44d7c2df1bad261606a802d07fa05c46c084010122370c065808d05460a746e6831b1b560be44d786751bb626141188da092f7568c4bd95a4930b00b400e817b20ca35a24bdd41101aa00b44bd941101aa00b436283fd02e226145048d8102be17b453d497b8bda0ff44bd817114e227fc0af8d80ab4b2aac3628ac0ab472ac436180d5019600b42f6897f02e629d46c0815f14060ff48bd8dd30462060c6d055a1806e00d41c754c38b021d5ca61952aab3f1c4c344559d8b0e13b4a6289130ddd4e0e30e849b2706483aacdc091012642faaccc321020602baacbc4150ee556563e087bf17ad564e185883eab23191c0f98224ab1f1f14588558d89ce2dd2aaec7750ef21dec5d9955d1881562e3df8af4970f0fb45c355898ace45129f7c7610ebe12e49f755878d8e2c625d2c5630c192db65b68ba50d922e9aac2c11703fa0592ac1c60b2031560607b80f51a2955fe89186b8aafb08dc141557b8eb20e4aa68c36129a155e603e912f0c9955de07e8352aaeb0ba493b48f98ca223e433b55738f7e2b5aab8c23706520a02ab7d12f00f955b6453889caad7466430955698a4e1282ab3c52d2445559609d8b8ca6cf03c4326851526cd558e0fd942eaac31dd46064c0181ee43d25dcc515207d2dbe5dc8b6f178e0f6c600555f966604ec61a4c3f8eee1dd43bc8c3a965b1b2458a4b25965a04e45924c3b987631043628c3e987b1ddc3bc8c3d186f1b243658c36987b1ddc3bc8c3998721b1c61e4b37966e1b1459c555d82722c72064c0fd0191556e3cc83d6aab30dcc209c2d70825555e98c94ed253555567b78edd076a3eea856c205040242b2aa6c4150dba510aaa2cb0f2a8a553458755538ef2479a234c4690c0e143aaa8c72d0d6d553e02c80b4aa9b4f343e38aeeaa9709c4aa4c7150d15551e083822caa8b1efc58854ed8ad253b2aa1c7930c821ee2aa0c209083154fe3c8872d0d7154f607a874d26d954ee3238222aa73019407a83270ffd429e21e832b214d5376a6e90f8a68b115c27993450901537e02894deaa6f016c93452e18b0e4b82a9ac71105d2106c20b876f02562a0c384553380be) (ReplayFast.packedGroup 6 0x37bc19687470a8a03f44ce8dff135e22bc3f49121250126be34a88f30e51267619680fd144e37ac3a38545054237a4020807b0fd21fac43488cd2a620d6a4c8c1eb1322379c881812502ee37944cbc1f9132b174c6fe499183da245c6f24987a69637da2f0c9870bc20fac1f38bf68bc32dfc1f68b8c8bb717542e687728493176c2f08248931f03cc861498b8bca1dca0d3c61b034d261e5808ad107d22ba24bfc97f1d4a145c6fd497f8a32144c6fc4971865625aa4b7c0f7268e21524b4c18102cd259603184a092b303ac969495580b2055a471c05d0eee1de4471494780c2055a471c45d2ad121562898ebc8f530cdc3fc478da1ba15d20d8c1b1277d18ce45585390bf7005425445b196e62d0412d8bd288eb161492885fa881b04ac0da43978f0611d2168c14b05a10b4e822839685a3187c8a6421d80ca251a10dc715257900969678024831713b4a5985fa804b3bdc01280d90062062c2f684bc83174f340c5878d0d8610043d4418b8bde516c01284b90436087406a80cb046200740168155011a023c0f08997031628741b989db131e086470c840d1ce108764e28a3312ca28b49b98a1284371e349fc418b83162714519896525ca28b20c5c7c70f922a6a04bc7172015009610d897f004a025c10d818b1562291c6d195a4804b025c012821b086e25fc1fa80750d86087413a88e3059908760c595a51561086e04b8a090d86087410d8a22843b025c982821d2992291a10ec18b01ae00bc14c80972392009406a80cb086e0b44a648a0d0842262c169821d0d323b7c0c082311e410b4e04b82752b490b4604b818b0d86086c558418b812e1b0c0c58401260d06663b5876f0d6d062e361802500ea025c0c58a0903324c3c5384199a3922834511806501ae032c049808d0122023c98289b9148e1084560836d069e3c1c7c28fab1c663eb476982d305a2152c22c80eb007a4e8a0c5ca0914460fd41be829329f21aeca6d82cb059226e438d864f0cca0d241298ab929460b5c97f8854812f009436180970316066452383f91042009404b8ab10316036406b8ac10d8a2aacacd873b2535066601280971479062e012809713d2283403a898b07ba062c982801d005a053c06a8171019610141158a2883174c1431991de812f0354016897f02e2025c3618e69019600740cc814f0456062c049808d0106023c2d88de51cf639dc73c8e7101d600f419881f10a9625aa0ccc02d011a00740478198812f0234016801d011e025c0ccc95503c205540cc908c92ab1b0c7348632929b195c4a4c587280518ce06a80cb0461025e3618e6901aa032c1158097031717bc4cb4097803a00b40a780d50126023404786c30c66025c70f818b12aa17b42f7817312e225bc4bc8e5924e2235c43b894922f61f244b2494981ae0234017808f12b247cc977896507624f3414c8e7283170354046802d011e25242f6817313a6062c72c83fd02be26fa4a4c6c312920354046802d011e25342f685ef02e628cc516818b1cb2170c9af83fd13e1253606b808d005e0f9c1098de71d0203ac01e83fd243a1a4c34c82991cf918ce00e802d029e1b0c319945b1321252606a802d22f6100c0b8818a8c67035401687a702e216c420586328b63024470c8e7f0b62397a319c08d1c363a0c73185b18302253210ec065012602340418091011e3d5c77f8e271eea3b1c7b98f35047203ac01e811b08b2251a0ccc0d901aa27342f58642832f065c0cc9084804b009436187a7043a252431989b90b622ac4acd8ab9004a036406b8091011e2c8c51182d712d2370c34a873b1b9125a610e89490c6626e4acd8ab9004a023c5918a2305ae16c455880d901ae02340488969053e1cec560871d1f1e38c417f8f3e92d308744a486331372566c55c8025011e2c8c51182d70b622ac410e959b1572036406b80910e762b0438e89691f4525262d88025043a566c06c80d70122023c361894922f62c8c1b28ab91562288c39d8ac113720b5c38e8dc91f460a944b4c6991eb5252610e88e381ae032c046809106da1c5413883208b63009410e86c30cba4ffa012c21d0d8600942d893050cba552c2e5c0d701960db22d8c0cb01ae16c4012930506d916c610e959b01b2035c361954b0ece265216ec76f0d190b6e4f68e3e812f273c7424025843a566c049808d010602440479305133a00944a48a0d1572291ca2d91c91446172c2108d911b8235546ec8dcb1afe0b6c16b82dd01de152c22c81f50236261c3ff908509da207c04b819e804b08744ce9305004a00c4016801d005e023c361878b1d56423447189690cba1af414e8e6728c20e3c2d8496991c6566c06c80d70e75172e048808f1b8626bc6c945b18eee035c06a80cb01260234016801d005e0b1c14c86ab1d5a51ec3b987af0e2616c42e58a8502aa08ac4cb84d312d235ac6a585151ad92676acd80d901ae1b0c4ce8eab11c60ad426c947b0e7527ae15486bc933b566c55c8a0d004a00c400e8091011e4c14523863313722b04a30834f1446108416b8f84932b1cec3db4633811a0244979421d843a18cc77b49858ed64f124b4c01d005a053c06a8171011a023c4f98a4d132a25a44e4815f26c118ce06a8093011a00b4048808f0d861e2c755922b05760ad420085ef09be136418d919d247a14dc0f08997133a18cc4c2874914a9))))) (q (q (q (ReplayFast.packedGroup 6 0x23343f4890b0fc222cc45380f714a2380439f8695250215d4366911508aa147445e890d0e4a1ca4199922c94a315140208a4d0fd6233407b85691bfa1d24896497f81ee0634ac8442d8ada0ab415582a705421a946a58df11bde37a4020897f1bee29343f087e91096223c43489711a9638e46f783450e761ba49418ded1ff60eac6f98439065610b41a9840705ee0c5a4bfc0410d4a15b42618a511bea1ba452687e11096226c9418ded277237e44bf8d978a86115c2794d918e7e1d1c6ff8b4d854e37ba528c3450ace1cea268c4d11bfd28b615282ad1bde26bc6ff4a1d830637ca383c2bf1bfd060e26f8dfb02cf01ac1aa8de703de060c2a280fb143a37ac1d7843b145a059c40890a1112e22044188d4f07de087c21780870ffe0cac383442f839a2094441923b085d059e1aa8de703de01ac0b381630b8600349478dfd0ffe023c104832b067237bc7008109219928b61aa8de701f6060c0f788330c96089250ec3af046e0cd413f88452192409485a800d02c50d562718dff00260d546fb829f1bd228b46ca484d875e378a1aac01306aa1c1e1528dee86ab041c2718dff004a004c50e8b4d1c0213646f987410e0e0aa41aa84391be11c1e6ff8e010e820cac6fa85410aca15642af8dfd1bf637e429b897f03fe022c5288d8086ab004c14f8de91be60cac10184e31bfe0094083806d01ce1c1c1478ded240a0be411c8de506aa213416f4b4d868a562250ecde3002637cc15482a51be237bc1d78d908027004c130c4cf1bed004e5a68dfd09b237d450e8deb09c637fc012810700da1a6422a8551095622bc8599075118e42bc6f683430026378c101914529e2158c6fd8df904c237bc519c0fd0e9a2152009cdeb09c637fc34c84d91bea11545a68dfd0aa212ac4579075115a40940098283876a37ca009c2830026037a50ec4e31bfe137c2678dfb143a37da516ca2d1465365626f8dfa9b274fac3684d9183f60cac21c84cf1a9603d40c28d8fa152225c2194d8d88ae237a6c5c32b087210ca6c4c3411bda022419e8def068a3804033832501fa15243a392ec9383102c0d1428783f6019c1da89c1216a43048648013050d2706006800f1381361e192833d1bd637cc11d83b51b070a1c40793389b031d1c93f4d7f8ba237f26bdc12725c509260848d4b008204346f381111bf603a406881ef030235ec6f58d7f0a8615141248df91bee0a648cc83ab0b7a01e483e89689aff04346f381091a9606040f7806501d243e48628d4f1be5092664985430a8a151c6fc8df71bfa09248cc4d7b830207bc6bcca431be535de0c08d7382e2378a6b8c99d1a9529c62de85c314e135b62f18dfc9ad7151c8854d69898e37ea6b3cdf1053a37a26b0c6e905e9357e15a8df09abb01b408480e69ab70eac2038df3087610ba05fc087017e000c6f2842b00ee355e2038d55837e06d26a9c1f1065623da6a8c4ab225e43ea6a7c089066242d25fbd12b1bd9273e05e85450a86151c2a48df71bf237f47008093233253b44e78dee88bf117c9444bd380e2324c87c80791bd200ec11f80430072117c6fa4b7f9be20f0c6f14b4d80da041c26c82051bea133c26f8df71bf611542a284e31bfe009450e856901ce0c941a183451bda43cc6f54ae9a16a2b460f981ef03da37f46f18de5156304948764aab841605ca54dc2370652151403580fd0ad2158c6fe8df901162a6c6f381f30c8e4d5447b8699118637fc2a2857309b64aa254dc08b0a8a01ac54d88af216641d485a827f03fa07e41d58de3240a379254dc45909c612ac34c8dfe92e337bc07e804100f61f844538541133a38042b485631bfa37e4045864d0b7a170c6f1926d1bca37cc0fb8970950b041c9538d4b14f701045264a7580824872538c1791bc5295622a8df4945b11542a28025143a098433a8def01fa1d3450c86991bd60d1451684a914aa158c6fc8855249a237a52ac10700da45140738de3040a501a516c675009e1154454889f11be37e445887eb115e242c5268d4b143a09842b18def0e9a28b43664a4d81ee01ea516c6951c021a646f5834500e222c43f590b3004a151403580fd242a28b46a5810701ce07ac85a8a47865637ca50cca190955098626c8df508aa15141588de912a2013c15d8df104c20a946f54a1d89b237d422a8e01135e1cfc6f782b1143928f607e874d0aed28ce26c8df4945b1a4c0458df9011237b44d793b91c0128a617c8356944710e49b64a1d8d2a25449408a19a7d61b3250bc459127e22dc8599280942708046f34a0d8112486a4dfc2b91bfe1d0419b85530d3a26fc34e8553216643242558017269528264d78dff13fe280e15c8d4a93ff03f44f9c337144d27c628f945293db182c61049e98da21f0c1ad47a98d2e276c3d445df9bf61a4c19489db19261fe42a285490a8e37dc7008dfd139e379c6f989211bc6082c2ef49db8006003c8f149cf840a159403986a31bfe009439c89cf01cd274e04585430ff1273e3518dff020e352c3598deb0d2608146498df30bbe378c26083b51bea2716a92907b2429177e25a84b9004a1aa434980730bbe0eaca92908b0fc201ec01d817302524e622efc1790bbe049c8f849b99bca07dc6f949af935e3c0c3a3832d0d2a15144dc89bf923a1ca24dcc7470d2a24243e186d0935f1a5419687470a8a21844598728933b) (ReplayFast.packedGroup 6 0xe94315c4df1a9512966fd84c71bee15444b543a5816e06046f1818d1be20f0c14e8de90082081c6f28087054637bc6f9832b041637f452a8e0101e607ac8b093bb1bda3fec80086931bee15443e840b792be202c05b8def054e0a9414d82a31bfe352c6f88dab074a37cc6fe87e7106612946f380f3087625fc6fd80e3019e15fc26384d30a2237dc6fa8951282d1296101884d142502de05b842781f203d4145cde706aa352a05bc95f03d603842528df105520aac14e8d4b1bfe37a403283a51b561fa46fe88691be60cac95f8df9016e378c1018de7087a4eec85283f11bda0bdc70082472a4102de2528df1055237cc1958d4b074a1fa443482ab1bfe36ac6fe90c500ca0a2c14e8de912be206440580b7110238046f38201084e4a3c1a9938f05f237dc8008dec884f07ac10182011426378c6f2928f1be6109c2108165010e068c31590b4894b129421c8df2894b257c40581eb094a219443390c510660e946a583551bce08941aa8de71be628746fe86471b29287610582091bc64a3c70444a587b20d241458a1d094a37dc5618de9059a1a9c7fd8ded064e441a561c23f0542269c6ff83f11c01129650e8d4b074a4314032828b03d603846f9832b06a6129415093a71bfe1a4c6d58dfd0aa242d40088d50894b0bdc1958d4b07b20d244af88b3111e0a2c0f580e11bd20b3425282f9075e37b46f182471ff60bbc10586930d4a1ba46fe90491c0128764af828b01c20d54156829f1bce37fc6f483f11c0228746f68247200237dc0358df3214a0bdc17787011bf2022c2a58d5292bf1f8443083a512be352a50ec32705f239524afc2ad1bfe0a946f783551bce257c4a08df292bf1d346ca43f1865a369a1d2c07f1bde0a6c8f08de885170e946a5828b053637bc07a918d05160a6c6f7829d1be20eac0f5888f1b1637ca145c3a51a9637a4020807d0fc237cc1d28de912be37bc1538dff1b5637f41518df11a960104149828b0756038c0708c93111e202c5098de7087622049c58de30fce081c1e483cb02de20cc43f8de508ca25fc1f8915b1bee37ec6f6935109a636b406e89511659284e10182011bc6423c6f2495f874a352c02083ab03d603d403c87e1111e37cc2528df105560f0c6ff8de3227622045098de4894b03d421c832b29ba10ac17b82f912bd0e96154829f074a12946f1495f9bda101c18b44a59be237a42678a1d1bed0e9614f82a9074a0a4c1d58df106aa379c1528def088603e46f481eb01c6324c10393fb07920f2c0b78df31bca07844af8acf15d62b0c232896315e60cac6fb84a7094a427c757825504b2065a6ddc0f71b67151c4b54dad8aa2080c1e18df31bce37c4079843b1cc243ec6fa87e709a620cc4bf8dfa9b57082c1028de31102379a52acd8f1b5637fc52a8de7040608041028de31bca37f46f98185016e37c46f582bd1b5a36ea52acd8f1b5637fc0c68df114aa0aac6f54a559b1e36ac6ff81811bc613346fb80f303d601946f98339040e379404390b5216636cc26b8a55095536ce34e8db29b7724c42e18db3899a37da6d5c1eb1b5637ac19b86971b66378c0c08de7040208146f2928f1bfa37cc04383b5050a426c42280f7204a37ec06f8db9898e37da6d9c33703d6080c6f380f30f5136ae03281eb016e36946f18df3040e080c6f28de7010e03cc0c688f71be221846d54d8f8aa615246b3cd691bed25a62e184ae816f07ac6f98339016e0d5415682a50552379c6ff8def1be210f43a080f9075e43c41ad40b79be6352c4b480870006003405b8de50402379c0c0888100f237fc3f082ab101638246f849699a9637cc19c81eb12d206140c08df11bce0a8c14e82051bde37a46fe80f5008215544b549699a9637cc19c89691bce08041028de51bfa15546c780411bd20a6c6b38dad81ea37ba6c7c2051bfa1554100928f0672019c0f5909101ea37bc1518df11c1240943f3807c92d3352c6f9833903d603cc4408dff054e0aac1508def1be237a421e90f9075e439a46fc555055a0a941548dff1bde37c4196874101f2110c99b886906b522066c78df31b6a36cc7008d4b01e607ac4408de9008244ec03c8de50fc21f8c104880b113e37f44b481630b7a170c00a8df70d6613048cc84c71bea37e446f8dfa910336cc7008d4b01e637cc4408df71b5a43ec6fe87e10412202c88b8de49b1f36cc7008d4b1be607ac0708def06562b6c1d58d8e95b7352c6f9843d065603cc56d8de90082537417b82f91bda091c8008ffb05de37dc3498701243a37e26d9cd4b01e637cc0f58da51b6637bc3a08d8f12820eac4328adb218a36de87c8de89b67352c6d28df31b6636d61d78dae9b6737cc07981eb2152225c219843b1b5f0a8c6f84d8f81e610f46c7488195b60eac6a580f3041a37cc0f586b305360a746f7844f1be242a421e8af310d222041f886c91e7136b607981eb0b8615443fe832b053637ba6d5c2a31bde10f46d3c74106b52b6e1068df305360a746f7844f1be210f41d78ada9acf046c04381eb213244dc1d780411acd369619c8df29b47010c6d0c4c11be9367e07b896a9b371acc6ccc567097929d601280bb064a044489189250aba155c6fb8e011bf21a541528d4b053629d46f44a5186560ce46f78e0102221574891490d853637a245ec1fb1a9d14760869144866715140208a4d0fd6)) (q (ReplayFast.packedGroup 6 0x15542a9854f1bfa37dc6fc902f2331129e00984a70f2e1e640bb43cb824a37940fb816d1bd601a40938a7500660f2a253c6931c0204946f281f702da37ac0348129024e29d40198c930ee619941e5c2ad1bda08ec20583cb05c61bac6fc8a0d006a009c01680130a82152428493ad1bf50f2e0438a75022a214485d881f0ff6068c2a9854f0be637dc6108df8855b106417a416d855a0a4c15683cb004e00b4009816d01d20a2c0738dfb0aba156c3de416d8d5a37dc03581251bca0ab46f981f7078637c4093812919260f2c3b983ab010e29d450b8e0102da37ec2a28801112e129c21c8def05360a946f48d4b15d701044b544a783ee29d4019915b085637b420386ff2a3505b60928de5055a0eac6f983c31be21ab46fb8a171c0201ac0fb816d010e29d4013802d002653c42ae8de701ce10ec088810b27f6352c0c68af315d6129c87f4a1780d607dc0438a75004e00b401980130aa620043ff889710d223c44cb8dfb142e039c95381111bce37bc72a843b242e0bdc8ad840705da37b250bcdfb0aa607dc53a85570ab637e46fe85f708661f2431749978aa628b46a5899d054e1f4434a8dfe8d5b0ab4093812919260f2c3b9816d006a1ab46cc84bd0aca1ef2156c129024e00cc6498299055a37dc35ac6ad0d6a1dca156cc930252049c01982990d62380434981251bca29d46e482ad1a96265c2a9811500660a2c07a8dfb1bde155c2ad82a71bf237f46ff84590bee12ac50b88a91bda206c45a8e171ac313d42038d60932f324c35882ad132e352a156ce010aa601ac251808706aa14e415482ad1bce37bc6f88dff03da110c07c880110d20fc26e4cc930252049c01982990d623804013802d0026039c6e48d4b145a042c6fd4dc9805a009c00980e701d204a40938033053204946f28a75132f324c3588e010aa61a4c043801302ee265c3e84da5a72e0aa46a54ac39bf64a9c0858de71a96060487d4a759b4a38045618a75148f291c6f74a7580260a6c15182a5054e37a46a58dff085e29d46fd4dc1806a00cc4d386b30dfa0e246e04dc58082370e8af81629b834b1c6cc4db782d2409c32646b18d561ac26c1c4c11bed35ae2b186fd2581356e0ff8df29aab07cc6b54a51866e170c34e8d8290ff15242a9854f1bf637dc6fc80931249219e6f381ef075603a40658def002601d40c0811310ce37c46f98a51087a10cc44990c5053a36da433c18103de0eac00984432152225c6ad887f10ce058a4bfcde9054237fa43fc18103de0454002928f1aaa01da217c0411be20a2c00982a71bfe0094217807b22461f843f3810d06ce223c453880b1066379c0c6897f1bc607bc43f80151b7e09246f683171ab63fea4bfcdf11bce324c6f981f1087625fc6fe87b31b820eac6ad8433062e0cc46f64dc1868a4704019812702524d5c14c487f9be238246f943ef83f64314033828b1a9e37b404887e1114e004c0068015000a046c47b8335065637ac6f782a51a9636fc14d8ffb054e0a8c6f48dff1be210bc1d5912307de04346f3442f8ace0ccc6fb43ef8fce21fc3f0888f03f6060421d8fff085e0fba6dfc6930d661f946fb4dbd854e37fa486c041121936b62a4833921690e9634e83a49b570e2409494aa8e0f159c009833f1aba00943834da7804a37fa160c699058237fa6c5c33f219d2956424908b11621f84255800900f914e615f82a50d7512966ff83331bd10e961538dea84c3022417c906c830714e425440b7a0ea4cba009c4a51bf60a2c00985471bfa02dc1d28d4a8027004c6a580b783060982009c0131bce12946fd828b016e37ac52a8087000600346f282071bc637cc0c0915f23ed29562528dfb0516295405b8deb03d622043fc4d518f8e250a009c4a51bf60a2c52a80b71bd607ac00982011a9637946f98087066a1fe2145c0f701f60a2a52ac1831bee2954567c4cf1a95295652a80b7158722046f54a558d26060c6fb81eb098237d4021896b011637e4aa19198830712946fd81831bc6080c6f380fb0a8a081c6f2808703d602dc6f580691be60cd447b88c3041637f43238a551a9615cc28887ff11e2038c31785f30bee37e44b59341008637d252ac4a51bf615140c18de3040e379404381eb016e37ac03482031bce03ec6f98335216a42cc5614183894a37ec2a280b71bd601a40f58a551bce03ec0c185c31bfa08246f98de5251e0cd41da8087216a426485981811a962b0e27184d91bfe45e46fa41839be612946fd8a551bce151407d83691a9602dc6f58335050e1a646ff82b91bd2060c5094a55894a37ec2a280b71bd6004c10082051a9637946fe8df301ee170c498462b887610ca252c4a50c5528761da93b294270b046f8495f899237da252c4a512a313746ff44a5816e37ac252895101e6379c1018de3040a37f46f98db9076a1a642e190f7002e468a4a8c4a5016e37ac0f584c71bee1a648a18881866a37ca433d07d21f51ea619b87a8909b4b2417a44a5817a0e944268dfc874b02dc6f581eb041608146f18df32782379a05bc1eb016e0e946f38355040608041028d4b1bc637946fe8df3030a021c6f882a3053a37bc6f480f5065601046d984a4909b15446dc43a5816e07ac10683a51a960aa415682a51be24e5c6ff8def1bc6110c07c8207041637cc2278de51bfa021c4268dfb0a8e1d3451f94fc909b) (q (ReplayFast.packedGroup 6 0xeac0b68de3006603942a085650ab2159c14c8dfd1bf638046f581fd0516133c6a587a9099a37fa270c16d1bc6019c53a84e10a8215942af85590ace37f46fc8dfb1c0207f4045828b1006233426084cd1bea37fc39f885489c320f481287e7099e352c45c8deb09c237bc26092151be911a60b68033192615242a38e011bfa269c6e0838913da11a409744e1805a004c64984e1067a249443f86ff1bf522e62678d4b107a40943f3881120ea29d442888b91bde02f427048b994ea211e423807a90a3484c423c00704fd20f66f9816d1bc629d408a8035004e07ec81e81630b7a12f434984cf1a96060426084c7099a379c6fa8dfb1bfe273c021828b09c21cac6f78deb0e9a25ac1498a068e57276c84d44e182da378c0338a75022a00d4395833d067637ac6f98ded03f6022427090b5051635a2407c80f265d1cae0b68de314ea0454013802d0026039c6ae80e9021a352c6f3818103de058c84c902500062a3237fc5431c0237e43598dc10e7517e60b68db51bc5138685090c902d2462c99744d1903a432411d82e3876a09fa0b6ca75022a00d46498125024e04a46f2808702da1bfc2688e01067e0d0c1a28def1be637b46f58427081601a42fc82e31bee21446fe88b91bf2385c2a6908885c705b42688e01068a37ac17183431bda08ec53a80d1067e37bc14086991bfe37cc89583ad1be204946f2840b084e004c15b8de9250a10dc21e82311bcd0b8e0b684d11c020d146f58069024a37946f983431bda102c11d833f1bde109c37f80e5010e29d408a80351082432485d881b216a0b8c0d1854b0dd213822fcc16d09a238041a28deb068637b411d833f1bde109c6f980e5024a3794094812714ea324c34991f11bee17e4423828089a305b42688def06760cf46f68deb0e56210441e8693215d20f6395884102da13446f7833d1bd60cec6f6823b130e05b409281270e36039401a84bd205e45ca395c1251bca05b42688def1be60cec6f6840b067a37ac11d86ff01ca29d408a80352176206c17181a30dd21bac270c5f30a1e37e2268c4e11bee13446f5816d01ca00d414885d7097913862688deb09c2352c03281251bca05b46f983411bda102c21386ff01a2021c53a81150026154c400900710d206fc3958437087a08ac6f3472b884e4a141f8897e89c304946f2816d09a237ac6f983411bda102c6f983551bce10f42139285053e37a2268c4270dfe04946f2808709c237f42aa872b1a961ef46fb883d0d2e134241ec42712c237a46f993ab1abd1ef6213869d12c226fc6f4472b8dfe01a40928de5010e29d485a90b3100241d4009872b1bee1a749a5909b002e0eac25885bd02ed1cae37f81251bca021c53a896b0f52010c6ff84c31be913866c78069084e1bfc0928de5010e29d440088691be61cac6a583551bce25043a087471bfe13846fd472b8dfe04946f2808714ea05b4072803500261cac6fb869d21360eac8c9472b8bc612f434987f88dff04944dc46ad8bae46622f2c6e90e55129e1aa8a271a950ede37e898a82db05b46f942178a82045401985670ad2158c6fb8dfd1bf217dc70b84591ac105b60b68deb00d204946f28087024e29d408a803303ee085c1e586ad103e0edc2a085670ad2158c4018df71bfa37e445d85f71c2e116420584a709e90ede356881f042e0f2c0928de502da37ac09481270066324c1db869323e237dc2fc85e51bd917e60fb8a75022a00d411d840b141a42bc0d1854b108217cc6fc90bb0a1e1ba417145e58e5a0ab21dbc6ad103e085c1e581251bca07dc0b68deb0252049c08a803500661ef42f283b71bf2247c156901f1bda17cc4e043b7806a085c2f283cb024a379453a81f702da37ac034812702521ef43568895103e04540198c930dfe0ab46f687b30816401c7248773034610c41db83b30c9e17e448a88290882073a37fc06919261ba43d987730dfe20f22f2c217079604946f2808714ea07dc0b68deb00d200d409381290f7a200c45d86ad103e04540198c931bfa285c6fc85f71c2e102c6f682ad0dfe1ba43b984f508b237dc2f28d98942f379448f898b8a1e142430c860e923f01a43748701107b20f46f647bd99261ef46fe85510a9a37dc6fc88b99b3235ac4c547bd992621446fb87bd0a9637e2428c5e31b311ab610b83cb024a37940fb816d1bd601a40438129024e29d464987ff0d5a37f442885450a8637dc6fc85e323e24662428c1270252085c0928de503ee021c53a816d1bd601a41e587ff0a821ab46fe88450066324c6b48df70a9637e43de8693215e37b438082ac8f7b1cec3cbc6fd0f661dca356c5470aa2359a1e5c027005a004c074828b01ce15746fd4217824a37940fb816d1bd6049c53a8115004e00b401980131c020f2c074828b01ce37ec2ac855b0aae37dc6fe8df90d3a17dc10b891f1172412449f84a78dd20ab46f64217851637ec2ad8dfd0aae37e42fb80bd103e23c40cf862f037e085c8148de6879738040928de503ee05b46f58069010e29d425386ad216a42cc1e585bd0bae37dc34e911109610f2e0928de5010e29d40fb816d1bd601a435688031176200447987971bfa0f2c34e86971bee37fc8cc84c91bf2130c6fd85f7151637d21e5ca7520921ba41e547978d5a00d48e78df7289e05b46f5869d024a37940438a7503ee4dea356c127024a) (ReplayFast.packedGroup 6 0x4c64986b108d215a414c88f701ce1f843ca94e707a237a415182a9150a044a21ac42b042e37f41e581991bca04b4095816d1bc629d408a8033192610d46a583551bce07bc2588e010d6211a414c83ab213112c61488a2d1bed10d61488df702da378c2de842b042e37f41e58a75022a00cc25884350bf307ec6f944d18ac2560a258c2171bfa06646f28013011637e42b0860b0c8510d60339099100644dc1d588b100120a6434987e48857085c6fe83cb033237940b68de300ce29d4013802d002637ec89e855b1bce039c0f7810b1a96060421585bd0c86182c6fc808b11ee1f84561442b852237dc53a87fc8797009c016801301d20a2c073855b1bf5085e10b8deb052237dc013802d002637cc1e5843501d20a2c2138dfb1bde362c19e8e0108561a546de44359be610d41488df7022a05b46f183cb01be204c45890a1042e37ac0fe85c303323794095806714ea00cc8608d4f002237b425883410d260a643ca83d0886b0f2c1488df7022a05b46f180df102622c410b8deb03fa170c53a82a31bde12a4213801121810f2e10b8deb02da378c0fe82911bee170c53a83ab0bf20ebc6f78df1084e0aa414e8d4b1bd2010403d87eb0f5225ac458869313e9085e2688def052237dc10b8e010d3a0f2c1488df702da378c08a833b1bda37cc1da880f01bd0f2e0b68de30d6e10d210bc4d11bde05b46f181fd052237dc2e18a75022a0cfc1e5821708d306646f28035006602240458ded08d237e237fc7012a35179634e819c89a3109c21ac16d1bc607f41488df70b8606646f28a75006a00cc0ce869d1c0210d4044808b1bda37e41a184698ac61c0417a81b30a1d10d60b68de314ea07f41488df70b86045410bc283218106769139135096106660ce84351c0206646f5816d1bc607d404382911bee29d408a8027005a004c19f83cb042e039c6ae810d0222352c6f38dfb030215141419098842f10d4700816d1bc607d404382911bee019c53a85410ac615a44018df91bfa22c422c85c3095106760b68de3033237ac1418def1be6134421384351c0206646f5816d1bc607d404382911bee019c53a8033002617943fd893108d2067440d88b50b7a170c6f684071bfa085c17a86e90e0237e422c939509e917961488df702da378c013802d002615042a280e71bf6042c9538d4b1242379a268c427086a38040cc8deb02da378c0fa82911bee29d408a803501ca0d0c6f98ded076a102c26884690346152c2f98df90e6a143a21ac1991bd605b46f185e51bde109c14184348bcb179407282911bee06646f5869d02da378c0fa811500260cec6f68df30476361c20583b514a216f44978dfd1082206c9ca81a28bcb0a446fb81991bd61a740b68de30bca1ade141842a8bcb0a446fb8553033237ac34e816d1bc607d4043806714ea20044019075116210d42f28def0f7a4d2c6a58017000e12c40af90908bcb05b46f181991bd610d41d88df1052237dc2a981f514ea021c033880120ea1a74157934d1bd110d61488df70aa605b46f181f514ea021c0cc8deb0d3a426a215c2911bee05b46f18115004e00b400980e90516039c6fd855b0aae37f44968df883330a446fb816d1bc60454013802d0066004c0cc842b01d20a2c2138dfb1bde0cf48918d8b227e0a642ab8e011bfa0eac1538df91bfe1a54496442b833210ac0b68de303ea021c1488df714ea10d470085e506820cf46f68df31bde11a41d78df105560aa46ff8d4b0d2a1f422f2c4351c02021c0b68de303ea29d40338195033210ac3ff9025052237dc08a803300260a641d58389132e430406f812f1bf616f46fe859f09c3156c3214435810e05b46f181f514ea019c0ca819908561ffc81282911bee04540198013068a0a641d583892182037c09785bd1bfa167ca4e442b852237dc0b68de3004e00b401980130a82154c2a885451c0237f46fd834529e244fc14c80e70216219c6a54199833237fc2158427169910ae0cc8dff169a05b46f186931be606646ff86a51c0210d403382911bee154c0fa8a75010e200447984691bda067420385e522b906760b68de3010e07d408a8a7500ce200444b87fb10363abc215819d1bce10dc0df822e88d305b46f1808703ea045453a80671002225c3fd881b2362102c8ad81bf1d5e10dc1178de6886b05b46f183af055637c20cccdf3032a0a446fb816d1bc6009c01680130d8606641a283cb086a15042a280e71bf64a9c56181110216379c3f08def1a96202c88b818107562b6a21ac16d052206543618199068a0f2c3498de303ea021c6fb806714ea20044018897116211a425584591bf2392421a8ded080e1c048ae446982da378c0fa8087052237dc53a83af1be20aa43e88d4a833353840cc86b70eda04ba148c16d1bc6019c53a8c9309c21bfc3498469107a37ac35986a71c0237fc45c8de5010e07d4148880111e637cc2fc8def0e531d0439442918dfe20f46f58291004e00b400980e90516039c48fc5591bf522e6095812d0d6920f60b68de3050613823fcc9db0ff111a62a084e102da378c2638dfb0a8637e4234883c90ff05b46f1802d002621fa37fc6ff1ad121fe0888df322460ed46f546ff806a1bfc25e8d7f051605b46f181fd0a8e2b3c27083ab02da378c2608df500861ea441ec2831bd51ea653a8ffb1bda02244b546ff89c2)))) (q (q (ReplayFast.packedGroup 6 0x158c19f8d5c8b83009c00981728b7f37dc234c027002644920ccc3551bce009c3238198888715148bb44099bee37ac2348de9046e102470089ff135e4d2c6a58dff21920d544328de71e06110c5094469865201ac1458541004e004c5048e010ac615a46fc8dfd011611642349143100223dc85a869920ea1f848598dff095229c41d58847140511a6013801303e607f46f38de306aa11a46a5864d115e22c483a87eb0d6e211a204c349153625c46a542619c02158c6fc85691bfa1164045823500d60a2c2a0827d047e091c6f48ded064e0be46ad8261100242d45aa874d10a642cc94184a909561bb42e085bf0d3e10246f940c99bde1d3421385670abe38046fc80c9047e091c6f48ff31bd903262af8df9011615946fe85671c021d342a08427004e0a646ad87ff1a960d541548de71be2237c2218de30192546451f47ff80ca022c19685411b0225ac954803b08b640823e8c29b1bd201043e885670abe38046fc82a71bfe1cfc4b78da08fa310bc1538da68f7b159426085d11bea12f48cc84cd008600c46fc8dff085e37bc3a6896e885f004c05f91228493101c90b418d830206345bf40bf821a379c05f818d1b5d02fe14d8de9008204346f381111bf603a401380bf1ff60a8c2178ded00f2380412487eb1b22378c46689430f5347046fe40bf822237ec0868de7054637c456883ab053637a403280e9004e004c87d87e1218a223c6f9843b017e36b42178e008f2f03a403d46b7875605c22efc56d0652109c032869313b623dc2ef85491bfe1a8c70044b18cbe1a3a253d3b9011637e2252c17302e2173c2ec927c88d3009c00991a8885710ac1458dfb002603cc6f390ab004a109c6f7828b1bf6004c03a83a5124a37dc0798de7017a111c6f98df108d20a446f544698d322954a94442b9bc603cc6f384271bde0a2c6fd8013030a10aa1d2c4271bde0a2c6fd833f067a0cec7008deb1bda1a5c857884911620e946fb928108aa10d62698df4874b352c2138def067a37ac19f8e010d2e0cec6f690af108a23c444a8df3074a0a1e013801302e605c42de85e3075637f499d89391086101c2f98286874b03cc6f384271bde0a2c6fd80131bc60e94215cdf10797111c85543a5884e37bc19e8deb067e380434b833b1bda42bc84587e1108a40946f981851c12001403e42c1802603a41458dfb004a109c6f78d8b1c0224940738df70aae4a0422c8df8852300942138def051637ec05d80e9002601c419e82a52246362c89f89251a96155c7008dfd1bee03cc6fc86951bce116494088af11e6412437486eb1bda091c177836521550a1e82c8de4842f11642a788a7095601ac04583a51bde109c47b802703f607fc6f18199a1da37f20b6c1f3257d05a60888d8a816f379c6a58181016e37cc05e80c500e205765218dea816f057400980b7067e44fa0aec093004a37e46ff854b12bd02de6f38d4b1bde05742a0801301ce02dc6f588671a9605740c08ada82bb0d146f580b7924237ca013cc93006a0a446fb81991bca04ac09680270a82154c2a8854b1c0237f46fc860b0f2e143a013c1991bca05b46f18a75022a009c0168013042e37f421580b702d23804234856901ce05746fd92a7228e042c6f38def1a9606049c8415d816e085c6fe81691c0211a41e5842b02ba37ac1488df702da378c53a8115050e379c0f78369033a22ac6a582c1272d0a1e1488df702d2380410b8dfd06aa352c0b68de314ea019c21580b7079611a42fc911e82d302dc10b8dfd052237dc0ae8deb0d3a0f2c215816d1bc629d40ce81ef094e379a05bc42b02ba37ac1488df702da378c53a80b7086a0a1c70040b781ca10ac0ae8deb052237dc0b68de3022a02e414584271bf637bc43f833f067605a47008ded10221a7405b4435885605746f5816d1bc629d408a83431be637b40fd83b522610a1e34e82871be510ae0ae8deb042e37f41488df7002616f4215828b084e0f2c6fd8def01ca21fc19f833b0c8638046f6869d265e399421a442b82da378c2fc8df3052237dc0b68de302ba37ac0338a75076a10ac2528e0108d242d486290c909621a646ff93b3108e280c6f444b194ea057484d8dea894b05746f582911bee29d434e909b052237dc0ae8deb0d3a1c6c10b8dfd0332379401a808901162a3c6f68df90ac2182c28787030d8110ae0ae8deb042e37f40cc8de5052237dc01a80e5085602240458ded1bf20d0c305850f1c021c0c34e86c1151d10ae0ae8deb02da378c0338a75216a43242158e0106862fda215c2911bee29d434e828482bb085c6fe815d068237b41a28e01011229d419e8def084e05b46f180671be607ec40188bb086a42d485080e5022a004c2158de7094a22ac4918da4894b16f43214435833237941488df70be6182c49f8df8885705741a280e501a2085c6fe81991bca004c80781ab2401057610b8dfd03323794096812b02da378c53a81150066324c1e5815d08563804358846905320eac2fc90c08857057421582171bfa0f2c1488df702da378c2588d4b06d2379c2588d4b052237dc013802d133a0a6c15384a5256d057621582171bfa0f2c0cc8de5052237dc0b68de314ea16f421a815d0d6e38042588d4b0302379c2688df90116265a35bc16d1bc610d40ae842b0ada085c6fe83cb03323794096812b00ce29d4013802d0066) (ReplayFast.packedGroup 6 0xa960648dfb050601c46f58329084e0674143c69912a109860648dfb0026428c0648dfb050601c46f5832900da352c2138a271c0225441a186991bda42bc424908b11621f842568009242500160648dfb050601c46f5832900da352c2138de304c21a4c1438e0126a6424c2a88df91bfa02dc1528df3076a5494422908b204a1f8481e800524250a960648dfb0b7a406c268860303ce403a143c06d1a960a0c0388deb0652109c51342619bc60a0c0388deb065201b46a5842700ca0984700869d0aa617945479073213623dc003815f26fd09860648dfb050601c46f5832900da352c4a88699212637e49dc8ded215e422c3f0921508690326251828300e237ac194806d1a96109c00989ff0812151470093530d2603246f680910686039c0378de30bf2129c10bc06511ee42d44b5911f0fc2432400390fb02be09fa064c0c91be5059e30281b6819301c46f5823b011215140368d4b05060ca42138065004e004c06490b5223e43242de827f076a1bb2064c54500da352c14180711bd60ca4013801303f6378c064827f1092422c3f09213001205cc2de9086819307ec6f183ab132101c606483451c020a0c10b8dfb0e8e15241a08ded011237cc19280d700e2109c0368d4b004e004c1308de9047e0a1c6fb81671bfa1ef434984b9052e05e46f181fb1b11059e0368d4b00ca009c0ff8db311ee00ec4618166850f0d240368d70842f032414183411bda02246f983451c020c94213806d1a960a1c3a08dff099213546fb8df50aa61154021807b12d61f840ff81f703e2229c10b8dfd1bca379c2548df90b7a1342143c325068a38041a08ded1be60a1c2138013054a0b04430894106b6379c21b90aa858322cc39342a5864a0d1470083411bda37cc0368d4b084e09846f485531bee12fc6fa92150fd221a4152428780da352c21382611bd21ba43758df913e237d4021807b0fc21fa44538869050e0a96511829d1be10a1e3a0871f0e3a37fc26491771bed0986044806500820be411c807b0fc21fa44258869250643841608353084a1c7c47b40c980e2004c0648dfb214637e414382611bed0a1e0648dfb00e2004c2ac80e7004a0a1a130c0c91bf601c400982611bfa156c073802512a109860648dfb00e22544141806d1a96004c01280e70aba380434a832d1ab6424a064c0710506109c1a4806d1a96019400983331bfe00943a680e70a820a940648df7135e380413085690ac60a646fe8df90756356c04583371bc60f0c6f894fd1be50cde2e18db70c9a001445887eb14990a960368d4b1bfe0a0c213802700260cdc6fb86b30aca157c25d8e011bfa37e4149828d02f20a943ff43378d2601b46a582830e9a109c00989af1c0215a42b1872f1bfa37e488a88af216621a446389431bce08c421b953d06ba37b417b9036866713346fb8283069201b46a5899d085a3802160c32714510a960fe8de2853f010c4b74283850637ba143c4c91bfd0a0e14182871bd625446fd806d1a9637fc1598de900820af46f88a4d0fc2422ca7f8df2851735dc6f342879b7a0a0e0368d4b002600941418693050e37ac038842f053637a41458df70d2a38040b482c0851701b46a587d1123d0a1e141802500261a5c34c8e011bee0cfc8b74283850e01bc0388de31bd60a2c14f828314010a7e143806d1a960a2c0388deb00de10ac6f183ab053e37a41578df1030a25f214fd57d05230104882428b850e01b46a580711bd601cc6fb806f0856378c3618027002637cca80833503f64d4c52190710a8a35dc6f88dfb0796379a143c28b1c020094361806d1a96004c14882a51bd61aec19b829f224e039c6f683a5215e37cc422889511e20a1c6f181fb076a363c39542a5852200940368d4b004e004c89184b71bee0a4c14d8de9066605c42154291804a01b46a58013054a37ac217833d053637a414883331bee24943e88dfa866701b46a58041243a37e42ab82c1866637ea152c28b1c0200940368d4b00260cdc14f912701ce37b41d290af21161f841528df70aa64d4a152c06d1a96368c03d429f866e00940368d4b002603942a0829f26a637dc49285650abe37ec6fe8df91ab6274a14fc06d1a96009c009842b058222bc83a91a502e10a2e012806d1a96004c0b4833f1bf6039c14585410ace158c2b48df71bf237f488a808b216648740208de9053637ac77d8df282cf00e422d84631bea21546fc406d82ce37bc1588de9054a37ac00984e31bfe0094036829f051637ec0b48e010d2e4d344228895017202ec15d8df106aa379c6f983ad0c551bb60b98de2853f059c6f782a51bd622042718dff004a004c0b38def053e35742a082a51bd60d546f386ed1c021c1c2b48df71bfa1a640f991428ddb138c6ff80250026059c6f7829f1aba15041528deb00d20ac46f483551bce1a5c9a690c915d237fc6f586970e36022c5478df90abe1aea14fc1671bde0a946f584e31bfe0d546f38325067e0cec7008df31bda1a5c0f88d8f141909261da8d72833309240da41679b2a133c6fb86ed1bd60aa40cc8de31be20a7c6f481671be506661aa8de709c637fc3a681991be62504234886b1bee23342a28a3c8ddb138c6ff802700261bb46f18199100244946fb48018652151434c8a3d118e42cc86491a68ddb0ca421384e31bfe0d546f381ef099e37dc2a295228d3f)) (q (ReplayFast.packedGroup 6 0x14066800d001e37dc00992a7139e151c6bf401380da004c0028113001a003c6dc4013801a03140388de3000a03a40368d4b022204346fd8de7002606046bc8dea8027003c6fb806d1a96151c2a48dfd1c021acc3de400f80e2378c002806d0a8a154c2a88dfb254e380405b8dfc801b01c46f1800501d201b46a58df303f6003c6f7810d1bce06040ae80711bc601b46a58005001e37bc0868de7030237cc074829b1bd201048168079001a1f844058e091b5d003e00280e900da352c03280711bc637cc0fd800f216a432447b87e1002637ac1da8850802702fc0388de31be607ec0368d4b00ca0014074800f11ee1f840098df500e600ec0208de9047e001406880cd019601b46a5802705321a4c01c944908b637e48498df680e701c46f18df303f601b46a58065000a03a400788f70fc20662009c06d1a96010c009400f817e37cc0388de3000a03340368d4b004e02240458003001a003c6f68df900e637a41208a971bea004c3f0880b21160b8c6f5829d1be206147044013800a03a40368d4b004e004c1608079254e0a2a039c34900e2378c6f981fb000a03a40368d4b04a603246f392a702c637ac1da8073058e135c6fa4163800a37cc05f80c91bce4a9c0368d4b011237b400180711bc603a47fd8163030a37c41558dff0e9a10fc03d41638d2601b46a58011001a01c46f181fb000a03a487c8dc50fc20ebc45388b31be236fc1558e010e5237fa064c06d1a96021c6f2800300e2378c0fd800501d2009c0098181087a47e487c81bf0fc206d44478407086102fe0388de31be607ec00280e9019a01b46a58027075603246f5818d0112022c0068ded1bf2091c0b18df5152e37a405f92a71bce06046e240bf811637e400280871bca003400183ab00e2378c036856d017e044c0cc87e1101640f42de84c11bee037c2688dfc833301b46a587970009058e0c6800d00060eac0388de303f60014074806d1a96058c6f7810d1bce06046e14163831a021c6f2808b1bf202246f6800d075601c46f181fb000a01b46a58027002606749538de7030210f40b190df102206fc44b8198833b0d241d580711bc6001407480d300da352c649856d022606744058163030a37c41df83c5042e1fa43f58869119a0aac6ff874d06b615d41ab84370a220bdc1178a4f062e52bc38193fd0ee5085e03682c11a9506760368d4b0fc20b020c6c3ab00e2378c0fd800501d201b46a5806511ee42d43f0882f214206740c682c11be906760388de303f60014074806d1a96019401380131bf64a9c0888de71bde445c21e8eaf1bca355c4c7418d80e2378c0fd806d1a96001407483ab019a032c0138c93017e37bc4068df1077e0f140c68aeb1bd1063611f845e817f02fc00240c980e2378c6f981fb000a03a40368d4b14860eac0388de31be607ec00280e900da352c0c08de7254e04346f780731bea13046fb82170006003c8ea921280e7010c160896b0fc2003c845827e80e30014074806d1a96019401380130b8216f4039810d1bce0324453828300e235dc0c68deb0bae37cc6fb81f1066a4f1a038c19d1bd622040ce8deb00e20eac002807304c217043cd80e900da352c8eb8de9055e26a2141c00500e604446fd85c10a8a151c6b68df684c306746f580c9211601c41d5912b1bda01cc9598de9276637ca124c6470c610676038800500e602fe0368d4b052602fa038c071033a37aa038c5c100e20324453800500e604346f381111bf617042de80e900da352c01385451c1e19342578e011bf21a4c9dc8ded065e1ff40f987a8833b01cc0368d4b053637a4020800500da352c03980bf0d2604446fd85c10b7a395c03840c9800a01cc0868de701d201b46a5802700261f840648d7721f503260028073022237ec0868de70b82174c6fe8647019237ac41780e900da352c1e1818d15a237cc6f8843b044903263f0800500e604346f381111bf617042de85d70ba637dc6fe854503e6220406440738b8201c40ce87e12116229c6f780731bd60ca42e085bd004e004c2e98dfd0aa212a400b86b704fd0676013801302e237bc0398deb0b8216f41d58995065201b46a580050aa203240f98de7254e29344288009210e2122064c00501d201b46a58065033a0a1c0648dfa80e737bc2e085bd000a03a4065806d1a960194013801302e21e6c1e48df3065611a46fb80730fc22f4c876818d1bfa379c2a88d5b254e032688f8003149901ce6f7888f0026009c0b883c31be237cc21c832b075643b46fe8d5b0865001600280c90bf2378a038c5d71bed00161528dfb04c20a0c0388deb065201b46a58427004e004c0028df500860b044b587e1001e422c13f83ab049237ca002c3371bda024413080051bee01cc14180711bd60ca40368d4b084e01940098333216a022c6fc855f01ce0d0c70083550d26276a1aac0051bee01c46f584c3151e1a5c6ff433784c20a0c0388deb065201b46a5842700ca022485a833380da352c1528dfb218a0b046fa80051b050b060218a4c854b00146dc4261800a37dc1308dfd0a8e35a2130c0051bee13042e88df51ad201b46a58043018a00146fb828300e237ac2a18a4d1bf21f842ef9198819316fc002c027002603240628004819303246fd806d1a960a0c21380711bd60ca41439352800b00148d4800500de0a942a582611bf1) (q (ReplayFast.packedGroup 6 0x16ae08e8172880335ec0b943f788aa11fa0bfc14b155a1dc4a95406fa04a3cea00dc7cd00361f140bf401b803601bc55e898107ba52e44ef406f80360f944c0401b803628dc530401b8bda10040bf87c50b56191400d83f700de28144c08a771d56057c26e8eda95ab1c343d84ad18c2e4982567d08b0fc2484a565c54509512b0e38a9552955f02ac38b8322953702e403c4a8d83e608821d7c14b2a561dc41d1401b8bda006a1d2c65107490eb61d783ad1d950ec61d88f788d83125449644018bda100400d46778cca1cb4360441d8ca21b1433b42eb85d61072542c773082a543253ed45b09fd29d659987c5167129c63e28bf494ab1efc5f74a518e26126c30e9384949f124cacf412d825a4a1a525c5151055291e04791748c6714640248455088655b424041838c6600440c1416d8c8e05b2521c7c118b5154e2a984ae927739d447f893a91232244772854d1dd122462a8854b1ddd06860fb8e490816224440d81a0947f161c5fd459f8b3e167401c4947887a425a3d3c5490e8e15da371c6570e3a062a347d3b5128e1a3a1f4c6e30f4d0f9e1f48c11162e0f9c5d44a2d8e7e2c54ac38b1c94530ba48b145238ac6148a513c953243e4542511c0911495285e043914082db150c07d816d22d9284e19480f520563be20c4c0f503124852506caab07ad0ec61d88ee094133f5c4f28f6e87d30fa45c38ad494072da45b586c516cd28063db94ed0f7127fe813884893eb00fc079818700f127c604483272169278e8d580432add240647a91290c990e9623b89010749276e3b5876f0d71273e1458a928b1f161c0cd858e938311bc9e54411841206e2125d1f3049610424dfc7c717dd26e6a4290d8936b1cb490849af806a008c0ab43e3a9e641041f1426f84c609bc01c445f88aa117a4d4c0f906a6545411249a7a6e2415a364c6c9164a04dc09a8b948d932c1c563813b15b110865f786c917d90a0e1418b1c88231084208499d9d12275c759499785520f5a198c33506623d524cacffb05320d1406d49918c6e384a1f4c3e907d62bc2426c76b0eca1dc4426498f8f821efc62441bb8376184a4c3c7c5184d21460f688508f7b19943de48238dda208a16ec27505b917060f685c085c70cd417149698aa225a24bfc6df27dd25f6077950292e30224a9c48978066225a4b0c0e12941257e0fb8b0291eb152c47a495d8a26365a401c7171005254e2a291aa8d3f024c34f4951822246fa49fc203215524e630e8aca92630fe4919492f8cca54fa496c65f2861249661e8c3e924700f4a8f491f8aae29f2486c617248d109e0ec84268857074421548f38e1a46f20dec2070379237e0829566917701ac8f246358b2e18d245cc38925cd22ce2a489e29157019c9d14897803e4032447c0f524392206080922290ff04049cd42618c160982433c05f20b52146076895c909307d4a8848478a9a144c3238a8b10b22512421c3430e0248e2420c1ff25d920f60a481430ccd208e04b8378903f1dc43b487b90c121062408cb9f0f8a2eba407c36b045211421dfc6e5077d203614782930e75200e24988018dca4c823ffc6e50ab11ff614993da8fa71c541b293ec87c704ec0e443db87b62e245d983e316ed0f6e1ed8bbf07d22f821edc3db07be304a3e8d11902e118e631c81a68f7b1cb4908870b0e220c5a3d4c795079d0fd61fa81528e570434118472982be0ef2393c21502be102238fc6e322f51c1e78b8ec5030236c2381c23b2761163e276858f0ddd1bb6387900a89ff13fc3dc44b18e1a12c235bc377125119e62a285748c63012423f9363013918ae12d88fb10de55ec33c40c981921ae22fcc36b08a117960a485b928990da62a283688bbf07bc11045c1830e254a2dfc5d3289d16be39b87b48ab3124c34844ff88961124a7687b6837706d40dd82090c1912ee01e8047009236a2256c02100660542253c0d1237112761cf929c893314fc30c850f0a6d11a63c887b888bf021c11c87d3236110fe33a807d26ea120a21dc5570a0d10e62a6929e886b29342a2936a8867079402c81e288634864326442f85ae519a216c11f036d10ae08f8201036d109e080842580b202ba204c13507ba063ca5d92ee87df2bdc1f743f38ac64d0a1f7cc0f17450f2e38784fe8793012407681c3252e067a1e2d2490d190efea7a941924924c4ca3a42dda0c61b9416e43a78d1a1dbc1d343a588ee19da1aac49d27390cde32e86d709310cce7dd8f9508163c2a197c37d155e0fcc86a8448854b40dcaad428b806a008c0a742878126158495a406d80da38ec71182f91c5d0a0e59c8135176509fe100954684c30824a5b42178eee39b20ced17b280a0a9c224419982764dc42d7418d8e220ba438441858e1e1c5c1bc4163820a02b20aec201279e512c08f942a819b1c5c82740c98ede1d9c1e740bf8e2a09c470140b78a8e07fc47b40b380b64cd2039c1c7214d01c62a380f10a2a17dc0cf8823103e22ec3f984f100120272036c06d1f1a0bf47a0406d85fe0bec79e40278a4a49a401193e6802703ec8e5400f80ba5122006c525016500160388de3001a004c6f580051be60cac1d78daf1bdd00160068a471be600140888dfb002637ac0388de300da352c0078de70302003406380c301d20ce44868e0100f21f841f789b480272204006400f801a00140868a46801b) (ReplayFast.packedGroup 6 0x83c2f484911712290c30e87790f821e844c78bd718c61e4451783710ca62d8ca58825b10e621d41cb8bd1121e1f7c2c08587273a31440988b531b422c3c0af81911d7e010c4b78adb0f6d083e349821b17121e7c3e087a105a62f5c6318c5b18321e443298b0f041e17a44c7420fa5e221d43ef886d10f221cc487813506e2057c20486d50422083c1dd8191066a1edc3fc871b2905086e52186c71b6637ac5c48a430f3a372c3e093d717ae318c3c888dd0b0216142c18c51131e186425c86370bce49ba0ccc85f0f7e124c0cc87791bce086c30e914e8437086c24981991b661f041698c1908432d8c04c85e90f82318c32b8b8917ae2d8c3d0877f131e2c3c0af92f1026a410c36a8873032a1a5c48794450de20b5c21044938f7e086c249934f033217a43c88b89004a290c3dc94f70c4a2da4104863d288a0b4c5e687c1131e2f5c6318c5117de194c6c044938f221e740128db71819066642f819905a71efc6d3419991be2e243ce86c303321efc3e087a127ae36cc5eb8c631bce0dc45a886570ab2124cacf886d04a61d9ca0182d30f7216144c7863718a1066646f821b0f3a00949a787910f7253dc5b482090c8251143cf87bf0f821e844c78a4317de06649eb48df8f7e237a00cc019114a120a46fc21b277a2e243ce87c10f424f5c5b18bd717423064598809916a204ec43a8005105a23544d7924520ae16a493893e7032a31442c092d7131d086e6168de91002237c10d4deb8f822e826dbcdb90f722bcc2ad8db69bd31efc616802514861b1c6d9836529ee11a4579844c9b97290c5c4879d0f821e849eb8c1916622f5c5d084771b952f363c087831799379e6d986c7148537961948ef89bc719048b941af806a007c6078b4d05ca06bc0734ddb92161b326ecc13520bd2f2e3bf8bca9baf0ffc1d7c14b075e0e8c24b8489170d37461e88597186250a21d4c3a10752051c5c348418aaa21026e7c05f0071373622681952485372e1b88dca9af30ddc6bc4bcb8f021e0c5e5468989361a226e5c13b27e909ae1358aea9ac31c5c8f64b77889a06946b0474584121d12570cb7707d62b826e4c10527e137163ce93d69b871e441bc8bd716c6318c5f7940110e6216ca518469069253dc3db844d286e1cdc10280e69b83054c0024dbf823a2aaa6dec79d0be12f963e18be489ff1e5427f40db81b642fc399850694a30b5c5be44ff89fe30321d3c275074d1a2630f86c30e26294434881430d11200638a880084ef09dc13380388cc7048ca6943a7804a1b0c34683a70cc2198c0a24db981a203942bf4db7a58a1132344c6c328e61ddc01286890eda1d9c6db46398052158415243d18b2e18e2152c5910c2e06ee0dd811f0c250a5e1c28379164649dc99f82a482d71e641e783d1052e05ac994414d8ef216443b94145829a05126dbc8670b7536d62c88da08ce71b2c3638db283330dcc2c194f30ce606626d9c7c118bd36be98c8569253536a62b4833f01cd369e3e08b30971300945118c2c87db0fb457a83eb17110fb61f691709aeb35d486c4145828a00e2064c799067e03226d2c385164649b41eb4da38ad2357239cc7390e6e039a6d0c7792826461a6cac3f927e5364619580b69b1f1efc52143d3823a0f4a6c5c29328f10b4e2c1813b05a516662cc8b9c8b5b16142d690d89b1302ac31081e48e5f1cbc39880e6939f273ca404d87870a55026c1d33f07ad35fe3ca93191afe4a6a6c0c587264d35feaa692769af702641f2815f1c0935e616b925491c323843004d77833652b24e0c9c1125135d60cd94929ae754743db4d718f2229f2333c70f23d90d563c886670ee504be0978355007135b610181768457034c071822a9ad706941b04c2f8452089c80c801b185d18fe31f80e69ad3381475b82fd1d9924062fb89009acf359c6b485150a2638f26b4cfbd0a3239026b3ce431f9a145c7df4d63864e3d522d7c33f089907a60f494f701cd07a63c9863f0b5d06c60f481e682bb0ffc0ae8449089606c41b5822c9ac3516c6a5c36b1a95288e3ca84fe8e8b1b740db838d288505769df874506fe0ffc224844b29f20d8c0ae401b8036288a523c01b148d167e00d859e94fb006c53e48678036219a500c01b140109be00d826e907b006c41e45e5803617921e2c01b07890a1e00d82868ccf006c3334b9d80362e726afc01b2145003e00d800e952f006c54b4169803605a26aec01b29a1356e00d93989aaf006c9244d4b803644e2649c01b2aad30fe00d9422987b006ca934c0f80364f721b0c01b06c12fde00d94f097db006ca7643bf80360efa5e9c01b1ae918d600d8634975f006ca244b9f80364c7a0a0c01b02812e1e00d92ac96ff006c8714b6980364eb25aac01b23412d3600d9460964b006c9894b078036449a581c01b256d2bde00d922495e7006c89e4af1803644fa073c01b01cd00e600d803895d7006c7fe4ae9832a4eda3eec6510f0a1f7256dc71b16e92b662a38572957b546c3db4aad82720f744d344ff80360fe427f432f8f2a0cba53bc4ed24d5298600d84fe946f1c6c31293228f7b25ec4978c250f7912c63c8911c831b0ba4a0e818c816b02d4988805b0961281612d8d628cd719ac3b949df871a0dfc0a7466b803619aa4c0c7350f6d1f3600d945883d3535c0f4464581ea371216fc04705fa08e404d90db05bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c2301c7c70f8a2bba2fcc7f90531167680487b68a6b125c56844f789ae2b420d3c63d034d02b69c3805902c602b429a80d32711121e30187b487ff1efc5f243a38dbe1ae20a2c14518190e8649b87a2870726744eb8d6e84db00841364377922e16fc014433d97e60b5c5b3432fa612167c30742d1836202c40679058854b06b430d859d0a0a184a13cc58311f109d6acc831c84e730e4620426d859a0cf416442658d8a2c720aec0e1019e0db20a2c32f260a52e41ff83a104ca09cc13c8793028a0ffc13c879329720a941ff82790ed60e8c3c883a104da05741398275260a1dec01a81510b6e1ec438c844906c60dac16880e309ee121a168c0e711ba112c10287ba828b05142f8415d98b652e41ff815d054b0b442f8415d98b652e42f8838307420ffc13982790ed60e8c0ae879104ea09941298c5b260a52e40a282a5179a1f146258bf117b231746298c6106ee1f721c1cc5b297217c41d0826d07fe09cc13c876b074617e462d83830cce31ba152c50505491f762c387dc98df1efc4c782d30f822c3c5eb8b631af630625acc7930e662d6262dc3ff260a1e4c5304635a8be40dc1654487890e18d2607c6e722f52a9e26c84d7059518d65b48aa70a6d140623b8c4087a30f44280863497f313f44824bd38f8a314a5e6cb39189e2c745f08bf518ce35dc62c43a187fe0e84982876b14c12e762ae92c495f72bec3e08b0096c31f045b0499d933a061c0c08e6e8b3319942cd859900712cc67058ed105f63b5a4ebc9d71b092ba65ec8adb8f8a2f82280c50101cd2a9e85e90d0828b2e1c0a24a9f9b3e25ac0758e428d2f2a7c34b86991f952a7e7b386951ee12a461a182ec94873ccc71282fd1ea928fe3df87c118c528de01a802302a127ee06880e104590c26184947c93d72dac3e28b6493b7563c58e49d3807e00f4002498581e608924b7cddd1b8e1bac6f045f9a0ce17e405649398e2647b20a2c145074524a6a2787b891bf043c2bf48dd867e1cea460cfcb1ee21a647eb489798de1f1463243a58d8a0e9224fc49f02922b423cfc5910f3e1174309487b89222b423fcc3450f6d0c86048808d06410efe38a83be8fab1c543bb8a0e8f4f1f5412f420f953e083a3d0c2771c051e7e2c893af00511d561c987550f451b563e1958a8d6f05240a18d568d17195c35b466386562a9a21ac455086918fe320863e894f129c57b433d867a0a620d7c02d035d032619e80c88c731b7c6c5441381fa1e9a124c54704910ede3b683b6875f03ec209436981e60da2168c2d1075d16d62da86628bff0f7497845e7806a225a2c9c593127117962d985e4832f021c0cb419d87f606722cad45b17a5124e20a85fe84bb00f412e443f808210fa218c0e129dd1086021843081f303e46a9401383e6004a124c1f3049101c60fc8070876f11ac1db441383e654ea1d4d45b181d05060a083a887072d4c0ba83830745102636c947a87771c4c34543a786460c841af82f482b30a9428480e302b218e216ec061094109e61ff930514c109ae96a85971739086eaa08468841f28fc5fc41998dbe27ac272412d8f5e1dcc6be812c828f1efc0a3417f86ee104a0a3cb89028e05fa0a5c4d913f5051e107814b0332051c30f8779171200943ce87c10f42303462d82111742086c5178b6304b6370a10dc7c1161e051c0cc814b042217a44c7815f0ef21e74606861f0f62318c62d86530d8e1e443c1820f17421e8401286c318321c6417b8365043609e41358c5084f30dc42c384ed2b3a28dc8ee426b82be0dc45c485e90f0600943618ad102622d4c41e83950daa0534439886d10ea09f44ed890f10f21f7c4c2871b0776063c0c884c70dde0cd40f880f313a6284c76b421b86e2318c329846f092e12245e88253098213645ae82c7007209f444b83bd18a221ec2c38928841f06640a380250f3a375c606414b9712052c0bfc7c117ad052e0128199028e12540a58b890c3e17a45e686c30f3a1f043d08c0d131e2c3c6318ba102be085c1bc8b6317de0b5c0bf947b04a6370a0bfc02502962e8430f86c318be05fc098952b28ae1db42ca82770d1905fe32b8371072a1b54439869725b1052e0a5817f2a5609e413541478f3a4f5c1078dbd028e06645c487c118b608446318bd70f222e8425c88dd0b0a086c628420f828e083a10dc6371ba1083e012879d0f82086a0a3cdc50332051c107819917121f043d08b0f18c62f5c5d0813906e24fd41ca846f10da21d4400888311aa0de45b1905717de3144aac861b15d1083e6e28b890332051c3e0898f161e2f5c76c8ba0828f00943ce8c0d1182418c16e8147041d0c5618a92788333066420483a708120664012879d084230321d3c495074d1086460906305ba12b41c18b248437303410883ff0435102661681990f820ffc012821104371e44530420f89162e1a0ccc7bf1bd60664107821b0812125436185e90c3a4d3c38990350a7e46642728803107d1026107821b092a10243e082d318be306440084208813083c10d849517121e743618a9128f6094c3e087a1181a0b4c5eb8c6318322d8ca00809910e621d442d882d060a0c1c16b834917de3734a22421b843637aa1cbd2092555086e5c4879d0f821e849eb82d317ae04ec5a8887511aa49c482b898f13223142107cdeb041e379a108cc5b0d8e317a107c1990436) (ReplayFast.packedGroup 6 0x11f43dc8da30f6d0616310871724e64b6c0f48a01030907a698a87bd155d06163108717015649d40f2811f074d02a616988e90c4202a46158229044e061493981e918b61eda0f4c2d311d218840548c2b030a08a4113879d0be207a4169837911d2188493987b90c6e13ea0c2c2d3015223a43108c2b04521c3c0c286bf0f261ee431f863729ee13ee3a993690af624d433884fb0f8216c43df87830d151afe474870f26d224d427d893b0f8219c45cd85b08cfb204431589b9168d00ae07284f9050e00ac3dd45678aca159c3dd457b927628fa29dc63b0e6e4c8a27dc8110c562d82054c2d3015223a2173d2730f721edc104833f15e24164305853a815311342258621086e06fc3ce867d28ca4c1415e836b06c60aec1bc82e7015213ec299885d09ca17c43c984b91ae513ee3d8927319c633d464787b90082541431f892919950b9e2268621273e079408f94d305ce550c2f842e78f3e416463784f90a6d03363108c2b0452089c1b2931505ce039c27d857b019906360c68a28874f53540aa8021074d19f63108437037e4554226946508960af415d8ce319ea34bc64781f1008201dca828187199632f448b811d295106c630f9369127624d440888fb0d7e19f4098846f15a206c2474c85f139e1d4c3e087bf26d224d4315886f11f60b4c3ce926316c64f5caca861f2aa60dc43888c630ca6270498e47bd84822af2169c1451b4e0b4a3c0c78116e10b4e16982118ce20842169c14511d20b4c3bc861d145e1ef442f87838f7e1f04aca8adf16c51e063c0878312062cfa3dec8e90f7a1c5c8f682d28f7b0b4c5708ac90f7a2d82570c2d310222b263bc88e90c3a4552481c25b12050b4e42f879d05a6372c9eb48e98ce205144744a61806a06da4e7c7c118d123a61088da7072e217c129959506e21e0ca42839282ff05fc1d347bd8c5631b23bfc6651ab50e5e61680dd1b1e1e743bf893106ca23a436181471c561c441cb87bd132247ac2f848e98f821dfc498814511d250f46de936891d30514a34477f81ba1dfc108c7c10d96051c25882108eff1f043bf89612a8a0fac9b489350c562e4a3bfc9610f82273c1fc879514fa1efc1698b0f07d623a409a8b5f168a1dfc4dc49cf97aa50f43d1893510de18ac58f8ac90bfe2d024b0c14510bd23a612d83eb026a18ac1cc893510e61e8c47f8b8e912f0fe414987fd18aa2aaa420cae107ca21021cbc365274a0e5c18e484196922b823cfc36b06c64c1407343d1947e225a018c03107a10cbe30d832e8d63185c3cf43b78ac60eda0b5c38902d51a062b48c2e825f164c09746398ac2273a2f2c1430bc916d60a2918689170ce4420441f81f635521ebcd7f16450f260f683c8866f36bc98c929b0f2a55d420f9277070a2c8c6c382e50dba0d846e3951d06461eac3588da50d02360a168c1eb0c850a56174953513590636174818d083648fc2b18d6a84eb5684999426b8f32197420486d70526130435e417f80b209d2096c1450f7e0fb206ecc2d02fe051406e863911d2197420486d7066e380caa483790f5e122c24a87990cba1ddc6158d5b16fe16d4096948d05a22c941358d85052a0f5a35bc76d0d6e54aa474c17f01ba23a41b18d7a91d30fe422446398c72125420480dd02fe05143ca929b263236bc6b78d73068649dc47485e90c8518e60bf879d12c2197431c85f092c303740bf81451b164a6c6d7879d11ba1cec4fd844f07b21efc3e082d327ae372c5d0468f9afa1a3a1e6c203079923a60ac8ad0910f315455583cc8d0318dc98c43c58f2a29821d0c44b14fa07549f4417f828a369caca8db70eee05fc38a91e7175505fe6db80dd02fe2eac30f83790f0605146c5877710be1efc3e08a3f18322fbc6288b6309da0b5c3d883a1078a102462f86571af21bd447493ca878b14343408fa487432584178417f9b6e2eac24f80dd185a179c9828d8b02fe1b941e2417f8c360de43c1879f032a1efc3e08a3f16c62fbc0bf83a1110d2eae6c5814510be1efc3ce8dc50f8251fc9eb4b9b8f3a1efc3e093d7131e37ac76c8b0e97271efc5b14b7d892a1022345cb9317362df45d585850d15372e09d931b267a1e8a5eac77f0f062f520acc28b02b1371e2269029215a2bda6e2c37107be37141ca4b518f7e37acaca83df26d224d4169886f07be1e745a893d69b8b41749b44db7828a362c6db8da726d136de169893510de05146db4dc38e1a197c225938d089936f649a886f05a636de3e087bf2b2a2c3c2ff8ba09b4f1f043df959507be2e824d4c32b087a26a26d0c20901cd0bd617f8e3e84eb09d421280d105e9360e6c184189b171b0c9e18146982b305404c8b569b0b10049368aab01c6142430849798f8225e26c0c0cf292d35ee3ca8d729aef2da429f4aeb95d61dca6b7c7951aaf03846b94aeb84a22baa6a9c0cf287531be2ae855b0f7531b649a936898d31efc60c4c5b8e6a1ccc0734c418c7e1ee261cc7c518810c5602d8314986b4b2455e49b5859e139c85f44878f221c4439689b5090e1ec25f2cc610f8a31b213cc47704f12f363e28c4e94e329c45f84b6796b6026460b4987930e306a577c6c311e6051a4ebd0190f7126764b092b0926f30d423b8c1a91f31d04a5147bd8dbe1ef23fcc59727bd0516a5c81448a031404613433d867a31a23eec7090e0a1cd495847199d56)) (q (ReplayFast.packedGroup 6 0x1fac4668b80973701d40678b9b23692e160858f6b0a8e033c5c288c7118a43143f78b971eba040c08681091c4a3c5c6d8851514f246d47478b9b8e0e175c2d54b9786563d8a5c9c2c11ec92e160858f6b01d215cc28a85131c4a3d940818b931eb9130e0858f6b1eda151c0408e2501fe040c0808db11eba2e1451e87f91ede3da426187bd1ec92e166d880651e2e042c7b5854701d2230c0018a170e0e292477e47f982163dac07485730a221fe2001c065118e230c8628013000601e23fccc2502163dac67d8413147a3dc47b786a317221fe48cc408182163dac7b6854701d202140408ec500ce07f447b8b848103042c7b58f6d0a8e03a406980d10196020478b81070a3a36c47ae803d00f640fc3f58519119a3d945c9ca3d09863dba5c7cdb1007a042c7b5854717710206042810b1ed63db42a38b8f0102004a5c7c10b1ed603a45c2c8c3170315cc5b8c51916df13047b2408180ca02046d8479780ce3b1215cce8f16be3da20b2ce2905723cca085c105021638946d8879702ca46d25b0c8971ea92d7e0df81c31dfa047c9c94165821e3c5c59f84c71ece1f9c41987e110161e5c0858db100ca043c78b81051c4a04447ae80e916be152c35f8f6916c216f42e98ec51092059477e8115150606fc8998f6296c309847b18efd087a47325afc7e1010a2d123cbc10b1b6201940828e25007a02140878f1702223d740678707030e3a3c2d585d70ba61afc3cb8b57968a1f825a4c707030e174c6df8e8e968f431490a469d9b623c5c8da8707030e3a3c2d585bd0bae1a747b34b4581f23d8a5a0c5ab1d1d2cfe0f981ed03de3db477e8ab11d892cf62e98ec4967729e47474b259e2e36c4383818721023a3a506ccbd0f6115ee3ca8a0d21190f2e1fc857a85cf1c5c1738a2f25b608a4113876118b60f2a2cfc59f188600e2590d1db17650f565bf83d4936b53cc4369051110648a44da923a963f0b9420d4b15826a17fc10a81ce95e3440490a4aeb825a2dba570c75f0f712b7e3058e5c8873115c28b8439172e027235bc5b929a51a3624a86b70d1910ce2198ba894331e745c480a908090ec604491b2875b55541d683b08d2b1cfc9408695143222bc0548acd92161b42391c72309e52b2639f8574957b2f840158bda955f566c511434786d60d1a34ed1ab095e3f0c34e8f6494a3359c52d44f989f22cf251fc3851782288a322c1170c8928a67968ddf2a0a3bc24ebc3d91d5527069be90d891a321bc46889c093a704d410a905e93830e543ad940c93730b5ca4f90d88777197436c83bb01b925e64e9807892df05cc5cf8170928b144c42a8457249d24ee035808b0a9642d2494c32926dd241636284809207474ca6948fb86f20bc2474c12d15990bce1bc82f2912f09040a2827a831b063414a487b8e2647ea41ec25b1079217612d91b6907b05145bc48219b92384450747ff8a32405422147fd81de27c23dec5430a2625123c7c0fd20da444c17b851129bd17ee40588a70b8615442fd938e8f07010c03c8c0101e63c62290c52118511e06032806b1ba50f4e145814f16fe0f4a3a9c7ff01b91cbe3ca888726311c3e9c180dc8dc700cc00f827a8d7f3d9c2a88f6c8d17009404680911f42394417e8f508cfb31846338c5317021b8c632466784de0c6a1c4c79b071111f6167946687db0fb423e45b198d62e9c1f58b148af74c643ca86d90af50f361e6844a8b271e641e741cfa082073a27ccb5702762c821e6c3cd09f504b609684f90db63bda2bdc7fd1042178c44b4389871253a20cec385033914d6145859289fb36bc321931889f3288c27c44fb8f1e51ba0a4c1490a6913e660683d9260512463e38b8488fb2f245d9443397661b145d6412d825a05144bc83eb25a104b609683d907890e9e02f827a868f18fc98c42898122023418f42518eca025a108c03d1df106c633286df0e5e4f920c2c27b04824642097c24500710336872892281530514015c2111b4e0b4c474862101521de451780a90bd2033416980a911d21e040978791015223a4169877910464c140668781025e1da492587670ed6199c9b48935122208a41138491273a04c40a181d103b219f40d882530056039c128818509ce2dd4916871b059e526c1a384fd051200e20c2c667044e08a4015939d03a2061448284dd09be526c1a282c684a3514489188dd04a2526c5fc8038805731bc01581858a6e07649ce412f8ef2199c4119369126a24443dc87b70e3615a44eb887b0b2204c40e8867d2b1a2412066c8e90152199c22680cd0f2647fcaa1833f2a3a1cdc3cf40cd85a602a43bc88e91046199c226945108964c1431080cd0f2211a43db871b0e6e1e043df879f0412519415181e3086604c441e936915d624d41b7886f122219f41ca8b3b14a25302066c2d301521de447488230cce1134a28844b260a1884aa985a30a222f2c06680e101c635cc39d946505460af415d87690ed61d9c3dd944f249609441049369025e079449a81310286217429588fb0cfa00e44b7893b263a114c020847f114a1fac03d8a4d01e63cba066c44d0896554c6a582bd057631bc2b380cd0a661392066c621273e07940a194d920b218ec27c8c4481530b4c474862101521c5c51792db24e61d940f48185019a0b9e310871725b649cc517876503d202ac93a81e5023e0b9c22641e98bba) (q (ReplayFast.packedGroup 6 0x38940838f1714f23a3c07480cf013a0ae40df81c30be6044e2168efc8007042c7b581131ece01ac2a284db1c4a000c2918f650a323d8c0838f1702123d74042810b1ed603a419581f101f2444c3f6874d02ca3dba291c4d90007136c71281131ece36c4001810b1ed615140748523124518262de89528a4748343f540038006136c712810b1ed614647b280cb01a603440898f6704923c5c5818aa6849338946d8810b1ed61514074820d0492058441888c70a0e3d94291857310a2144428a86079dfa542c7b445238216192c7b542b981d2033c53c809d11ea0ae2283c5450a32412a26dc00301fe04046d88f1702c243f40808f1702063d743f4886909b625047b144f18b7a174c1b48ec489b7000c08980ff020205842618f6502063d7408588f11ed5130e0808f1702063d7407f8db102163dac7b3854500d603a406980d10086398403c86930fc21fac862889b119a130c3a38f710e763d8c37481f11a9e25747aa87011ed1130e0858f6b114e254c2de81011e2e040c7ae854500d603a442a8f6904c23bf40438b4482c33c5c5a48db0822713340898e2501fe040c165411399f6034c00184cd1ede13047b285d102163dac074851902263d7408681091e2e36c4261829f1ee205843d98464853f152456441619eca042c7b58519012a3dbc00180cf19f647c4357829f0a6e354c755872d0be618240a383cf1dfa305ca318bc30792058476244c39e2e231c46290c50fde2e6c59d429f8c0e354a089c00309823d940858f6b0a32025467d80d3099a3dbc2e883490e9a133c6d8811309b6406414f85491ed23dc48cc860723e1000e0858f6b01a6033c0688f6d0a8e000c3238f17020e2bdc0868db11c4a3d741708f670986133426dc10b1ed603a47b789230e9a4a42261c00305c23d9c06780d101a6042c7b58f6d0c8e3c5c57b8b711c490b8606780d101a6042c7b58f6d0c8e3c5c57b8e25020e36c401e810d1eba130c7b484db0ae20b847b8832d1df23dac28c8f651eba0bdc17f82fb1e663d5403186a089b7130c7b480cf01a2034c0858f6b0c8e3c5c57b8e25021a3d742a384db05ee0bfc17d8f331eaa210c91c8f710dd20cb43a38e2d232a232a26dc0cf01a2034c0858f6b0c8e3c5c57b8e25020e36c4066c0cd1055130e0858f6b0c8e3c5c0868f5d019e03440698af71c4a041c6d8854708b214542618a4b0fe21fb4859889b0c9a189c27844c382163dac28a80d105ee0bfc17d8f331eaa48e437484f3173e22da001cf6d09863d9c0018e2509b63c5c083816d171e3da20b6c1071b6200f40b6810b1ed6151c81f82e1821a3d740838db1010a01ac0858f6b0a8e03a406980cf019633ec28885190a462e447b28f5508ba4d0419385090dd20b8442790bb10a643143fd93370a0e07e476280631dfa04944b742e185f60c9c03582e1250608d47998a97173e1ff40fc81fd1dfa049476244db810a01ac0858f6b0a8e03a40f9869d083e004c85a88c3049215cc6d8851902123d947ae874d09b63dba34ec5531b6204243fc45238a221464291845d1ec9154e0f9810b1ed6151c07480d30492231c47785730a22145428c8f691eca54249a0424980ea08340858f6b019e032c67d90b3218a46d43838187164a3a3c08e85ab0b7a1e6c2e7895315963d9422985b910ce240a0b6c06b02163dac2a380e91ee22d5c7ae810d02123c5c6d882491ed2116428a857302da231c4628553116a1c8a124cf7116ae3d740848db1021a3c5c035810b1ed6033c34e87ff1286231c46190c511da46d41248707030e16f45a047ff96ae3d740868f1703e604246d8810b1ed6151c07480d30e421ffc7b28553118e23bc2b9862f0a2217cc9a04553819e42cc862855312d246d42de8ec5030e2d0234ecf1703e63dc4042810b1ed6151c07480cf083e004c85a873f0fc242cc7b784d70d392d5e042806b02163dac074832d0826230c008c0b71ec5000e2618f671eda000c7b480ff1b62042c7b58f6d16ae00447b24b578a8e010c5c540119ed2022c0808f1702063d74035810b1ed600447aa8327083e23c63a684d71edd004602e8f6902023c5c0818f5d01fe042c7b580110a0e0c3c350d17f112d141e6d88a7b1e650046045806b02163dac2a38b568007040478b81f302063d74035810b1ed6151c0748cfb000615cc51e84130a223dbc7b886a11eaa27c428390b300211a8629193b90d424cca283c45502f3135c7b2401182163dac0818f5d08263dc42a380e90ae614445c881011e2e07cc07f8db101a6033c67d84a90fca16f42e186931d8a4ee47aa897111e218bc2f993fd0a0e1dcc01a879502f1000e0808f1701fe36c4035810b1ed6151c07488c7118642cc5c080130006285c00887071dfa12a45c2c5bd24d92e0608187f9972e3d72261c10b1ed63db42a384c3170a3da42318b811c4a03fc0818db11eba0cb419387f91ee23d544638523218a149c5c94b819eda130c5c28f6902163dac2a38b810fe21fdc86288cd0ff23d7408681091e2e36c48da8b9b030e3a3a5c0cf6d09862e147b4846301962e046d88109020e3d7478b832d064e3dc47aa85230e0214446108e2914f218647998e8f2a5a09046e74b81970a3da4061810b1ed6151c0748ba71eba043478b8b811d1e061c0e390c723692e9e3fc88c7173f43144914b8182163dac2a380e91736) (ReplayFast.packedGroup 6 0x3d947b48511268104860618e8f019e03440698af71c4a041c6d880a51eda000c85990c5236a05f4762812714c609242de8f6705c219340b640c3810202947b6842b1dfa07e406780d101a62bdc7128085020e36c401e810d1eba042c7b580a51eda151c5cb8a9e810317cc04080c31dfa04ac71281c3038a3c5c7478107021a048402f82c28243000c2f9808101863bf40958e25038a3a3c09080a50052055a095c0a500061dc42f980c30c1e18643d780290c2a3bf404081bf0196040478b81c11d1e048402c954f12aa0e741bf8b87070214140bf40c3810206fc0858f6b014a3db42a38003019e04ac0da8f63082a0e140ff8f550186389407f8103020236c47ae8f1712e2191c21e8833164a2612061c003010206fc09580cf036a10547aa80891ec60cc40528f6d03fe030c6d881071e2e071c2278e8e8187042c7b580a51eda151c01e8d9e8103042c7b580a51eda000c07481651c4a021410f8f17020e04346d88f5d00ca00f404082e11ece030c1248ec50572543c77e869d01363d8c6c887ec85732e7c40e4249824e175c53140c3814a3db40ff8f628103087c78b810702ca38940528f6d0492030c0408b8f1ece05b60b68f688493042c7b580a51eda151c0b28e25043e3c5c083810d1eba3d8c19584f0843f087c7b142438a322f14706421f814a3db40f9810b1ed6191c10681651c4a000c07480cf043e08841d7843d1eba04246d88707024e05cc2eb85531ecd087e0528f6d03e6042c7b586470a8e20bc0c1c8ed0c5d05960858f6b014a3db42a380e901fe040c0808db11eba3c5c032864703e603347b1843d06560ebc41788ed142e18b45c28efc819b042c7b580a51eda040478b864701fe03a476287070bbe20c48628522814b042c7b580cd1e2e2cfc1248f65043e36c4121878300861f8c3f780a51c1a1a82052c1651aa60ae471280cd1e2e060c77e81c11d1e0164001812104923d9410f82430986042c6d887830fc2226c0528f6b019617cc5458f6908c62e1c0a7418384923d9408580cd043e090c6d887830fc2226c05280031ed6033c09581b71506060a15cc2491eca042c066821f048636c43c187e11136029478b80031ed6033c0e182b91dfa3da409581b7081b17cc545421f814a033478b8003019e03fc712821f0386071c77e8e8f081a113e02989de843f042c7b580ff1c4a09247b28e0d0fe620cc0848f5d014a000c0b280cd1e2e2cfc3b7876b01d2033c67d8f63089e10f4594821f0802221c762815f164d02961248f65019a3c5c0858f6b014a3bf4391810901fe3d7471292df009214648308f63089e10f41958a251d5215143cbc4cf1ecd1c8e0df82491eca033478b8b3f02163dac6d8824300863564350c0771c4a040c7ae8359887a3d8a111c19f02363b12052c1bf04923d9400180cd1e2e2cfc3b7876b0ee2042c7b580e901a233ec1118db1048601943c18d59218a389408184c3014602947ae8a8526623d547b4854313e1088e0df82491eca000c0b280cd1e2e2cfc3b7876b02163dac07480cf19f6042407f8f5d1c4a012428c8e0d0d3a1fcc3fa883310d23d8c21e832b04460d642b784010f2e432a124c249091f13646d842b9838e0ae2152c5c11df909260668f17054a3b140f7807504860194001810b1ed603a42608f670a8a09240818f5d21fa43144f88f55049a123c04580871ed23bf4095800e891f3d8c03a80cd1e2e13047b3824902063d740858f6b0a8a090c03280f90fc2148a152c00302ca049c5554243819a0594001876f0ed6033c67d84010e0d03360b280030ede1dac0678cfb020e36c40668f6504861004762817d1d1e16e42f884d71d55090e0668f650196034c0688b031eba033c57b8e25020e36c4001876b0ee2042c7b58cfb236a1f8442582a50a2214547b4845d15be520477e86e9048624ac0e28e8f0242018401c8867049a3ccc9418f548487000c06880cb05ee0bfc17d8f331eaa090c0318b5505d90a968da87e30fde00f4001876b0ee203a406880cb19f62564714809d05ee0bec34e8f33037e3d5477e824300c616d417681c516aa123c1bf89af1d1d033606580d301a22c0c7ae80cf15ee38940838db100061dac3b8810b1ed603a467d85190d423bf40668d5912b2071417b82ff1d1e3ccc090805f10ce16d4229867126f1033606780d101a62bdc71281071b62032c5818f5d02ca000c3b7876b0ee233ec2008ec502fa3a3c6a98121019a0bdc17f82fb1e663d54121886720220bb415282f2819b042c7b5851901991a8606780d101a62bdc712810b1ed614640658b031eba041c6d881650d3a20ac3f6889b1aa609840c1c5f303051a76001876f0ed61dc40688cfb05ee0bec34e418395163da20b2c6a102ca17447b3416583063d9407f8e250092042c7b585190b7a254c45488b50fde0592350c5bd03063d940858f6b1b6217447b380430869060e0858f6b030615142608f668d3b2a147aa4523a1fa36c20abc1bf028a055a278cdb1007a0214074896a83073d8c06580d301a2060c78b8b031eba0cac2788e25020e36c401e808501d2174c76281fb12d5060e7b185bd000603a40f885231b6204247ae832b0ba2174c7b38ec5030605ec747814502421ada291c10b09b63daa278c10b1ed603fc0808db11e2e136e2e884f11ecd10b62a18f6885732d7c747416581fe)))) (q (q (ReplayFast.packedGroup 6 0x1d3428c80f100063c5c0008031146638b42ba8f691ee2151c7b68f63050e27ec1a181bf12be3d52018c519009203c446388c511421fbc706809f037e071417b82fb1d1e3d540a988970b4619c42424003800636c40188ec502f63a3c26784d900a6137c7b38f651ed611542a284e3028a03ec7b781131dfa046c0b08e25038614641218e0d01fe0f240ab86470fee11d47ae88cd146505860188ec502f63a3c0018db100a613647b284df1ed6133c7b38455028a03ec0898efd0236021c271854503de019c00c812102af000c6d884d91eca137c7b584cf1ece115407d84e31ede15141588f3327522284463864b0ae500667b780010a2202c417b812b05624ae400c8f331eaa11dc23c82390f4d04ae7b78f5d058a1d343c7830f1ac5006615892b91e663d54027867504720062090c0871ede3d743a68b970f1d044e08f814f02aa06fc0eb85a31c4a03fe28c86308063000c6d8803109c63dba018c031000636c407f810b89be3daa07fc0fb24da16f41038a4909b22ac47b38f651eda1afc4a986472166231c51e89430ae63d7439f85131ee21a7c7b44031800636c477e80311d1e070408c84d91eca137c27184cf1ed63dbc7b380fb08aa0284069cf6700d61514000820b0b7e2e24069801b1ec6401c7aa40d39ece3dc434b92810e7e364a050c0a1003e133c7b3806b09be3dac2a280fb09c63dbc01a802d006613647b28efd1d1e04640e081ed1eda191c1218e251ec6021c80990071eba3d5419d830b2b261f3417640a189b23d9477e8e8f21da3db426f84cf1ed63d9c05080a5a63205d2050c1c10b7a254c45690b31066231c6a883ae8063000c6d8811d028a48f401885e9155500c67b6811d000636c40a2923d0262056c2f481750bde138c7b784df171206447b588150c8e1ea443794151745000e1068075030e1c1c747811d02c23db400180310bae47640b9926d0b26038c77e918f23323d947b484c70bee211c7b54031800601d410681611eda061c7478707023a03cc7b380311dfa028405280cb0b4616e40148f65008611540a2814f0516016471281c3087218c428c8f690a2210ec7b540cb828a054a052c145037e038406a8f6d03e6047407986b7014a1ea40ba40a59eca3d8c77e86bf1ece04740328cfb0b7a173c2ec80c31c4a0164052866b25920ab2050c075041a058435f8f67030e3a3c383811d01e605cc2de81450d6e3d940219219235500c603a820d0006061c7478707023a081c3e8400380ea08340b08f6d03e6061c7478707023a03cc032800119f61dc43b5876f00063894042803d01a60eac1c2838706fa3d8c35b8f6501fe3d9c35f80cb01423bf404781bd2406081c9369169037e00c46af85bd020e219c7b58a43144d028601e8f6d03e603cc0e1843901423da2065c0e1064a100485a85bd216646aa050c093032a3d8c01e8f6d00ca032c0838f5506620282083c08505da1bfc17b8f7101360ce484a40ff823a33ec2eb817324da035477e81c308723da4231919910ce0e8c79986ff05be3d52069c0031c4a01d41068161030e3a3c383811d01e62c9448b8b5323b203540708efd0b7a3d9c35f81c3019503360a2815481973bf47b18f6d01863d9403085b902aa0e741bf8b871e66114c22e82df09523da47aa88a90bee213445a86e909e9030e22a84a9116202063f58922800701d410681611eda07cc0c38e8f0e0e03cc03280030102384c5a940a59ece3d548038d4f002a4e82040c2071dfa021c7b180e100b202347b681f3023a0eac1c2838706fa2dfc0b7814f08a606fc19780811eaa0cc420580a117ce17dc7b484631ece1afc3eb40a18816021c86b81a081030bb4185830f0585000e02c808d0ede1dac0b08707023a33ec5928401070a0e1c1be83d50b7a175c7b1932b029e05542298f670d7e3bf42f28087095242cc6a790b51eaa0ce437f8f708003032c06780030ed6030c78b80011c4a03fc6d88081037e02840c38b251d1e0df402c83d28143000471280ff1b62040c7ae80a51eda030c78b81f302163dac32380e9019a3d5405082f713523d8a066c06503e6151c4f890c521f902860008e2501fe36c403281031eba02947b680c31e2e07cc0858f6b0c8e151c001876f0ed61dc407480d119f62a1477e8f63010e10f48414081800238940818f5d01fe36c40528f6d01863c5c0f9810b1ed6191c2a380e9010220c441a8833218a23344b88a3d1eaa3dbc050878321f201e47b28f3300761a1418788968143000c0008e2501fe36c40818f5d02163dac0528f6d0a8e030c78b81f3010220cc4b88f55049a033409380cf01a2061c5928e8f070a0df402c82ed0146053a040c0011c4a040c7ae80a51eda030c78b810b1ed60d641d74001814a3db40618f1702163dac323854701d202140698573118a230c46487ef106602041d7809d0002011c01e80131e6636c41588f5d06960282040c1071d1e030c78b8081019e06fc0e1811281a7042c7b5851901a63d92083c10b1ed602947b680c31e2e191c2a380e9008a071c1218f6501a62f1404e40d38102042c7b580d30a2214549a08f68818702947b6800301a6033c0688af7021a38947ae80c31d1e048440e810705ee0bec34e8f551dfa07e412682ed038a04648c4410782421fc406780d101a62bdc71281071b6200f4040810b1ed603a48a88a4b013e) (ReplayFast.packedGroup 6 0x36c47b78043180200943f087e31032227c06185190a2638947b4842700b21094612846327c6466478b81bf03ae050c2f9877f1dfa00a48e081ed0445030e0018b01090a1b2c57f40178b723d940618f6908ae005c2d1800309be13742f78db11ede10fc799816b11e6048a0b5cf69000633ec0a38b011636145c2768e25161a243431d882082473dbc7b4892f183a0b2c28b83151c49030e00b804b800200b62ab857e802f14442d1800309be16e46d88f650086005c2638f6707ee22943f591b500f2389407a866d1eb9005e7b284df1b623c5c07980430006131c03c8f670fc6227c1fb4003809638940168db1002e3dac0018f170002048c116900f04063db476284c709a63d9c35f8f650b86030a091c1bf002e3dac0258e25005a36c401e80eb09a63d9426e84c712463dbc1658f670fc21f8c22a88a70fde4a0404e8f710a222e72085ca2302ed035626f8db08097005c7b580d50a62000c78b804b03ba041e67d87b081ab00b400b8f6b09ba035418a82c881ab005c7b580031e2e012c0ec8e8f005a36c42638f6709a63d9422a84dd1ede05f476281070d7e074c77e80df040600fc0438119011a3d7407a821d12d629941928bf70d2d012e0018f17000208b401680d51b6100b6085801780063c5c00b804b005a048c6d89209107e249c1b2822e8247012c0018f17000208b4025801701ab000c78b82031d8a08bc0be844923de3a3a016c04b005a3d9c035801700063c5c000822d045e07ac1008205086e3bf47b68f63010e035441f91bb05ee198c7ae40d580063c5c000804b045a080c762801719f636c40be8e8f084e28bc833404b805a3d9c2a2806b002e000c78b8001037e07640e981dd1d1e3bf408c804b1b6203dc0be8ec5040608c406f80d51eca11540838f6d1ec6048c25485bd02ee400c1e685bb0be1048e04388a92166206c85a8dad033e0c947b885f715ee158c7b441078ba61cbc2df40df83ee3d8a06ac4371b6203dc67d87b100ba000418c85331e664b2c93d83131eba41bc7aa404b805a3d9c035801700063c5c0ec8e8f0096035476284d91eca115402881d31dfa07d4043854509c6046400c804d1ede07740df8c471eda3d8c2e18953115222b440d889f0f9e409494a819f23624ea4240865506f6037c2fa823d07721d72025c01700a2000c78b81d91d1e074c77e811903ba06fc0168f6700d633ec22487b105620d941b1927b1ec63ccc4dd853322aa012c1788f6508be3d5206ac00325863c5a038cbed0d3e3db42fb8f6880ab3d9c32684af1ed20fcc34b402d899e005c0018f17005a3a3c21390670e2e13042b68cfb00aa14a43d84057866236ea02ad06700b2076421390ef0b6e249c85e91ac805b36c42608f6501ee000c78b817d1d8a175c531926d006a3bf42668f6f005a473c8cc8d991eda3da47b885f70a262a2c42c829e805b000c78b8db102fa3b1410185d702ee298c00084b702d5005e00b8f650982005c7b284d71c4a000c78b805704023bf41028f6d1ece05e40168ec50b86041c7b480171eca36c40be8e8f0b72018408d8f6300aa03540ab80e300ce03c40428f6f00e2048c0df8227200e05749528f5482473d8c77e815302a212b451b93bf0246262c37f86e911763d520bcc01709b23d92083c515120101c67b886970e7e122a02bc05500063c5c395805500063c5c0168ec519f6000400b8f6509b236c40be8e8f1ec607ec0338e2501e208b40df81d103b63bf408d80571eda151c03890071ed23d5437d833b061a23ea02bc0f1010a00042608f670a8a401c7aa833b00360a1c7b88f69067242549514031a11a1ee43c985f0805b005c7b284d91b62041c0018f1700ae389402a820302e600b40bb80171eca000426b8f6f171200c47b481a10d2e1aec27d8be4806314540184107802e2dba02bc5d71c4a000c78b820300ae42047478045122e3bf40e2805502e200b40ab85bd01e23d9c035810726ce3da2083c0031e2e080c8408e8f008a245c77e81c502e2045401a801f00663d8c0fb90071eaa0cec5a6810680af05e471280171eca01540bd817f037e3a3c02283890b7a000c78b82030fa20e1c1248f6f004a00047b393671ed22ebc02b8db11cae1a5c0d0c33f0ac645120bcc01702f105fe0018f17040642720bdc0171eca05b60a28161823a1ada040c0f10f1a027202ac017154e3d92018c03d149a1f8c3f780f102c2027200bce250a320124237856d002e00c402a808101263da429b845708fe05142d1802d003a27240aa81391d1d02066d88519009203c40018f1702ae0b0481f87eb119a29ca02ac0171b62389445280808063005c6d88f5d1c4a2e7c28c87f1116e231c4158e291c5a0bdc17d8f331ee23d54120884306860bbc7b486e91b2d005e7128519009200c400e801f00aa3ccc2718f6f0cea05b47ae8e2910761fc400b8a8882db1e5c28c804900063c5c25184550c66120434b889d17da229c7b689530b8616f40b2ca631d8900c627180031e2e3dbc012803102ae38941588f330a32059445093a908aa1e5a0b2c51901e2231c3a4857482af15242a38f7117da3db2018cf6f028a389428c846f01e2000c78b80011eba0b143a680311dfa08040ab8575118a1fbc7068161837e08b20abc56d00063c5c2a485450a86151c7b88f671ed23db42318adf13da249c37b853e8063)) (q (ReplayFast.packedGroup 6 0x3d7419d836d24da0d1c0b8417f82fe005c747811b02323bf408b8ec5002a03fc7b580f1008a026c3f890b3098a3d9c93685bd159505fe0bf8db1000624aa0bfc2391b62005c747811b022e3b1408c8efd040e005408a80ff1ed603c40228095000600045218b0700f21f843f188a70fde4a8c7b4855f0ac23d9c7b68acb047a16f45318f1682373dac07880171d1e0114001813d1b62046c7b4916b2545046e09e8db101fe3dac07880171d1e011404a8003002213047b38979036a1f843f5880b119a046c78b824d02fe3db49c7824882ff005c00180f1012a00442608f6712f21fac466854508ba05fc1308222849b3c5c288801109823d9c22e8093000215c412684d71eda1f047b79481040a316c33b8eab0d2e2f9208dcf6b01fe192c08d413d89b203fe7b58f651c1a1fc440390b3000635646d880171d1e011407f85a5051604f43cb8e0d0fe2228485987ed0a320214035826508aa254c22184810f961e1412b86c506ea41da145c0171d1e045c08c8ec51dfa292493686091ecd03fe70687f1100e03c402280ff002a04fa111c5f304463bf2132c5450a320202126c003128617ec78b8249843e3b12121c0171d1e000c2de85d72b0a3b1211ccdb11e66000c5ef8f5c80ab13047b3805d0a4e000491192cb08ba16f400b8e8f0006136426984d70bd236c47b58f6f094200fc07b854504d201e400787e1114e08e402a8ec50ba630c2008c5bd0126000c00080850982136426984d71ece36c43c08f6b1ede03dc8da85450fc2229c25786970472158c76285d31eda08f478b8011228908f600b8e8f038e191c08d4011864a004211cc0031e76409400b8e8f0467558c7b14223802e3a3c0e281190fc2206406f819e805b005c7478efd038a36c400180011eca35640168f6a843f1cbc6b641ef8a4a07bc71287f10fe61fbc04280ed214220cc1118efd0996087a111c0ed002e3a3c0e3800303da467c428421f802e3a3c10f82090c1613842de85d324163b1210fcf6700d6005c747800300023db435f81f303be1feca1783251d8a081c6af41ef802e3a3c288852514f238920efc5bd0b8649b476241db802e3a3c001820b040a08247628f171dfa07042ef40c981920b2a0e1cc0122121ef20a8c15302a2017c811417f8ac239749a185111c4a03c42b9416d8a22149c2168572823703ac00191b502361f9c7b68833151901be0fa80031016206447b908f252a10a47b14061a18a46d200bc00300c205b47b2801700de06fc0bf85110a4a389402480d5036b46d407591c282ff01840258016819714842bf401780c213747b4816d1eca018400184df098e36c47b3854b13c6005c06541798ab6010c01280670006000407981ef2a0a43d43f0881911ee0c947b180e70846082494a8efc80fb36c4001807c82db134c03041418ad2039a08dc0fb000600f48da87e30fce1fbc419809d254621442888606819b03ec0019165118d014e08e80530199044e2b2826104123da4206864280ef36c4001916480c33dac00b800300c23c5c07d811b1eca01dc6d884cf00a6138c7b3814508aa48f4089811d1dfa3b1406580c393fe254a03bc11b1eca3c5c07d800318021fac466807702da030c7b6864715b1030e26d8141018505b600085110a3210947124141802e136c2f881ef00063d9460087eb119a1f9c41980fb0002050471284250c9614444c287c70af105060018c010fd6233407d85071ece133475540778006046c7b28c010fd623343f388330fc2206440580751e2e03ec00b8131037e356471281d703be3bf404381ed0442191c7b684db1b7e3b14424950f00ee2c1442a905282373c5c08d816d1d89046e2608f6709b236c426b801706d2032e2de871880df005c06540619ed6005c001800102363d9403084d90982135c6d88f670282403c0a882331eda045476285c300de4e3a0a0cf6f004a3dac6d880f71ece000c0df81d903a2389477e803d236a1f843f188190fde027495185111ed2117499681410d6e058408a8ec503ea17ec0cf95071ed9046e00b811b1b62133c2718f671ede051422a854502a606fc0ec8e2500921464706808102f61fc422188a11209046e00b80030002019407b8c010fc2202c40c8179201e054c1168f6d03d6080c10085471d8a3bf49df8f631092046c8478a1708522b9431381a282f3000c0df81d91ab2389203bc0fb0006000467d8db100ca010c60080770fc21f9c21b8833044215bc47b8325069a47a47ae412b88b224eca4384f3064a1c84374951d1ee1030e6df8ec4802f005c7b585a3000616e42d985b71eca17a42f780c30a2204ac6d884cf09c63d9c7b7817902f605ac221417b88aa22a4859889f118e4ea479982b11eba03f43a6867882d705ac5968b1682f31c4c3448801283d05ae36382648257000c67d80f7008630043f187eb113e23341fb847f090a3d9c2298457099a3da47b7809323320a7c33a8f711e6638dc35788668187030c00b8f6b000617a457c8b090ae22c2a061c0171ed6000c2f78afb0b723d942de80c31ece11542a2806b0bde000c00085191c4a02342138059084a02c478b81bf03ae050c77e808703da05ac6d884e3003204ac7b783bf02360ac47628f3316a619d45c48b1682d707b407d800318021f9c091c8330c960882061c5ef0b723d942d985a30006000467d84cf099a) (q (ReplayFast.packedGroup 6 0x1e403b87e11062229c25586971ec607c46a78f550036192c0ed404b801e3da400c8f670a9601ac04580171d1e000c0008f650096156c26f84dd1b623dbc07990f5004a1f8459f88f7064a039c104820b1dfa3b140e0817880973d940078f6900323d9c22c854b00063dac07d85130096138c6d88c011cc21f843f590c50d26229c44d88cd151613cc33c85f30e3a3dc43d9856905a204aa025cf65001e3da47b5851301f63d9c7b784e500963bf410480510cf2231c46290b3116a110c54586970be65272028c02500021d3439f8f5d1b523dc2025c00f1ed23dac28980fb002e3a3c02684590a9601ac0458003023207040058e2500a228cc14f804b1eba3dc4799833f1b1a19d47b1889d268a401c3e586e91eaa08d418582ee80a307040f680fb02462322025c00f1ed228cc1588f5c8033003c7b4808b002e3a3c00184c10ba23d940268457098e3dac07d85430a26133c2668db11ede30049bc87e10fd619d440c889b119a3ccc279811314661ba477e8f5d061204640f690e9226e087416c8f54801f014471280191e2e005c74781c70016003c7b2804d0006012c28881ef036a36c2028c0510a5614a4083405180323c5c0078f65002e3a3c001800100963dac07d805101c615042b08f6d00aa07cc3238221037e070490480af1dfa36c400f8c01036e1f842f9818280a3012c7b580191e2e003c7b280171d1e01f402885bd0ba2174c7b38ec50a8a46ac047d0272415014603e80191e2e005c74780511ece309499885f3099e3bf42e08db080a3023c6d894df05ee48240df805100963dac2a2806b00fa006478b80fb002e3a3c1308efd03c6021c08c81ed0c36142c7b190071eaa1c0495c8f711eba0ce43a38946811f012c7b58545001e3d9422a806b00fa189400c8f1701f6005c747804d09ce000c6008e610fc2229c40c89530f0a098477e8087023207b40e08805033e43a43e58ff70b0e0dcc32d904c80fb006478b804b1ed603ec0018f6d03e6191c02a8221044a06fc9048db1019a354202ac00f1eca000c41890c5180236c43cb882f0006003c7b28831218a30046d890b31eda006478b801712a6077c2fd802d81423b1200cc001005a389400c85570a4a15fa00cc00f1eca024c00180011ed601f400c8db100ca03dc60087e11032023c02a8f670abe118c8cc84cd01863b1406480e7050e291c0f58f6d1dfa4b347b18547142e0ce419884291ee21c040d185f30a1d0326000800301263dac03e801900aa3d9c2af9199099a3dbc0618ec50d26003c7b28db118021fa44858869218a03dc032832501923d743a689e8819303840008157160e3d8c45e8f548187080c0bb80c922890156001800f1eca00646d88c010fd623343f088a7218a03dc032807d005a389422180c31d8a298c02a8203003e3bf404380df0a8a024c00090b5064a039c2b18f7107621c841968f550cf23d7428892b88187151403e808f0006003c7b280191b6230043f0880b218a03dc0328001271e3db413082871dfa0c9404381f52169023e00b8e8f022a045c0b24019805a38940078f6500a2133c2718f671ede01ac22a8545003205ec14584ab0d2e023c7b1880b01863d743a6832b12ae0bdc99a8efd03ee0482061c093000600040d08bed1d8a4e3c7b6408f88aa005c747804d113a230c9d484811e661b14158867901fa3d7200cc001005a389402884cf1ece15140078f6508aa01ac2718f6f002e3a3c28880af10fe06fc77e80870232006405c81f903ea3db40698ec480fb003c7b28003011e1f84600807d1b61023e2de800f1eca229c40589531ece17441218f6c80fb16f40168e25001e3d9400b8e8f0006014426784e31ece3dbc035845512a615140bd851110fe3bf404381190186006476281f900cf174c7b6402d802e3a3c01684df001606fc0e2827f1df900b60168095001e3d940018db101d6019c2e88f6d048640943f390f480cf36c42de800f1eca005c74780031ece25e43f088a7101646ac06286bf285e2cf2016c017001e3a3c0338efd038a002c26f8db11eca013400181b50a2200b2033c00f1eca005c747800300aa3b1408b84d11eda019c2638f670d7e0042033c0551d8a13447b681fd002e3a3c08b8067010a003c7b2804d000600047b580f1011e151c7b3855f148e133c192906900f9023e2a28011a71e170c40988b12355003e00b8e8f0006003c712801109823d9c2698f6b001603c40e381c51e2e3bf426c8db112f21f8402a8ec50bf613447b64055824a298a007c45d002e3a3c001800100aa149c02e80af037e13646d8803f09a63dac07b80790fc641e400784a10b4604fc08b81191d8a49b477e400f89ae01740008527015e4b2c134800f01fe4d0c30d808e81ff135c2698f6b09b213047b38db101ee01dc48e85451ede01740008527015e15842b18c311ee21a5c286873f0dd21c92047c0010a4e4b2c22e850919f6315a022c0171d1e080c10382a51e2d002e09e800b0596002c7ae813d1b6203fc0b8806300061a1449582f705f62d82005c13d1b6203fc0b88063002e3a3c08d81191dfa023c08b8ec5001604547b580f1008a000c00081b5236a144428a90c51ed211745d78adf04823db47aa8547047a3c5c0d08f711ec607fc1d84171802e3a3c08d81171d8a046477e8207011e045404a80011e6605fc17b8a4305fe) (ReplayFast.packedGroup 6 0xdc407883dd0bd2312c0af837715422a7463381450b4627ac0958be50f2204f462e8db50ca652c4a5e825b0cf621b43a4873d0e9611bc0908ebf0dde1bc418385890b16137c28b82d5097640ca09ec7910b2205143bc84950cba2df4568814d048a35f48088379071d04ae4f58c65011e0dc41ee8c67085e28145f88c5d288a0de40ca8939166650944c340df8bde023c0918bd906e203c41ee861718ce1de406f8c6118ae27ac50286c118b9037e2f485ef189603c40918bd902be0ddc6338145011e1de406f86df0f2225ec396848718ba36d426389eb04b63afc3a18ec2824717bc55184fe821703c42f485ef181a042c551812314462f62091c5e90bde03c40858c4b0b0e023c1ee8371024221b409185ff1665048e2f780f10bd2042c6258587011e0f741b8812110da1e24633861f2aa6046c4f58717042e1c444c38c5d18ca194c276959d23ba1c6c38e862526462f92090c78902be21e446c87d9077a17142e386250d3611a45f2411b81e20f742f78aa3280252c41298c5d02271b94346410b811e05143bc87c5189e042c613811317c2041c81d83dd0e4e13b446d8b3907a221bc30f95532802315c386891b18d5044e3e28ac109fd042e3e28c4f1582023c60687790c3a28bc4f5810b14462f82085d03b07ba1c9c46d8b3910de42e4a588c6a820f50b481d40ff81322c5207dc135166503c607885ef13b503e690780dc81e704b40a2884081e31f043df8b0e81bf125406f4045808a2b5a075c5910c1e2b44a0993d881bf1b5c47940d5947e02a2038c07100b9034e6b6844c819b305404c9564819303242a685551fd903267f5854f1fe1030e1e0817481773ca421e8fde8173066c4da40af8d2e2822050c83d17b9023e0a2946c80fb16dc0f240798eee0de41d08ad480ef019c4eb806f07ba0f940a28ba280df04b4588943d028a2b4a033c12d00ce01bc03b89d717b101de09683eb028a2dca038c12d01521232037c14500ce275c096806f07d62b6a037c12d13ae217c5bc406b8f822b6a033c12d07b2019c09687c115b9019e7558ae280c31b246e0405d828a23a202bc637211901562378aee80571e74096802b07b5012e02c811f03ae053a022c7c515a500b601b802304f500665b68432802f4f5c37393d7186639a45fe4011922e513ca4c860e801f460c491400b80162794460400381a20cfcabf4001802e3a3c0058db1007e000400c8f17001e3da40458003098e13342608f6b1ede3d9407b8c010386144c22b93790fc21fac33a889b119a3ccc4ae8a8b14661ba42f98f5d0612308c7b68f630c52015a005c4cf0003000426f8db1002e3a3c01f802d001e3da47b380032af1000600b8e8f008a006478b81bf001638940e98efd023207740468f6b005a00441018f67001e3da40018cfb0c9a22a440d8001017203dc07e819f1b623d743ed92c300e21ec415f853902163dc493d85ed1ede1c4c5164001801e3da40168f670c9a22c43f5804500323c5c0df800b1c4a07740e9808d0022080c00b8e8f000600049808db10fb64b0c085804b0a2248cc058404b80323c5c008800f1ed200b47b3864d008a06fc0058e25115222d40e98efd29c6019a022c0191e2e00441018001045900b62de80191e2e087c008c00f1ed23d9c22c854b00323c5c0008ec5002200b42e18f6d040a403c11881bf008a023426f84e314463dac7b784490d2a2fb47b840459c4a137c005402d9d8a003c7b48f670c9a005c7478003115a409411940119d8a3d9c0078f69002e3a3c0018db1007e0044025864c802300446d8802d1d8a3d9c2de85c31eda006478b8205002e3a3c01f800f1ed23d9c22c854b000601147b580f700f21f843f588a711362334a4388f509e601742ba40459ece006478b800f1ed2000c80d80450be614b447a8e2500c222da008c0171d1e36c401f802d1d8a045c0078f691ece152c00c8f1700063d9400880551eda16f40358f6b203617cc47a91af116d01ae00c8f17040a003c7b4854b0006300407b87e10fd6398444d88cd12ba2a2c42a805d8e3a17cca4e8f70808b000402e402d802e3a3c7628117001e3da47b3854b00060004288802d1ed601147b280111eda01762ad857e80ab01348d5804b915a22c481287eb153650ba022cec5005a134c7b5402d8a22003c7b480191e2e14542898e251eca0174440887f037e3bf401680f7091d00b600b8e8f001e3da47b3854b00d6022c00184d91b6200fc03c806f0fc1006600c80451ed6191c0078f69000600b47b3804b1eca070c2678db0805b00b40258f64805b003c7b48459003201147b5864701f615340018513038615cc6d888c7005a42cc565404b808a012c71280191ed6191c07d81f30006000426c80771062231c02a8220808b00640f9800f1ed2005c747800309a63d94026804509be131c6d88f6701e601e4862893a808b011406a402d8032189400b81df0b8600b2022c0bb002e3a3c2698f65009a003c7b480190a9a000c03c87e1098e3d9c73085fb1d8a13745cb80451ede3d7401281690d2d01160078f69040e282c0224055837e05b49114051928203e4430401980323db2025c0171d1e071c005401980323d9c0078f69002e3a3c028804b0b7a174c326808f1d8901460078f6900323d9c22c854b00d6005c74780030002134c26c84d71ed636c47b780fb007e))))) (q (q (q (ReplayFast.packedGroup 6 0x8ce09d87c514cd05e646988710f16020c0438085039a20944418a5304664bbc1ca875b0b5205e44fb4233828a0f6403b8a7d12b508c60a28083010e02145508165045a266c0bc89fd208625da116c77504570514112c311141d053e3e081450f3a05940a7825b185a02a45c4862b126a2e2409687a30eaa1d4497b410b93f6113203bc07702160f741f091fd02160f741f29293011d01de03b810b07ba0f94373808e8217019c373822507d604b45f087c50215089603386e50dce01c404741ed83da0592111c3a914c2106a110c0a91b1d087e1c98164843b1984236420b8cfa306a102c36b286d08063c987b923fe1cd431f41ff99661ec20a0c205028107e604c8e3e83eb5264061877283df049c2cd41eda1b2052a056c535015907ae15b88f283bb05ac0a28019027207ac06f81dc83d719cc6c741df966e2cd20eec273186e30ea0b5c16b16322c4c0edc6cb17c9054608f91f503a205420ebc5b310cd072ea4587e8824304840e9822a8393051420241c386e22812090c201024107064e78986801b041400640718f3a01c2061c127018506d642f8bb283471d1420841a1a9d635da0c7c13b0b0a4b746ba4183809209920bfc135284d05ee0208acf125105c6138880301b905965d081710f1605920bcc3fb078905c63df8ba282db0d943e98271156905964a784911741055ea1b844d040a1ce20a7c12d01520fba026c25b0ca60dcc16b90d324b22f44439886d009a216c48788831356528c37886f5081e03bc0e285170672153c0fb90b68217042c04740a7981a53dc047879108d21edc39b872d014e053c5998157288a0654104816517b2516c58881350bfe352c43a92fd089905963c887b708d21cb41c28297284205b20abc0a70f223034a7b84690f6e1cdc396814f1666516c6b883d9011e055c0ca820906c211341068b11026a0724414887125de0e645ec8253066d055e053879129ee11a43db87370e5a053c59983d10e36023c20d8b23059e2f6458880bf0bfe2ec462e414f87a230343db871b0c4a516c1bc8d5d03d20694320863d04a2106c6258c53130e0b3c59592e0814f1e4460687b70e5a1cdca2d846929ee1f140538c6b0eee19740a7815706de105c20c821b02ca35740b3414f8f8a029c63587770f221edc3968469011e094c0b88b3902f251141eb8745029e2f820bcc7c5014e02fc635417186f21c5470141578f8a029c63587770f2230343db872d07a21c6c6b883d908d2023c1c9887310ea243c46a8157059e05947368171012e1f544c3900518b105c63c887b70e5a0f4438d86f10eae1f14234814502e2261c8028c590c6e185c62793d7164249c20b8c7c50c3a4f5c59085a882cf1b74acb416586f25534a2241578f8a029c63587770f2230343db872d0e6e516c23494f7011e49dc20b841b17c20e340ab83790e8a2ce40a7c637029d055e10487771cda35740b340a78f8a1e4460687b70e5a0f4439b871b28b635c41ec846929ee023c338865302ae2dac0b2817107262f444398875121e20b45ba86f1059e106c0ca82090e7235741b080a7167211344c3820d0a2e072a0b8c6530f221edc39b871b28b653dc1298d9506ca2f8458e844d215a2bdc6ae831b16720b3ca4f85fe82cb1e4460687b70e5a0f4438d945b1ae20f64047814506de0dc420b81e9157a0b3c19b86f104a60a0c95041578f2230343db872d07a2194c33887c50e3635c41ec8469011e051417b825b06f251140ca815702ca0dbc1b88417157a40dc14b816d8c6e36920b2c625072621cc436890f20a21f6437885fd059e316493b863717c21e2462741578f8a2ce412d82f70ca61edc38d83d90eb60e4c439890f0de20b3c93b841717c21d943a28991029f313c3938b1c829b4be4974414b829e005c0a28b7b029a2ed452a8bf10dce2b9403b85ed0295053e52a85ef17e1053652a8bf1137e303c5f1414ba5ca2fa20a4cb67165d04f626e82ca82572e2400c812b17ca04e40b5412b971230ea091c6c905a62b12090c1d3094d046e5f58ae702be2eda089c03d0086392a085c12d07ba2f62050c0a11685037e08580f10bd217bc606808f028a037c3e28c4f1582316408d8a2317c21c9c59c812b0242246c0898c6a824304ac2f7810b01be1f1462c859101e2023c2f48c4f181a2b045118be10e4e2ce40d3837107ba057c1bb843728363adc439886d10ea23fc09087df024604c42dc813d031e064475c82bb1a96111c324864b008631bc31d8a28825717bc60680df0f8a03c404785e9189e2b040858c5914462f843938b3906e20f740af8253283621cc436887511fe04843ef9465041a063c098812395a2530c24a8c6a82371f143bc85ef181a185c62b8a2f158217a46278145011e03c4511836517c204f4098828315a213dc0a485e709121364358826f00720b1c123831b03a6113206fc5ef011e303408580f10bd2312c629812317b2057c3c483dd06e2037c439887d0bfe4bbca0083bd166604c4129827d02362b4427b814b13d5037e08585ef18a6037c0918bd90c2e2a8c63385e91896023c60680f10ef223fc0958a2f1cda0d9462e813d026204d45688b3308de13040a6841d18c105365688489092e185c36f87910a762a4c5ae859e827b0dc41ee815f072a21d43ef906b031d04ae487885b11fe17bc0858c5301be3194047812317b2) (ReplayFast.packedGroup 6 0x48540b9c4c11dc504ce14090af046e3b444218ebe821b13347798cc91dae0bdc26091991dc617b42ea85cd242a07243f48b8912161b4c33886751d7e210c2da805b1661034621b854d0aa2151c05e80c705ee25440688edb1dda3b9c09984c105463b8c2f68ec900860724086807b07564752086c23b021904ce23184c11b3646647718ec90d26010c03d87e121160a04857810d846e3b4475f87010611034617b895100ea15342a88547017a031c0688fc71f9a175c23191990982366c26686931f7e0004021807b0fc2422c14090af046a3e4c380863481a30bdc2a685510a8e150431282bd055e0434068815d026500d62eb9199097a34fc01a846723b104fe03d918100863d2a099c5d724da083419f82f712a24ca42d581770266040c0f083fd030e385436a8ac681a30cfc17b89510aa2151c2a0925d1a721a2c7a7813f01ce040c72782fd1f3e1c04068413f85ee0572086c2af057a0cfc17b8951021a3c9c345851c821b25442eb815d01860cfc994817702e604341e3812919c247c423241338b5649b40bb81731d4a32e41db8daa81db03b40e381f31f1227d200ac13f002a04cc241413f80ae04fc23887ca82ff049410384a524da175c68941799ebe3b5478483c3122d034606780d105de0bc4019838b049e47440b941678d922e24091406780ce276c1ef81452ae504ee31d8ba50f7504de0b28bb5043d04d63df8db2820f21ec06e40d58ab63682054c0e1034a11340f181e513764aec20d408b87b2411a044c1b9036e007c111408791f226e2042c18d05d226b491f80a30836082462d40839ac2054c05594d480af015c3e1813500ae041c0428aa50152020c5114085826a021c02b808926d205144f080571712362c503825304e202144d9408980ae051409681350f3a02241ef81b4811304d4503408580ae0214044830522a64fda043c107126a221409a808700ae1e7455280d5143e294c0a281b4810f051409b8935122221bc42b882701162784503805707be021c04293f725de094c09880dd21724e0c4cf924514cd022e0968aaf13c22acc09d89b302ce094c045808907261d6437a416780ae037485c83368277015c045808501121bd4182865704a60eec5474137943e051449a888514a6276209ac7bf00ad041e02b87bf1481015e09b810712c6051403b8057134a270c0448085045604d4a5f8a3b034e04ec41488710bfe0fa44f7413b826e041c4b18145138602141158135010e073209bc7c70f922a6202bc179020e04dc02b81070276041c0d381670bd6021c042817f147228c43138587264a08544b1417f834e059c2f58087011602143e48a6f0b0e2384109897682cf051402b8179020e021c045808502ce27544e1898d02ca08942c2821911c1059e0d3878b028a015c3ba8179020e021c0458089045608bc0a9816714be005c515896d245e086403b813513a620947388e7f1d0e2854828849305d252d43db4167a7c204ee09d8a80826f08c44c9405780ae041c0a292411385015e08380850456015c09b8b1512c61f2409bc0570456041c0438085147204dc43a882d045a073209bc22d23e5015e0bf81a70eea05e43c58137029627f45919277070a55d498c81b302ce0b943db80570af61aac6b9413782fe041c09b83910622069c3ba81070f6208cc3e489ee84672c8c3029318845705e44cd8179020e1f244c9417f82f205fc11582318f92266a115c17f0456021c0a28165045a08e4125812d13f908b60a28165026a25da115c7c902fd08960a289ca82ff05e408380871472264c0a289c314a6222c416817f12c505e60bc81a7820e29143e38abe82f3041c0a28775034e187c0bc41a7834e08ac0a2822d034e1f240b28a81044a005a115c7c912ed069e3ba81a7045628d20d3c14513860c44aa98a2b044a258a0cec52524d105e618887b082771f2451a41378f922842083c179034e041c4c481a702f2041c543814513ce0c441128a690276085409b413b82f2069c0838a87028a279c1128a690622021c04285e914fe161c3139325026f554c4d14107828a08cc09b81070bde25b2083c1372792041c2f785ed0461041e475888d14a6022c2f785ed142a29740ce810713ed04de18892530276011409b898d047a271c310919a847b022c043928d13ba17b438f89d1020e26f209dc08b010e48a4475888d11ce22fc47288d324a61dd404291c50276294c4ad894b1046259c9188982846708cc2f68a6a8473496c529423392e601dc4ea80870466297c11e8a1b14a6222c416817f047108f64ea897300ee08cc52f819d13f21c9c11cc9990622554a119d35d26e6235c50d8877033a531c4fc4231810e022c9148ff914b9069e0bc8aa1150217b45378587010e022c0a2860102ca23ac4468a53029606744fe878b0f7218940d342258272494a0d3c81712ed05e60438085028a08c40bc89e7034e2884529888b105a08944d19245062247ac5344225828a279c0d38a2114a6222448788bf10b60214044861b044a2aa44d59235136e2adc1738a59246e2afa112c1450eee08920d3c145103e264453f8233134606b460f8a6d24ae069c20d87b700361a0438094fa8467279c0438085062247ac534813b20aa49120bcc179028a4f220bcc14506221dd450781790f8a267a0bcc1790c2e466a0bcc087010a08cc0e681791051)) (q (ReplayFast.packedGroup 6 0x39347a6808d00b604ba060c4c71a6e146c03e84a502de17b422681c8817b52a40a940b39a9a3a7a052c4c705ee17a47ed8d3724da030c53181751e1e3c941d583c3078e3df48ab907f1d3e3e742d99440806f00dc2f480a4806f131c17b80370b9e17640598f9d0a36134c23640b3804634dc17b82fb05f239347a69167043a16d201bc023006e3f6c9368a6302ea3c3c79283ab07863df48ab907f1d3e3e740aa93bf152101f61018c3c808b0054007800d0aa2155431280b3008a02f42a8855505ee131c7e58fb700fa24fc794819d018207242f68174818315542a884c71f960bdc49f8f291f6e0674049807507860f041e393330182394c0bc84dd058d03062aa85511f9603b417f8ea31ea6075c24e407d8a8203042aa84c70aa23f2c79483f9122e3c4c17b819d1a9a3a8ca978e5305fe3d4c24e807d2039030608780ca817b15542a8800f0c4a02cc02285410177148496240b3898e0322022c4c71a79005600785510aaa03440078625038e003c2a88093002a331c0228ed502d214846c0404585ee05da01ac1110402481a00ac4c7001d004624e839f232d003e006854d0aa2151c2aa80bd018e150417b8625001e3b6c7768ef51dce00447358035002a010c0b9403588c613340498cc905ee466426085d50b9a17a42f680351afa176c433839b1d7e529c0aa8e0b00420bf417f8ed11dae1c04a2f40359dc63bcc0498cc90a362e4437e83b727123b440a3811f10ce3afc34886750cde0cf40d684ac8023151c2aa8ef50aa23b9c2a68eed099a3bcc66480bd018e150417b8625007e004401a8eb1002a118c26691990982176c2f68b910dfa0edc0ee85590cfe02cc24c40359dda13347798cc9030e00d48cc85db0bda1bf40a389da8023151c2aa8ef50aa23b9c2a68eed017a031c00840358d261acc76489f520f604ca008c03f05ee004400ac6930d663b24882813280231dbc2668ef3233213042f6801127c6567c0ee40119de623cc0ee400f85ee15442a38625001e005498c926d00223c4200ac6250bb21ee2008cb531ada3a846a68f26801f003c2a68547017a031c2eb84c100223f347df84632332010c6cd8693000201ec3f0908b050242bc11b8f9310863d12008c4c10bae15342a380bd018e150401a86930d5e1aa435980111a7e3f9c7c081f500860eac88740118a82151c2a68035096a1acc35486af0d26175c061926d0982133405e80c70c4a005461093e3131617cc30c802900221d8c094840114c602ec07083ab0d260a1484587e1027e210c02240bb9f063dec78c8f0117121704748849d1e6e19d40e5813e802b15042a3854d006a1acc35486af0d26175c061926d017a1ba43808731002a1d8ca4c8401075601147bd8f771eb23c04021915b221a224a022c3ab008a3c347828043220a4cba022c0cf07563fd41b680451f163e644e28f9a808b4cbc422908b112a1f848ad8faf242a3f6200ac5d724da030c2a085470a9a00d435980c523e234b46688d0921d63402007c54d0aa2151c2aa85410c4a35147e98a571fde00d42eb8463099a49b406180151e2a262c35a8e5b16a635b47538d4d1e6100362a685510a8e15542a08625086e003c0068d451dea3f4c52b8fef006a175c231926d0186133400a898b0d6a199472d818c802b1da43b6949907861ae2006c00f021a10dc2a88555018202f406382f70c4a24fc26384d31f963ca40648fe5008601ec3f087e32116227c83c80bb1f6e06cc75180ed030e394c00680270a4a05e40a2892d037e01147a9825504b6005457e41b385463dfc0d983ab26de0abc7a941b383662d4a0cec5510c4a03242aa801f023a067475180ed1ca5043600785510aaa03462638eea801f154431280d1021a003c0dc84c71da906e60dc81c7898e22420dcc2f7098e05de0bb8ecf0e02210c0138ebb05fe381a0bbc2f705f60be470381791d75003e08680d10a9a15440078177098e3e9a0d3c4c71f8905de21b893f098e05dc78f417980b60672076c18701d9003e08680d1086e15342a88625127e069c263800f05ee146c78d8f251e3a0bec5c885251c39003e26382f70a3606e45c883b70a4a065448b83ab02ee3e1c71a800f02f106e60bb8fb2834f069c2638437127e15443128cdf037247441e0908d039106e6312818d078e1ee20d9c5ed039105de21e81771fb5069e263854d0aa2069c7d9843d1fb5069e2a8817708823eaa0c6c1a70f4a07220bbc43d05ee05dc723819d004e016c3808f4905f23e5a0bbc2f705fe0bec7a488431f2d0436068854d0aa2151c06385410c4a04340bb81b91f8e497469c8fb5031a173c2ec81cd0ee6071c0d941cd886e0bdc28d83b71f3e0bec7ee8e4f087a048479341b98d5a06e20e3c3c1024e440a0dcc0351f9905de05e80c702ee3ee47f48d3f0bae1abc35484011fc2080c21e8f2a82ef024c17b81771f8e3ed40c681b90a360edc23586691f3e049401c82fb05f2393c02d8f4e837334e40f784a5040606ce7ee843d1e4d063669c926d076e3f7421e8f271ada36ac53141778d2610dc03a85d70d661abc35186a9098205dc021807b0fc21fa4845890b031a069c165418d87560634142834f1ec1069e8be81f4831b0eac1428f8317121b420bbcfb11a6610047ec8203087a3c8a086c43705ee3b5c76d8eed1dce0d3c08686930d663b24099908b0fc2) (q (ReplayFast.packedGroup 6 0x845f6803080431be48cc80ae801748cc224800b00b63aac02a814506d60d8c0148f472a2e324c500820101421da43b5802d1ff60a6420b8021006601bc05883331b3a2d2a016cd6d075900a6005805b028a00b414d83151c8a00a4017801d04f500a61b1836b00aa3aac5f28201020e080475580551f9202bc3998bed18b614747ea82271dba170c0a4400b80b601547558be5028a0094224836b0402002c016829b0562000434c802901c6360425e81dd09ca4cb474b402986d6009462d8d4b0ace1a5a005c0250892324c1b580551d56280c02d800b0162537c136400b804a324c1b1836b1d56307402a8be500523fec00082c90d3201e400587bb0ace2c0a03cceab183a009402a8c5b2772089c6c08d6703be13140fc4029804a28043b3876b0402324c02a81450032083420b80790e662fb462d851d044e35a40ef81dd0236026482f8005148e054c014802680f31eec143870a80df291ca6b89a103aa04ea033c6e1074e001202dceab00b501560a7817100de02b402a8daf26324a6c40685d327b50156060814f00ce02b403c80eb00de42e40a2814700aa1ddc8ff80c5206a2d42062c563026503060a78067015a4c1485c8055018247fc3dc863f201e16ba060c57d00cd02b603c806f029e019c85c80eb018a051c0608145015a0372062c14f018a036a06ec147028a2d4206dc06f01d6036a056c71301f21874387849b0159036e6b784fc80f301bc0a78067217201543bb80eb0f7251140d187b680df053c32f80670e2651c2033c06f01d6053c06e8067133a01543bb81450e1a197c3ee80db155e09d2037c067029e0374129879d028a01e403b80f30f8a01ba03cc147028a4da43e0893502ca4bac52a4067829e0154a2d87b90f6e019c1bc89811b8608a40a04067829e037402a87b70f7229f4a2d877701d605140d18419288a40c41c6870d0f62188c61f81ea80631b040184055829e04d402a80eb00cd01560a7816300f20f6402a4163829e42e406e81350e1a1d9c07587dd133a036c9ad82b324bd01563e0814f2172037412981350e1a554c0758017028a05943ca87932b2a4fdc43a887711aa24f42d3805526d104d63ca81451b4e051407587930f221e540a3877d0f4624cc3ce87c10f7e217c1e89595026a263c4a68c5082b3511c3dc414f844224c43e087bf1b1e053c5b141438dbe51da09fc4311ae504de1b2844c8187165422680c3187904ce0a282750a1d03ae96780eb14460882097c44d08964bec6a540c184a6051406040eb81d61e744c885f081d703ac49c80dc81d7185c10b8777028a03ac3d886870e1a2b441bc953281d703ac24a8ad081d7164409785e9028642e430b86e50b72504c4e68777028a099c51180eb071e0ad41aa813b28ca237c8fa956b09c904be37285b911e62bbc09882530c2e16440a281bb02b2139c52780eb0c9e1d9c1ec87b726d21c6c49a886f12220e6437788108183369c0a280c126d103ae4e685a302e21ddc3388145086e03ac85c8a0f101e127c06e80b10d0e1c3434182f315de179c078827700ee114c7ca8fc11c8a012424188a3114a21a43f5897d12463ea41588dd481d72734075863b0c7a352c22440eb8c2e051424a80eb0ea504a65ff87c5002d041e2b384bc818b03144b0865d020e04a43cc82931b4904a60968127126a21bc12983f921a60ffa093cb89025a4da2044c7931c2651144c88379086219040db940b0111015e3bb868e809b015c026405180ae0142009c057002502de02b80b6824b015c89b410d80ae107a07bc05712d503b602b897481c3015c45940d380ae3bea068c05711ed032e02b906c81931f1449b40c58cba1ddc3cc86d7018a0094135829311724d9425a8276818b1b5c32e93ff286a19743bb8799096a1acc45c80c50e1a566c3d040c58dae04b43cc865d0eee50d435988b9096a03149a793e31f9e03247e884c10dae4d3ca3d8fc104ee144ca1c8a5a81931b5c9a7865d0ce2132c25f8dd528f64c2c7e0953726ee3912062c6d7025a4d3c06484b7096a131c0628fd08193197436b93fe818b19c409684c1099e23cc7e08dd50a12010c07b8fcf0f7e2512059c14b0f8229c2013c027016631643c5894f18a21f2460440c3a15a1132060c7c1126a21bc09b40bb807a3792059c7c118a1009e3df802717a50216042829480cf1b943bb86c10e1a197c3d88a4f0c45016e0a2804580ee019a01bc07713b5009e2f7878b028a253c2f686db0dce3aac1ec87c7041e2e0c6018bfb17762d3c576401582722342007c00f05fa0bfc682400f99ce0bec674400d8a9a15442a08625001a003c00a8045004e00dc0d382f7067e2544049851d089500de17b895107f2245c22384c70f721d7c2ec8b5301763c940598f0e804f1544312854d006e131c013805b0f710296226917c80b71e941e385d901a60722013c2f71f4e016c3808843004e0bd47a1405b9f4e0bdc7c882db05f205e47a14037834e131c7d98037003e04540938129024a04747878e9f00b60f1c2ec8d6d1a9a3c9202dcd3705ee1dcc28d8f9d05f639348b381631fc606fc7ed91b1168e207201bc4c71f6634dc17b8fdb006e029402d926d0186298c0ba8f0f1e4a0eac1e183c71efa455c83f8e9f1f3a127428d8f4d0ee60bfc2d08e4d0a5e184202dc4c71f6634dc17b85cf0bb203047ce82fb05f2) (ReplayFast.packedGroup 6 0x11467a80f500ba01cc671807b0fd221a4163807d80063464697843d06561d949dd90a500aa342c17b8ca506820c5c08280d5083101ce0588c85009e31e202ec4bf09aa01140018c8f1a3233d46978d3b01ea010402e8af31b7201ec288852d0fc632943f78e2880bb323c02080031a320cac3d687770ef21eac67181f100ba152c6a088e308ba147c65282dd00e6283202ecc8f0006346407a805d02490116269807d0d8601143b0875f098e5224022807d098e03143ba8779053a03045c48be501b2127408e809a818301143ba807d0eee0a743bd80190182131c06283d900061d943bc917d005e10dc5f280d9093a004408e811f05ee31d46608cc50832030a060c04500fa131c36187610ebe1dd40608c87053a1af40648c7a818b1b0c3bb8775018a0772060c0c11a621b0c3b0875f0eea0a7435e8cff019300bc34c8be481831b0c1ec87770eea1de43bd80c122fa031414e81dd003200bc5f280d9093a004408f82f70191036665b86991959032621b80030eca1dd45f284190186344c34c8cf881871ddc3ba80f5242a1fa4434835d06a61b14195832713822fca060c15b01371d7c3b294e480fb131c02280030f5a1eac06080c31a3234d469d804308aa026c50680c919960a7403e87e3242501f60018d1901ea34ec3d687770eea1de43bd8d0313e6352403e8d0b230a38841d581152206245ca54812280fb1dd403e802f19c6061c4ed409b8006346407a87770ef21dec14e801102a6340c24e82f7037e484c08a87e31c421fbc685809b061e3292064c0c9053a340a064c17d0006346407a93010fc2202c08b91f71a5d03163b0875f2911030e15b80448183011415b8c8e808b00d402284d31a3d01163ba8c0d008a000c21b80351a1a320469580c11a520a8400084c90006343407a8d2b13e63482060c0f515e20fc2022c003027a131c2ae87770ec21eac3bd823f068a0114370830f123e1c24062873a808b0d1411f82a1098e000c0608045108600d46868c811a52327c68382fb064e1d2c0c4404580061ddc3b287750ef21eac3bd82f705120c7c9dc86ff005e030c349821b019234a403b83e715d611dc02240c980061dd43bc8b6901b2343464092150fd2242c36780c90da103663bb87750ef21dec06c40c181820a64062c693006a031206cc3e715d611dc2f040c5800634346408d211a46010c44740c188de1eb43d5853d0eee1dd409682931a52327c6918517183902f601a8d248163010c0208cee815f00d464040ad8f7e276a001c0030eea1de42f8408d8eea01e2044c02f17c901e601789da80bb1eb43d5877b191e338c0c38181141a05846654045991e25646524003800600d63bd80770eee1dd403889da8007000c1b1836b006a0a8c1538d29004a011201ac0350ec2050a023c7ad0eee1dd43bc87ab0ef6054c04640458ebe3102001c0350dbe01740ae85cb006a1a4c2de87610eea1dec03c800306da042408184b928ee0a8c14d80451a4a320464f8ceb1a42011c72b40038ec21d7c072800280f305742e587610ebe04440b4938106d901763ba808900ba01e2044c08922f901e61af8367006a11a431f802500f20acc694408992fe00d63ba8c0d006a1ddc15f82bd056616f43bd808900e233ac64080410143137426b84cd0141022601a82b3057a0d943bb87750ef6276c03b8ceb106e1dd4044825b13d502866908d25086a347a044c775011d00d61a487ad0eee1dd43bc87ab0ef602b40178be5015e5584044801906c60d940ee8a0301620e6443988ff10b60c1c04a80a10d8a21742378501034214fc01a8de2814300bc05040b18ef61ddc3ba8089003200bcab083651406096c050c7750eee20da044d561015e00bc3d687770eea1de43d5877b1a52111c6978ce306ca0fe404482a3057602846818c8f13b60ed40c38ccb141a047448b80bc815f1dd43bd8044815b1d843ba87ab0122024c06b80d9004a1c246858d410e7635243758a951571023609181fe811333d41578d2880f31eac19085ca80c302fc3e9847d17c9015607782ff06a500c61c582ea805f0154616402d805a0154030402d8f161e54574878b005e1e4c6258017006200b2037c01b089900be3c5802f27ad01863c58c0c80b7006c225402f805e00b43c58031a99e276a017c7930f162f32016c78b011d006e00d92930bd200b200dd293001600bc3c9899100360154053813e803700bc709862500162644a4a91ff28b61e4c5008159011242b49498055045207a46ae8157003606bc105876f163e06540e986670966009c2379491187100be94985f0801712c40054021979e313c5ad81c31899002e0058021080600b602a802c8043002c201805513b64bec1fc83d9041a08044c8822900420214017808f0382015401887c517c22ce407f8b6a80632f645998b6525de02640e7402f80aa05144ed82830f8a00a607d81648043276c10681450042314c0a581651bb22cca010c20d028a17a436487c5036a2fd459c905f18b1002e00586e7028a008403b805513b5008602a8021005200b606f85f08053002c0108b5911be16f402a84e309ae13342f48029040202340498a50805301540a282290202054c36480611aca3a5c74a8e99007a10d2010c6e70017002c9e1802105621122010c1451d56011402a800b155e1c34a0c89952b362f94165836b0402)))) (q (q (ReplayFast.packedGroup 6 0x4ac6968cb9214a054c0ec8ce0808b0094007803300060b34692812d008900ce15580bc801f000c01580090f5a1d943d5877b00ba019c155806d05ee003c7fd831707560fe41e184190066346467a8d2f19960bfc0fd8ca50096048450683830c8900ce00187770eea1de43bd802f025605ac0198cc1196206040a981d119b100ce3bb87750ef21dec3a68c6b1826246c6768cab087a054c0e88cd4801f0bdc155800f00fe00cc3bb87750ef21dec0b581dd1956419c02c815519aa04740c08cbe806700bc3bd87770eea00643bc825b18d61d3401983c30256024c0b54033800600bc3ba87770ef6006412d8c6b0e9a1cfc68d8345053200cc00187770eea1de43bd81dd294e32c203fc0031a3233d417c8d0a80db019c155805d00060094015958100121eac036843707f23fec18e80731a3233d46858041064e4584abb406d80ce0aac02e8003004a00acac080090eee1dd43bc87ab0ef601b47fd83c300fe00bc039812b02d60c8c049874d0122304c6558ced087a0fd40ec8cd48127000c3bc8cb119820fd40ec818119b1024653d87eb119a1fa443480410e9a3be41ae80c70f9228f203fc003004a56040328d1919ea34bc6658041065607ec0708d49277235042a180f680db019c155800300121eac02e831d00e600ac67a80252b0246043f0884b00d901ce3bb8775005e280a036c0030ebe346467a8d0b250601fc374806d1a91019e02e8003004a00acac080090ebe019c7fd80351a1a33ac683807f223634ac374806d868a5472033c02f025a33ac0018d0d00ce04b4001874f1a19019e8c087eb119a1fa443480410eee1dd43bd81b518d6096c77c835d018e54c202ec02b00120094001829d008a04b4686829d054204b4694802f047e1d3403382f700ba0c3c68e8c9f06560842033c7750eee31ac3d687790f561dec75a86e11a3e14fc280405d853a0a840968d290e9a00bc147812d1a0e1d843af87650eea1eac20b94e71a3a2fd42058ccf1ae61ee40de860b0e11011611f80090ebe17e2015c02500061dd43bd8c7f191601cc647874d00560a74640844907d900ae0048073191e00bc3ba8777000631fc0128c8b0e9a31ac55d877b003203f43d582cd18f2011448d825b06460c744718ffb19120f0c2a18c8318ea0cac0fd80ca801301740048073191d002636f8003004a560401582f70122017434987ab1a8601b46a486b31a761394004829d01250026349877b1a5201dc87d87e10fc6229c3f794870fca3504229800911c6019c652406d8ef60cb43a3835700fe219467a90c5053a43ec03b8d2880570a34048805d004a1eb43bb87750ef21eac3bd809b00da1a9c3598d431a920cb42a4874700fe33d414e8eb50dc20e9c69481131a6a329429f8a0d0b623be428c80810056033203fc0410eea1dec3a381b5065a1ddc77c921304b61fac63588cd0f82104a036c003004a026cac0828d0122017434987770ef61b7c6a18d3b281213942a2871b08de3ad45328cf50082484c3f087e3114e20e4a438d4111c601fc685806d223649ac12f409b8122017401287770eea1dec6478c8b0d4a0aac1508c91190231e43a385b10056246a049c32319ea238c02092131a8244bc88a409180ba000c36f8d1880bb0244001805d053a00d468640918122000c02e8c7f004a3454361869319d229ec3f482cd1216030a048c00300ba00943a48d1480ff1c0481b406780061ddc3bc877b051a0b3475a896505ee144404f405d8d861a4c01280030eee1de43bd80912b02019c3a0874d1a8a1acc69c84e5051a01741668d251d6a01dc17b807f0fc21f8c45387ef290e34fc22e88e312ca4c34651405d87b200943618d3909ca000cac087770f560a740588041230248743f18d3f0fde158c22e88e319460c8c714914b0a2206fc996805d287d019e0488693004a026c033832d01260a7406180032b021a4c4838899114e1fac03d9181001202c467b87e50d6633c2049c067065a1a4c0488025013634940628d2b120e226435988a70fd6348452680090fc9019e3498091004a026c3ba828d05261dec0da80032b021b0c3bb80930162030416680c51212226443287eb06ae293449182f7007e019a062c693005e1b42060c0032b021dd406080c38da21b343bd8a1881832424432835b086e0722058ccf3053a349204dc7770eea1dec03b85b100fe00ac56687e8812701049098ef90fd2096c6ed40918d2600bc0128c8b0e9a000c3bb87750f561dec3688c6b120e229c01a8c81053a31e4022891b09820c8c64388e3290e322203ec6c503b501761cb86e90d861ddc3af87750ef21dec88d82ff09f2280c9ac8cae808b31e433a8c84804b0094570400f8006003c64e8c9705f2326a012c0250ebe1eda012c05d00060094022834515e61134ab0404580ba1b0c0228003058d01ce15580ae80bb017426e8c8e80bb017434980030ec21d7c03984c709a6137435e8d3b281234d468c834508aa03d48c087e10fd2229c43484ab290e15446a08d4701262bcc03e8ce280e7011426e8cf480bb1d7c3dc87610ebe1eac02e80910126035c3848d7280bb156c31280450006017403984dd1a6a323c68c8cf51a5e03d4195809b021e15fc288807b0fc21f8c86288a711361fbc7148ca5123e35042638d3b12761084a4388f503f607dc3c294ca8137000c26e8d19191e) (q (ReplayFast.packedGroup 6 0x350a003c007001200443bd80010ef248f408f80530552000c26f84cf09b2003469a8d1919ea350c6818ccb19a634ec02780fd065208dc22a8545115500363b0802f00121d7c00084df09b2133c0cc800700221dec3bb8775003224943bc805313b60f64006800f002a2052008c00100120aa401787ad0ec21d7c3ba87ab141a137c26784d9033203645f2400f80021364000820d07b201d43bb87610ebe1dd426f84cf033207740c9816a801b002400080030ebe1d944cb80a4801300d400080030eea1de468680071a52137c26784d91a4a348468f80fd0e9a15142f885bd12a622bc8598869118e19e42bb85110a32327ca6f82f700bd001e2718001800e0094022802b0eea0034000874f19c2061c0564001801a00040038025008a00ac004800f056e00443a58d4280231eb43bc87ab0ef61d346718a0d1a064a7408e8ccb124234ba007c00d0002001c0128045005600243a780031a0233cc0bd83ab0149003600080450056002401287750ef21dec0098d01001a32e40a98011037e0764679825d19450036019802b004a00240098d01065200041ec8003008a56043bb87750ef21dec01f81dd00f6350c3f087e9056e2064845886919e6003c0bd83ab0f0e07240918437037e0d4c02a8d2d194628741d981d319a204640fb80ed01ee067c32c84ef001a16348ee403380121d843ba8779028617c2008c0032b021ddc3bc877b02a600440df81d905ee0174651401380561d3c0034001800600940229581005600243bb875f0eca1de43bd82c3059600d46928001065200f43f087e30fde004c01d8d27079e011c0df8033253a07643718c9f05ee544a019c0350f5a1eac0ff85bf006500ee2a3803a806700d43ba8cc302fa01e2009c03d0fd221a43f08025001200ac022800700060b0c01a8d2500020ca4ac080650eee1d7c3b2877b0066336c1a9801305ee349c3718d1d079e47044908cc2807b00940048045000600d40248d24807700d403287ad0ef21eac50b80d1199e07f40a88cc303fe49b401f85bd014100ce1a787e910d2336c8528d1c800f00ac00380330ef61dd4001845107da336c2228775005e304a019c00700061134015802500120114003803306520f643ba877b036a1de48be83ab02f600ec2228c1302522bd40938139253100ee3d687770ef21dec66a82b719c62e24aae8ca927a2004417b80830312259466e40338006560466b803300f61fa4434894119f900ce3bb87790ef600ec01f8043007a01046568cff193233940aa8153009600446c49148800f000c01280452b0200ac00487770eea1dec0288059086e0fe455e806705ee001c67e832b06b62194862892300f600fc01940078eee1dec194835b10ca43148649181124601ec003803f00c632ac65a86e3076a440c65340678006560403287ad0f560d744328861218a43248c0892300f6001c01f80330652284c0318cab197232d415b83b5016e28346538cbb01b2178c6b640638ef21dec0a9915903b232541718ca080671de43bd8c99006632b202fc7c906b9017601e846080b31dd401793d3182501463ba877b00060094022802b00120b0c02883ed00021eb43d5805d00b207fa02ec7770ef21dec02f815502a61b8c0ec82f70176327a028c0032b0210dc01a8d2500020ca41ad8865218a01261608aa71a3d011602480251916002463d806900560114642806700ba31cc3bc877b02a606fc6438545030631c464181d900a231da024c0251916002463d806900560ca40228c8500ce017463987790ef6054c0248c8d0eea17442f84049837e151c0868c7703b231c428c8049010101760338059805e5572022c025191600ac022874d09ae323a022c02b00b2018c0228c7100ba002463d8329004a322c07e87770ef20d5c43588cd00da098c03985110a2a452454b8c8880e7000c3d58045004a322c01580fd00b231c4031805d001231ec194835710c61fbc43588cd00da0c7c4ab809f1c5a150c8158c9119121a4c9dc406d8eea1dec3bb87791d822dac28887c10af101763bb82f705f6225c63e404580b2011402e80251916238c644854300b200ac0048c7b065203f43bb87790e9a255c1ab851110ca2594859845b190e1a64a434067804a00ac3a78c8a80bb238c02c80630eee1eac3bd82f7030a1b8c0128c8b00561de43bd8035253a320463982b7191e1d340a3955c80b300240018c0a808b323c15b80ae806707640a9402b8006009468a8c7f001233e4ac0808d00561f8c3f790c50fc2019400187ad0ef601dc68680331962061c0be8cd91982011402c81011a1e0cd405b8d170b7e403c1fc928a80b3000c6668cb10f5a1ddc3ba87790ef632740f381c502ce383468c84d71a210116001876102fe2ac4687854501a6345a019c0030eee1de43bd93d102a606fc0198c9d007a383404e8d110a220b72019c7790ef6054c00194a703b2047466c8181198100ae00187770ef21dec1608d112302248c03d90fb19d2327401f80771962343400893d102a602ac16e400f801200940018c8b1a0234546799581052255c2004c009004a000c3bb87750ef6003c68a80331a860064017804507b202c4015825b05f231ac684834f1ff60fe4608402b80060094015958100121ddc3ba800f0066350c02283d9016246043f48869053a34543bc87ab0ef601cc191831d1ff6) (ReplayFast.packedGroup 6 0x402a80168003000c1e88009181a05140b2801b012201c4511804f0f12009ca7b87910d26007c1b2805d0ca60dcc20380a50092000401d8625015602a407380e900f200640af80290636094c9338bd111fa506c361847b08e6244c4368875001621e446c87d90fbe00942c581910b921c0c90e922c805301e402480a5012a028c02c86390176410a013cc0d028a059400d809100e2288c027805d011201f401383730f0e09e40078016804f007c03380750047025c3dc401f80060f44606814502ca02440388a23009e0174329801f011201f438e8a772b3a010c03f401f80060f44606814502ca006c04880711446013c02e865306e61e4403c8019003e019c2f4801700fe04e42d6401f89da161c3c4959d10124772005c13100e20124052804701e21304244849700522d74013809300710026606814500ae01c40058023011200243c884690f6e02ac10287388013000c00483d10036014c0a28165004602241e5804f05ae01cc02e840700b2026401781ed138221cc436842910b6243c441801f060a0c0c91d86f304b209541a884eb09d2065a017c145005201e2011c00b000600241e8801b00a605140b283730e3a195c21789b9238e244c0988195004600bc02480a528ae009a011c071028a05940538a2301624a1c0278067004653142c080268017000c00483d10036014c0a2816505ae0dcc038805d09da002c489891910e2223486c90d3247604c4129819503360164511804f003e00f40448657003a567406380438bd2019a01ec409291e380a00fc71b0e3a007c3db400b87a213b400d82d7080e10bc80280890e361e449a486d90b3a4f8c39e8fa48013006c0a2800307a20244005816500e6014c02680088017051400c4003828a015c6068003001604da001c01b00860dcc029800301222814065400380861c3402d803d0d82014c02e8059013200bc001405b981a01c4005805b00ce08045ac80cf025d016e021870d00360dcc02d80592aa6005c02fd2e500f1016e05c86c1002d010e0a28164803702cc00d804280ab533c03c4043802a023a00dc01b1819000e01681450cbe1c3405a8002803702cc00d8145147e01bc1a4807900aa017402981650086013a02ac0b300f2006c51f8055010e01ac07f808280af01dc03c4055803600c402f814500c628fc05b8064803702cc00d8c0c808b1c4496d80848067001c0194015802a030c1bc403782b24e52013c0af2902009a018c031002a0de2018cc0d018a00c402585e927aa021c040802d14fa022c01b4031818a30343e28031010e17a40168a7d006e4f5c1ec9047009d00de04b8e128063021c2f487c5005d00ae04d83d08043004c03c401f8f22022200ac0150e1a00aa00ec657255e4c5a00acc0d002a00c451f806b01220324043825b003a030c51f8379003e21b401584b100de016c3d7809d0112516c6a583d90ca200844a4873318de159c05480ad0ad500c60618a3f009e0244064808704b60de4028801f10e623fc4d880ca803f506c03c401d802a17a40a280c306f2024400e801f0056018c0da80570f5e00c409892870352002c0684031874a032a00fc0c3028a006400e807b06f2024406480cd005600c43d78c2b250e04c49e8804516aa00dc044401d803a051400c8079018628fc1bc80910192007c11382290362022402a807b28d604e4022401f803e0346066814500561ebca5440cd81860de40d2806f16b21e7a03dc09100fe1f1403d40cb89620222064c0c3010500ae01e80c901963034061837909ce1dbc38287332aa600b43dc802b00de1e7c32085f0819730342ee8bc12aa600b406183790f6e081462d40c98192030caa9802d06f2303401581590836002c5bb40c98186554c0638379059e3034043808300565174005806f11ce0d2442d830104b6370c04840c78b0a4f5a062ca3f1819030e60680050035030603380bd8f8a01a202ac05727aa070c02a40bb832a02ba05bc72700f1011602092f510b900063c887b5008a1cdc00040b18142025c013c60f004d02be3098026815b140c01340ab8c7a009a054c63b004d029e30d8026814b185c01340a18b2e009a030c16d00c1027e00785f0813b089c054409b84b6434c439890f0299025e31b8026812706ac013402f805e557a048c02f106d00460178010804300bc0104061805e0182014c02f0051023e0178a74811b00bc0534087805e023a041c02f13d5020601791da80ff00bc49b407b805e140203ac02f202d01ce0178a9c80e300bc551406d805e2b02034c02f189d019e0178c4a80cb00bc5e14063805e2e3202fc02f182d01760178c1a80b300bc5994057805e2e5202ac02f178d014e0178b6480a300bc633404f805e2f62025c02f17c10006000850880931644013404795a2009a01ec03d004d01163068026808717fc04c88732086216c0ca94550605006e00d81368083096c1cc403f980e1f146024001800209d201ec001141d00ee0008c34806f00042cc403580021bb2019c001145d00ae000900a804b1e24394401980e200da00ac0011045004e0a28076802300845cc400f805e037a006c0010f61002632990d910e6216c1b9825b010e52f2003c619004d001600080968007015c00240018002002415a800109c6000c26f80070eee1dd4004876109b21d7c267819903ba3464017955d0e9e))) (q (ReplayFast.packedGroup 4 0x242001c009000e000c016807900260514606808d0f6e0564a2d80890016021451f80310021002ea8e88dd0215002603c93d7000600b405980c1004604e400990d910ea23548e2400780f24f5c0018013005a001c02c80670012002c0a54009800e000c0338001100600c2003c0010e2601e49eb8139002600b400487b9001a189400391c5119e235c828887728660654a0a8418801301e49eb81390006004c00080b3011e1f144d3821500d2001c1f181950161000e9eb800100061c4c2de8079002600b49b980b325ca1ee4006815906de55049ca8006800701e400993d726e600b40598139002602449ae88d710ee01042de8001181a020c04680330f7201146ab8036800300043e280090006006c0a281b527aa0dcc010805e8017063c01140098012021c00087c5181a01b4511804b00064f5c00d802d00f22ab40114009817a0002001c5e9013d00060288c0d0012000410b801b028a05941b9800307a2101c02e800b01121c7432b8019002e007c033802509da16140c5801d0c4a4c640274025805a028401d87d2803f085c38e86570032005c0a2816506e6160c3c289151226018200cc5e915860294033858f00b1002e00480bf0003006c0a2816506e6024400080670bd2005c03f807900325292000cc0d028a05940388a23009e) (q (ReplayFast.packedGroup 2 0x533c62440098026533c0044005961e1f24006400180020012005c0090f8a002a001c0030c0500061fe8000802b17b40004013800600fa008c003025100360018af48017000c5df400980062ef2003c00324410016981800080074a4c000c00f010e01e4009802d0002000c00a80b3000a42e401a80830056) (ReplayFast.packedGroup 1 0x78001002a000c0038009000a003c1b88013299a0042004c0010016003c00080058f92002400b400380060012003c145000d002600487c717ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37078 : (runProg 6 (evenMask 217) (s37078,get4 s37078 0) p37078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h64 h76 h84 h94 h95 h100 h108 h112 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s37078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z733 71),Z4350,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1435 84),Z5615,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6900,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3586,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z940 u20 20),(R Z4623 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1735 u36 36),Z5990,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2598,Z7072,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z362 71),Z3782,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4857 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1908,Z6430,Z1908,Z1908⟩,⟨Z2761,Z7327,Z2761,Z2761⟩⟩,⟨⟨Z551,(R (R Z4038 u76 76) u120 120),Z551,Z551⟩,⟨(R u121 Z1270 121),Z5342,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z6757,Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z7618,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,Z4415,Z780,Z780⟩,⟨Z1554,Z5741,Z1554,Z1554⟩,⟨(R u126 Z2394 126),Z6953,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z271,Z3635,Z271,Z271⟩,⟨(R u84 Z1000 84),(R Z4667 u112 112),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1763,(R Z6066 u95 95),Z1763,Z1763⟩,⟨Z2644,Z7153,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z421 65),Z3823,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1127 u94 94),Z4935,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1952,Z6542,Z1952,Z1952⟩,⟨Z2832,(R Z7454 u95 95),Z2832,Z2832⟩⟩,⟨⟨Z623,Z4114,Z623,Z623⟩,⟨(R Z1336 u94 94),(R (R Z5400 u112 112) u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2131,Z6786,Z2131,Z2131⟩,⟨(R u64 Z3089 64),Z7671,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R Z4459 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1616 64),(R Z5786 u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u127 Z2446 127),Z6995,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z313 7),Z3677,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u84 Z1016 84),(R Z4724 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6190,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2665,Z7213,Z2665,Z2665⟩⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,⟨(R u71 Z1167 71),(R Z5215 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,Z6666,Z1977,Z1977⟩,⟨Z2885,Z7520,Z2885,Z2885⟩⟩,⟨⟨Z653,Z4262,Z653,Z653⟩,⟨Z1370,Z5441,Z1370,Z1370⟩,⟨Z2206,(R Z6820 u95 95),Z2206,Z2206⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7746,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3545,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z888 u20 20),(R Z4562 u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5845 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z7043,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3733,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1046,(R (R Z4810 u76 76) u120 120),Z1046,Z1046⟩,⟨(R u100 Z1863 100),Z6330,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2706 100),(R Z7263 u95 95),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z509,(R Z3998 u76 76),Z509,Z509⟩,⟨Z1210,(R Z5294 u112 112),Z1210,Z1210⟩,⟨(R u71 Z2018 71),Z6733,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z7583,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4303 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1400,(R Z5506 u120 120),Z1400,Z1400⟩,⟨Z2232,Z6883,Z2232,Z2232⟩,⟨Z3351,(R Z7782 u95 95),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z746 71),(R Z4360 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1458,(R Z5629 u120 120),Z1458,Z1458⟩,⟨Z2334,Z6911,Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3594,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z944 84),(R Z4650 u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u100 Z1740 100),Z6006,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2607,Z7080,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z366 71),Z3795,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,(R (R Z4869 u76 76) u112 112),Z1103,Z1103⟩,⟨Z1920,Z6474,Z1920,Z1920⟩,⟨(R Z2770 u125 125),Z7346,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z558,(R Z4043 u76 76),Z558,Z558⟩,⟨(R u121 Z1277 121),(R Z5349 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),Z6764,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3034 57),Z7637,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3454,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z798,Z4430,Z798,Z798⟩,⟨Z1564,(R Z5754 u112 112),Z1564,Z1564⟩,⟨Z2405,Z6965,Z2405,Z2405⟩⟩,⟨⟨Z291,Z3644,Z291,Z291⟩,⟨(R u84 Z1004 84),Z4687,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1787 u36 36),Z6110,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2651,Z7189,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z428 65),Z3835,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1135 7),Z4982,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1959,Z6562,Z1959,Z1959⟩,⟨(R Z2850 u63 63),Z7473,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z631,Z4215,Z631,Z631⟩,⟨(R Z1340 u94 94),Z5406,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6798,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3119 u128 128),Z7695,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),Z4515,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z5799 u112 112) u120 120),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u64 Z2464 64),(R Z7003 u95 95),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u7 Z317 7),Z3692,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1020 84),(R (R Z4777 u76 76) u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u100 Z1850 100),Z6214,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2671,Z7222,Z2671,Z2671⟩⟩,⟨⟨Z484,Z3966,Z484,Z484⟩,⟨Z1182,(R Z5232 u120 120),Z1182,Z1182⟩,⟨(R u7 Z1987 7),Z6710,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u64 Z2895 64),(R Z7532 u95 95),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4272,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1381,(R Z5474 u112 112),Z1381,Z1381⟩,⟨(R Z2214 u44 44),Z6828,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7752,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3550,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z4583,Z897,Z897⟩,⟨(R u65 Z1703 65),Z5858,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z7047,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z334,Z3739,Z334,Z334⟩,⟨Z1058,(R Z4827 u76 76),Z1058,Z1058⟩,⟨Z1874,Z6358,Z1874,Z1874⟩,⟨Z2719,Z7275,Z2719,Z2719⟩⟩,⟨⟨Z519,(R Z4008 u76 76),Z519,Z519⟩,⟨Z1222,Z5305,Z1222,Z1222⟩,⟨(R u71 Z2023 71),Z6741,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z7591,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z704 u94 94),Z4308,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1407,(R Z5552 u112 112),Z1407,Z1407⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6887,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3357,Z7818,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3428,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z769,Z4371,Z769,Z769⟩,⟨(R (R Z1470 u30 30) u61 61),Z5641,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),Z6925,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3608,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z950 84),(R Z4658 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1749 100),Z6026,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2612,Z7102,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z370 71),Z3803,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1109,(R (R Z4887 u76 76) u112 112),Z1109,Z1109⟩,⟨Z1924,Z6502,Z1924,Z1924⟩,⟨(R u126 Z2807 126),Z7378,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z570 u44 44),Z4068,(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1288,Z5376,Z1288,Z1288⟩,⟨(R u121 Z2115 121),(R Z6770 u95 95),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7645,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3471,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z809 u76 76) u112 112),Z4435,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R Z1577 u63 63),(R Z5770 u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2426 u63 63),Z6981,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z296,Z3651,Z296,Z296⟩,⟨(R u84 Z1008 84),Z4704,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1791,Z6126,Z1791,Z1791⟩,⟨Z2657,Z7197,Z2657,Z2657⟩⟩,⟨⟨Z440,Z3854,Z440,Z440⟩,⟨(R u7 Z1143 7),(R (R Z5039 u112 112) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1966,Z6602,Z1966,Z1966⟩,⟨Z2864,Z7482,Z2864,Z2864⟩⟩,⟨⟨Z641,Z4239,Z641,Z641⟩,⟨Z1349,Z5413,Z1349,Z1349⟩,⟨(R u108 Z2164 108),Z6808,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7707,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3522,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,(R Z4541 u120 120),Z859,Z859⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5820 u112 112) u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z7020,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3708,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1025,(R Z4788 u76 76),Z1025,Z1025⟩,⟨(R u100 Z1854 100),Z6274,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7233,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R Z488 u76 76),(R Z3984 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1198,(R Z5265 u120 120),Z1198,Z1198⟩,⟨(R u7 Z1995 7),Z6719,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z7550,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z679,Z4279,Z679,Z679⟩,⟨(R Z1390 u95 95),Z5486,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u108 Z2220 108),Z6834,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3322,Z7761,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3566,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),Z4600,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1717,Z5954,Z1717,Z1717⟩,⟨Z2560,Z7053,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z338 7),Z3754,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1073,(R Z4832 u76 76),Z1073,Z1073⟩,⟨Z1893,Z6374,Z1893,Z1893⟩,⟨(R (R Z2741 u54 54) u61 61),Z7284,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4016 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u57 Z1239 57),Z5318,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2044,Z6748,Z2044,Z2044⟩,⟨(R u121 Z2963 121),Z7596,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4320,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1419 u20 20),(R Z5570 u112 112),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z6891,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨Z3375,Z7831,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3441,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z774,Z4388,Z774,Z774⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z5735 u112 112) u120 120),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u126 Z2382 126),Z6934,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z267,Z3613,Z267,Z267⟩,⟨Z969,(R (R Z4663 u112 112) u120 120),Z969,Z969⟩,⟨(R u100 Z1754 100),Z6050,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2623,Z7132,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z392 1),Z3809,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1121,(R (R Z4895 u76 76) u120 120),Z1121,Z1121⟩,⟨Z1937,Z6526,Z1937,Z1937⟩,⟨(R Z2821 u120 120),Z7418,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z605,Z4091,Z605,Z605⟩,⟨(R (R Z1314 u30 30) u58 58),Z5388,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z6781,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),(R Z7655 u95 95),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R Z4443 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1611,(R Z5776 u120 120),Z1611,Z1611⟩,⟨Z2440,Z6987,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z304 7),Z3666,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1012 84),Z4716,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u100 Z1799 100),Z6150,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2661,Z7207,Z2661,Z2661⟩⟩,⟨⟨Z456,Z3861,Z456,Z456⟩,⟨(R u7 Z1149 7),(R Z5054 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1973,Z6634,Z1973,Z1973⟩,⟨(R u127 Z2869 127),Z7506,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z649,Z4248,Z649,Z649⟩,⟨Z1360,Z5433,Z1360,Z1360⟩,⟨(R u108 Z2177 108),Z6813,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),Z7718,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3530,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z881,Z4547,Z881,Z881⟩,⟨(R u1 Z1672 1),(R Z5835 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z7037,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3716,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1034,(R Z4797 u76 76),Z1034,Z1034⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6306,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u84 Z2696 84),Z7249,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z492 u76 76),(R Z3992 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1206,(R Z5278 u112 112),Z1206,Z1206⟩,⟨(R u71 Z2010 71),Z6725,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),Z7573,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z689,(R Z4287 u112 112),Z689,Z689⟩,⟨Z1394,(R Z5492 u112 112),Z1394,Z1394⟩,⟨(R u108 Z2225 108),(R Z6850 u95 95),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3327,(R Z7771 u95 95),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3572,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z910,(R Z4611 u120 120),Z910,Z910⟩,⟨Z1730,Z5974,Z1730,Z1730⟩,⟨(R (R Z2582 u54 54) u58 58),Z7061,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z3775,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,(R Z4850 u76 76),Z1077,Z1077⟩,⟨Z1899,Z6406,Z1899,Z1899⟩,⟨Z2749,Z7300,Z2749,Z2749⟩⟩,⟨⟨Z545,(R (R Z4024 u76 76) u112 112),Z545,Z545⟩,⟨(R u57 Z1250 57),Z5325,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2056 u36 36),Z6752,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7603 u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4339,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1425 84),Z5608,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2313,Z6895,Z2313,Z2313⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3390,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z736 71),Z4352,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1438 84),Z5617,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2323,Z6903,Z2323,Z2323⟩⟩,⟨⟨Z194,Z3589,Z194,Z194⟩,⟨(R Z941 u20 20),(R Z4639 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1736 u36 36),(R Z5994 u95 95),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2599,(R Z7073 u95 95),Z2599,Z2599⟩⟩,⟨⟨(R u71 Z363 71),Z3783,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4862 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1911,Z6442,Z1911,Z1911⟩,⟨Z2764,Z7337,Z2764,Z2764⟩⟩,⟨⟨Z552,(R (R Z4039 u76 76) u120 120),Z552,Z552⟩,⟨(R u121 Z1271 121),Z5344,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z6758,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z7625,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3449,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z782,Z4416,Z782,Z782⟩,⟨Z1555,(R Z5744 u120 120),Z1555,Z1555⟩,⟨(R Z2396 u112 112),Z6957,(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨Z287,Z3639,Z287,Z287⟩,⟨(R u84 Z1001 84),(R Z4668 u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1765,Z6082,Z1765,Z1765⟩,⟨Z2645,Z7157,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z422 65),Z3824,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1128 u94 94),Z4946,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1953,Z6546,Z1953,Z1953⟩,⟨Z2838,Z7463,Z2838,Z2838⟩⟩,⟨⟨Z625,Z4115,Z625,Z625⟩,⟨(R Z1337 u94 94),(R Z5401 u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2136,Z6791,Z2136,Z2136⟩,⟨(R (R Z3095 u44 44) u58 58),Z7672,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),Z4462,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1623,(R Z5789 u112 112),Z1623,Z1623⟩,⟨(R Z2449 u112 112),Z6996,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u7 Z314 7),Z3689,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1017 84),(R Z4738 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z1847 100),Z6194,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2666,Z7214,Z2666,Z2666⟩⟩,⟨⟨Z473,Z3875,Z473,Z473⟩,⟨(R u71 Z1171 71),Z5220,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),Z6682,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u64 Z2886 64),Z7524,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z654,Z4263,Z654,Z654⟩,⟨Z1375,Z5462,Z1375,Z1375⟩,⟨Z2207,Z6822,Z2207,Z2207⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7747,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3546,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z891 84),(R Z4563 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),(R (R Z5847 u112 112) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R Z7044 u95 95),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3735,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1049,(R Z4811 u76 76),Z1049,Z1049⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6342,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u84 Z2707 84),Z7267,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z514,(R Z3999 u76 76),Z514,Z514⟩,⟨(R u84 Z1213 84),(R (R Z5295 u112 112) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2019 71),Z6735,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),(R Z7588 u95 95),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z701 u94 94),Z4305,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1401,(R Z5514 u112 112),Z1401,Z1401⟩,⟨Z2233,Z6884,Z2233,Z2233⟩,⟨Z3352,Z7797,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3422,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z749 71),Z4362,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1461,Z5630,Z1461,Z1461⟩,⟨Z2336,Z6912,Z2336,Z2336⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3595,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z945 84),(R Z4651 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1741 100),Z6010,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2608,Z7089,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z367 71),Z3799,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,(R (R Z4873 u76 76) u120 120),Z1105,Z1105⟩,⟨Z1921,Z6486,Z1921,Z1921⟩,⟨(R Z2771 u125 125),Z7360,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z560,(R Z4044 u76 76),Z560,Z560⟩,⟨(R u121 Z1279 121),Z5350,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2099 57),Z6766,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7638,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3455,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z805 u76 76),Z4431,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1574,Z5759,Z1574,Z1574⟩,⟨Z2412,Z6976,Z2412,Z2412⟩⟩,⟨⟨Z293,Z3645,Z293,Z293⟩,⟨(R u84 Z1005 84),Z4688,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1788 u36 36),Z6114,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,Z7192,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z430 65),Z3837,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1137 7),Z5015,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1960,Z6566,Z1960,Z1960⟩,⟨(R Z2851 u63 63),Z7474,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z632,Z4219,Z632,Z632⟩,⟨Z1341,(R Z5409 u120 120),Z1341,Z1341⟩,⟨(R (R Z2160 u44 44) u58 58),Z6799,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3204 126),(R Z7698 u95 95),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),Z4519,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z5800 u112 112),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u64 Z2474 64),Z7014,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u71 Z318 71),Z3694,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1021 84),(R Z4782 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u100 Z1851 100),Z6226,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2677,Z7225,Z2677,Z2677⟩⟩,⟨⟨Z485,(R Z3975 u76 76),Z485,Z485⟩,⟨Z1184,Z5233,Z1184,Z1184⟩,⟨(R u7 Z1990 7),Z6713,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z2896 64),Z7541,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4275,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1387,Z5476,Z1387,Z1387⟩,⟨(R u108 Z2216 108),(R Z6830 u95 95),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3317,Z7753,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3551,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,Z4591,Z899,Z899⟩,⟨(R u65 Z1704 65),(R Z5860 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z7048,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3741,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1067,(R Z4829 u76 76),Z1067,Z1067⟩,⟨Z1877,Z6362,Z1877,Z1877⟩,⟨Z2735,Z7277,Z2735,Z2735⟩⟩,⟨⟨Z531,(R Z4010 u76 76),Z531,Z531⟩,⟨(R u84 Z1225 84),(R Z5310 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2024,Z6742,Z2024,Z2024⟩,⟨(R u121 Z2957 121),Z7592,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z705,Z4316,Z705,Z705⟩,⟨Z1410,Z5557,Z1410,Z1410⟩,⟨(R u108 Z2271 108),Z6888,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3359,Z7820,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3430,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z770,Z4372,Z770,Z770⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5650 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2346 u125 125),Z6926,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3609,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z952 84),(R Z4659 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1750 100),Z6030,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2613,Z7113,Z2613,Z2613⟩⟩,⟨⟨Z386,Z3805,Z386,Z386⟩,⟨Z1112,(R Z4889 u76 76),Z1112,Z1112⟩,⟨Z1925,Z6506,Z1925,Z1925⟩,⟨(R u126 Z2815 126),Z7382,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z572 u44 44),Z4071,(R Z572 u44 44),(R Z572 u44 44)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5379 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z6772,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7647,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4436,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1578 u63 63),(R (R Z5771 u112 112) u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2427 u63 63),(R Z6983 u95 95),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z297,Z3661,Z297,Z297⟩,⟨(R u84 Z1009 84),(R Z4711 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u100 Z1793 100),Z6130,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2658,Z7200,Z2658,Z2658⟩⟩,⟨⟨Z450,Z3858,Z450,Z450⟩,⟨(R u7 Z1145 7),(R Z5040 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1969,Z6610,Z1969,Z1969⟩,⟨(R u127 Z2865 127),Z7491,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z644,(R Z4243 u120 120),Z644,Z644⟩,⟨Z1352,(R Z5415 u120 120),Z1352,Z1352⟩,⟨(R u108 Z2166 108),(R Z6809 u95 95),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3254 127),Z7712,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R Z4543 u120 120),Z864,Z864⟩,⟨Z1659,(R Z5821 u112 112),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z7021,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3710,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1028,(R (R Z4792 u76 76) u112 112),Z1028,Z1028⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6286,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7239 u95 95),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R Z489 u76 76),(R Z3986 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1203 u20 20),Z5266,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1996 7),Z6720,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z7551,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z680,Z4280,Z680,Z680⟩,⟨Z1391,(R Z5488 u112 112),Z1391,Z1391⟩,⟨(R u108 Z2222 108),Z6841,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3323,Z7762,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3568,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),Z4602,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1718,Z5958,Z1718,Z1718⟩,⟨Z2563,Z7055,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z339 7),Z3756,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1074,(R Z4833 u76 76),Z1074,Z1074⟩,⟨Z1894,Z6382,Z1894,Z1894⟩,⟨(R (R Z2743 u54 54) u61 61),Z7285,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4019 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u57 Z1242 57),(R Z5320 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2052 u36 36),Z6749,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7598 u95 95),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z714 7),Z4328,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1421,Z5575,Z1421,Z1421⟩,⟨Z2295,(R Z6892 u95 95),Z2295,Z2295⟩,⟨Z3376,Z7834,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3443,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z775,Z4391,Z775,Z775⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5736 u112 112),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u126 Z2384 126),(R Z6937 u95 95),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z268,Z3620,Z268,Z268⟩,⟨(R u84 Z997 84),(R (R Z4664 u112 112) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1755,Z6054,Z1755,Z1755⟩,⟨Z2629,Z7146,Z2629,Z2629⟩⟩,⟨⟨(R u1 Z398 1),Z3818,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1123 u94 94),(R Z4899 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6530,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2825,Z7427,Z2825,Z2825⟩⟩,⟨⟨Z609,(R Z4095 u112 112),Z609,Z609⟩,⟨Z1317,(R Z5394 u120 120),Z1317,Z1317⟩,⟨(R u121 Z2125 121),Z6782,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),Z7662,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨(R u1 Z823 1),Z4447,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1612,Z5777,Z1612,Z1612⟩,⟨(R u127 Z2441 127),Z6990,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3670,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1013 84),(R Z4721 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1808,Z6158,Z1808,Z1808⟩,⟨Z2662,Z7208,Z2662,Z2662⟩⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,⟨(R u71 Z1158 71),(R Z5205 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1974,Z6646,Z1974,Z1974⟩,⟨(R Z2874 u120 120),Z7509,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z650,Z4254,Z650,Z650⟩,⟨Z1364,Z5435,Z1364,Z1364⟩,⟨Z2187,Z6815,Z2187,Z2187⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R Z7739 u95 95),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,Z4548,Z882,Z882⟩,⟨(R u65 Z1689 65),(R (R Z5840 u112 112) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),Z7038,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3718,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1038,(R Z4800 u76 76),Z1038,Z1038⟩,⟨(R u100 Z1860 100),Z6310,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2700 100),Z7252,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z493,(R Z3995 u76 76),Z493,Z493⟩,⟨(R Z1207 u20 20),Z5283,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2012 71),Z6726,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z7577,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z691,(R Z4288 u112 112),Z691,Z691⟩,⟨Z1395,(R Z5496 u120 120),Z1395,Z1395⟩,⟨Z2226,Z6856,Z2226,Z2226⟩,⟨Z3328,(R Z7776 u95 95),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3574,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z915,(R Z4612 u120 120),Z915,Z915⟩,⟨Z1731,Z5978,Z1731,Z1731⟩,⟨(R (R Z2585 u54 54) u58 58),Z7062,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z3776,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,(R (R Z4852 u76 76) u112 112),Z1079,Z1079⟩,⟨Z1900,Z6410,Z1900,Z1900⟩,⟨Z2755,Z7308,Z2755,Z2755⟩⟩,⟨⟨Z547,(R Z4028 u76 76),Z547,Z547⟩,⟨(R u57 Z1253 57),(R Z5333 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u100 Z2057 100),Z6753,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7607,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4342 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1427,Z5609,Z1427,Z1427⟩,⟨(R (R Z2316 u46 46) u61 61),Z6896,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z740 71),(R Z4358 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1443 u76 76),(R Z5618 u112 112),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2325,Z6907,Z2325,Z2325⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3591,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),Z4642,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1738 u36 36),Z5998,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2602,Z7075,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z364 71),Z3786,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4865 u76 76) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1914,Z6450,Z1914,Z1914⟩,⟨(R Z2766 u125 125),Z7338,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z554,(R (R Z4040 u76 76) u120 120),Z554,Z554⟩,⟨(R u121 Z1274 121),(R Z5345 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),Z6762,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R Z7634 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3451,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z783,Z4425,Z783,Z783⟩,⟨Z1556,Z5745,Z1556,Z1556⟩,⟨Z2401,Z6961,Z2401,Z2401⟩⟩,⟨⟨Z288,Z3641,Z288,Z288⟩,⟨(R u84 Z1002 84),(R Z4683 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1779,Z6094,Z1779,Z1779⟩,⟨Z2646,Z7158,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z424 65),Z3830,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1129,Z4950,Z1129,Z1129⟩,⟨Z1954,Z6550,Z1954,Z1954⟩,⟨(R Z2846 u63 63),Z7468,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z628,Z4203,Z628,Z628⟩,⟨Z1338,Z5403,Z1338,Z1338⟩,⟨Z2145,Z6794,Z2145,Z2145⟩,⟨(R u108 Z3107 108),Z7676,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3503,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),Z4463,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u64 Z1626 64),Z5794,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u64 Z2462 64),Z6999,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u7 Z315 7),Z3690,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1018 84),(R Z4745 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u100 Z1848 100),Z6202,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2667,Z7217,Z2667,Z2667⟩⟩,⟨⟨Z476,Z3881,Z476,Z476⟩,⟨(R u71 Z1174 71),(R Z5228 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),Z6686,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u64 Z2887 64),Z7526,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z657,Z4264,Z657,Z657⟩,⟨Z1376,(R Z5466 u112 112),Z1376,Z1376⟩,⟨(R Z2212 u44 44),Z6823,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7748,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3547,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),Z4570,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1700 65),(R Z5848 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),Z7045,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3737,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1051,(R (R Z4819 u76 76) u112 112),Z1051,Z1051⟩,⟨(R u100 Z1867 100),Z6350,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7272,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z515,(R Z4000 u76 76),Z515,Z515⟩,⟨(R u84 Z1219 84),(R Z5296 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2021 71),Z6738,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),Z7589,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z702 u94 94),Z4306,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1404,(R Z5518 u120 120),Z1404,Z1404⟩,⟨Z2235,Z6885,Z2235,Z2235⟩,⟨Z3353,Z7802,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3425,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,Z4364,Z758,Z758⟩,⟨Z1464,(R (R Z5635 u112 112) u120 120),Z1464,Z1464⟩,⟨(R Z2342 u125 125),Z6919,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3596,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z947 84),(R Z4654 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1743,Z6018,Z1743,Z1743⟩,⟨Z2610,Z7090,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z368 71),Z3800,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1106,(R Z4881 u76 76),Z1106,Z1106⟩,⟨Z1922,Z6494,Z1922,Z1922⟩,⟨(R u126 Z2803 126),Z7372,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z563,Z4059,Z563,Z563⟩,⟨(R u121 Z1280 121),Z5371,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z6767,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3046 121),Z7641,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z806 u76 76) u112 112),Z4432,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1575 u63 63),(R Z5761 u112 112),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2423,Z6979,Z2423,Z2423⟩⟩,⟨⟨Z294,Z3647,Z294,Z294⟩,⟨(R u84 Z1006 84),(R Z4699 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1789 u36 36),Z6118,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2655,(R Z7193 u95 95),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z431 65),Z3840,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),Z5019,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1963,(R Z6582 u95 95),Z1963,Z1963⟩,⟨(R u127 Z2862 127),Z7480,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z635,(R Z4227 u112 112),Z635,Z635⟩,⟨Z1346,Z5410,Z1346,Z1346⟩,⟨(R (R Z2161 u46 46) u58 58),Z6806,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R Z7699 u95 95),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),Z4520,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5805,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R (R Z2476 u44 44) u46 46),Z7016,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩⟩,⟨⟨(R u71 Z319 71),Z3696,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1022 84),(R Z4784 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6250,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7228,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z486,(R Z3976 u76 76),Z486,Z486⟩,⟨Z1191,Z5236,Z1191,Z1191⟩,⟨(R u7 Z1992 7),Z6716,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2897,Z7546,Z2897,Z2897⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4276,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1388 u95 95),(R Z5478 u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u108 Z2217 108),Z6832,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3318,Z7754,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3563,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),(R Z4594 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1706,(R Z5866 u120 120),Z1706,Z1706⟩,⟨(R u121 Z2551 121),Z7050,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3750,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1070,(R Z4830 u76 76),Z1070,Z1070⟩,⟨Z1879,(R Z6366 u95 95),Z1879,Z1879⟩,⟨Z2738,Z7278,Z2738,Z2738⟩⟩,⟨⟨Z535,(R Z4011 u76 76),Z535,Z535⟩,⟨(R Z1232 u120 120),Z5314,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2030,Z6743,Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z7594,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4318,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1413,(R Z5567 u112 112),Z1413,Z1413⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6889,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3372,Z7822,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3433,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z771,Z4383,Z771,Z771⟩,⟨Z1490,Z5715,Z1490,Z1490⟩,⟨(R Z2347 u125 125),Z6927,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z247,Z3610,Z247,Z247⟩,⟨Z958,(R Z4660 u112 112),Z958,Z958⟩,⟨(R u100 Z1752 100),Z6034,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2619,Z7129,Z2619,Z2619⟩⟩,⟨⟨Z387,Z3806,Z387,Z387⟩,⟨Z1114,(R (R Z4891 u76 76) u120 120),Z1114,Z1114⟩,⟨Z1928,Z6514,Z1928,Z1928⟩,⟨(R u126 Z2816 126),Z7391,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z599,Z4080,Z599,Z599⟩,⟨(R (R Z1311 u30 30) u58 58),Z5380,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z6773,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7650,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3475,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z4439,Z811,Z811⟩,⟨(R Z1579 u63 63),(R Z5772 u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2438,Z6985,Z2438,Z2438⟩⟩,⟨⟨Z298,Z3663,Z298,Z298⟩,⟨(R u84 Z1010 84),Z4714,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z1794 100),(R Z6134 u95 95),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2659,Z7202,Z2659,Z2659⟩⟩,⟨⟨Z452,Z3859,Z452,Z452⟩,⟨(R u7 Z1146 7),Z5045,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1971,Z6622,Z1971,Z1971⟩,⟨(R u127 Z2866 127),(R Z7492 u95 95),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z646,Z4246,Z646,Z646⟩,⟨Z1358,(R Z5424 u112 112),Z1358,Z1358⟩,⟨Z2171,Z6811,Z2171,Z2171⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7713,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3527,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,(R Z4544 u120 120),Z869,Z869⟩,⟨(R u1 Z1663 1),Z5830,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2516 57),Z7025,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3713,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1030,(R Z4793 u76 76),Z1030,Z1030⟩,⟨(R u100 Z1856 100),Z6294,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2694,Z7241,Z2694,Z2694⟩⟩,⟨⟨(R Z490 u76 76),(R Z3988 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1204 u20 20),(R Z5270 u112 112),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u7 Z1997 7),(R Z6722 u95 95),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z7568,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z682,Z4283,Z682,Z682⟩,⟨(R Z1392 u95 95),(R Z5489 u112 112),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u108 Z2223 108),Z6846,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3325,Z7766,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3569,Z141,Z141⟩,⟨(R u84 Z905 84),Z4604,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1720,Z5962,Z1720,Z1720⟩,⟨Z2576,Z7056,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z340 7),Z3758,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1075,(R (R Z4835 u76 76) u120 120),Z1075,Z1075⟩,⟨Z1897,Z6394,Z1897,Z1897⟩,⟨(R (R Z2744 u54 54) u61 61),Z7286,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4022 u76 76) u112 112),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u57 Z1244 57),Z5321,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2053 u36 36),Z6750,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7599 u95 95),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4330,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1422 84),(R Z5584 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2308,Z6893,Z2308,Z2308⟩,⟨Z3378,Z7836,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3445,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z777,(R Z4396 u112 112),Z777,Z777⟩,⟨(R (R Z1498 u94 94) u125 125),Z5738,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2391 126),Z6939,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z269,Z3632,Z269,Z269⟩,⟨(R u84 Z998 84),(R Z4665 u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1756,Z6058,Z1756,Z1756⟩,⟨Z2632,Z7147,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z415 65),Z3821,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1124 u94 94),(R (R Z4901 u76 76) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6534 u95 95),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2826,Z7437,Z2826,Z2826⟩⟩,⟨⟨Z620,Z4100,Z620,Z620⟩,⟨Z1322,Z5395,Z1322,Z1322⟩,⟨(R u121 Z2126 121),Z6783,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z7667,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z833,Z4455,Z833,Z833⟩,⟨Z1614,(R Z5780 u120 120),Z1614,Z1614⟩,⟨(R u127 Z2443 127),Z6993,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3671,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1014 84),(R Z4722 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1817,Z6162,Z1817,Z1817⟩,⟨Z2663,Z7209,Z2663,Z2663⟩⟩,⟨⟨Z461,Z3864,Z461,Z461⟩,⟨(R u71 Z1161 71),Z5206,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1975,Z6650,Z1975,Z1975⟩,⟨(R u64 Z2883 64),Z7510,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z651,Z4255,Z651,Z651⟩,⟨Z1365,(R Z5436 u112 112),Z1365,Z1365⟩,⟨Z2189,Z6817,Z2189,Z2189⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),Z7742,(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3533,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z885 u20 20),Z4555,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1692 65),(R Z5841 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z7040,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3719,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1041,(R (R Z4806 u76 76) u112 112),Z1041,Z1041⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6318,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u84 Z2701 84),Z7255,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z500,(R Z3996 u76 76),Z500,Z500⟩,⟨(R Z1208 u20 20),Z5290,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2013 71),Z6731,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7578,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z693,Z4291,Z693,Z693⟩,⟨Z1397,Z5497,Z1397,Z1397⟩,⟨Z2228,Z6872,Z2228,Z2228⟩,⟨Z3331,(R Z7777 u95 95),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3577,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z917,Z4614,Z917,Z917⟩,⟨Z1732,Z5982,Z1732,Z1732⟩,⟨(R (R Z2586 u54 54) u58 58),Z7069,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z3778,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,(R Z4853 u76 76),Z1082,Z1082⟩,⟨Z1902,(R Z6414 u95 95),Z1902,Z1902⟩,⟨Z2757,Z7322,Z2757,Z2757⟩⟩,⟨⟨Z548,(R Z4030 u76 76),Z548,Z548⟩,⟨(R u121 Z1265 121),(R Z5337 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 Z2069 100),Z6754,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3018,Z7612,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z723 7),(R Z4343 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1429 84),(R Z5610 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6898,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R Z4359 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1447,(R Z5622 u120 120),Z1447,Z1447⟩,⟨Z2332,Z6910,Z2332,Z2332⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3593,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z4643,Z943,Z943⟩,⟨(R u100 Z1739 100),Z6002,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2605,Z7076,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z365 71),Z3793,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4866 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1919,Z6454,Z1919,Z1919⟩,⟨(R Z2767 u125 125),(R Z7344 u95 95),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z557,(R Z4042 u76 76),Z557,Z557⟩,⟨(R u121 Z1276 121),Z5346,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z6763,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z7636,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z787,Z4427,Z787,Z787⟩,⟨Z1558,(R Z5750 u120 120),Z1558,Z1558⟩,⟨Z2402,(R Z6962 u95 95),Z2402,Z2402⟩⟩,⟨⟨Z289,Z3642,Z289,Z289⟩,⟨(R u84 Z1003 84),Z4686,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1782,Z6102,Z1782,Z1782⟩,⟨Z2649,Z7166,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z427 65),Z3833,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1132 7),Z4953,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,Z6558,Z1957,Z1957⟩,⟨(R Z2849 u63 63),Z7469,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z629,Z4211,Z629,Z629⟩,⟨(R Z1339 u94 94),(R Z5405 u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6797 u95 95),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3117 108),Z7690,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),Z4464,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1649,(R Z5798 u112 112),Z1649,Z1649⟩,⟨Z2463,(R Z7002 u95 95),Z2463,Z2463⟩⟩,⟨⟨(R u7 Z316 7),Z3691,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1019 84),(R Z4749 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6206,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2668,(R Z7218 u95 95),Z2668,Z2668⟩⟩,⟨⟨Z483,(R Z3947 u112 112),Z483,Z483⟩,⟨(R Z1177 u95 95),Z5231,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u7 Z1986 7),Z6702,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,Z7529,Z2888,Z2888⟩⟩,⟨⟨Z663,Z4271,Z663,Z663⟩,⟨Z1377,Z5471,Z1377,Z1377⟩,⟨(R Z2213 u44 44),Z6827,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7749,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3548,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),(R Z4579 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1701 65),(R (R Z5850 u112 112) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z7046,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3738,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1053,(R Z4824 u76 76),Z1053,Z1053⟩,⟨Z1871,Z6354,Z1871,Z1871⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7273,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z518,(R Z4007 u76 76),Z518,Z518⟩,⟨(R u84 Z1220 84),Z5301,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2022 71),(R Z6739 u95 95),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z7590,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4307,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1406,Z5551,Z1406,Z1406⟩,⟨Z2241,Z6886,Z2241,Z2241⟩,⟨Z3355,Z7803,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3427,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z759,Z4370,Z759,Z759⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5636 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2344 u125 125),Z6920,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3606,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z948 84),(R Z4655 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1746,Z6022,Z1746,Z1746⟩,⟨Z2611,Z7097,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z369 71),Z3801,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1108,(R (R (R Z4886 u76 76) u112 112) u120 120),Z1108,Z1108⟩,⟨Z1923,(R Z6498 u95 95),Z1923,Z1923⟩,⟨(R u126 Z2806 126),Z7377,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z569 u44 44),Z4060,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1282,(R Z5375 u112 112),Z1282,Z1282⟩,⟨(R u121 Z2112 121),Z6768,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z7642,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3469,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z807 u76 76) u112 112),Z4434,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R Z1576 u63 63),Z5766,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R Z2425 u63 63),Z6980,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z295,Z3649,Z295,Z295⟩,⟨(R u84 Z1007 84),Z4702,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1790 u36 36),Z6122,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2656,Z7195,Z2656,Z2656⟩⟩,⟨⟨Z436,Z3841,Z436,Z436⟩,⟨(R u7 Z1141 7),Z5027,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1965,(R Z6594 u95 95),Z1965,Z1965⟩,⟨Z2863,Z7481,Z2863,Z2863⟩⟩,⟨⟨Z637,Z4232,Z637,Z637⟩,⟨Z1347,(R Z5412 u120 120),Z1347,Z1347⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6807,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R Z7700 u95 95),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),Z4539,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z5814 u120 120),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2507,Z7017,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z320 71),Z3707,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1023,(R Z4786 u76 76),Z1023,Z1023⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6254,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7231,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R Z487 u76 76),(R Z3983 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1197,(R Z5261 u112 112),Z1197,Z1197⟩,⟨(R u7 Z1993 7),Z6718,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z2898 64),Z7547,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4278,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1389 u95 95),Z5479,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u108 Z2219 108),Z6833,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3319,Z7757,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3564,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),(R Z4595 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1712,(R Z5869 u120 120),Z1712,Z1712⟩,⟨Z2556,Z7051,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z337 7),Z3753,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1072,(R (R Z4831 u76 76) u112 112),Z1072,Z1072⟩,⟨Z1882,Z6370,Z1882,Z1882⟩,⟨(R (R Z2740 u54 54) u61 61),Z7280,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z538,(R Z4012 u76 76),Z538,Z538⟩,⟨Z1235,Z5317,Z1235,Z1235⟩,⟨Z2038,Z6746,Z2038,Z2038⟩,⟨(R u121 Z2962 121),Z7595,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4319,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1415 u20 20),(R (R Z5569 u112 112) u120 120),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6890,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3373,Z7826,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3437,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z773,Z4384,Z773,Z773⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5723,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u126 Z2380 126),Z6931,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z265,Z3611,Z265,Z265⟩,⟨Z961,(R (R Z4662 u112 112) u120 120),Z961,Z961⟩,⟨(R u100 Z1753 100),Z6046,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2620,Z7130,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z389 1),Z3808,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1118,(R Z4892 u76 76),Z1118,Z1118⟩,⟨Z1931,Z6522,Z1931,Z1931⟩,⟨(R u126 Z2818 126),Z7413,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z602,Z4084,Z602,Z602⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5383 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2121 121),Z6780,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),(R Z7653 u95 95),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3486,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z4442 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1606,Z5774,Z1606,Z1606⟩,⟨(R u127 Z2439 127),Z6986,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z302 7),Z3665,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1011 84),Z4715,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u100 Z1797 100),Z6142,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2660,Z7205,Z2660,Z2660⟩⟩,⟨⟨Z453,Z3860,Z453,Z453⟩,⟨(R u7 Z1148 7),Z5049,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1972,Z6630,Z1972,Z1972⟩,⟨(R u127 Z2868 127),Z7496,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z647,Z4247,Z647,Z647⟩,⟨Z1359,Z5429,Z1359,Z1359⟩,⟨(R u108 Z2175 108),Z6812,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z7717,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,Z4546,Z873,Z873⟩,⟨(R u1 Z1666 1),Z5833,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z7028,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3715,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1032,(R (R Z4796 u76 76) u120 120),Z1032,Z1032⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6298,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u100 Z2695 100),Z7243,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z491,(R Z3990 u76 76),Z491,Z491⟩,⟨(R Z1205 u20 20),Z5275,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2007 71),Z6724,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),(R Z7569 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z683,(R Z4286 u112 112),Z683,Z683⟩,⟨(R Z1393 u95 95),(R (R Z5491 u112 112) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u108 Z2224 108),(R Z6849 u95 95),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3326,Z7768,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3570,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z906 84),(R Z4610 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1729,Z5970,Z1729,Z1729⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7059 u95 95),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z3763,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,(R Z4836 u76 76),Z1076,Z1076⟩,⟨Z1898,Z6398,Z1898,Z1898⟩,⟨Z2748,Z7295,Z2748,Z2748⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4023 u76 76) u112 112),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u57 Z1248 57),(R Z5324 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2055 u36 36),Z6751,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7600 u95 95),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4331,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1424,Z5606,Z1424,Z1424⟩,⟨Z2310,Z6894,Z2310,Z2310⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z779,(R Z4411 u120 120),Z779,Z779⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5740 u120 120),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u126 Z2393 126),Z6940,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z270,Z3633,Z270,Z270⟩,⟨(R u84 Z999 84),(R Z4666 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1758,Z6062,Z1758,Z1758⟩,⟨Z2635,Z7152,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z418 65),Z3822,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1126 u94 94),(R Z4930 u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1951,Z6538,Z1951,Z1951⟩,⟨Z2828,Z7446,Z2828,Z2828⟩⟩,⟨⟨Z621,(R Z4111 u120 120),Z621,Z621⟩,⟨Z1328,(R Z5399 u112 112),Z1328,Z1328⟩,⟨(R u121 Z2128 121),(R Z6784 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3076 64),Z7668,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R Z4457 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1615 64),Z5781,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u127 Z2444 127),Z6994,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z309 7),Z3675,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1015 84),(R Z4723 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z1845 100),Z6178,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2664,Z7210,Z2664,Z2664⟩⟩,⟨⟨Z462,Z3866,Z462,Z462⟩,⟨(R u71 Z1165 71),Z5213,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1976,Z6654,Z1976,Z1976⟩,⟨Z2884,Z7511,Z2884,Z2884⟩⟩,⟨⟨Z652,Z4256,Z652,Z652⟩,⟨Z1369,(R Z5440 u120 120),Z1369,Z1369⟩,⟨Z2200,Z6818,Z2200,Z2200⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7743,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3534,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),Z4559,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1694 65),(R (R Z5844 u112 112) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),Z7041,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3722,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1044,(R Z4807 u76 76),Z1044,Z1044⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6322,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z7258 u95 95),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨Z503,(R Z3997 u76 76),Z503,Z503⟩,⟨(R u84 Z1209 84),(R Z5293 u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2016 71),Z6732,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),Z7581,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z696,(R Z4302 u120 120),Z696,Z696⟩,⟨Z1398,Z5504,Z1398,Z1398⟩,⟨Z2230,Z6875,Z2230,Z2230⟩,⟨Z3337,(R Z7781 u95 95),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3585,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z938 u20 20),Z4615,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1734 u36 36),Z5986,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2593,Z7070,Z2593,Z2593⟩⟩,⟨⟨(R u71 Z361 71),Z3780,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,(R (R Z4856 u76 76) u120 120),Z1088,Z1088⟩,⟨Z1905,Z6418,Z1905,Z1905⟩,⟨Z2758,(R Z7323 u95 95),Z2758,Z2758⟩⟩,⟨⟨Z549,(R Z4032 u76 76),Z549,Z549⟩,⟨(R u121 Z1268 121),Z5341,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6755 u95 95),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z3020 57),Z7617,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4348,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1431 84),(R Z5614 u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6899,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37078 ok37078)
