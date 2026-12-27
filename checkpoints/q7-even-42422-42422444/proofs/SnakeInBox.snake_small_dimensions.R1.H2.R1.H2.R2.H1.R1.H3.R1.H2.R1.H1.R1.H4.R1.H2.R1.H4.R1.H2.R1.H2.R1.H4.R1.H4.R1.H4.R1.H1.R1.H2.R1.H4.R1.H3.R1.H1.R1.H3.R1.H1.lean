import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s41735 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162443) (lf 8191246166121964421146) (lf 90117)) (node (lf 12819112095) (lf 1117012563415990362) (lf 12819112095) (lf 12819112095)) (node (lf 129207314800843) (lf 1035953269895905380) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621361843598311524) (lf 9372063008604333998182) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 92919001391241) (lf 3285391) (lf 7674728333653995716650) (lf 92919001391241)) (node (lf 1035923583082487942) (lf 83566507950104) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 123709085556881) (lf 128649974464566) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762097385646) (lf 7674728314962298044424) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11879456905) (lf 2953019403) (lf 11879456905) (lf 11879456905)) (node (lf 11879653521) (lf 9371927857734559154200) (lf 11879653521) (lf 11879653521)) (node (lf 16711885013) (lf 1053958868151468090) (lf 16711885013) (lf 16711885013)) (node (lf 1007707) (lf 7969759128750899150860) (lf 1007707) (lf 1007707))) (node (node (lf 48930482233367) (lf 131948911968263) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235326147) (lf 1035947767908483100) (lf 15235326147) (lf 15235326147)) (node (lf 123709958062240) (lf 8855473099850629562452) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211553) (lf 7674737328758622568468) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597573) (lf 3391829) (lf 7453367399271520305184) (lf 1597573)) (node (lf 10625756950164750401552) (lf 1117018059967332359) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12249124496039062568972) (lf 119852807667756) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130857656139946) (lf 81372115697684) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 42334217805837) (lf 3424633) (lf 8191264192615101841456) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 1008889885857595416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 1008922871206674486) (lf 14295916691) (lf 14295916691)) (node (lf 16175186096) (lf 5682263784414951669772) (lf 16175186096) (lf 16175186096))) (node (node (lf 14161191059) (lf 116559507972180) (lf 14161191059) (lf 14161191059)) (node (lf 4228309031) (lf 9150638986443679940632) (lf 4228309031) (lf 4228309031)) (node (lf 122610245066907) (lf 1144042956669141050) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204243140798) (lf 8781559983183671934988) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 119307817394327) (lf 128652189450298) (lf 119307817394327) (lf 119307817394327)) (node (lf 125908377182403) (lf 11274993708) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 1117015860944044118) (lf 15772442787) (lf 15772442787)) (node (lf 3260715) (lf 7305658333195195957270) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 7674755351953225105444) (lf 1409392645)) (node (lf 11476967587) (lf 1117024657037197323) (lf 11476967587) (lf 11476967587)) (node (lf 7449731147) (lf 1026932871938015276) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574827) (lf 7453115184498247565320) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81605370723245044590002182) (lf 3441023) (lf 7674737355146901635140) (lf 81605370723245044590002182)) (node (lf 11068532859376786292748) (lf 1116976278525132824) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 972894631594852500) (lf 1026940568519524406) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023603) (lf 6272568601973985820684) (lf 2023603) (lf 2023603))) (node (node (lf 5704425477) (lf 126453166161964) (lf 5704425477) (lf 5704425477)) (node (lf 11585104751532957909034) (lf 136347495268380) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451415) (lf 8486529206778466173004) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 7010456383720266088468) (lf 3260681) (lf 3260681))) (node (node (lf 32437673615379) (lf 116557292945492) (lf 32437673615379) (lf 32437673615379)) (node (lf 12027664488512300269574) (lf 126455112319030) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 8855464095949909688410) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 7674728322658879438870) (lf 3473717) (lf 3473717)))) (node (node (node (lf 73735) (lf 3359079) (lf 7453376409769309945894) (lf 73735)) (node (lf 125355601207458) (lf 1116976278524887064) (lf 125355601207458) (lf 125355601207458)) (node (lf 62127843434573) (lf 1117018059967332396) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735783) (lf 8191029983444245594120) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187857) (lf 83568655269895) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8634031073187070640152) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038389123694614) (lf 1144039658134208566) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114800375) (lf 7453205258689818394636) (lf 17114800375) (lf 17114800375))) (node (node (lf 84023517438318590189256710) (lf 9060401206) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 17114325151) (lf 123151745237020) (lf 17114325151) (lf 17114325151)) (node (lf 1144037465621381278) (lf 1117009263874195540) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211543) (lf 7453232284685629177876) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305635340) (lf 123154362794070) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14564335753) (lf 1008922876038611028) (lf 14564335753) (lf 14564335753)) (node (lf 127008828350631) (lf 9372063005305799114848) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244351) (lf 7305631313796454940698) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286727) (lf 3342667) (lf 909811794104107034) (lf 286727)) (node (lf 14966579355) (lf 1144034161448697946) (lf 14966579355) (lf 14966579355)) (node (lf 8634058124478226456714) (lf 1080990365681320038) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 59930564976683) (lf 9372063014101892137072) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 6198790635083801870468) (lf 3408241) (lf 8191264189316566958122) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 83568655433752) (lf 97318121824393) (lf 97318121824393)) (node (lf 16174948497) (lf 954875276826345526) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946257) (lf 891787499989942280) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14027202705) (lf 3892543499) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026295952) (lf 8855446045267516456984) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 15101272217) (lf 1053962166686400570) (lf 15101272217) (lf 15101272217)) (node (lf 2089087) (lf 7231979437793722482700) (lf 2089087) (lf 2089087))) (node (node (lf 18143619751945) (lf 136348770959414) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235375299) (lf 1117015860944044060) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 9150639019429028773972) (lf 1859683) (lf 1859683)) (node (lf 3326241) (lf 8191327227616722354196) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204363) (lf 3539285) (lf 8191264183819008819232) (lf 1204363)) (node (lf 10805780625) (lf 1053968763756265483) (lf 10805780625) (lf 10805780625)) (node (lf 114362968260804) (lf 128649974431788) (lf 114362968260804) (lf 114362968260804)) (node (lf 7584194667) (lf 90168208719908) (lf 7584194667) (lf 7584194667))) (node (node (lf 918813498284261508) (lf 3187075) (lf 972874283515314224) (lf 918813498284261508)) (node (lf 129204361715875) (lf 1080947480969265176) (lf 129204361715875) (lf 129204361715875)) (node (lf 1744981) (lf 1080980466318344246) (lf 1744981) (lf 1744981)) (node (lf 1007735) (lf 6272559594774731063308) (lf 1007735) (lf 1007735))) (node (node (lf 12013756563) (lf 136350717272184) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 9372062965723380514840) (lf 34638307680295) (lf 34638307680295)) (node (lf 122060489179290) (lf 8265096220299510841420) (lf 122060489179290) (lf 122060489179290)) (node (lf 3187075) (lf 972854492306014220) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 136348770959418) (lf 119307280490633) (lf 119307280490633)) (node (lf 15369674949) (lf 126455112319020) (lf 15369674949) (lf 15369674949)) (node (lf 59930430971973) (lf 1117018059967332438) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440941) (lf 747680008495218710) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 7010528451209908797478) (lf 4630814725)) (node (lf 12013854883) (lf 1144050653250650123) (lf 12013854883) (lf 12013854883)) (node (lf 14027448523) (lf 1144026463994478636) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574767) (lf 5682263782215928414216) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433745) (lf 9328574471) (lf 8191291226307494019142) (lf 1433745)) (node (lf 3288719403) (lf 8265060162915189489688) (lf 3288719403) (lf 3288719403)) (node (lf 48934106587207) (lf 1117012562409111606) (lf 48934106587207) (lf 48934106587207)) (node (lf 135255098540210) (lf 6125012663782550487052) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 83572884127876) (lf 136347495268363) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124557991190806554) (lf 116553870131228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 105785658228184424395685918) (lf 9371972922318135263308) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260685) (lf 7969687075554907602964) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897410068490) (lf 1035944471588290644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217821735768159698950) (lf 139649252048950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616103) (lf 9150639022727563657306) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178809) (lf 7674755344256643710998) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1122439) (lf 3228009) (lf 8191264187117543702566) (lf 1122439)) (node (lf 56628540203047) (lf 92369177755672) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396716465226540220432) (lf 1117019159478976556) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203907735727) (lf 8191047997842755108872) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435957261) (lf 1008889888475185176) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 981868287690981400) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603545) (lf 1144040757645852726) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 7969732107153134878732) (lf 2039929) (lf 2039929))) (node (node (lf 87421443301523) (lf 119856096297014) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819243169) (lf 1026932871938015260) (lf 12819243169) (lf 12819243169)) (node (lf 53332690018337) (lf 9150566961834990714964) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326231) (lf 7231889370199221420052) (lf 3326231) (lf 3326231))) (node (node (lf 2214846491) (lf 126450683002891) (lf 2214846491) (lf 2214846491)) (node (lf 118760544960648) (lf 1117009267095699540) (lf 118760544960648) (lf 118760544960648)) (node (lf 135805189808295) (lf 9371981942711529554020) (lf 135805189808295) (lf 135805189808295)) (node (lf 3350935) (lf 7453223280784909303834) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 7453223284083444187168) (lf 286739)) (node (lf 8191210140627843104918) (lf 1080987063388209163) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535388921925) (lf 1144042959487877226) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288176133265261412394) (lf 720652914447876108) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 352267) (lf 3391859) (lf 972870984980430890) (lf 352267)) (node (lf 792726454291169416) (lf 1080947480969183256) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5839167571) (lf 1026932871938015286) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695761) (lf 8191264170624869285896) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1812111379) (lf 128652189450268) (lf 1812111379) (lf 1812111379)) (node (lf 3959840803) (lf 8634103130781108699160) (lf 3959840803) (lf 3959840803)) (node (lf 1794139) (lf 1035953265466703930) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902398014) (lf 7453376395475658784780) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214797321) (lf 116557561364538) (lf 2214797321) (lf 2214797321)) (node (lf 11953868503918561476612) (lf 1144039658134208540) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6913024067) (lf 9372062998708729348180) (lf 6913024067) (lf 6913024067)) (node (lf 3211559) (lf 7453178242589612261398) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3490135) (lf 6272640672762163413028) (lf 1597587)) (node (lf 1008894837821472912) (lf 1117019160754192486) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114362968211596) (lf 112155286781996) (lf 114362968211596) (lf 114362968211596)) (node (lf 7584194661) (lf 909831586588475454) (lf 7584194661) (lf 7584194661))) (node (node (lf 253969) (lf 3416479) (lf 7969903271426765963326) (lf 253969)) (node (lf 128654337392778) (lf 954846689523875864) (lf 128654337392778) (lf 128654337392778)) (node (lf 1531272257522515988) (lf 123151745466422) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1007699) (lf 7305577262904345001996) (lf 1007699) (lf 1007699))) (node (node (lf 46731190509587) (lf 3892674571) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 112161460944924) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332690034775) (lf 1008918473160179788) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293443) (lf 7010438369321756573716) (lf 3293443) (lf 3293443))) (node (node (lf 972865490711134356) (lf 1026932874555457612) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 117111747289221) (lf 139649252048940) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134568224772871192612) (lf 1117024657037197398) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211569) (lf 7674611229068567592982) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 7453340380972290916390) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 83566507819032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893198023) (lf 1144030862041055276) (lf 13893198023) (lf 13893198023)) (node (lf 110620845065368920025317422) (lf 7453151213295266594824) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695883) (lf 83572212285464) (lf 7969930299621600002122) (lf 1695883)) (node (lf 3154468903) (lf 8855355973274968883224) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470535) (lf 1053965465221333046) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147479) (lf 7453178237092054122508) (lf 8121147479) (lf 8121147479))) (node (node (lf 116558232961156) (lf 139647305891884) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705567) (lf 125351036895260) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202833862863) (lf 8855491109851092566092) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244303) (lf 7305631310497920057364) (lf 3244303) (lf 3244303))) (node (node (lf 119857371897994) (lf 1117009263874179079) (lf 119857371897994) (lf 119857371897994)) (node (lf 14564253893) (lf 139649252048954) (lf 14564253893) (lf 14564253893)) (node (lf 56631493189671) (lf 9372063002007264231514) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359035) (lf 8191291199919214952470) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3391851) (lf 8191327237512327004198) (lf 1122313)) (node (lf 10847144912193109417990) (lf 981877087944785944) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 123709085573325) (lf 1144046255204073516) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485263) (lf 7453232278088559411208) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288604689) (lf 1053925885017407512) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1053925882802651160) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 1117024657037197366) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264484952) (lf 7453232280287582666764) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 86871620378758) (lf 125351036895243) (lf 86871620378758) (lf 86871620378758)) (node (lf 4765294659) (lf 1008922871206674460) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315872) (lf 9150593983432754987092) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277083) (lf 7453277320681902964756) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 136348502523990) (lf 2080595991) (lf 2080595991)) (node (lf 50032947060803) (lf 126455112319062) (lf 50032947060803) (lf 50032947060803)) (node (lf 1108012517094375590) (lf 9150666049822886068324) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3195205) (lf 7010528444612839030810) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 7453340377673756033056) (lf 1106053)) (node (lf 53328528777233) (lf 1144037459715145824) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535388872717) (lf 3892756524) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962027) (lf 999876091345354764) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1400971) (lf 3539315) (lf 7674728336952530599984) (lf 1400971)) (node (lf 1400875) (lf 918817891968008216) (lf 1400875) (lf 1400875)) (node (lf 5839151171) (lf 1117004865827602486) (lf 5839151171) (lf 5839151171)) (node (lf 13577312605488510795824) (lf 972852293282758664) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 82814444134824463330082835) (lf 139647305891868) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417813) (lf 8634112137980363456536) (lf 417813) (lf 417813)) (node (lf 12765696389844703002650) (lf 1144039658134208570) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140204310257855) (lf 7674755338759085572108) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88520954929301) (lf 126450682773515) (lf 88520954929301) (lf 88520954929301)) (node (lf 14295802051) (lf 1144050653250650140) (lf 14295802051) (lf 14295802051)) (node (lf 15369789635) (lf 1026943867054456918) (lf 15369789635) (lf 15369789635)) (node (lf 3326247) (lf 8191075027137100775446) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3391835) (lf 7453250307880231714852) (lf 872488965)) (node (lf 2886000675) (lf 1117021358502264843) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 139646432919596) (lf 6376005711) (lf 6376005711)) (node (lf 7315693613) (lf 5460866824533992112136) (lf 7315693613) (lf 7315693613))) (node (node (lf 647179) (lf 3539325) (lf 8191291221909447508030) (lf 647179)) (node (lf 59926403964941) (lf 1026904284635545624) (lf 59926403964941) (lf 59926403964941)) (node (lf 117112149942421) (lf 131948912230454) (lf 117112149942421) (lf 117112149942421)) (node (lf 679987) (lf 8191020978444014092300) (lf 679987) (lf 679987))) (node (node (lf 5704458261) (lf 119856096297004) (lf 5704458261) (lf 5704458261)) (node (lf 171531867439128) (lf 128654135607324) (lf 171531867439128) (lf 171531867439128)) (node (lf 69825498701911) (lf 9150566957436944203852) (lf 69825498701911) (lf 69825498701911)) (node (lf 3514795) (lf 8191029990041315360788) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 1117004866834595916) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 11274993718) (lf 1630279) (lf 1630279)) (node (lf 15369781412) (lf 8855446081551400173658) (lf 15369781412) (lf 15369781412)) (node (lf 3326257) (lf 8191210135125922136086) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074183301) (lf 3424613) (lf 8781505954281794551846) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 1008889885857382424) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040714439) (lf 1117015860944044076) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090855) (lf 7010438362724686807048) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433759) (lf 83572212318232) (lf 8781623070961850581072) (lf 1433759)) (node (lf 7449468967) (lf 8043735262827291246616) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 1035953265466703926) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 6125039685380314759180) (lf 8523800631) (lf 8523800631))) (node (node (lf 47830836387863) (lf 112159246352438) (lf 47830836387863) (lf 47830836387863)) (node (lf 11732696719070832476190) (lf 136347495350300) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1144037465621479630) (lf 1008922871206690900) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3424531) (lf 7231862348601457147924) (lf 3424531) (lf 3424531))) (node (node (lf 18143888236557) (lf 1144030862041055243) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564253833) (lf 1117004869049188428) (lf 14564253833) (lf 14564253833)) (node (lf 108203214782563847118798886) (lf 9150621011627589025888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 1071939182069088278) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188963496369373188) (lf 3539307) (lf 7453277332776530870314) (lf 1188963496369373188)) (node (lf 127005338427555) (lf 1053934681982844952) (lf 127005338427555) (lf 127005338427555)) (node (lf 15101206733) (lf 5771837494) (lf 15101206733) (lf 15101206733)) (node (lf 9372026984762366017742) (lf 7453250292487068925960) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805715085) (lf 1143997877296545816) (lf 10805715085) (lf 10805715085)) (node (lf 1369155862660497424) (lf 8265123213309972791320) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12691900407449987498008) (lf 1117004865827602490) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16712122584) (lf 7010528436916257636364) (lf 16712122584) (lf 16712122584))) (node (node (lf 13745439023113) (lf 126453166161974) (lf 13745439023113) (lf 13745439023113)) (node (lf 97322144410151951708749891) (lf 1117009263874179100) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025179345) (lf 8855464092651374805076) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440925) (lf 7969849205141493235732) (lf 3440925) (lf 3440925))) (node (node (lf 6375596055) (lf 1008926169741606923) (lf 6375596055) (lf 6375596055)) (node (lf 120410416455883) (lf 1144034163394855002) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755045) (lf 9150639029324633423974) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227975) (lf 7453340374375221149722) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 7674755346455666966554) (lf 155653)) (node (lf 14966595743) (lf 1117012562409111563) (lf 14966595743) (lf 14966595743)) (node (lf 129207314768067) (lf 1080989266169692260) (lf 129207314768067) (lf 129207314768067)) (node (lf 1621361844068098150) (lf 9150666053121420951658) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 10268844169) (lf 3309935) (lf 7453376411968333201450) (lf 10268844169)) (node (lf 1035923583015338118) (lf 83566776385560) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132505178579089) (lf 131948912001078) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372022478413690945710) (lf 7453376393276635529224) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14026940553) (lf 9328492572) (lf 14026940553) (lf 14026940553)) (node (lf 16174686377) (lf 8412724187497681911832) (lf 16174686377) (lf 16174686377)) (node (lf 14564368537) (lf 1117009263874179130) (lf 14564368537) (lf 14564368537)) (node (lf 1007675) (lf 765688909446594572) (lf 1007675) (lf 1007675))) (node (node (lf 1677910025) (lf 131950455947318) (lf 1677910025) (lf 1677910025)) (node (lf 13624729795) (lf 1053962166686400540) (lf 13624729795) (lf 13624729795)) (node (lf 123709957996704) (lf 9150621005030519259220) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244321) (lf 7969885233938512265236) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204359) (lf 3424597) (lf 7453376406470775062560) (lf 1204359)) (node (lf 10805829785) (lf 1117018059967332363) (lf 10805829785) (lf 10805829785)) (node (lf 12249124497688531337228) (lf 123151745204268) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 130857655943338) (lf 747680009770287126) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 909823888732012592) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 1026904284635512856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569923) (lf 1026937269984591926) (lf 14698569923) (lf 14698569923)) (node (lf 132507124760752) (lf 5903624713299868942348) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10403111059) (lf 131952670539783) (lf 10403111059) (lf 10403111059)) (node (lf 4228309015) (lf 9371999915328597213208) (lf 4228309015) (lf 4228309015)) (node (lf 122610245001371) (lf 1117024657037197370) (lf 122610245001371) (lf 122610245001371)) (node (lf 140203706269886) (lf 7969930265536739541004) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 119307280507017) (lf 131948912001035) (lf 119307280507017) (lf 119307280507017)) (node (lf 14295867589) (lf 119858042454060) (lf 14295867589) (lf 14295867589)) (node (lf 1876069) (lf 1144037459110920278) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 7453232285785140805654) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 7969903257133114802212) (lf 2483134469)) (node (lf 12013838499) (lf 1117024658312331376) (lf 12013838499) (lf 12013838499)) (node (lf 6375989319) (lf 1053954470104891436) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 7674476113383164837896) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187979) (lf 3473791) (lf 8191327254005001420868) (lf 1187979)) (node (lf 11068532857727317475340) (lf 1143997876692008984) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 117112082825364) (lf 1035947767908483126) (lf 117112082825364) (lf 117112082825364)) (node (lf 1859795) (lf 7231799293808627335180) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 128652189450284) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957909018) (lf 139646432804892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451407) (lf 8634103159368411021388) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293449) (lf 7305604288900155785236) (lf 3293449) (lf 3293449))) (node (node (lf 85231410240267290920763402) (lf 981901273039798279) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736546106338197510) (lf 128654135607350) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273482311) (lf 9150612001129799385178) (lf 57731273482311) (lf 57731273482311)) (node (lf 3506485) (lf 7453376400973216923670) (lf 3506485) (lf 3506485)))) (node (node (node (lf 188423) (lf 3424615) (lf 8191246172719034187814) (lf 188423)) (node (lf 125355399856260) (lf 1143997876691763224) (lf 125355399856260) (lf 125355399856260)) (node (lf 62128917192783) (lf 1144039658134208556) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058063) (lf 675614717875765256) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1140957193) (lf 83571944112152) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 8855392002071987912728) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 1053968763756265526) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 7674566187574735667212) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546404981246148614) (lf 9328836662) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 139650795946142) (lf 128649974464540) (lf 139650795946142) (lf 139650795946142)) (node (lf 1144036915530023070) (lf 1144030862041071700) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3227927) (lf 7969741118750436147220) (lf 3227927) (lf 3227927))) (node (node (lf 1279038238836817932) (lf 123151745466379) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 118761216065732) (lf 1026937274548125780) (lf 118761216065732) (lf 118761216065732)) (node (lf 135805726941383) (lf 8634112179761805312100) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277119) (lf 7453205266386399789082) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 8781559990880253329434) (lf 155659)) (node (lf 12819095703) (lf 1035951068658057312) (lf 12819095703) (lf 12819095703)) (node (lf 8634058123378647646346) (lf 1117019162700349542) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076604459) (lf 630578722877046792) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1138699) (lf 3457393) (lf 909820590197129258) (lf 1138699)) (node (lf 97318121808009) (lf 1008889885857513496) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353681) (lf 112155958018102) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 8781541966586139164680) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7674638256168252833928) (lf 9328607260) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 450611) (lf 9150593950447406153752) (lf 450611) (lf 450611)) (node (lf 136904298930329) (lf 1117012562409111610) (lf 136904298930329) (lf 136904298930329)) (node (lf 69826438225983) (lf 7453340366678639755276) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214797333) (lf 139647037456438) (lf 2214797333) (lf 2214797333)) (node (lf 1613893) (lf 1035953265466703900) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 9371999948313946046548) (lf 6913040483) (lf 6913040483)) (node (lf 3195173) (lf 972858890352525332) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3359063) (lf 909815092638990368) (lf 1335435)) (node (lf 123705863905425) (lf 1080990361923141643) (lf 123705863905425) (lf 123705863905425)) (node (lf 936861435992506508) (lf 131948911968300) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315742821) (lf 972868787232243750) (lf 7315742821) (lf 7315742821))) (node (node (lf 112159850864778) (lf 3219847) (lf 7453367415764194721854) (lf 112159850864778)) (node (lf 95668988559498) (lf 1116976278525100056) (lf 95668988559498) (lf 95668988559498)) (node (lf 46734814781461) (lf 1117009263874179126) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 6493920523659648335884) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 9060139052) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 11274649628) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410617757850) (lf 8486457149184428113996) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195139) (lf 1071933684510949388) (lf 3195139) (lf 3195139))) (node (node (lf 119307817394313) (lf 139646432919563) (lf 119307817394313) (lf 119307817394313)) (node (lf 14295801989) (lf 128654135607340) (lf 14295801989) (lf 14295801989)) (node (lf 57731139018789) (lf 1144039658134208598) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 8781397859094644441110) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 7453250308979743342630) (lf 9463472261)) (node (lf 15235080355) (lf 1144050654123114616) (lf 15235080355) (lf 15235080355)) (node (lf 14027448519) (lf 1008922871206674476) (lf 14027448519) (lf 14027448519)) (node (lf 69826438324327) (lf 5903624711100845686792) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695889) (lf 83572212203544) (lf 8191327255104513048646) (lf 1695889)) (node (lf 3288719399) (lf 8412634115505134338072) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 1144034160575987766) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 6272586616372495335436) (lf 2023543) (lf 2023543))) (node (node (lf 954846693886673028) (lf 136348770959404) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 5771804700) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 8634112166567665778764) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293453) (lf 6125039689778361270292) (lf 3293453) (lf 3293453))) (node (node (lf 120407194820755) (lf 1035944469373550603) (lf 120407194820755) (lf 120407194820755)) (node (lf 15503843527) (lf 11274993722) (lf 15503843527) (lf 15503843527)) (node (lf 65427989127207) (lf 9371999951612480929882) (lf 65427989127207) (lf 65427989127207)) (node (lf 3227961) (lf 7969903249436533407766) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1237127) (lf 3309929) (lf 909818391173873702) (lf 1237127)) (node (lf 10846928735012479320070) (lf 918826693161484312) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12396716473473078771728) (lf 1080992560946429996) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203773485287) (lf 7453205256490795139080) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 2214731785) (lf 1008889885857349643) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 1008889885857857560) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 1080992560946430006) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147497) (lf 738667311682322444) (lf 8121147497) (lf 8121147497))) (node (node (lf 711652314142883974) (lf 123154362794038) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1450145) (lf 1117004865827602460) (lf 1450145) (lf 1450145)) (node (lf 53332689952801) (lf 8412724220483030745172) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162395) (lf 7453250299084138692628) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 128649974693899) (lf 2214846487) (lf 2214846487)) (node (lf 118761216065672) (lf 1144030864859971668) (lf 118761216065672) (lf 118761216065672)) (node (lf 1108016365720846534) (lf 8855491123045232099428) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3547567) (lf 6272640667264605274138) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 7453232291282698944544) (lf 548883)) (node (lf 1318945) (lf 1117015860944044039) (lf 1318945) (lf 1318945)) (node (lf 44535388921869) (lf 1117024660258488432) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288167125515646877738) (lf 738667312957390860) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 614411) (lf 3424627) (lf 7231979457584931782704) (lf 614411)) (node (lf 92919873962120) (lf 1116976278525018136) (lf 92919873962120) (lf 92919873962120)) (node (lf 6107603027) (lf 1035940071326974006) (lf 6107603027) (lf 6107603027)) (node (lf 62129454063665) (lf 8781559980984648679432) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127763) (lf 136348502523932) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 8855464059666025971736) (lf 3959840787) (lf 3959840787)) (node (lf 52232909840411) (lf 1053967664244621370) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457101795695841518534718) (lf 7674737324360576057356) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 48930482233353) (lf 5771837451) (lf 48930482233353) (lf 48930482233353)) (node (lf 11953940561512599404548) (lf 1117019159478976540) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913024035) (lf 1035947767908483158) (lf 6913024035) (lf 6913024035)) (node (lf 3227943) (lf 7674539171474529533974) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3277145) (lf 7453232293481722200100) (lf 1597603)) (node (lf 1335331) (lf 1144040757645852683) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 119852807700524) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 972886379418288198) (lf 7584194637) (lf 7584194637))) (node (node (lf 385041) (lf 3441021) (lf 8191264200311683235902) (lf 385041)) (node (lf 26941055131685) (lf 83568655548440) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531270608053633044) (lf 125351037157430) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1007667) (lf 7453151215494289850380) (lf 1007667) (lf 1007667))) (node (node (lf 5704425491) (lf 116557561364524) (lf 5704425491) (lf 5704425491)) (node (lf 450585) (lf 116559507521564) (lf 450585) (lf 450585)) (node (lf 53332690034767) (lf 1026932871938097228) (lf 53332690034767) (lf 53332690034767)) (node (lf 3318163) (lf 7453160227091591118868) (lf 3318163) (lf 3318163))) (node (node (lf 972861642219094152) (lf 1035940071326973963) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125907840311429) (lf 11274764342) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134568226422339960868) (lf 1144046255204073558) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3244337) (lf 7453277321781414592534) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 7969849215037097885734) (lf 10000375941)) (node (lf 1351717) (lf 83566776254488) (lf 1351717) (lf 1351717)) (node (lf 14966972619) (lf 123151745466412) (lf 14966972619) (lf 14966972619)) (node (lf 110621361578709332567638062) (lf 7674512142180183867400) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302663) (lf 83566776221703) (lf 8191291228506517274698) (lf 1302663)) (node (lf 4228243499) (lf 9150503878454858579992) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 1080987063388209206) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 7674539165976971395084) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558434312324) (lf 9060171830) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823216672815) (lf 126450682740764) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862815) (lf 9150639015030982262860) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260687) (lf 7453205263087864905748) (lf 3260687) (lf 3260687))) (node (node (lf 119857170497674) (lf 1117009264881107028) (lf 119857170497674) (lf 119857170497674)) (node (lf 13356277897) (lf 954875282463555660) (lf 13356277897) (lf 13356277897)) (node (lf 61029808136231) (lf 9150612004428334268512) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391803) (lf 8191327228716233981974) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3441003) (lf 972868785957175334) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 1008898685709058072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132505178595533) (lf 1144050653250650156) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773485231) (lf 8191102041038283653128) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5436088337) (lf 1116976278524854279) (lf 5436088337) (lf 5436088337)) (node (lf 1369121227842879504) (lf 1080947480969527320) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53332287332377) (lf 1144046255204073526) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712122584) (lf 747674510937079820) (lf 16712122584) (lf 16712122584))) (node (node (lf 86871553228934) (lf 125353654517814) (lf 86871553228934) (lf 86871553228934)) (node (lf 5033730115) (lf 1026937269984591900) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457250336) (lf 9371954912317672259668) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293467) (lf 7674638249566820237332) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 136347495612427) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 136350717116502) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365720617126) (lf 9372026978707803340900) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227973) (lf 7453250302382673575962) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 7674701306558673305632) (lf 1138821)) (node (lf 10625473221738958618640) (lf 1144037459110920203) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 59928820162573) (lf 112155286749228) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407411765419) (lf 76974069186572) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1663115) (lf 3252619) (lf 7453376415266868084784) (lf 1663115)) (node (lf 32438747504683) (lf 954846689523843096) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839151123) (lf 1144026463994478646) (lf 5839151123) (lf 5839151123)) (node (lf 13577312604388730732592) (lf 999873891047030792) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10134659219) (lf 11275395126) (lf 10134659219) (lf 10134659219)) (node (lf 303125) (lf 8855473066865280729112) (lf 303125) (lf 303125)) (node (lf 12765696389844702937114) (lf 1117019159478976570) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 140203773386943) (lf 7969903243938975268876) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84122774184073) (lf 126453166161978) (lf 84122774184073) (lf 84122774184073)) (node (lf 15369543875) (lf 11274731564) (lf 15369543875) (lf 15369543875)) (node (lf 15369789603) (lf 1035951066443415638) (lf 15369789603) (lf 15369789603)) (node (lf 3162411) (lf 720658410730946582) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 7453340379872779288612) (lf 1409359877)) (node (lf 3422871587) (lf 1117021359777448042) (lf 3422871587) (lf 3422871587)) (node (lf 7449747535) (lf 954875276826345516) (lf 7449747535) (lf 7449747535)) (node (lf 7315497005) (lf 5682227753418909384712) (lf 7315497005) (lf 7315497005))) (node (node (lf 385055) (lf 3359103) (lf 8191327250706466537534) (lf 385055)) (node (lf 26941055082509) (lf 1035911484024504344) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 136347495612470) (lf 119311307415701) (lf 119311307415701)) (node (lf 13651140118577370775602) (lf 666609717644263436) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1946329093) (lf 125351036813323) (lf 1946329093) (lf 1946329093)) (node (lf 34638576115739) (lf 136350717116444) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690001951) (lf 8412724216084984234060) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178761) (lf 675621314945531924) (lf 3178761) (lf 3178761))) (node (node (lf 32437673631771) (lf 1117004865827602443) (lf 32437673631771) (lf 32437673631771)) (node (lf 56630151012419) (lf 119858042454070) (lf 56630151012419) (lf 56630151012419)) (node (lf 125909249589412) (lf 9150593986731289870426) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375413) (lf 855766399552307222) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3457381) (lf 7453367402570055188518) (lf 13221666949)) (node (lf 125905424130211) (lf 1026904284635299864) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040845519) (lf 1144037459110920236) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735787) (lf 7453160220494521352200) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1695903) (lf 918817891967762443) (lf 999913473465630800) (lf 1695903)) (node (lf 7449600047) (lf 8265096191712208519192) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 1053967664244621366) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 6272613637970259607564) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447000599) (lf 112159514787894) (lf 47832447000599) (lf 47832447000599)) (node (lf 11732696719070564040734) (lf 139646432886812) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1008928926708908190) (lf 1026937269984608340) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195157) (lf 7453223277486374420500) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 1144030862913814612) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564335813) (lf 1144026466813460556) (lf 14564335813) (lf 14564335813)) (node (lf 108203214782563297027211302) (lf 9150639026026098540640) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522875) (lf 6125039693076896153626) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188963496839159814) (lf 3162479) (lf 7231979454286396899370) (lf 1188963496839159814)) (node (lf 783718705347707014) (lf 1080956279747117080) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 16174948557) (lf 119852807700534) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762366017710) (lf 7453277314084833198088) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879456909) (lf 1143997877564981272) (lf 11879456909) (lf 11879456909)) (node (lf 11879702697) (lf 8412697165899917639704) (lf 11879702697) (lf 11879702697)) (node (lf 15101272277) (lf 1144026463994478650) (lf 15101272277) (lf 15101272277)) (node (lf 2040024) (lf 7305676342096147333132) (lf 2040024) (lf 2040024))) (node (node (lf 1677910037) (lf 128651921014838) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 1144030862041055260) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 9150611997831264501844) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490077) (lf 7305793440084505690132) (lf 3490077) (lf 3490077))) (node (node (lf 6375858207) (lf 1008926172627337306) (lf 6375858207) (lf 6375858207)) (node (lf 129206509478091) (lf 1026943871617892448) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642343) (lf 9371999958209550696550) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260743) (lf 7453367395972985421850) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 7969903251635556663322) (lf 286725)) (node (lf 10671579287) (lf 1117012563684425818) (lf 10671579287) (lf 10671579287)) (node (lf 8043708269824413548682) (lf 1117018063188721764) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621361844068098148) (lf 9372026982006338224234) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 11342585993) (lf 3342703) (lf 7674755355251759988778) (lf 11342585993)) (node (lf 97318121824421) (lf 918817891967926296) (lf 97318121824421) (lf 97318121824421)) (node (lf 16175079633) (lf 136347495383094) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 7674737322161552801800) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 9060139036) (lf 11879587985) (lf 11879587985)) (node (lf 132503030800529) (lf 8486511163792654336024) (lf 132503030800529) (lf 132503030800529)) (node (lf 136903762026649) (lf 136347495612474) (lf 136903762026649) (lf 136903762026649)) (node (lf 1007725) (lf 7010555458514021908492) (lf 1007725) (lf 1007725))) (node (node (lf 48929945346057) (lf 131948911968267) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235342531) (lf 1117012562409111580) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976446263456) (lf 9371981933915436531796) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277089) (lf 8191246162823429537812) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335431) (lf 3473749) (lf 7674755349754201849888) (lf 1335431)) (node (lf 123705863954585) (lf 1117018061242564708) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912724082885) (lf 125351036895276) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207784521898) (lf 909811795379175450) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 8781560002974881234992) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 1035911484024471576) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569875) (lf 1035944469373550646) (lf 14698569875) (lf 14698569875)) (node (lf 132507124760752) (lf 6051198665889813790732) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013723795) (lf 131952670539787) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 9150666008041444212760) (lf 3691307031) (lf 3691307031)) (node (lf 122060489244874) (lf 1144050653250650170) (lf 122060489244874) (lf 122060489244874)) (node (lf 1148553160883421374) (lf 8191291194421656813580) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88520954912905) (lf 136348502523962) (lf 88520954912905) (lf 88520954912905)) (node (lf 15369609413) (lf 123156577386540) (lf 15369609413) (lf 15369609413)) (node (lf 57731139264581) (lf 1035953265466703958) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375405) (lf 7969741119849947774998) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 972867686445547556) (lf 4630618117)) (node (lf 15235063971) (lf 1144046255204073483) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 1080976068271767596) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897103) (lf 7969624018563054534664) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187975) (lf 3506559) (lf 999906876395864132) (lf 1187975)) (node (lf 11068532859376786243596) (lf 7822338305145354944536) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 118761551593620) (lf 1053962166686400566) (lf 118761551593620) (lf 118761551593620)) (node (lf 1859763) (lf 7453160222693544607756) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235091) (lf 131948911886347) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957843482) (lf 3892756508) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105784551419033653416149022) (lf 8855464088253328293964) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326217) (lf 7453178241490100633620) (lf 3326217) (lf 3326217))) (node (node (lf 85232590831888008332066826) (lf 981901276328181844) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736550504384708614) (lf 131952670539830) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731273482279) (lf 8634112174264247173210) (lf 57731273482279) (lf 57731273482279)) (node (lf 3522869) (lf 7674737329858134196246) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 3457383) (lf 7674755353052736733222) (lf 319495)) (node (lf 125355601207428) (lf 92369177640984) (lf 125355601207428) (lf 125355601207428)) (node (lf 62128917192781) (lf 1053968763756265516) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 5903651732698609958920) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214731789) (lf 981868287690473483) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 9150539907251877609496) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 1080990361923141686) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 7969714092754625363980) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546408279848181766) (lf 119852807667719) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564849) (lf 136347495383068) (lf 1564849) (lf 1564849)) (node (lf 1843297) (lf 8412697198885266473044) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 8191102047635353419796) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305586188) (lf 123154631229526) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 972891882010476680) (lf 1035944473802883156) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 135805726941351) (lf 8855473108646722584676) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309887) (lf 7674566195271317061658) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286731) (lf 3391821) (lf 8191291202118238208026) (lf 286731)) (node (lf 14966579351) (lf 1035951066443415563) (lf 14966579351) (lf 14966579351)) (node (lf 8634058124478159274122) (lf 1080992564704575594) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 109412288176133265261609034) (lf 909801899774525448) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 106507) (lf 3482023) (lf 8781559999676346351658) (lf 106507)) (node (lf 792726454291169416) (lf 1026904284635430936) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8855446076609906966672) (lf 981896874993221686) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856913457) (lf 7674755336560062316552) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 9328836636) (lf 1204243) (lf 1204243)) (node (lf 483379) (lf 9371954879332323426328) (lf 483379) (lf 483379)) (node (lf 16711884953) (lf 1026943867054456890) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544902529118) (lf 7453367388276404027404) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1677893641) (lf 139647305891894) (lf 1677893641) (lf 1677893641)) (node (lf 46734412128323) (lf 1080989262411497500) (lf 46734412128323) (lf 46734412128323)) (node (lf 7181475939) (lf 9150666041026793046100) (lf 7181475939) (lf 7181475939)) (node (lf 3227941) (lf 999880488116797460) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3408215) (lf 8781559994178788212768) (lf 1597579)) (node (lf 15100813465) (lf 1117019160485757030) (lf 15100813465) (lf 15100813465)) (node (lf 114362968260748) (lf 136347495350316) (lf 114362968260748) (lf 114362968260748)) (node (lf 7315742797) (lf 909820591472197674) (lf 7315742797) (lf 7315742797))) (node (node (lf 112159649513604) (lf 3375485) (lf 7453376422963449479230) (lf 112159649513604)) (node (lf 1053937981793255562) (lf 1143997876691976216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48933972254741) (lf 1144030862041055286) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 7010429357724455305228) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 3624239115) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 11274731548) (lf 34638307581975) (lf 34638307581975)) (node (lf 999919527894007962) (lf 9150539935839179931724) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3252619) (lf 5682272796012252938260) (lf 3252619) (lf 3252619))) (node (node (lf 720660063086346376) (lf 139647305891898) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15369543813) (lf 131952670539820) (lf 15369543813) (lf 15369543813)) (node (lf 13134568226422340206660) (lf 1117019159478976598) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522861) (lf 7010528442413815775254) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 7453277330577507614758) (lf 10000343173)) (node (lf 12013887651) (lf 92369177509912) (lf 12013887651) (lf 12013887651)) (node (lf 14966989007) (lf 1080980466318344236) (lf 14966989007) (lf 14966989007)) (node (lf 69826438324303) (lf 7010429355525432049672) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302667) (lf 83571943850008) (lf 999907975907491910) (lf 1302667)) (node (lf 4228259887) (lf 8486421091800106762264) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 1026943867054456886) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 7010456379322219577356) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558434312338) (lf 139646432804871) (lf 116558434312338) (lf 116558434312338)) (node (lf 34638576148511) (lf 119852807667740) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202833862875) (lf 8855473095452583051340) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 6272613642368306118676) (lf 3162383) (lf 3162383))) (node (node (lf 86871821664394) (lf 1053958868151468043) (lf 86871821664394) (lf 86871821664394)) (node (lf 1035941177349128326) (lf 128654135607354) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273252903) (lf 9150666044325327929434) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277113) (lf 8191264178321450680342) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1368199) (lf 3342697) (lf 8781559997477323096102) (lf 1368199)) (node (lf 10847144907794593103878) (lf 954855490180513816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396716473473078755344) (lf 1117021358502264876) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 131407411994831) (lf 7453223270889304653832) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288473609) (lf 1035911486239457304) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 1026904284635775000) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348761) (lf 1117021358502264886) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147481) (lf 6272640659568023879692) (lf 8121147481) (lf 8121147481))) (node (node (lf 711652314142883974) (lf 123154631229494) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12752126112) (lf 116554004594716) (lf 12752126112) (lf 12752126112)) (node (lf 53332287299617) (lf 8634085149367948017748) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 7674611227969055965204) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 128652189450326) (lf 4228128799) (lf 4228128799)) (node (lf 118761216049288) (lf 123156577386582) (lf 118761216049288) (lf 118761216049288)) (node (lf 1108016365720846502) (lf 9150639028225121796196) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457347) (lf 7453232287984164061210) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 7453250305681208459296) (lf 548899)) (node (lf 53328528793629) (lf 1117015861950873696) (lf 53328528793629) (lf 53328528793629)) (node (lf 42336231399437) (lf 1144046258022760560) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176132714901618730) (lf 882782501033508876) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1155211) (lf 3473779) (lf 7453340386469849055280) (lf 1155211)) (node (lf 96768366002312) (lf 1143997876691894296) (lf 96768366002312) (lf 96768366002312)) (node (lf 5704933443) (lf 1053954470104891446) (lf 5704933443) (lf 5704933443)) (node (lf 13577312605488510992464) (lf 8191291192222633558024) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422740499) (lf 136347495137291) (lf 3422740499) (lf 3422740499)) (node (lf 12013813906) (lf 9150611964845915668504) (lf 12013813906) (lf 12013813906)) (node (lf 50033349713947) (lf 1080989262411497530) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310388959) (lf 891789699013197836) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5972959257) (lf 9328836666) (lf 5972959257) (lf 5972959257)) (node (lf 11953940565910645915652) (lf 1117021358502264860) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15504023779) (lf 1080983764853276758) (lf 15504023779) (lf 15504023779)) (node (lf 3260711) (lf 8191048005539336503318) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 7010528450110397169700) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 1080992560946429963) (lf 2617548835) (lf 2617548835)) (node (lf 5436465227) (lf 128649974464556) (lf 5436465227) (lf 5436465227)) (node (lf 7584194605) (lf 999917872787210328) (lf 7584194605) (lf 7584194605))) (node (node (lf 647185) (lf 3473789) (lf 909831585313407038) (lf 647185)) (node (lf 26941055131661) (lf 981868287690752024) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522401300) (lf 126450683002934) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 811091) (lf 7674512144379207122956) (lf 811091) (lf 811091))) (node (node (lf 1946361877) (lf 5771722763) (lf 1946361877) (lf 1946361877)) (node (lf 991287) (lf 11274993692) (lf 991287) (lf 991287)) (node (lf 69825498701915) (lf 1117004865827684428) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 7674521155976508391444) (lf 3350935) (lf 3350935))) (node (node (lf 972865490711134344) (lf 1053954472319729740) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 125908377182341) (lf 112161460944950) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 1144050653250650198) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260721) (lf 7453340372176197894166) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074117765) (lf 3375461) (lf 8191210143922015158310) (lf 11074117765)) (node (lf 6778363941) (lf 83568655302680) (lf 6778363941) (lf 6778363941)) (node (lf 16040714443) (lf 136347495612460) (lf 16040714443) (lf 16040714443)) (node (lf 110621361578709332299202606) (lf 7969660047360073564168) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433735) (lf 83571943882776) (lf 8781587038866296668234) (lf 1433735)) (node (lf 7449468971) (lf 9371864807339775852568) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 1117015860944044086) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 7969687071156861091852) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 3892756491) (lf 1237015) (lf 1237015)) (node (lf 11732412989545260630046) (lf 128649974431772) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202699612367) (lf 9150666036628746534988) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293455) (lf 7674566191972782178324) (lf 3293455) (lf 3293455))) (node (node (lf 981871590588432522) (lf 1117009263874179083) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14564335815) (lf 1035940075756372044) (lf 14564335815) (lf 14564335815)) (node (lf 65427854647335) (lf 9371972933313251541088) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440955) (lf 972859989864153110) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9739988966106397196292) (lf 3457387) (lf 999890383721447462) (lf 9739988966106397196292)) (node (lf 127004935774371) (lf 1026913084218572824) (lf 127004935774371) (lf 127004935774371)) (node (lf 15101206735) (lf 112155286782006) (lf 15101206735) (lf 15101206735)) (node (lf 140203773452495) (lf 747672311913824264) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5436219409) (lf 1116976279532273688) (lf 5436219409) (lf 5436219409)) (node (lf 1369155862660497452) (lf 1116976278525362200) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 66526426865689) (lf 1144050653250650166) (lf 66526426865689) (lf 66526426865689)) (node (lf 2040054) (lf 8781397853597086302220) (lf 2040054) (lf 2040054))) (node (node (lf 1253401) (lf 126452897726518) (lf 1253401) (lf 1253401)) (node (lf 5033746499) (lf 1035944469373550620) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738332016672) (lf 8486529211176512684116) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375389) (lf 7969786154746709934100) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 139647037456470) (lf 6375596059) (lf 6375596059)) (node (lf 99740291179273090748661770) (lf 139649252048982) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 9372063007504822370404) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162439) (lf 765696606027989018) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 7969849211738563002400) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 1144037459983581280) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12249124497688531386436) (lf 116553870131244) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 129207851638955) (lf 747678910258659348) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155085) (lf 3375481) (lf 7674755358550294872112) (lf 1155085)) (node (lf 32438613270563) (lf 83568655515672) (lf 32438613270563) (lf 32438613270563)) (node (lf 14698586323) (lf 116554004594742) (lf 14698586323) (lf 14698586323)) (node (lf 132507191877809) (lf 1071931485487693832) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 11274731531) (lf 10403094675) (lf 10403094675)) (node (lf 169328146415636) (lf 9150620972045170425880) (lf 169328146415636) (lf 169328146415636)) (node (lf 12765696388194831515674) (lf 1080992560946430010) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140204243271902) (lf 8191264172823892541452) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 119307280507029) (lf 128651921014842) (lf 119307280507029) (lf 119307280507029)) (node (lf 117111747289283) (lf 11274764332) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772475619) (lf 1053965465221333078) (lf 15772475619) (lf 15772475619)) (node (lf 3195179) (lf 7453223278585886048278) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 7674728330355460833316) (lf 2483101701)) (node (lf 6644097059) (lf 1144042956669141003) (lf 6644097059) (lf 6644097059)) (node (lf 5302214727) (lf 112155958018092) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 5903588682303826657288) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 3383707) (lf 972881980096708670) (lf 647199)) (node (lf 59926672416781) (lf 1053925882802421784) (lf 59926672416781) (lf 59926672416781)) (node (lf 118761551708356) (lf 139646433148982) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023651) (lf 8781316788803793485836) (lf 2023651) (lf 2023651))) (node (node (lf 46731190509573) (lf 125353654517804) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638576050203) (lf 3624239132) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701855) (lf 9150593979034708475980) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211529) (lf 6125012668180596998164) (lf 3211529) (lf 3211529))) (node (node (lf 32437539397651) (lf 1117004867103031372) (lf 32437539397651) (lf 32437539397651)) (node (lf 56630687883331) (lf 123156577386550) (lf 56630687883331) (lf 56630687883331)) (node (lf 125909249589412) (lf 8486529214475047567450) (lf 125909249589412) (lf 125909249589412)) (node (lf 3391797) (lf 8781505945485701529622) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3506533) (lf 7674728331454972461094) (lf 13221798021)) (node (lf 125905424130181) (lf 1035911484024258584) (lf 125905424130181) (lf 125905424130181)) (node (lf 1712209) (lf 1053967664244621356) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 7674521149379438624776) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695919) (lf 954846689523597323) (lf 8781650096957661364312) (lf 1695919)) (node (lf 11879702699) (lf 8412670144302153367576) (lf 11879702699) (lf 11879702699)) (node (lf 103367511405016791359471638) (lf 1080989262411497526) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 7010483400919983849484) (lf 7986798647) (lf 7986798647))) (node (node (lf 47830836371475) (lf 116557292929078) (lf 47830836371475) (lf 47830836371475)) (node (lf 96114251522628260181950494) (lf 116553870163996) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144037465621479582) (lf 1053958868151484500) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227925) (lf 7674584206371291693076) (lf 3227925) (lf 3227925))) (node (node (lf 18143888187405) (lf 119855827861590) (lf 18143888187405) (lf 18143888187405)) (node (lf 14027366537) (lf 116559507538004) (lf 14027366537) (lf 14027366537)) (node (lf 131407143526599) (lf 9150666047623862812768) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162431) (lf 6272613645666841002010) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10268778629) (lf 3244399) (lf 7453340383171314171946) (lf 10268778629)) (node (lf 8486285992611741450374) (lf 1116985076766146584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027432081) (lf 123151745237046) (lf 14027432081) (lf 14027432081)) (node (lf 8855513644349823500462) (lf 7453340364479616499720) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14026940557) (lf 11274518535) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849705) (lf 8855419023669752184856) (lf 132503030849705) (lf 132503030849705)) (node (lf 136904298930389) (lf 116554004594746) (lf 136904298930389) (lf 136904298930389)) (node (lf 1040507) (lf 7453250294686092181516) (lf 1040507) (lf 1040507))) (node (node (lf 18143619768329) (lf 128649974431755) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624713411) (lf 123151745466396) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 9371972926716181774420) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522845) (lf 7453367392674450538516) (lf 3522845) (lf 3522845))) (node (node (lf 10805829787) (lf 1035947767908483083) (lf 10805829787) (lf 10805829787)) (node (lf 120410282221763) (lf 1035951070872649824) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642341) (lf 9150666050922397696102) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293511) (lf 7453376403172240179226) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3260747) (lf 8191264180520473935898) (lf 548869)) (node (lf 12819095707) (lf 1144034161180262490) (lf 12819095707) (lf 12819095707)) (node (lf 8634004080183119200394) (lf 1053968767917047910) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 9372063010803357253738) (lf 1925227) (lf 1925227))) (node (node (lf 11342651529) (lf 3375473) (lf 7969903260431649685546) (lf 11342651529)) (node (lf 92919941079177) (lf 954846689523761176) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101206673) (lf 139646432919606) (lf 15101206673) (lf 15101206673)) (node (lf 62129856946281) (lf 8191246156226359771144) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14027071633) (lf 9328574492) (lf 14027071633) (lf 14027071633)) (node (lf 16174686353) (lf 8634085116382599184408) (lf 16174686353) (lf 16174686353)) (node (lf 16711950553) (lf 1026940568519524410) (lf 16711950553) (lf 16711950553)) (node (lf 25502367852) (lf 7453277316283856453644) (lf 25502367852) (lf 25502367852))) (node (node (lf 5972893719) (lf 136348502523958) (lf 5972893719) (lf 5972893719)) (node (lf 14161633475) (lf 1026943867054456860) (lf 14161633475) (lf 14161633475)) (node (lf 123709555343520) (lf 8855491114249139077204) (lf 123709555343520) (lf 123709555343520)) (node (lf 3293473) (lf 7674755343157132083220) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597575) (lf 3490133) (lf 7969903254934091546656) (lf 1597575)) (node (lf 15100813471) (lf 1144039658134208523) (lf 15100813471) (lf 15100813471)) (node (lf 114912724033677) (lf 126450682740780) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071985919098699946) (lf 936838890701586468) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 79174300680324) (lf 3506553) (lf 7969930285327948841008) (lf 79174300680324)) (node (lf 90068884532267569981440010) (lf 1053925882802389016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981901281160872082) (lf 1053958868151468086) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16174940336) (lf 6124985642184786214924) (lf 16174940336) (lf 16174940336))) (node (node (lf 14161207443) (lf 136350717239416) (lf 14161207443) (lf 14161207443)) (node (lf 7986405415) (lf 9372026936926361485336) (lf 7986405415) (lf 7986405415)) (node (lf 122060489244826) (lf 954875276960628812) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162371) (lf 8191327223218675843084) (lf 3162371) (lf 3162371))) (node (node (lf 119307817394325) (lf 136347495383051) (lf 119307817394325) (lf 119307817394325)) (node (lf 13758931077) (lf 125355600674860) (lf 13758931077) (lf 13758931077)) (node (lf 57731139264549) (lf 1053967664244621398) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391789) (lf 8191102048734865047574) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3342687) (lf 999889284209819684) (lf 4630683653)) (node (lf 11476983971) (lf 1144050653854679160) (lf 11476983971) (lf 11476983971)) (node (lf 7449862223) (lf 1117004865827602476) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574799) (lf 5534689829625983565832) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1302673) (lf 3539327) (lf 7674755370644922777670) (lf 1302673)) (node (lf 1433647) (lf 918817892639277080) (lf 1433647) (lf 1433647)) (node (lf 52232775721043) (lf 1080983764853276726) (lf 52232775721043) (lf 52232775721043)) (node (lf 1728691) (lf 7674521151578461880332) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235077) (lf 136348502523948) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104749883086422042) (lf 112155286749212) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658228184424664121374) (lf 9150611993433217990732) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195149) (lf 7674539170375017906196) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 1008922873824018516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12027736550504854511622) (lf 136350717116470) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029942616135) (lf 8855491117547673960538) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424567) (lf 8191246163922941165590) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3178857) (lf 7969903258232626429990) (lf 581639)) (node (lf 1368103) (lf 92369177722904) (lf 1368103) (lf 1368103)) (node (lf 12396644407632502292496) (lf 1080990361923141676) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203907735759) (lf 7453178234893030866952) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288473613) (lf 981868290979348504) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 9371900836136794882072) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 1117019159478976566) (lf 66526426882133) (lf 66526426882133)) (node (lf 139654621749478) (lf 7453223273088327909388) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 84023517546408279781031942) (lf 119855827861558) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564833) (lf 139646432919580) (lf 1564833) (lf 1564833)) (node (lf 53332690018385) (lf 8634058127770183745620) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293463) (lf 8781397857995132813332) (lf 3293463) (lf 3293463))) (node (node (lf 1302559) (lf 126452897726550) (lf 1302559) (lf 1302559)) (node (lf 114362498449544) (lf 1053958872312397908) (lf 114362498449544) (lf 114362498449544)) (node (lf 131407143297191) (lf 9150621013826612281444) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326271) (lf 7969714100451206758426) (lf 3326271) (lf 3326271))))) (node (node (node (node (lf 548875) (lf 3440973) (lf 8191327230915257237530) (lf 548875)) (node (lf 14966841503) (lf 1053965465221333003) (lf 14966841503) (lf 14966841503)) (node (lf 1679437) (lf 1117021361723605098) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261609002) (lf 666609718919331852) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 221195) (lf 3359091) (lf 8191327239711350259754) (lf 221195)) (node (lf 96768366002340) (lf 1053925882802307096) (lf 96768366002340) (lf 96768366002340)) (node (lf 1728595) (lf 1008918473160097846) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 7969903241739952013320) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 126450682527755) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 8486529178191163850776) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454554264) (lf 1117015860944044090) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 14093884496544902529086) (lf 7674728317161321299980) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972893717) (lf 116553870163979) (lf 5972893717) (lf 5972893717)) (node (lf 55531042086981) (lf 1117018059967332380) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 9372026969911710318676) (lf 7181492323) (lf 7181492323)) (node (lf 3162407) (lf 5903651740395191353366) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3424599) (lf 972865487422292000) (lf 1335443)) (node (lf 15100813457) (lf 1117019159478976523) (lf 15100813457) (lf 15100813457)) (node (lf 112713499443340) (lf 139646432886828) (lf 112713499443340) (lf 112713499443340)) (node (lf 7315742765) (lf 909823890007081008) (lf 7315742765) (lf 7315742765))) (node (node (lf 139275) (lf 3391869) (lf 7674755366246876266558) (lf 139275)) (node (lf 128654538793098) (lf 918817891968040984) (lf 128654538793098) (lf 128654538793098)) (node (lf 1531272257522516036) (lf 119852807929910) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1007715) (lf 7231790286609372577804) (lf 1007715) (lf 1007715))) (node (node (lf 1220629) (lf 9328574508) (lf 1220629) (lf 1220629)) (node (lf 65425170161703) (lf 11274764316) (lf 65425170161703) (lf 65425170161703)) (node (lf 1826911) (lf 9371900864724097204300) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 5903633724897170210836) (lf 3260675) (lf 3260675))) (node (node (lf 7969714099905612644488) (lf 954875276826345483) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125908377247941) (lf 136350717116460) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134568226422340206628) (lf 1117021358502264918) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3178801) (lf 7453250300183650320406) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 7305766428382346068006) (lf 11074084997)) (node (lf 15235113123) (lf 83565836730392) (lf 15235113123) (lf 15235113123)) (node (lf 16040730831) (lf 1117009263874179116) (lf 16040730831) (lf 16040730831)) (node (lf 110621361578709332567834702) (lf 7305577260705321746440) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1433739) (lf 83566507786251) (lf 8781650087062056714310) (lf 1433739)) (node (lf 7449485359) (lf 8633995044390051610648) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1035951066443415606) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 7305604284502109274124) (lf 8121147495) (lf 8121147495))) (node (node (lf 954846693886673028) (lf 139646432804875) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705591) (lf 123151745204252) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195679) (lf 9150621000632472748108) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211535) (lf 7010483405318030360596) (lf 3211535) (lf 3211535))) (node (node (lf 981871590588432522) (lf 1053958870366240852) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14027382981) (lf 136350717116474) (lf 14027382981) (lf 14027382981)) (node (lf 61029808365639) (lf 9372026973210245202010) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309881) (lf 909809595080851478) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1630343) (lf 3359083) (lf 8191291208715307974694) (lf 1630343)) (node (lf 10847144912192639614982) (lf 92369177985048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027448525) (lf 1117024657037197356) (lf 14027448525) (lf 14027448525)) (node (lf 131407411994799) (lf 7305658325498614562824) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5435957257) (lf 1035911484024225803) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 1035911484024733720) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882073) (lf 1144042956669141046) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121032793) (lf 7305658327697637818380) (lf 8121032793) (lf 8121032793))) (node (node (lf 83573018345606) (lf 125353386082358) (lf 83573018345606) (lf 83573018345606)) (node (lf 1597507) (lf 981901273039798300) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 8855446078252865290324) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244315) (lf 7231916391796985692180) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 131948912230411) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 125355600674902) (lf 1663051) (lf 1663051)) (node (lf 1071983720075411622) (lf 9371999957110039068772) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178821) (lf 8191102050933888303130) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 7453277327278972731424) (lf 77978150488493595035746308)) (node (lf 53328528777241) (lf 1117015862219309152) (lf 53328528777241) (lf 53328528777241)) (node (lf 59928820162629) (lf 1144050656069271672) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407411962059) (lf 936825696562053132) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1269899) (lf 3506547) (lf 7453367408067613327408) (lf 1269899)) (node (lf 96768365985928) (lf 83566776467480) (lf 96768365985928) (lf 96768365985928)) (node (lf 6107619411) (lf 1080976068271767606) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992432) (lf 8191327221019652587528) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5570256915) (lf 136348770959388) (lf 5570256915) (lf 5570256915)) (node (lf 417829) (lf 9371972893730832941080) (lf 417829) (lf 417829)) (node (lf 12765696389844703002698) (lf 1117018059967332410) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140204310388927) (lf 8781541968785162420236) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5972893705) (lf 119856096297018) (lf 5972893705) (lf 5972893705)) (node (lf 11953940565911115702276) (lf 1117024657037197340) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15772459235) (lf 1117012562409111638) (lf 15772459235) (lf 15772459235)) (node (lf 3309863) (lf 7453205264187376533526) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3359067) (lf 7305676355290286866468) (lf 1089541)) (node (lf 2885984291) (lf 1117021359509012586) (lf 2885984291) (lf 2885984291)) (node (lf 5436465223) (lf 136347495383084) (lf 5436465223) (lf 5436465223)) (node (lf 7315693645) (lf 118755511042136) (lf 7315693645) (lf 7315693645))) (node (node (lf 385035) (lf 3506557) (lf 7969930293024530235454) (lf 385035)) (node (lf 24741897609229) (lf 1008889885857628184) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 128649974693942) (lf 119311307530389) (lf 119311307530389)) (node (lf 811059) (lf 7969660049559096819724) (lf 811059) (lf 811059))) (node (node (lf 46731190542357) (lf 9328836652) (lf 46731190542357) (lf 46731190542357)) (node (lf 991257) (lf 125355600674844) (lf 991257) (lf 991257)) (node (lf 53332690001999) (lf 1144026463994560588) (lf 53332690001999) (lf 53332690001999)) (node (lf 3482023) (lf 7969669061156398088212) (lf 3482023) (lf 3482023))) (node (node (lf 972865490711117960) (lf 1080976068271767559) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8412670172895966150788) (lf 116559507521590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369781444) (lf 8486511200076538052698) (lf 15369781444) (lf 15369781444)) (node (lf 3309873) (lf 7969849206241004863510) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3391845) (lf 855775195645329446) (lf 13221601413)) (node (lf 6778298373) (lf 981868287690506264) (lf 6778298373) (lf 6778298373)) (node (lf 14966972615) (lf 1117012562409111596) (lf 14966972615) (lf 14966972615)) (node (lf 110621361574202983892762670) (lf 5903633718300100444168) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695879) (lf 83566776221707) (lf 8191327257303536304202) (lf 1695879)) (node (lf 4228243495) (lf 954846689658306584) (lf 4228243495) (lf 4228243495)) (node (lf 65426780905495) (lf 1144037459110920246) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800663) (lf 8191048000041778364428) (lf 8523800663) (lf 8523800663))) (node (node (lf 30238650343447) (lf 9328607286) (lf 30238650343447) (lf 30238650343447)) (node (lf 11732696719070832541726) (lf 131948911968284) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 140202699612319) (lf 9372062994310682837068) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326223) (lf 7969714097152671875092) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 1117009265149542484) (lf 18143888236565) (lf 18143888236565)) (node (lf 14027382921) (lf 1053954474265886796) (lf 14027382921) (lf 14027382921)) (node (lf 108203214782563847118798918) (lf 8855473106447699329120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 999881587628425238) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1188959098322862084) (lf 3506539) (lf 8781650069469870669862) (lf 1188959098322862084)) (node (lf 127005338443943) (lf 1035920283473330200) (lf 127005338443943) (lf 127005338443943)) (node (lf 16174948559) (lf 116553870164022) (lf 16174948559) (lf 16174948559)) (node (lf 140203773452463) (lf 8781397851398063046664) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731940489) (lf 1116976279800709144) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 1143997876692238360) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769369) (lf 1053954470104891450) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712122584) (lf 6494019602851450667020) (lf 16712122584) (lf 16712122584))) (node (node (lf 18143619768341) (lf 126450682740747) (lf 18143619768341) (lf 18143619768341)) (node (lf 6644359235) (lf 1080980466318344220) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401054597152) (lf 8634103163766457532500) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391773) (lf 7453340371076686266388) (lf 3391773) (lf 3391773))) (node (node (lf 4228112407) (lf 139647305891926) (lf 4228112407) (lf 4228112407)) (node (lf 99740291233317385788735498) (lf 1117012565630582874) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243941) (lf 8855491124144743727206) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211591) (lf 7453277323980437848090) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 8191210140623480274976) (lf 1335429)) (node (lf 10625756950164884619280) (lf 1035953265466703883) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12249124497688531386380) (lf 5771804716) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130857656139978) (lf 972858891627593748) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 42333143932933) (lf 3408249) (lf 7969903263730184568880) (lf 42333143932933)) (node (lf 58827831877675) (lf 981868287690719256) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 981901273039798326) (lf 14295916739) (lf 14295916739)) (node (lf 16175186128) (lf 5534689831825006821388) (lf 16175186128) (lf 16175186128))) (node (node (lf 12013707411) (lf 11275427894) (lf 12013707411) (lf 12013707411)) (node (lf 3691405351) (lf 9371981900930087698456) (lf 3691405351) (lf 3691405351)) (node (lf 122610245066955) (lf 1117021358502264890) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204243271870) (lf 909804097522712588) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88520954929289) (lf 128649974464523) (lf 88520954929289) (lf 88520954929289)) (node (lf 125907840311491) (lf 116559507521580) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 1080987063388209238) (lf 15772442819) (lf 15772442819)) (node (lf 3244331) (lf 738672809240461334) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 891802893152731172) (lf 4630585349)) (node (lf 11208532131) (lf 1144042957541720170) (lf 11208532131) (lf 11208532131)) (node (lf 6375989323) (lf 1008918473160097836) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 7231754255613330292744) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647215) (lf 3408255) (lf 999903577860980798) (lf 647215)) (node (lf 11068532859376786292772) (lf 1080947480969297944) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 118761551708308) (lf 1008926169741606966) (lf 118761551708308) (lf 118761551708308)) (node (lf 2023635) (lf 5682272791614206427148) (lf 2023635) (lf 2023635))) (node (node (lf 5704491029) (lf 126450682658827) (lf 5704491029) (lf 5704491029)) (node (lf 32439015923739) (lf 116553870049308) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938767) (lf 9371954907919625748556) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227913) (lf 6272586620770541846548) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 1144026463994478603) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687948871) (lf 125355600674870) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369535652) (lf 8634103167064992415834) (lf 15369535652) (lf 15369535652)) (node (lf 3424565) (lf 7453367393773962166294) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3539301) (lf 8191237165519779430438) (lf 1105927)) (node (lf 92370051022980) (lf 1080947480969052184) (lf 92370051022980) (lf 92370051022980)) (node (lf 53331750412365) (lf 1080989262411497516) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192090799) (lf 7969669054559328321544) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7600842271574581133446) (lf 954846693215076376) (lf 1071978764487688286) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 8486457120597125791768) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215052822) (lf 1117018059967332406) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 7305631306099873546252) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 116557561364534) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 17114325167) (lf 5771837468) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161129118) (lf 1080980466318360660) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162391) (lf 7305658332095684329492) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305635348) (lf 119856096297046) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14564237449) (lf 981901278274338900) (lf 14564237449) (lf 14564237449)) (node (lf 131407143526567) (lf 9372026976508780085344) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211583) (lf 7010483408616565243930) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11342520453) (lf 3260783) (lf 7453367404769078444074) (lf 11342520453)) (node (lf 1035920284480454790) (lf 1144006674530418712) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 132506252353741) (lf 125351036928054) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762365821102) (lf 7453367386077380771848) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805715081) (lf 11275427868) (lf 10805715081) (lf 10805715081)) (node (lf 16174686383) (lf 9150566928849641881624) (lf 16174686383) (lf 16174686383)) (node (lf 123709622493337) (lf 1008922871206674490) (lf 123709622493337) (lf 123709622493337)) (node (lf 1007723) (lf 7674611223571009454092) (lf 1007723) (lf 1007723))) (node (node (lf 2214797335) (lf 128652189450294) (lf 2214797335) (lf 2214797335)) (node (lf 14161584323) (lf 136347495612444) (lf 14161584323) (lf 14161584323)) (node (lf 123709958062288) (lf 8634112170965712289876) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178785) (lf 7674728321559367811092) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 1053962168901124186) (lf 10805829783) (lf 10805829783)) (node (lf 129207314784459) (lf 1117015864165466208) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621357445551800420) (lf 9372026979807314968678) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3342663) (lf 7674737332057157451802) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p41735 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ac8c351dd886a01848ee528180c20f0a93fc0c10e9a22a440a8468a4fb018400380748eaf1d5c060527b8aca087a93cc06102fa058293bc60b07ed49d62b59108a4e747fc40c472d80c21cb2938c4d508861cd41e3526f8e9a030239fc73f11361ecc17c526d80c201ea8c0c0c123020be2935c0c10e9a22a439d8076a313462413652698fc24982933c183232d494e92980c0a4cb44ac17c48919162224435d526380c200f40395261867a0d5292fd1ff0f6549768bf807aa4b705f407582cb232d49660308074a4af018401f8074a4ab15ac235519780c2474c422879704d600440029196a3a701843a1876723a5470e8e18270a4a71d4c3f1c8810fc549462b5924f8182467e8cf821ea49b044c0f88091067a0cb40e19239238e1dba8d5c017018246ac395524b908a1e8a924c2e30d05491e035820d02d949160f9808f24891fce44d87f28fff1fa43ff524586aa070c3f29243908a1dca920c437243d48fe120825e8e9f1d3c0605109818211ac884874ca47b0b8c34f523ba402086a91cc11302bd0a8619e82a0a46f125c2988518911701b44455235917e1f4e45887d2a467471c3c1523191021e82917c2a3245b028c915c7a3108a1d2a914c09501f647b2913c8450e61489616f827aa4471c1c44f88b1115d1ce639c882691170b7c4455221917e20e645888389143228c450521f8eaa030290ec83110a22312410c8b110411c4636b85390e21486e1038362a4330cdc5535217861e0d3c1a1521581f245f2909c49321f9484607f819f0111483e22780dea41b03dc8df520b8546482606091ab0f39481e454879aa40b08e42e98272a407226c3c952018f0647fe44d873ea3f301948fc51fd80c603048e281668fa322f43e851b385461ca63cd8729236547ee3ce91cf05ed47e601d80728e8f22ac3a351f7a3060bda8fac7af05f143f635d870721fa223a8f9c8bb0e2147c68b388bb8e0e43f445d51efa1d221528c7c6bb231e21528f6c055014d477e04880650472477c151879123d722ac3ce51c3a3861e4a8f4c06523bd46fe04a804b014d1cd63ff80c10e6a1d5a399c78f0f2e1ca4399873b0ffa46fa8f3c75101811cb6060874d0ea21ca4396873b0ff246fe8df8076a3cb03041e1875123c7226c3fc51e18f2e21143fe51df847209b28eec3750785476e1ba84d5079147660c191b8a3af044c8e051d580c603b40c180c10e9a1d44394872d0e761d8c8e9c0730006057a8e8c0a305e61d1c8e7c8ab0f61473604d91cb8892037a8e4d1c5018147068e080c0a38f226c3b151c58ec6470e44d8750a3831d4c891815e8f6f1ccc3db51bf800e0f0a8bec09522f946f6454875ea377018c01e80eb02fa46e6039917f818245fc39d51b791021dc28c9d1930f1d46d60f8815ea3671ebc17951b191521e3a8d7c069011146b6455876c8feb22a43fa51ab91561d3a8d4c091059203c48d051a780ca09ac8d2c21b0f1e22a43bf51a381be10cc8d0c21b0182467e8bf877e83a3025c0e8519d823605aa8cdc72d0e7e01ea8ccc76511021e528cbc15f00e646563af919391521cea8c8c8ab0eb5463e45e888ea31b03c48c242658132099288bc09b222d462e399879690e322fc4588870a3131e5c06087330ea9099617382ae84c3098400f826483ab025c0ea5187847209aa0eac12303a946161799183818246063d7917f91521d328bec053014d45ee03682eb111708fc13d47378e6e222a8bcc6cd0e1e43ae87586f0a2ef0084019825ea2eb11742145173812e07528b8c6610e3d45be1d184bc8493092412586c8a2db140437947398e72229a8b5c2170ae145a60df81dea2cf1b3488c47bd91621ef28afc7070ae6457c4575165848a00d28b1c6d90e214586410915f9162212a88cc6fd0e211efe38391190f7d224e44986baa2bb120c352515b8ef2208e4518822a2b31b8438f51578dc61bd28aac83f10a21f628a9c81f106f22f441b51518a321aec41d88a31125453e26c914d903e20ae45e882aa297228c3df5149860e0bfc06f51478dbe13b40ad84daa28b0b9c155514385ca0ab28a0c3af08510e461c880170fde22a4393513f87fe10a2443c6fd0e1a1a5445d88bd110d44f6378913b8ade44e645088a3109944de12082aaa26b01a4080828b011144161c19104a267026c2288383081944c60cc912f82360522896d12d225e17dc2fe8d4ea25f35542fc8d4ca25b351c6a285fb1a8144ae3c788a90f5d44a645487dca24f032c06d8230a24b1fec891c8810ec9448606880d70069447e318911d8b66446e38388592233228c459424584860914364511788a6103288ac6e10ab13e2634f86a705c63e1622d80de9e733e2479c84cf1f09444e101855aa2231b8c37c510f8a0e1bea886c6e10ded442e3fa910991522052882c09b08a210122aec09b06fa44122acc55d01b61562883c2030afa11342af5105884a112420251038e020fcc31691018a2e43fe383883721fb22f445650fb85d20aba87cc247055543de380862d07e6184242bc8b110ad43d6380863b057e43ce38387ab111a22d2878c70107e61472877c5e721c943b623a848701bd43ae44e90e9917a22ea0e7c12b039d35be36186bf0be217ac176827a9abf357c6b784e71b3d357e27584f11abd439e24f84a10069439612382e50505438e3808531092e145a870c6330839) (q (ReplayFast.packedGroup 6 0xb2c04a80f90e5239f4076816b02ea47e439d88a90f360a8c15991ed207503060bc87930f1e4b2c16680c10eb63fb47688ff31fc6023415a82390546461c946475b83e61d6c03287651cf23bf480a80ed007207640c88073a47601ca3b2c08f059a0cf4916475b811e0b348258e7120263bc419e80ed03b200e415a876481830b3496b87711ed63fcc8258e791c5a3bf4088803b011e07cc03280ed03b64b7c0ba91f90e761cf419091d1115222ac0608271248a0af43b587dd0eb609ac19d81c506b6050c11e86d524254b7e0ff817180d605c2944c29504bd1dc696b82cd01221dc47a28fed1cce3b4401d823901da0ad494482a28ee3024496b82cd03e60cf43b8922d847248b415352dd9ca2076c720477181223bc47b082b50222076c152877103854b5e0ff919d80d606648ce478f8f1e4b2e7fb904d0f3a41e23f0c08f0222075c0e1478f8f2605e43f08e790f1e0db294ec56d25394a662cf8034831303b40c481d7247647e23c7d04b01da0194166809501f205ac0ba81991ed60c848fc873b11521e3c135823523da40e23d5c88d0f551f863f0836ca33701848cd879ea39f1db410d47e181220b343c981790fc208e40b581750332473c44d879f054e0cf47338f452576464c0329298a57703b48fc528980ca4a223f0c0f9059a1e4c0bc8e711fda0184076833d02d605d40cc8f61007601cc39d88a90f3614fa0b5c1ff00d605ac07c87e0a47303e405347e1803a029e04a80a68fbf01ac0ff819f02d51e7616b8797811e08e419e82a70f3a22ac3ef81f325751e4e0bc854306d91d5621c84432471150e03581ff033e05c2060c0e703e6023c16687970f1e1e4c42288a911361d543a587730f5e1f8406080a5038a0be41ad854308c214443849089220e421295ec10d0236467c95cd2b903b2075c75952b99dc2076c7a947a381220cf415387a3108a1d2c8cf800301454a3616691bea45b1e7c44d91cf8f2601941669298a37f03c417951a786424b3a8cfc09103e60cf496581c28edb02443c28781110222ac3d0876d2519461e8e7879c8ecb48b4152472981fe46fa0bcc1790e52414484a8ff920fa3ed416581f104721d9480c80f1241a3c2c0ec832502fe469a3b2c239022607c404782cb00ca1d9478582b505461e7c44d8793064a461a3b2c2cb00ca0c948c3879511021d940af817b242a3dda394c7291fee413483c8fb30ebf023c0f9833d05ae08e419692b88e534834394919f1fe63ebc77e80e7065a07cc0478065059a1d7c0c3908707c20f648459085210610dc2e691c28ebf0cb43af5239a1060f5c842519f859a024411c9239233e3e4291cc23901220194166832d257a0cb411c809100ca0b3419e9239054d4af676882b5054648e691c879e8e530b348258fed1de2024419e80e7056a1ca415252698886498683283d720c11d7e8cb875f0eca22a444087af0f921e5403282cd067209c492980f5210a0f8484386ef2115494e17c85fb211548e644d8793230d467e19e82a70f3e226c3c98065059a4b348c3519783e60194196923882f305e496b8ff880f703b403d4763a57a15ac8cf4179a4c2465c826904b1ce23fb47d192cd02f114fe0488095054e08dc8f6903282f3044c0f980ed00c20cf404882cd02f2072429f90690ec605f480980f924a51d8e0f98061059a48e49348762a4a705d40c292db20cd14fe29f91fd02ce150c3b387e506b914fe2a0853f24a60d720bcc0610ede226c3b1923902fa05e480992d9a42a3d828cbd261259a0b5c96c8e671fee3e4407681f724b6465c7f18179242a3d1296cc2d7011e07cc96c833d04724ae6153879d11564ae296cd2d920f14b6e101857b04610f3603783cca5b30b5c0f992d8a5971dc415352318cb61c8a3b8d2310ee1498696592d703e64b3496d904d209639c47d182cd01da060c93091d30fcb21143f252db83e60b5c96d8e7b1f663c1c0c180e3232d4b6e16b81f3259e4b667d78e7924cf03b493352cf85ae01940f99261259e461a921d2430f2d4b5e82890951cfa3ed416580ed03064b560f892d3864a465a968c2d703e60cf48c3835d259f1e4c44d87e0a59b0c841918fa2a5973fb47fc8e671fee3e4416b832d01da060c0fb919690131fa44045135809e44d2044c04d01114b2623d8428a58f22a43b55227802e489c3cb4177821e05dc0af52c583fe037a961c033076d4b0622d929ea413482415350fb813243ea95fc195043d145628a90fca57b03d421c80c08ea71d4c06052bb8642498295cc7df24c14936032924ca4d3226c93452b78a12161a95ac1090896037a959c1092563113406f52af890a161a044c19b01114ab603091b8a5571a3c23452a9812247f2953c7f50e751cd603080930e6a4772941c061250548ce919821ea54b0dd493b51c3a3860302951c2d1230d4a8608487f8a38b1fdc401c8ab10051fe604c82dd01bd102604d84088e9b0184060874d11521cec03b80052311152e385854a8ea303048e2816080eb03043a687511152226c39d87f900ea001c1e0440d8136103260acc09181a192c60a529f80da0b7c06f529d80f6480410f529183e6023c948529b8aca119a94cc321230d4a5e2b2846aa52b11342b15293865a465a948c113251f0cb48fe528d854e00440e1528b88fa037a944c077250f47fc3cf528581da10f4396528385f2) (ReplayFast.packedGroup 6 0x487c1df84331d060f341b7837b002e011473f51319c824b749758e5091bf237c0268239012246cc15a913125e9237e97988dea5ef121435352f181fe01a410092f0a5e7067c97a82b525e54bd69518ec4a5e708e416482a324961d2c9518f331d8a01040ed80a291bf03fc034820104720b24048823123660ad478f92a31d8a237c17c87b324064bc68f485c90b9a1f7c7908f1100524bbe17792ed88b2037a46fceb301fe01a410086930d1a3c6479083e107ba11d41778f1b098a3c3406f84ad11bd3b9e048838123660ad477352eb8082028a965c00901824b2c90a8e6b25cb4b9495192e99f2e4b9e105923aa5cb066c96852cba5964b8e9068e6aa5c311ec35351fb859247ec15152d98c6221ea968d2a31f2d4b2e07c920d1ca20c6c73692b580aa029a952d11b0b614a8e19290f9233243ba94ec23902d549a641887eca3a3028c00282a28e931d243c2821a8a6720dc29985168013002480980f124d239c48e8806101e207a4164809103220e048198055014e03f4832926d25231cec3a0874310a21e143db821f08c60be2943c783250b47fc936528383d2075c01d9142884f109c0545279846e00f4151928724b149a6004901301e248348e8cef103b20ad4164809123a200148d9522b886e2142834c043046e028c91582a282f305e41079069087249a21c0c09105660e02004c0c124f23bc407382b5059200247b081db008247423d8c18d24b1002677880091ce200e407382b505920a9617991df0f6500269419033034a03fc02c80e7056a0804164809105e646cc3d88009000a47ac8e882a5037646140bc802902914a0e07382b501220e0611b91b286ff0e041bf86c8a50349648ca90eea4f349e49099032a4f30c6c96c52778f1a1e7a937c0ff034a01348d7526183b6481292dc8ad109e15ba8cec1ff03b646747b55255902622b2922c7090ac148ee08d816ca46f1d54844522f85461e7c901826aa45b480c87c522582fa43ba90bc0fd014d484e02a9238a42318d416151eda3da0a9a902c11122c547e613891f3a3c20f0a8f8c6ef067147b63d087e306a9477e8ff807680f7018403d476381ea1d8a8edc061253946ce16491b28f470b4c3d151d1811a47428c4c0652311470e03291c2a3771bf48f951b581264a1239ac43d0e69467e16592828e67019c399517983d646ea8b1c2d3233d451603292d08543024415050e18872495245ec2cd05f122e60499276916f024c952454b888e152a45ac2d7252122ce0339204916310fc8ed48af8dfa47c20bbc1eb02ed22ae03792b4915307ac93c48a383d6496a44dc4372501226616891de91271c0c90b488d8dfa45e2442c6fd22c501de030807680f3018403c46158dfe1852308c6ff0c21184e37f86128c1f1bfc307460d8dfe183228dc7010a35145e38085168387023c0e1426b80ca09aa151c0910545071604781c48393023c0e443c580ce0f121e1c0670785028e04680a287eb024c1fa43c180ce0f021e4c06707910f1e03383c6838f023c0e3426f80ca09ba139c06504e509b6032826c84e30194138416780c6059a0b0c06302c1058e031816282cb018c0b2415f80c6057a052c08d0149220e23290e0854f024415343f781260fda386c6fd0e190d0638183408a3b1c0428e45198e0214621a4c70306910d1e3818346868b1c0c1a243438e060d0a387c6fd0e1d1c4e37e8712854b0244152408980d60222440c8a311250466451811890c7228c431482f914620ba3e3c8a30f8d2166451885890f722c444c480d916220323d3c8b10f4d1dde458877690d3226c43447cb91361f2a3c6c89b0f191d7644d875c90a322a4937472791521c9a400c8a910f51fae45488008fb71fac3ed47c58fd61f123d6c7eb0f591df63f5877c909f2144427483f90a220fa418c8511061209e428882690272144409477b90a21dea1bcc88d06f121d6446887490cb22344324811911a204242dc88d10b51cc645e873090df22f44374861917a21823f4c7e9110921b63f4886c908f1fa442348358fd220d240ec7e910392116422888290d7211443547cf908a1f3a421c881108520ce44088328f9b22043e6478591021e12395c8ab0e551fc645587f08f1722ac3c5470791721c1a456c8b70e0d22664578706912f22b43834895916a1c1a447c8b30e0d1aee44c86ba8fdb225c35d4759912a1aea398c88f0d750de63f6837882331d6408c40178e62005a397c72f002d1cae39580168e4f1c9c00b514381d601ce0308072a26f0cf40f982d306a943e603292a2a1df044c03191b48fc307a43f050e581ee012c8d7509580da4892836c701246d1c4637e87108fbb01a4908479b8132450a3c9c09922891e3e04c9136880b026c20240ad812a02b23b8c06d21dd09ee036827a880f026c203440b8136102a141c06d050509fe036827e84fb01b413e428180da0a02155c09905550ab604c82ac855f0264157476b813243e2158c099056105ce03581728153025405440ab812a02aa0b7c06b02dd05b6035816c839f025c0e741cd812e07320e9c09703a51d9603690e48eb70bbc907417980d210cc06f82ef20da10ec222926082d70b2404891b2818305e4060816b20a106260f4818882d70db483e82391ff2023c84a82cb25ae3ddc0b58f0b01ce0ad402081db245d05ae7fc92d71eee41f411c808f212a))) (q (ReplayFast.packedGroup 6 0x1dfc10d81d902d7483477e40e7802e05ac07380ed1dfa1ca473c416b8182080400480171fe60b2c0b58e7925aa3ebc3228efd0072496439e91911dce06840cc90871ed604440ed8143063612b481c8f0d20fd42361368f85802a0f0a790c45b26413c3602e928902e53b9e73c82cb25aa3ebc7868e7905964b547738fae9e1b00740b64ee7a5ae3dac18d92e32071191600b86449cdb115c1e647638596172434686508c8b0e0491c45cb85de3e12231c5970c490e0602980551ed608f618d903882d7030400b8ff302d607c47d78221833e08040b8416b802e1ca477e80091fe603041a58221033e06947d7816b1ed5088600b80c1040200247f982cb04420f5c841908b0b9a08f40b88fae847b0c94877919904e1088607f80170e52030410080091fe64214110923b011e0b2c0328faf064a43bc3b3912323161d4c1388433211a10dc2e0802d079a420a110d0851dfa3fcc04782cb00ca0d2c7b5816b1f5e422c34980ff0fbe00a4846918082d701040ed81111c5a0b2c19290ef0ec21d9c8c891ad2316050c0e281c304d609c4845831909260d0411e85cb260d005e0048239002e0ad4073816a802f002404882cb00ca005c768822102ea0e0498a80f1032206540bf818b1cce40147c88f4501ee012c1ec811b01520f848048ffd248e103c8018693086e401c0f7927e87030b2c90a8f45031a063c733900507be0f841ec8ffb200640247fe843725f1088600480171da2030432280f107023fa402a8463017a07ac0f78f91200e48347338763014e03f48018221042a02b4207926d24e6119a110c11b248e0674802856d250e08823b1c46303de401c0f380f107023fa41658f4525761d0c3db82f9256a032407e836320061c6c347900a88c703c41c08fe900aa02449068e6708c63d148be80fd1e1a400a231c0f10596019495d873b0e821d0c42887850f6e029c10f82f901fa118c8014645802e3b447f192151e8a0c6c9098fe8802f002406080170ec619140ba817f03163b149738eb28c8b08e407880911dce07a4165806525ea39b472081891d660164897819d1e3649b439d87410e8646c442887850f6e47a4219821f05f217042b486850c8a3c749908f209cdb4bd411c80f11dce07a4109804f1cda4ae4868c19b225d39b611c80f11dce0b2c03291a9043610cc3c1878724061edc8f482f90b821a143228f2105de4bec33e4763802e0024060920d0ec606440f480f11cda014c951917d0192031c07e90d11e1b3c3493650d19f92434c868819d225d434e078926d01e2024416580650e761d043a191b110a21e143db91e9043e0be42b4864506c6434c38d90d4a40315b4936920104393c360788091059601949484e6d9e1a07a40788091059601940c48f5b00aa029c07e8f8725224c5a3b1c76302ea05fc0c58e5b25ce39423b1c0f1070239b402a809103d20b2c03292a31cb601ac105930503ae029c72880cb01fa3a343b18e91225e0674747856d043e1e0c98192030d0a1a3c8f48e930b824c82982c09501e20b2c03291a9043610cc3c1878724061edc8f482f90b8219143428e9305de4c1406f871b01fa3a4421c8e8ca6431c6c982531f864a43ba834c2b720d11f863f0931d861a0d02788cf110b9a3c7a004cfed0012412a98dd1230e5d4c2e985843700de426a846d08d086e01bc84153198fa2225a98bc0e124d94c4e42887570e761ffc9895315802e3f8a989c077000e0f02988c26d0f221e643f887ff10da0e541e284e70c014c3e2e68898a61710e4985820f21414c3626a8166a61710cc21d80df05de4292984c5c90b9a4294977909aa11b10e4846820f21114236219843b01be0bbc84653078fb61aea982c2ef0d014c0e164878726031edc17c52fb8c4a165c2d08262a2630dec1e64017801208e416480c1002e03b489892fb1dc20ad401c82a30f3e47fc9749258a5ff17041b7843307760f3478852fb86ce0302898c017018244c497492faa5fb1c6c1b152e9831a3d4c0ba818325d14bee898801701da0b2497d80fd204a49b43a187b705f21a4c81552fb9e1a4ad480852f18b820f32971c16d251300bc9445279a04a10ec21c902d0e3640a2898c017001203048989215031a49e294ec24504c549e6076838124263d6a8d9d18b0e8649b2898d2131e1a08049518f9d247200740b94f0d81da0b241599278802f002411c80910182005c8988f0d1dc20ad407391b29e1b0b2494e80b501ea039c7208f1907ba3c3478f83d725e23c443cc85cd06e21ffc1e1529d8472024494e92e31c814a76100817525fa4bec1f0929d056a3c6c0c781871d6648ec76252fd85924a7415a8f1f0d264994978c23904d64bc41928ec4a5f708e40488f1925c70ad48d95131a2624b8a97cc37125e717348f991e8a04f019404881f1064a061c87c902723160f6490f8437204544c600b9131242a394418d92131cd94bae34782f8a263484c89852e5a44e47a2965c5cd086e4622898c175051e439200bc0090592030400b80b501ea039c9658f191dc2390497a8f1f25e20f743cc8f0d07ae1ffc7888e838b9a237e1b883c28e97112c1e643bfa5463f2200bc00904720b2406092cb002e3b8473582b50546492c3a592e51dc24ae49758f52802f08e403282c90122237c72082b511320a8c2e0879f2496471c3a5913125ae396c0f8811302c2) (q (ReplayFast.packedGroup 6 0x3b440e38f91064e0c8410d83bba45a1e0a193c1dd1e8a087602690d0838f483476881171fc607b471282d104720244032832d038e3d1402081dd02ee043c3b0876722461cbc3a3919123d6462c3a991d1014a050c13982b9071a12542c883bb06f222520e3c32d241a3b4408b8fe303da06a60e38fe9226a06a480290f90f2a448c3c287cd02ca087c2758338838f0b4411c82b7245d045e1688239241a3b4408b8f91033e44d47f482b71cf5045e1688239065a07dc08b8f4524de0a2c87c8fe90f220adc8f582a2822f043c0af8767231643e2039c01705a208e40488065001201cc78388fd1f660c9c7068e7d1cd60cf48b187a30eda0a9c08b82b9043a1e848f591b70e9e225c29981c6864f0b44834832720760a2c02782d120d240ec97d8b38864f0b44834823924c249347868f71033644d419390109f670274168823903b24ae47359019009a0cf4153879f238e465c7cb92bd03360522783c2d10472405c7d98e7d067a498478382a69f670b448348fb320760a2c02787dd209b4a8c7da4fb385a208e419e9163054e04343cf92030fbe3eca80bc09d05a208e40ed8ff71cfa4b7429fc33d054e14fc3d04ff78f3a3ddc02681a5254644bc7da4fb3a59a43e27b8c3271ea53c361938f969e0f1e84728853f8fc614fa773c23905a239ee151879f240638be19090f89c5b01ac962407380e6005a47ec1f303d240620e1d20d014e39ac02981d71ca101ce168823900e63c2c060c33d03e60c848f64073a41a469c73e401780123fb40608e71002e3bc40e18e2d202607a447e80e3007201ca716c00906d2070a597c58b0b6123f60ec83692025070e0608e71002e3bc4071803920963fb482888fd03861cec92c48fd9fda412c0608e71002e3bc4071803924b2076480981db1ec2414439d91290a7f44dc96b92cc802f00240608e711fda14fc80988fd165e00f400b4b2f83d2450a0e1c33d05a64b1c90381c300220a9a47ec0fb03ae45f47b041c3867a07cc0e1453f801203048258fed053639c49149033007a03ec169833d0a7e10763cf91ff00f10c9e169833d064d0a6e1b4905082f3013c12f40c18012412c7f680c12026483477881d91c5a40cc0bc828b16560a6c59741799fda412c0609013241a3bc40048e2d20660a2c20e905120263bc40728fed03b207a4080808f11fe23f40bc91a09c5b03940ec81e900860adc3a4c74901451e36170820f25651e0610785ca895b08dc151927704b11186340867f0b3a189220ec2d3067a483477881d901ca0c9e0f491ce84430dc41e040c180120da406041998cba037a060d04b1fda0024828833d241a3bc402290330516013c3ee92cd176501160f9833d05a6023c11b8043056e0a9c3cf91eb0f1a096483585ab20b60f4c1ee906120ca019c07484370e9d005e9149032801303040048ff7002e05d40228e7b0322060c0c690171f663dc4100923a808b41e48268045016a06642309016833302d483c8221095901160ba9079008a405c0c5817f1ee24b9c7d9418988864622022d04d02ea080407f83271f6606240cc909b0f02413420e909d00d2023c168804503ea42842e590a3214a17343f0c68b23d219443f48798808b01a411c82d1008906660ba83d9213e063c0cc418980d206223c0c02902d90c9e04782d100ca07c40c38325213e43e41f083d923164274920909a808b0114851422184423ecc10580f7012a01a483c8239011e0b4403292151ee204440c7909f07be0f6484b90a321360dc4023930925c908860bf817b202e48547b8401780123fdc83c904d0182005c73d92a31f66088419390168eb71cec936432784164a0c7b8831f823605ca110d07925463ecc105806b0442038407780e3213a3c1c04a831f21361ca485285d3064d1ca6105806b0eb50c9e16891e92316029c3a1803700f10c7e16883cf2146425c984803f23d2464c03c4221a5463ecc105806b0472023c16880651c5e49b439d873d23621d1c8c890f923d20c9c18f92d71ee2044401d87270b22088478381db0286029424a838d0eb20de42e690a28443025407c93092145005e0048221202e413483c80c1002e02d4230c0f308c101169849188802f41347fb901703d2005c78381d905a2428c022909b0b9a46948f4404587ae0f641e9909d213e425c2b68419008a087405287470f01005e82692a31f66082c0f480690472023c168809501ee428c98491890866005a256cf0701d2118684e841d87ba425c16883d721464be484d4221801241e48268ff725463ecc11080c0833348ec7b84189886605b40148017a616037c84e82ef07ae4294222909a8013030400b800902ea0d9c80a818b02fe3dac9738fae81cf082c0b640098012005c7f980c101ce40540f481991cf2062477e82bd807207648a1418980ca0b2c04780f103d24b547d781891ed60af48428381242d0af608d91db210e06749239089087249420ccd0151fe607a407882cb0696066498f8faf041605ac0ec821b0f061e1c90187cb0f6e0af4138925306710af67f9901501e20b2c0cc931f1f5e07a40ec821b0f061d743c08747235a0194047877f10a21e1c3db82f905e60af420e831f0e5110760ec819b03463dac843811100821f8405281430fae1184256881108391ca67f9901503b207a4716816d021a070c322d319068106660f480f1237a) (ReplayFast.packedGroup 6 0x71c170809501de03ac11c80af0166038403283691ea64094088803b25a2082c39488ab205a408c2e991e90f221cac1b8902100ae109a1bcc03d00f1071e03980a301d6005c11c80b3034a40647a9833d0076107415341a586d60022051c073002e00240518e67034a3fe49068ed101ca071a193c5ab09590696193920d1da203947f181a5226a3fa415b8ee6864f02c47a283271da203947f18321063643e47f487950516013c89187dd1f22043c0af43279e8a48a415ec31b1fd1028e0048365014506760ce80e501e63c620cecee101d24092060c8811076145a052c3e10361028e0518017047201cc05980a5016a02cc060901901e642bc1ee90b507ae42ac97c90ac818308e405980c08147028c00b8073016604bc7fb819a8147005c11c807301660024051819d057a1e5c19342bd837604448b18f0b01ca40620ddcf5301ca3aca0cec0170472002403980b3014606ec906819d033e0ae689a81c18f2e3ddc18d903a833b067482641bb9cfa4814728419d847249340dd40a3833a08e406080a2833b066c80b920d234e3c2a0cdc239014b030473e40a39eee075c80c40898cce1c72039c0730012066c0448ff301463bf41b4901503d20af2051c0fb0702029a044c19b00e63fcc00b800905e241f416b81f306424b540ce8faf01123bf401c92590e761cf496391b10e8e09ac00881c10146071487a80a4838307648ce901481130b5c1908089033b08d4931919304d5066e004836500e639e40ce800900e6005c7f9907d033640e41458efd0642070480a81d91659066e19081f305ae023c032823504d6462c90f832105ae08d413587952246465c7d7831b1ed6066c08d9247246d07069378f6b03b62cb20ced20d1cf10226914903880e7005c0048073011206740e08ed1007238941a582d10472496439d91b1240e43e415382a3061e0d0c15c9318838306740e0837901f6025417082d1236243e48f48369064a3f8c7c881ef0352401c22d84572016174c7fe41c181f60254170875b05a2024403291b110a243e4219832503523e420cec19d03ea07a40f382e105a208e40488065071a0da477090290072496439d91b1240e47a415385c103820d8c393871b06de40b42e98e6d20450e360ce836901f602540fa81e9017a079c17082d1022e40a403581a90b96115c81690230ba61ccc8f4419d877e0b84168809100ca0da43b680c702120e343cf803900763b8478c8eb323b6046c78d819d248e49b478e873b087221423cfc23905a2466c153809100ca496439d8741236221443c291e906c649e415e821b037a4bfc393476d85c20b44936873b071a082c032809110a210cc0d4865d805205ca24ac7bf06390e3616892f5057a0e321dfc36905c2025407d82d100ca0244936873b10a210cc0d491bd071a0efc94187a2877f03ec8be438da5aa3e5a0d4c06b0416037a044c0730112002400b81a91ff23b4401c92590e7646c471743798e76498c9148fe883533fe407d832121f2462c3a19259006e029a044c073002e0b4404880650012022407d8105021223f40d48f0b203242bc01c81d925464a0c90092591f6a3ddc858873b023606749238851087242ca0e1c745103a11aa0ddcec524c23cca044c073002e0b4411c809100ca002404481c303e623f471883bf1e1600e492c873b0e7a46c49038747232243e48f482a70dba0cfc0dd81c125ae02943938f770b22050c24a838d0eb20de42e690b4877f07cc47e9215064f3ddc18d92292075070e004801700e60dac0e191a71e160af480c41c383524064941917d1eed06a61688239067a466c153408985a208e40d48fb5067a0a9c3cf91ff24c649647ce8039011106a616892d4811348a47624073802e002403981c31cce06a47c88089064d0eee338871c811302f4105810100d20b8416883691fc607bc80383bb01121db406f85cb08ae402c7fe85d323d21e641df830887770404105806905a20a2c7f490090776172c3c6900b200617243f043278416040403482e106d23f8c32e80891e8a1db419381dd241a3b423b6cf451fc6025476881dd11fd1976080820b00d20b841688239012201941458fe90776037c219874f241a47ac76882b705450eee04a8ed1056e0c6c465819b1e8906a60d481eb038f0da47f141a983520da47f1821b064a0eea0d4d20d1da20da47f181dd064a06a47a241c385c2070c063810101f604140848e411cd63a340ec81e905a20244032821b0efe214421d84391d264bf474841c3838e0da473581e92546396c105806b05c2070c72081d9064e00a4299c20b02e5070e0f4809503860c9a1dfc7e90d0a19420e3c2d1077e0da40e3853320d2082c170865d202207a43b6465d80d20a2c47f80df16720c2432e86228edb082c03482e10eda4042299c09d0a65071e1b482d11c1a41a40e34e7b8b2e16da0e3c11705c20b4404880651cf60a2c47f92a31e0e071c7cb4f07822e01a419392d09cf74a8c7ce4e0d83b24b423d1d31f1e650efe1b483bf06d2483477081e9041601a417085330edb0c9c3b6808711fd1db601480e68e5f196c3114533843a4ae21dfd2f5012a045c03482e105a2024403281c325463e5c19381c7a342083c0e3432785a2024403291a2838f3f3422184391f860f5c1df411783d207c47cb4073802e00240398ff91cce045c7f181ed241a)))) (q (q (ReplayFast.packedGroup 6 0x3f40544ffb8d7a16e27fcc6fd1ec13fde29a85709fe7127425f4fed845a161a7f4d2550841226631588989fc70e8c2614fcf9042215c2d686b5095d3d6e3148f5a9f9b12742614fcb893a0ebc2614fc3851e165c17686829f6b18f47d9c3030d413e8e1d484c49f3b225443a86129f2f21bc3d24f9186064b827bbc4fb09793dc61d785bc9ed712c47b0c82711593d6e32086109ea7165c30f4f4587fe149278ec77b11593c6e04383ec9e33165c786c3a90b6d146e29a851a9e171df40f14f078fe2205a773c4650c66107a770c59b0b3200d2768c45d0add3a4e24e85249d231afc2924e8fa2921a9273ec207039939e633480de9ce304fc0f14e6b8f5a0b0a733c207008528a643a8894943f13ec2bf49998d9224fe09481cc868b38941a2879f943e18e449f4345933224fc712879f011e024c048863b0c5e18d44d98a291456165c32d861f0e3a1c7c297834b07fe0d144fe8e5b8fb220fc28d4e5185ce1e3a718c5970b7138960478091133238363818897061a1f441a34977a4461bc247fc30d068d23f612082ac8f47024c04687a29133024c04887968fc3228443947a388ca107a3cfc6e1145e1e7619a89768f2f1634309476d892614723adc2e724351d5603287fd23c6462c8f3800d04d91d1e049844110a1177600e825e8b971764432875886bb0cf41ae453f86ea14861e18427a54e01da1dfc1fd03110e36101810725610af603184d5116244940b342b9807e0a6e0768076847b167430f41cf807e0f0c0e0d2a724b1012e02580a883770b8c34e844f0cf9067609187de8337081409181cc831314840e741178d16171c32840e98646057a073c1f7065a057a039c1fd039901163778602808707340e8812b0a49005e159823723f500260048017008a412c0218e7906d6064480a404382ea44d481c8235008640540ca817f0316421c7d78f6b0236491c844908b07be0f643aa907f210617341b883c30ffa462c199826e808705d489a9039046a3fcc0398f6b242a3bf4021908b01ce4b5c7d740e7811e01940898325030e421c1ef83d920fe420c2e68371244e09ba039c175226a08f2022c01702ea0024022807301d203ac1b58fe301ce060c3ce8f9725ce4062074c073002e03a408b8e671fc603cc0c49002822f03a40398045002e05d4004819b022e06741df8e6a833b01cc022801702ea002489a83d707c248341c680e5032a3c6a08bc175022e44d41eb920d0376062c1c6419b81d201cc0cd8e6b01e63a320cdd20d033903a6039819b0382399c90a829b1da203a480141c18382066e00b81750012066c7338f45226a0af20cdc00906d2002400b804505a205d415c819a8383011400b800906d205d40e0819a834b13340b34073802e01cc0d2842703223f8a213c1a500e6005c2138017008a01cc0d281910f3a4062256c5a12531109e0c892e8883b17742f186c881cf06340c88f5280e7011400b817500e6039c7338e6b022e0efe0cd817f25ce396a1c0c3cd07cd0c9e1969136822f39ac0c58e5081cf011400b8009022e039c7f1818987c2065480240e782ea44d416880e707ae0f841938189012a0e340ca838103b23c6a1c6cee1202240ac81182b7261d06260ba83e107ae01a4168823901221e340c4819502fe4b9c7e54189a056408c81485cd03ea0622193c79d2162065480c41178012011416882390122005c0ba8327022e3f8c8019009032a05fc8028f9107b2046c7fe92470b9a10dc80381ef23110e0678d90692085045e0048017008a05d419383bf070207a40fa81172052046c923438182ea0b4411c809125ce0e041c6817f07b23f3c7e492cb1f850efe1688239012223f43ce9019215e42d40ca90b107b24b2c856438d870205fc0ca8fca87030b4481290271f2d0c9e0738fe303163d12073c175226a0b4490692b901ce41a47ad818b2021039e759818b1dc101ce02282d10472005c004807301ce0e0414dc045002e05d400483dd226a0b4490a81c11da23fa47fd900900860adc19340e781ce399c1b4819a81cf039c7a283e1031e4012039c009008a0b4411c807305360e061c08e6683370b440cd438186d214fc73e429b808a0b4400b8175001244d414d8fe9201248547688043056e12b444c85ab0b9a3fec1e98ffc8537002400b8175008a070689a9215234e0da41688f0b207642d402182b7095a22642d585cd21560f4c85640738012011411c8065002e05d403981c11cce39440c78e8f020a4b6c748836903ea10e40518e7c8383002400b8175226a070415e8f448383002400b804501cf05d489a836905a20702039c1751d1a3e1c89a831b2081011600b80451ce201cc0c8901280e7005c0ba80451ce2060c7d1818d1ec2046c0ff816c808b005c0398045202603cc83283e1032a419a039c009002e05d489a9033046e3fb40398045202607a40ca817f20ce3e8c1ec83e1023641848328067086e028c073905081470244169833d24110116004801702ea01cc89a90331fda48547788045053501ce00480171ec205d489a831b2065005e0048073002e028c73c80eb06d640520b5d19304d902be1969197233209aa051c01700e6069480a80e502d5005e0398009014603ac00b836b1fc5005e03980a301c603ac0598017001202bc770879706d23c2a0e3c73b00f102be03980e122fa01cc05180170012) (q (ReplayFast.packedGroup 6 0xac04b89630ab61bd437186e105060d8c4fd897314120d3c85681bf123128267dc832520a927ee50e89fb0a72282250ec5310a82287276dc02900363b6c0a881491e7f141437d4ed786ea46aa4c6c15b1f3206447304979837e25ce7ca83251fdd258e0f086f4925f119492d41e181a2033404d80970d7e1b842b0852c827b24bc09e896d03c225a48cb895f12c61c0c86988ad104e139424884b1027e241a0f0c1e1120d256e812857091933d8448741e1837e25b449790d30e06258c87f906c827b04c44c4892f027a241c49781e107e31b8414ec5070ded07864c681bf0a2203440668095012e258c2b185411dae02847a0895a827b241c06880cd013600a400d8099012e25a48cb8f4d0a5214ac35f86c30dee142c845814b0c4a3cfa098c7030cba026c04b91cf224a0cd4869890712da25cc4af813112d23d34294852b12c62634297848f0d7e1b0c36884e723a2225c43d883121d2227c26c870d0de20ee42e3863d0bd625e2098c95f21a6232438180950116026404b81bf0e0e225c3be88370eda3d044ad80a107e23b2c75f81e303c20a7409e813123034c6c0bb4973a32e25a40df90d30e061c1c3e2809b01320c3419b918111a20a7c27f822d12fe06c4231812f12e6095418e522f845a06c27a0c09b012a3d02916cebf064a3b22913c3230c89488e3f69221904e12ba8fdc8270fd944968fd9124a4370fcc871521586061a9a4d8c63b136147ee8e7870323f60cd4869895f112e465c41b8969037e41b44b152138d7a1892904c55b0e4547ee8e784f123a2209c8fd52058606480632c86a0a3f7026c04b813f0962123c24983350a5625a28f6c63d06961c7a8e8c703115a0cd486951cf866a24ba7c7c08703693d0623c842c927b026c04c86370c5a24f423189429db73b6c7a0833d1f1d472642d87c09e173c2c3834f8f812a025c7c78f409e0b0adc1598f04a287026c04a847f08593cfe76d829f1e7d3d3604d80970a9a14a279fc0cf019a026c04b89ff0a5215341b191431e813b6e04c8f3f1db607640ed8f4c9db73cfc04a80991d52075c76d49b1813602643178639136147161f98516a35313cc8d2c4930961465e04d8097232d468e7968e9f03b23cba8d0c49109d212c283ec6df02b613a409b84db229a12c2825c29f07e6412c83e5039853e0fcc81c504b9f5e0cb4825519d8b1a0a7c1f98612a3371f144145197893a14aa7c7d197065a3cb47c781dd1d7d465e04a80971fb63cf40ee8ec8a323225439b86949da7290c50b80d10186025404b89bd091a3b4a8c0c70326320d1a8bec62f053e0d1c307916390ea1f5a769c46501423b4a7fac89510b616b27eec29f037e3fd279fc0950132025c7658fdd03ba3cfa8adc8750c1d450e4bf834f147d42b6504834f12d114fe21e853e9fbf163c317829f145328a430749b591761c3a4d8c9b508c626c27a7c09b01321cba322c7030c893d0604a80971dbb3b747a0491f866a247a76ed0ad1e9e076c76e4f419e823f7a897c6331159449619a8906a1eb4c641a150d381360264317863921a625fa86ac5350a31434e23189728e731ce425850d183ba075c76950b59ec212ba859c65b0d4942c6378889f215f215c43d86af0b5d1976066865c9e833d040ee8ecca15b075c0ec8eac9dcb076c77250ab85ca091c13e50a5a32a057a851c2df047e0a1413e50a18d561ad426c46458c5e0a7c322424d849a093c364509f909615c284ec0910592487a84dc561018e123284bc43d06ea0f248e283f6a11715ec2b0508982121232843c44106ea174c1e450838ba60f1a83fc1130ea141e6049843f10a141ae16b81fb23cd41a62b38548a0cf1b543875065820a418610080dea0b70414828c20301bd413616e878ea08703fc02791aea08318c44d9503b8b1a16c2819c41308223aba816c737114907060e083c0830b3adc0c28e9ea057488428c5029820e03e475a4427886e109c1e340178c16005a813c5e70505409642788aca043026417380dea02f043c0898ea08ea3018c3a8501180ba00d27d2c2c9046e0acc1514e25888a171c1e14a3383d647240b24a2f85be0a24184483d907e231441e88750c821834355870c945703ec0544a0d8a1216024fec4110add27a628686fa93970c8c7d249b38b1616ba487c49109ca12c23cfc4910f3d23be2b88853909e23123cfc4e50e2212c43cec8231181054e08e81cc829b054c00e814c8a37190438743458f3e38943bd808d121e023c0f082130f3a0d1450692af0b0e28ac23c863313650d163bd808f011a243c0f1812f107e0d14519809313d2146c4e58ff313f91e763bd808d121e023c0f081e30f3a28bc4298a0d042e23bc282813f1395214e487879d145e13f428589cb026e23ba3cfc79f1396214c8085013874a16da808c79d0df628ba4f4c90f011e02347384853921e1e74517808f011a138c4298a0d0a1623bc4f481370922078c8ad84b090a7243c047808d1ce2243c3ce8a2f10a6085c80948538efa214c2718345202228ca3cfc90f0f3a28bc1a28a33011e02343cf84e309fa141450689e911de14e410b916b03c21ddc425479fa042405c3cf502387461312810c34514661bf44565019871612ba80bc3a9097a405636185b6a027143447750118ae214e44f4500b893a45ba804c49d0979401e174878ea00b225439b869a9ffb) (ReplayFast.packedGroup 6 0x3c3c06b85610a02138c03580691f5a455c2bac975141627244f3898d0922084c2ba4faf80da01ac0348e7303063e9a7d6c0d701aa01bc03685c10d023eac83a90630b8e41da7d5cfab219a17248674fab8b9a174c86f4f9980de01b486d90c90b9a41ba46ac50d11a93c16037806d00d63f1c192906291ab3c3c06b80d501a623e4466856106c601b40358a09069e23522bac5751e0a451a7a0c06f00da19842f94f3387e6107a796c4db229a12ba787c6e10de93c26037806d0b2a17c2782c82b10913bde2488edb229a451a76dc139121d3b4e11a87fd231621ac13783350c013b363a087fb24fa0f02765c61b0c3a17aa75fc2cb23112dce0c192d28e671ccc13642518d861b1c1284a4b846a290e16c826c947f477c40c4a2585d60d8a50ec37d080927fe08881db03890926124827a93f7144c0e449f783e2044c0b349df80c607e490f49db87121b224e7c523220927161688272937b049c0b949ad8fd219424d4c22f0902160a4d0c4550c2e0e24203499b8da21b4c65c4997912a21d4306499583720d0a4c8c3ef0c1925e64bc8a5b02722dca4bcc135027e2b724b9c06b02da00a406f4957950202845284951954a17e455149438e020c3c0df91509283198449cc6e50e3924de36786f08e970fa43a583ec926714048b749198402408241ec6290a6a20f435a86ad0c1a21c4386483d8a6a18a441e88d892231b3437844ab8d6a12ac2d8490d8b2e118c803861e92170ffc21749038b2a16da47dc63b0142239e44a88110845236629a851691074954441465d8c7e163c30641e187360eb401a416b80ae02b20a5c5050ded04c60b580768013002409889a9066a255a09ec087052d04c60048f99027a04c437a89570cba033c06686e103c244544ca836313f60c8c50441319f3200244ab865d01a2033c066814b0dee1b8c37089bd13360d8c4d689a10d06192c09848cb903e20ac26d414b8a02002409e865d0a1a264448580cd01860254014801b012e2364118814b026e468a09ec9570cba026c014801b012e242c4ca86fb09fa142c4c8814b11b2124409b815b20fa3cb4799852f0a2614a44cb41319f7a0c847d540098cba04f400481311f32239c49b88cb0dee26f447d89429197240c04d80290036025c27e850b029624cc4658491026e056c83e8f2d1e6614bc2898529127123ee303865d01a2033c06686e30dc22504341836312a2192c1a78fbd064a4162473cf990cba033c066809911ce2714488829f0a0e1bdc370836312320d3c48648e79f32197406880cf019a025c4738511037e141c37b86e1137a0d8c2b1897311f60a7c4f68541147d23ee04c80971fd60c847f848e78cba23ec473829f12f2271614e89bd8136026490949798136025c4ff89ed232e14a429589cf0a5e123c35f907d0dee142c47848fb869e26f44bc809b012e3d34294852b13ee276c297848f0d7e41f437b850b11f526f68cb84fd221a42b24bcc34b1f3242b43708edb0dee15ec39048e79f320c3c32e80cf019a02641a087d5104624341b186e11e9a1bdc4ef84fd0a1627144738917826e4682486d049064a3eb2098c009027a04c44a589171e82197406780cd0136025404c802b012e26f4050890d053e28ec2318979140a06fc9168ebf05060c8c2ce8ecd0c4e19ac1b14979944a26f406780cd012a00b400d91971e9a275c1db836314960e3c1a78f08921b197406780cd012a026404b8ecb1d8206fc1918a051df23d341b14009827a0c3c098865d01360264486894b0012465c5028979137a287451d829f07e6489c7d74a1d8262243409e800912f2465c502894b122e26f432e80cf019a025404b80a1037e3afc76983231e9e0d8c7664979813602541d1842e801304c4486894b027a0c3c38189d7001225e450e8a430c6a225443a8ef714760a7c4b1864514960d2c77f8a310dca1c7c31e860f0b1216348098a249dff1b742c790fc9def026c04c86250b12167487e86dd14612876004809b012a11ec21649e58dca45c24bcc09b012e123c249852b1409258e1878929869e1912004c131121a252c09e800901a2030c2468979147626c44de8929053e1c0c8798963058525e64de89d7019e033404d8095005a006c04c84631e9e28941db83631496188c1c7834f0d3a41ec78482b5212524a609889bd13ae252c09e80cf019a026c04a802d003602644948a3b08c63d3c51283b706c6292c311838f069e1a74782907a925304c44de894b027a0a7c4bc8fb3125125e632e80cf019a025404c802b0d3a25e415d8ec106460c9477c8eed06c619841414979812a026477b89638142245a004c65d026204f4486894b142e25e40048a43242a24a2004c9bd13ae026c04a802d0036026404b846513ca28ec0048463144a0edc1c7896293cb0c3c4f24979937a275c187865d019e026c016801b013200ac13d9215148611944bc83b708c628ec4f2c29f0c8a0c8c7d849798136025404c8979071e28942318a3b053e3bfc20a908492f3025404c8f0f21020ad415b9099050a40f24b1cec3064a4172486ca1d121a279450e8f99027a19744b180d1019a025c4ef855b12f127964b18a1d13ca1bd27f7c62d23393f062c590fc93cb1b844ef89e50a6a27da7dcc50d0ded3b0e7dc8ec708223b0a7dcc413082a3f027ccc0cf0056455c1414a1d827a197406880cf019a))) (q (ReplayFast.packedGroup 6 0x214c2b7532f881a1124218532d8ae244e689c86f0a6570cd466e5329823a0522993d155068d4c961998cc8895712d4257831b09551e5e3158796a6470e242065321904e21722fac6e50be94c6e1c4837d0b6d4c6612782410b7124de2fd8936a62f0e944815315871616da987c38b12054c2e12985bca2a7438c8a9890ea60f16549834ff58b1617dc3188ff4a6131b54321870c9b0f14c477b4d7f9afe361a983c6e30bd535fe3218d7ea60b0b5c5b953038c82192c6c052ff827e04e45314d9b8a82366a93fc0f524fd45c68b881b4a5fb0cdc53c4d858c7e361230ac58f0c96185297dc13f121d4be62c591faa5eb06a40d852eb8c5222b2974c47b074a0f9a973cb97027e3632833c64320cd4b960fe80dea5c70e942de52dd866a3332519c06314654b5e09c813f14b14b562e690c89f3b1bfc7ce52d389c61be2968c6fd10f6227c48852cd8c621c1a965c6a910f54b1e3148df0a58b227c37852bd866a4aee19b8a66a57306c41ef81aca56b084c1b652a3866a2d4294cc2e90d414a461ea85eea5131b843905287823a0542941c33516ad49f62758ad6a4f30cd45a45277869e224c91ad2350e1d49ce43a865ca4df1bfc315858d1f393c2e09f8f0aa4cf380c3188dec8cff0ba433f5261841a05ca051c1f30145476e07791daa4ab03bc86d4ecd81de3b32929c0f525d541ae032906aa137113484d5069887241a2213c0ef084d0af60fc82bc86bb0b4c1ae4117888a045a057c2d7015d467e16592668e6b03bc39a4fe781da467a088c62b1fcd01060888040828701940a1483d8c8220f24fdc1f513f506960fc81a4a1071114841506585c2419283ec49120f9422e101908a81d307dc07447a38c661e8a150c2d30541438607990e0a4a303c445e524d888222e245bc43d116d152e0fd854a91670b5445948b180ce22c259bc209166d418e1049062a07718ac81d4a258416289232ec6290cb928be0808a2ea08317dc820502785da409a0bbc06302ed24f631d893c831308240c4476b85ca1daa920c409080e12741be84c2a24f0684893523b8ba6148291cc08f012223fa91bc45b05d2037a916c4650add489e37e8894a4271c0c44a51e984aa0b0a8efc4fb0b0d474687982c09cd739ac43c51a1827246828e7c2df050101d603a8001001e07028d5c23f04fd1ec60be85f280770c940c1810f00761ec40af80bb016209c48c992588f6300ec3b3912323161d0413880b30f61468e8ca925891170a14445519d86e20f128b8c171063e06da8a8c0fd01554536159928c8e671154174861b0cf914862908732a24b08d413549c58472271288ac05902a134462fe85fb1a2144262fe85fb1bc53f9e1c7903a9dcb3b947f386330c62350a7f3cee51bd618dc6a84ee58c5218b43158d449dab3b547728fe6a1ff3cbc72f817b1ca943ae79781871c8f063c7234ad196262b441c78ae2a1bf04fc3cf50db8ada11aa869c0bf017a09ac8cc816481ef08d416b826a809703dc02550cf893a149a866c20902a5432636690eb0e194316556833516511e6e123879aa15b0b5c19091c2a13301242d58392966f114c291855e96572cac12a8b368cf708fc14146798cf2037433d5093859a03d4842c6932211015e02b80a6a10339540c18f3693c313a427684ef1ae1271e31b85ac938327844e384eb1381278627884e713c1290e2e98a42a0ff08d475f507b8f2209b2812d0250aed41de2bc85110ab541be32c85eea0c7148c8b9474983ba03943a44ed583ba075c76a505f83f21dbe26a81608287024411c872a808301040ed81428ebb1d743b7505d81a6008c0e650598b6e415636184c2a07b40b434a4fe1865a228a7ebc23923113a3616891e89c873a3420a8e429f631fec8f1912323ce002c0b04faf8b1a18ac2d74fad8b2a16e27a0c8030f2117ce16b92928bdf17cc35e85ee9dbf07ac74f4ecf9d9e3f840ed8ede9d9f07740eb8ece9ce746f40af4e658d9a1c32725c3ff0c3d39263728f409c7b07c483f4e3b82a206b24e4c9c91c9638e40ec8e489393272471e81db1cc927260ee81d71c7523b612a86390b65148600a80050a41235610981ac8aeb40f428089c9207a15d437486f50dc61b847d88e7311da3ebc7828fad11a93ebe28688cc9f5b03bc7d6868508ba01b40138019086e3ebc7eb907524da1d0c3a2886b103a181423485a3081e0eda7ebcfad00d617347eb83250d4e0c0c48d4fafa18a173482f48ed8a1a23b2739c45d00de01a41c583e691ab01b403488d51ce53e6601f925907263cb63f8873c9d3714340a74e8780d601a47cc49e78c62256a4e4d03d0aea117403780690a020f9c1c5903d09c601ac37a86cb0dc63ec47438faf11aa27242e681831fad27264ba89c913ce12440ad8f2c91ab01ac0348e611d360c9446a4e8780de01ac0348e8703063f1a824c491095d40f62ba900788ba01bc03483ea839f0dc40e74ff1a4be0bda7d8c0d701a63ec27f5c06f00d601a474b8e61099e3a1a2bac5750df53ec637085609f333cbc7cc818b1f5705fc7234f9980d63cbc0348e579cae05ec7254f2f832206340c18f2e931b09cc8cc816691ab17344ba4575931a235428080d31e1e035c2b08faf09c601bc8ab85751f323eac34e8fb101aa034c7dec36306d93ec60ba8a0b81a60314118457581a6035c2b0806b00d215d24c6c8d501a6) (q (ReplayFast.packedGroup 6 0x516ea2d8af90a822baa580cb010a622bda03ac06700e952fe2899096823f047c09086c8a93b1b34a4e54bd861a0c2c63e54bb8472028aa5cc4a50a4d52de22b83eaa96b124ca2154b3866629f2a58c6cd0da633caa57c6bf097952b612a8c68a95709545d754a98b1a1832a53c6fd0dfe362aa52c509255d528e12a8c6ea887510c44b54a1810e14241f6549f8dae4874386549d8dae1b6465d429d8dc60a72815c6d70a82125c815870ca937032c2b1450b8a161bdaa4cc8bf0e1d525e8c79040a92b1544391549388f24adaa39c493092e3582240c5f70c7e51ca238c48108e2037aa48cb0309de3662a47c3351965522e275948aa91b0cd4660548b89ee2bb26adc4eb1ab552262fe8cd2a90f0cd419b8a9aa1e31bfc87852c987464b226d1c4e71b454fe61c593f8a90b0e74261521da43a136aa41c6b90a311e2640e8788a8330cdca0c54818da21b4c65749fd909a27f2a3fc33519e551f619a8bc8a8f718f42f7547986161b6444054778c7218ac63654758cc22504350878d0d3d51ce31c887b112e4d04444886f0d2e0acca2c4bfd8bf22ff2a38c335196d4d9637f9364a6eb09549ba546f89ea139c575546d8dbe0c2c3f6546b84aa2ec29eec49727b951a68e4903aa7bb4f7428c51fba3f612caa33c6d7092e15048159118a8cb2164820546395c60ccc654546186662c02a2fc30b0dbe2202477c8ef22315176232902498bb3174314862f0c56317a6cac5350a723652a2dc5350a722ba2a2cc58d0c1d371e38086ff1b8d515e38086ff1b7d456e44a858d22b55156286910ca7bb4f7426d536988aa276c206528b88de4a2a976c06f25d9129e01984a6a6cb4da44474d43a6ca350aa29c6a7226a0f9aa28c5b700ba097a465c4911195513e36f84daa89b032c2b0544b81ba0ba49045449824e05baa23c6e50e3d511606d848ca2eb0fbc8ba537b909622fc9bd5443906e1462a20c3df05254dee36b853926f550fe29c9308a28f125c2989146a87b21ac300543b875a16eaa1cc3a5085150de43d88bf0e1950d619a8ceaa8671bf437f8e06a863114c20351a9827246a2a17c66708ee1a7a3f7c7270fde0e4aa16c5950b7550ae35690b49b971bfc6e550d589264352a14c25d0b7d509e38086ff1acd509631a8976a847166c12d85bca8431b64387541f866a2eda87fc335177943ae87590fea83b11341fc8428a837124485a5419866a2a02a0bc45308aa4df2a0ac58f0c7e183aa09c34b06d942ee178836ca1732a4c2768c54a16f116c889501f8196156a80dd01b217215b480f501b8ad2159c80d501da03a42dc2b590baa8231c0437f8dc8a65f4cbc217540f85ba0ab2878c897106e43c2a06c37d080d502e1998cd4a81319047325407866a4fa241ec3f31079501619b90c49887310c316862f0c5231128ebc06323ad500e81e89109c27384c317862918dd5006a00862d0c5e311aa00cc6d0c76354a9ffc62f0c5230aa9fec53909d64cc473253fb866a331a9fcc48f09794fde2a08e64a7eb0ea448153f3866a30aa9f8c33519954fbe19b8a9ea7db14e427590c8a7d7091412f53e9866e2a826e5c6fd0e02372a9f3c50d22214f962719110a75b1c049d653e388ca028420f53e1a41a0f9a8b5c3890b6d384e701863518d935460508e1298d714e48b54c439886354431d8c6aa7bf085c4ad4c438c6618d462153dd905e20ea62ed3dd0c6a18c462e53dd9bd618e463541df842e077a9edc6af11294f663bc877d22961c1c9ebc6b306394f5624b8516a78f09549e353d38a021bea9e8c49d12654f3e8a586b706394f362a085351b414f2e19a833715454f2619a8bbea78f223c9ded14b10b20c749de85b0a78b0cd45a953c3866a4f0619b8a50a77f166c12d85b8a77b0e2c09784c2a7770c8443988630bb14ee624e805d26df0164261513ba2762442438d36f10e24eba9dbc63910f54886910885ca76b12446cb533ba6761bc29d9c33519c14dee386937b0add4ec6097831c863322b487e8827063212c29d7c64b0daa1c329d6c49321694eae19a8c22a7530cd461053a7871e3f3a9d2c31921f94e8e04383eaa74300848d7539f814207929cec25526814e6e26a8eb8a73321644d9539790d61ff29cac6b906394e4e29c870ca7230c2c36e8730a47b48f43535249a4921a9a9c5d38b11594e3e37e8706a71b0cd466d48778ef621da9c5c82723414e2618186a4a70f11fc2c15385866a30929c1c47f0d3d4e0618282fd01bd4dfe23d869ea6fb1b8438e537b88ba18f434f537980aa02b29bbc33519454dd619a8c1ca6e708b42c049db870e276a9b8c4e709e236629b2c62b26c94dbe2c7864b0c194db60508420a6d7121434f536990b204429b3c45501bd350e6a186390c6e310a6a1cc5d0c76350a9b2c62f0c5a3102735ce6b0f2d4d8e87982c29fd302847f4536180aa02a29afc45d083d4d768e4831ca6b7217442f87c5104e4d6618e86b909654d5e2248406a6ab1f0c3e288270e0e1ac4259535389c61bea9a8cf6109694d3e09f8f6aa69b374c2728da8a69714e44ad534987061144203534787c601441f5534589ce2df29a1c4e71b394d0637f858d0c564cfe88d85ae932f1bfc2c6862b132d4cf62128449097a127c24e840ca677227c41c90e2a673032c2065337a1c62bea3f0c65d0fc224da99ac33516594cce19a8bc4a663) (ReplayFast.packedGroup 6 0x5d406b80d30ac21afc062806f00da01ac034805f004e008c00c850322de41c47e98e9721961014054917321ae3c9c807809306ea10f401c80e303e2496439d87f5237a21441e1826921dd267647490070b9d25ee30d840692cf41744b3479d8dd20cd4711879d1429259e06b80d3120a15844acc6bf0a4d24167d485cf11d2035c069904f120a156c38a905d0dca25d444f86bf12b214ac1ff896710f60cd44bd862f1255259e38186ff133925664ba88a7109e15bc19a845d12b2119434f898292a7095482049058b9e23a48278fa10dca25d444f8839066a25844b38953120a459e0df906ca09f23a4803c4eb1ec93ea647485cf0a5e3d94298833512ce3e8635f8a2c9ecf0cd419b88cc9c3b0c341a149759c3a25d27b2c33512c13d7e4c1846512b1388e487813f1209387649b8335123625ac4c14a2da0ba149a505c5d325a91ddeaa29167064a48722e7c8e90eee282c4f89007130e3d7c71187150b9e0c94a9945cf8dca28b44c3830b0d96274c248806d00460064a2c890f02a2207c7b38e1d0b9e1cc27afc7771416401c4c389f11382274c36588e900de01b40358f651f423d7c38c8323209d3d962489459121e207c415832509b93d7e71187771416274c037806d00460064a2c81511ebd388e3bb8a0b13e223a47b29007130e1b9451689d30d9601b403584d52a66388c2e18fa89c4701b40358e2306161244398881f2a7554ce3728a2d130e01ac2e985cd2a661c5c7ec553393a601ac01180191226054409f83211e613d963bb8a0b13e22704474898713a61244365954b105a136c4258ef70ae254cc192806d004600640a88f64aa67084c47a806b00d254ca803c8e90eee282c523954913e2274c24889c1200d552e410953b921e516609f8912a00f01bc0348a15117e2314410884f095e3a1ea2c856e942b1b2c037806d0e1a18f42f786e6941723a401180190aea1b8450a850d029e26e4503ca0b1d0d27764748a070a7214d44ee4a158dc2551c0358069004600641998a15137323e429c88e28eef1afc47480d701a60314037806b00d254ec37089f1130e0ccc49388f50a0645c40d9916f042604bc4dc8913200e1ddc425896b091a15cc2bb84cd09963f123bbc77703ca02844a3553b91d2035c06985612a9615d44c380d300da01ac03483332a8a249c47a8a090a0654ec8b8554ba7a65526523853913e13c1629c8f05130d551e4b0853913155516036806b1f4f0c8c1908fa6aa87446c4e3554186460c847d44975866a25d250ac151036525ae036806906060a52474c96b11d20cd450a54a98a0652a2a9fc703061a1cc2a9ec02300320542a9dc369052923a6a9d89e911d154ee199896aaa53124439cc7390de1547e4109048a9530ea48044f9986e23e62a2cc38b24a711741f349c19382274c2728a14a3e7179ca6151df859e494a1aec1f306b9467e192919ea38318aca54503d8c565162690c6fd1a413bfe37f8efe8a2b1c0428a4fb180c64702766c0631f6103de19080f69c7b174c8f98a42838305f476691231152004c00181c092ff023c71e450b809e45921f8d52907e2142c8ef8ca68a1754a41f89521198a32dc4bf84910a1646842978c81103e20dc28c81bf16a925fe1f895290b050fc61f8847919290fc6242951f19d618cc65b845d0a1618f41f88ced09de25fc67185fb207a24da4bfc6e50cee11d44bf897b090e43b42a99539aa461c82a9bc4fb0b01547ea8f937d0af24432a8fcced066e142a95bc6e50cee1c7a285d2b708ba2a9ca94897f12f6142c6768c810e061214284847908ea33aca8f8c952a6e338c319836d0bf60bc4802551f8dca54e4a9b85512a3d54e6372871f0e420db433b8553256554de1b09523020645c2a9ac5b7277e078295bcaa72a524adaa99c12f0359142e370850aaa63154c2c1552b820e483aa94d52b2a520d9c3905529aa5215eca9586f6aa5f08bca91552d89fe12faa95c6e12a5333b411692189cf3199c73c552787f21492a92c2e320b5548e1b0835f01bd4dce27f9372aa4315342c1551f889e1c72924d2490d3d354ea8f8e030c66354aa8fc6290c5a3552a8ec5351109025604a809b085d546e04b809b0a55546617e86650d45545e35f86c1025954561d99428aa2716641d085b6aa231794364550f8a5e1602a86d3190559542e02d814e94334f3450c8dbaaa1314e492d42bf853e0afa85cd0b918b1541e02c825eaa0b0ebc2184d218e061bfc69055038742127c26155018cb21882a62d4c50d4553ae04d94eaa9ff11342b054fd85ba0abaa7dd31b080d53e616e82e30c4153de2cb8fad0cb2413431054f585ba0aaaa79c29f068153262cb85b9299253c602e85b6a8a3090415850818d8a090ca284e5fa10206340bd8e5ea9df0814a76c12302d9177601785dca9d70df401a47e78fd21f9aa74c2e70559539e1c38404a937031ca4d54e58c7a1882a71c2ef0d0553868178e9921523f544519072a99b533463954df89aa38f2a6ec5971ea6189412094caa9b70cf453454d9a86214aa9dad473276a35a2a6bcd0f0a723412a6ac63b05893f7e3258fdea9a70ac4a658f52a9a30c3432254cf824e1b22a66ce07053e3492a65c6250cbe0aaaa64c5970c4a48fc2dc54c7841a06d2a62c0c901961a0aa61c2ed04f9286629c8d96940f2864503853113e953065dd85351779))))) (q (q (q (ReplayFast.packedGroup 6 0x55661158586a8b71f941ad4b01a8b62c04586501b81ea406aaabc30d2aab0a7c1a355538b3a1882aa8c65b22b31a7c8ac86a0a9f73c148e786a0a82f505ca7d554f8b3a19ac310554d841e156aaa5d4071e1e2c2a1c3c3870a3e1032aa4c49d097e551e29590cd0a493f3e7e792c4aa8b19ac2f5553da80e2c2aa9dc3af0979549622d9524aa67116c229823caa031b9433585eca8f713ec1db545981da1a4c7f842f385e6498a8acd37d0f1a4562a2ac5351cc9503636885312279487636b921d22314c3624886d70e2214e4272921ca5ab016c25e514fa09212448a752c3869e0c3c1a052b5892e4712958c59d2a014aae08e81210a4d49ae2fb86430daa221a92fc65904793b2619091f883bb07740eb8ec8a3f30b5c13851e184e247848ce51cb8b9a3ea28c2c5cd05ae47e28c1c44524753d4627186ef0df62f627a5c1ed01e61d5a7a4c2e905593cf679e8eb09c7b38f47534f439d6e3d240ec8f569e7b3d440ec8f429c7b3cf40ec8f4a98133abc7538eb1088a08d41b88e3c980730046028c130bee302a600cc09180617ec6004c098bf217f460450d7805e1e4a865c02f029142662cb9098a163047c0a45099a9f24aca126c24d0f250bce92f82f2a11f0d2c95a507b88925032838c0a1152541761878342a09f08240e65025841a05c27d5c18b1f5540763db92509f57084c7978faaa0370b3c8c191de82870b440a1475f9d5a3a7c7508ea70ebe3aa2807c1eb2466057a803c09105920acc8c24ff185920be27f5d01b20391f7e3ef801d0fb93f4e12382e504f53f0e228838307993ef62e48a4b0f3221b42ff4ed38b9a3b4c1e14fa98eaa0f0c7d0c00f002a4622500ca010a56149c2dd8f9586fa50c27b2c447087615ba7afc4470cad050e0a1907a9e730ffc2954f278a9a149a784c11b02dd3c1617682809d37082c0b84e97988e0cd460d4e2381da3fc403b4d0d8a6215c261dc2ed0cf5285660d8a15066a311a5ebc6610bd5291e02e92c304c528de21a8468945b01741314a158df6306c50a8c3b0a0a0ccc5424a158df628542838c3e942b30f460d86fb1e1e312429c8ef70a1a2a12505c5fd0c62281e85886ab0d524cfa500c6c30a4e14ac1c4943093eb114c20249f19a1a0d3c66649d393a627024eec6cd136b1bf44da49d3969e0ccc4f48a5893832e2419a8b4e86a707ec1a9899c93730c0c7d686a70d4216e42278fc2934b0cd45e0499d81ea10e48c2499580ba53aa4c5c84b117e15bc345870c930f455428c49838e06085c81249758c662f5a4b7c1fd012e041c8e5496b81ea4aaa4b3c06124d52586143895d847e09ea4a3c411213124ae19290f8924f110c1104913820601a410792b091f3026417280de91d310f41ba83c0849f0abc155824f0c3d238e0919062919307c40b0467f83f24c3206bc61b0cfd03562cb86208077196c350402788ca457a00cc8e311d2009c01d86f71226232449380d51e32238c4748927003201b4034802501ad035603680690032009451b89470c5e25ac47c80d501af098c14940d5946e1bfc447914b130e0c2c06b80d500da01ac03482931e12094c33e831d0e3e04bc48dc369035923e60368069052923a6471891311921bdc01388e9066a23e2482c65b0c4123e636884eb123601bc03580690a0625ac0da8983042623e4453884f0aee11747af83a307c92326471802711d2270446486d1066a2574711891b104e25ac453898311f31bc44ba85fd1e1225ba464c9d328b2261c487830b1052249c3e2831d00da01a446448e38dee515401d46f780763d9c37b83331e1e23d237bcf0f130d069e3a092588077238c37b803b034e1b4447484e3066a01bc036806b00d2551c7b3898b035a084c2b8884d10922284874897528f61c320d3c8e30dee00ec19a88e9034e262a464c2530525069e19a812f0dfa3d9c48d81a711f2260c49586350a0623244ae48f981aa034c1818fbc91c73d9437bc03b0dee27c447180230032140474d48e38dee27c401d89050a1a238a37bc8f90dee24160ba8a0691f31bdc0ba803b11d2008c00c814f11f21404aa448f98dee15d43bbc333130d1bde01d80d701a6158447486f70eee23e42ba8987025e241428189d2920b291caa2879e91f31bdc01d88e90a1a55223bbc6f70076138c06b80d30ac223a40358069035a084c3bb8a472a9215c442490e90e2255144c347778a1a00ea37bc90511d100ee06b80d30ac2009c474806b00d21ddc0d9803b0dee23e4482c8f5137215d247cc4ed1cbd1bde37b89f0807701ac03481b30076238c27b8e5e807701ac03481b300de01b42758e5f11f226e47f590cb20e23f4c79c8a0b0075220e31988828eef54f43bb89f5004e23a448284eb09da291c0a588f8920b54f43bb80d701a61584036806b120a41c47e983251315241648289dc8eef008c00c8151120a27742ba877712273d944f84777920a27742ba80d701a6158447480230eee280448991731e0a259c2678961201d259e0358f9512c306fc4d247778dae23a4275806d20e201ac7e9806f2196134c3bb8a0b01aa034c0118019004a05248b98175201e43bc3b3918b138a0aac8474905893a035c069856114591e7618789948b9f043c24d84da81c7188414c88fe804f009c7b385ce80bf0fbc30f4027933a259c4828fa911d2173c0138335131625743ce8960804f) (q (ReplayFast.packedGroup 6 0x10dc3fd87fd23c6448c8c5881901ee20cc75595fd2bfd20ce07f806905c6549483280df1c5a3ae475681fd1d3e405c191867e81ef478c40c87fd23161fec41980ff086e116c75c84cb0ace57fc75586ef09f205d489a91af1d4a0a2475380f72c030da475655ff81ea1a4c23555fd8ace3ae410180df058e0ba41768ea91d4e08e42e6826cabf73adc1ef8eaeabf30ba422a861b080e00cc15655f781263acc0488ea92b9a173475e8ea72beb186c3cd55f38b8e564471295f1a72e17fa402c375116e20148f18e24870f114c1c355ef86ea0dcc75883d31d5d57b603287572312202400a83f69faf02447eb55e99d761a342e9844507c23adc377860310ce1fd48d895e8abd757ac3d991deabd7174c22291e3240657a61e180151485579e07a82d923055796757907b884a41eaaf1c0f103de41faaf0c43d086e3acc75a809b1225577eaef8ea91d1a1e643f486510c0e182c75985232265577e22b820f00d2408407f8ea303d6066c74f496b8162172474687990fd21cfc303860b1d6625ac89954e99d6a49961eb8eb08ec708cc11c94e91d511cfe346800905961d8c21d84471d6a3ae4932800504723aa417389130e7e38e2932c68d0b920b2c932826ca0ff1a342e482cb1ca202440068ea904da0b9c3cc82af0fd2181c3284e518596462483f82391d4a394475455518b9204c4aa8496b83ce02f4133845d12d640a475181e903de57824b5c45100de1a342e482cb20423aa4746879923621fa439d86510c0e4d242128eaf05720f5c71c42678d1a172405e81e705963ad4ae68eb100de11441c195df2bc63ab413390211d523a343cc881d0fd225ac328840f0c0e101aaf1c1fb03e6578675c85231d41577e1c184510d1a4414206840f0c0e11a43b195dd908a206a133ceb52b9a3ac431e82f10d461a340f382672bba3a840f481f11d463a7c7e1817101fe0684115829522223adc7f98d5f182557762918eb903f23a7c0918e7cabb73a8c08581ed0f023ab2aeaceb50b820b2c098800900e20bc43a68437087610e47588ebd1d7201bc4e78ea302161e047568fe11d3e0834aea41318002003409849cf8b82080c22b806f0bce3a9c16580092bb60e3406f8eb501fe38e48fc89cf1d6547e604984350e99273e07f8e390bce3a9c2e082032bba3ab4aea8e9f139e0cb475791f923260ae2aeec0ff0406115c38d908b0ac20fb41158171139d467e8cf8e9eabb73aec2f38ea70596170417486770cde3aa404882391d1a46243cc881d0406115c2b085650afa3ad4349843508da3acc2079348abb302c40fb8e9f29de05d40cf95d7a4da38e24e7c37b0bce3a7caeb9431139e181c30d83670ebd575e2f38ea700de0024a928eab0596109475a80f506ce3ab40fb8ead0bce3a9c1e882032baa4a4c1e98e38abab05cc4de812508394a4e74f81852525238e1b38ead03e607dc75088e31d3d574e75683671d455746ae68ebaab9f1dac75455cda3be171c167868f01ea10dc3d987af0f72478c400881d1c4a0f1c08b865512d611ac1b783750a72181c2078eb328623ae2ae5ceab059e1a3c07a8ebb260257263fe87431c4a001c03b473f8e7e01daae3ceb911c63a82ae2c65520d2210c43f55c380121a2c3468eb51d560b8445555c18ba60dc422283c8838710ec077868f038649b2adfc7650f365514512408981be39e4044844d0d49342637f8d08ab7b2a347b7c63b15953da631c863718912a1631b8a849eb33d647b482b31edd2cfe140867b052d2a1e97f8ae6949f293c09a8139167d293e543813f149d342638087031a1156ee2f3845905da56e61e6803305053dfe8198f7e9f0f56e47c384151d6956e620c84111d6528fe0778a3f146d56de0be8164ab6b13545f755b383d6133c0b250db886e436a087c10f1f610ede02e83b6ab63104451b860b2b5f205c40183f4ab5b016c0a84a37882228daaa8c2d90e9953e6891937d8e8201e2526ca6d027e29327d3c44722f12dd600983c094133e9c5044225844a160252eca5d02722dd2840d08104c13eae611825519993cbea7c865f0d41395e7978fab1cad15d68868f4f0cb655449be869f0a5e15e42ba50f18c5a43c2ad5c22d06d94eb61c593acab53162480955a7874a16fa9afd35f0d4556961d485be97af1b0c35f8bd68aef11942bb55a3814204fc0f24f438922139c2584ed59daa3d0a957c4fb255d56861d78094ab3f13ec7d14a15803600ac13149b186d64bda49ec9b1127a2852acec30325ed566e36086c50bd5566643a9212ab2f02842114ed7887a3b5aacac4970a313cf61d280949d1717347454ed983b63b62767cecf1e79564e301886d0f31564675285ab1d5d563e8f183c2aa8b1b942ce9544ab1b1404811558b806600c418a55898c5a1bfc24b83f328be21cc3065055875e41547b855878062128cac2c52b209e1492ac1c0990136118aac0c56b03de087aabfcb0b08ca2b4a864c52f219155f654d813f14a155ee19a8cd8aaf311647165487827e521aabbc4550a4955d62919112a7334e64447518fa31e16b2ab9d2a700f155c65c4813f1ae155be2fd8b12aadb095458a556b82722de2ab4cd7b2acf36342fb8d82aacb05b4ab1c02f0505360633486a093e327c46ea4d758bf617f46ba4d799af217e46c05561aa4a1a7aaafc4890d4d1996332952aaabb1994350555b890e) (ReplayFast.packedGroup 6 0x10cc3238ebd05da179c340528d899e061c0b2512588b203fc034809912320ba475680df1c5a0b5c10181fd1d3e3ae41969017034a1d9c8c591250f1e3a920d2c1a524ff0f6475b527b801217342e48eb125de3af2394c0f11d4603d475a80b301c201a474682711d52026419083251d5a3a7c48c872908963af4af48eb08ca30b94754809105be3aac1768ebd00c60b1c06e80d901ea10ec34787570e9e1fa48d686510caa182c384870b1d663ae42b185110a463a8480b9255867a07228fbc1f700c60cb44c691e723fa480c0088272931b002c006898c9f4b0bacaf58ea693ef0b1c16f82e11d4e3ab411c832d0f1709cc8cc89f6884b1a3c93f42598122179c75880671d76038406580c70192030c12c8e39020603fcafb8eb51d463aac21b869305920acc8fb82f70f7220749cd90db1d6d096611b82530bce3ac475d85c101c2032c01e80770a7e1cec39e87431d66481c92a878b0f6e3aac16482b31f4a096417b86072b221a4c1be8eb5084a101a92ac1091d6a495421b843b1d62179c75e5255820a3a8c0848eb501c2032c063803d0b82024492a8eb1084e424c3a08785251a02ec16982d51d5a3af42ef85e5299e3a7c0be84d51d721c6c93d8560a99f05cc09294cea51b01848bc88511d3e07a49465255820a3a8c0848eb5007a424c2e082530e761d0c3a291b110d62074b0e8ea70bce3af475d868b0bfe4954ac8962187a23adab0ec23705a209b294bc1091d6a588407081011c720414751961d1d4e032494b8eb12c460a0a94bc1051d46040471c817d03d6024403081091d6a038406580c7038213549318eb90e761d148ff8851103a578416a8ead1d7a3c8438d8685252e1582b11c03301960f32b10c435086e587e7598fc31d6158760f582d116e5586e0ba817d2c3305b474f561789aa3c1a869c1f903ea07bc74f8ea11d4606748698e38ac2b1fd43b887651d6217041e3560b9d761a4c178845d0426042c041808507b23adc0ca960aa4eb10e493a561381c23ad4814810307aa3a8c71c8eb7032649b2aeed0ed2bba584621d8eb4abbb0b3c2b290ed1d6a1a3c23595dd0ca1583e5b98ea6ac1b03fc75181031d6a04047558083010a0f6475d8eb70d260604b05c6a714f5582630382acac0f004c00a8161233209b2b02c7fb0ffa448c8c58161002209b2b01c5cd1d7557de034810101bd57d60f682cd10a14a9e1e192a724d957c6afa8ea8abcf186c15655e181220b4c8f355bba1f23aa24e7c0b5017a10dc21a843908763ac47598eb91d7a026c7e19525139e3aaa950c2cb05a23aac9508ea8a9db113c38d85790ac146ce05a80bd2052041421b8435087210ec7558eb11d663ae475e89cf1f8540468d9826a86ff0dfc808543d878638942e085cd1d7a3a9c14494c3003e46ba979c06901fe0f7c1018eaf07b20f847588eb506e210dc75d80091066116c06f82c705d20bb475492f31d4d4e6e0f381eb03d23a7c75081a329d9491e75b81a3248d434e0338eab01ea00f403b873b21a63a9c16595e71d7a116c22a8eb91d6641e40fc81f51d3e4a360cd8ea0a1a73aac07a803d00ee1cec3fa90d30b82572c75e845b08aa3ae475988e909aa132c74f8eb703425592869d1dd1d661154ae88ebca0cb00f429f4f0782e63a7a517c43b1d79092e11f82471d76092c1e985bb2b222e9c1eb8a2f2b761a7a5d3cea91d4a3aac1598ba696eb092c1238ea904a6040475582b307a63aec2dd9591174d28ce3c0939a922708fc143827c910f110caf08eb882c72dd4753818702c6221c16482cf1d523af447495f51d65058e03687fb0ffe448c3a289f72b66058c0b28ea11d46000c05881f703f2025c92c8ead1d7238e417580ff12261e0475d88331d69221e5ba8ea7030e221c71c80ed24c61cec8de816302ca004c05e83c0910f061c443843701ea0f040078a331d4603dc75d488780da061c75a8f07017a111421e844302ca3af47598eb90ece0bb404d95e10fca1edc3e7838d1d5a3a8c1ad9251251a0ce48f886cd0c6a221a783c22107ba3aba5bac18705960c9411a912521a61e543cc91230ffe2dd40b1404986e210dc004883312e616ac75580f50d263b4c2e68ea705da01241e0906508aa3acc51b8f07128d419607f80691c5a037c74f8203273501262d5804906e21fdc3f889471d661ffc3a287fd10d6424c71c883312e61154755869320ca17fa849c0ef00ed41962e38ebd0b9a3a9c176806d0ffe1d148f18009086e019c07a82b92bee38e407f80df03ce08048f382cd1d593b4eaf883c292e720cc07b8eb707be3abc1b881ab01fe10dc89a8ea52b223b4c7538289235e007ca6185c1285a0f0c53a87fd066e50f2419c0f71d6e0f7c757837103563af4ae6868b1d5644d4af940f781ee0ee4271845d07c503de00480ff00d210dc033805120ca003c00a83751d66580c07b845512e617341de8ea705da38b406f8e9f03ce080c1008eb91d5a159c8498eab10661da43778187106a13e24b9c0ff00d210dc1e384cf09963a7c75c81ff033e53bc4b995250f023a841768eab1d5a07cc75380f51d7d580e21b8ebd0b8e580c1e384cf09963a7c75c819f2049580e34585c72c0541968328ebd0b8e389434596038ffa57f64358044a0cb03fc21b80f707860f042e684cf09963a9c74f8eb905da07fc0cf845b12e503de00480ff00d2))) (q (ReplayFast.packedGroup 6 0x1e1416f956503423a8c1abc0ef032256021aac2ed08b219f219cc68b1d750bd600d95cd0d163aac080827f00a24ae48d7427f9d5e0dc4af9421b8512574475541658b8e3aea0b1ceb91d7615acaff40f787c23ad4024c06700363a8c0f5817f086e03cc0248ea706460ee407b87fb02c61d9c8e387e50f9e1e0caf08339043e086c754856b048e0b940b2808f0ea60b3416d8eab1d7a0a24a6185e5055a170476581a59d6606761ba83c282cb078c3ba90e90fa223fc1aa835705b639920b1c01b1d4607ac033816502be135400590171d721d4c04b8209059a0b6c7558ebd02024b0207bc01b1d4603cc21b817f03d6383c891878502ca057c877821b09ae134c009811503c61de43be88810e0e3aec2e185a70d223b4a024c323046a0b5c13587952406448c8f3800b02bd006e75d804501ee3ac40b182871d4a012475a801b033903fe1918e9e803701140b182871d4a180c75780f71d623aec0248eb500363ab4004806901fe150c74f40ff864603fa0cec3e11d6d058e07b8eb10c0a3adc022801b1d5a1f7c74f84cf06462ee207fc1f7099e4a340b187691d561ffc16f8927071a3ae207bc0451d76002407f80f703fe180c757819d1d560a2416f929f0c0a22ac2288eb708563e1c7a8419d81fe3aec004804501ee09fc75e860300363ab434682f5033a069217acebb1d7a1a3416682f11d5e10cc22b844b08a23ae475a86a31d6610ac7c381fb012626dc212419d808a0a1c752801b1d5a0b340ff80ff00d223e4754819d056608dc75082f5230e0a8213fc2ed2af106963ef80f7808a006c7568ebb1d3e03dc75c92f308ae3adc0d283230e510696022806901fe080c00480df05da3af494f8eab058e006c75687cb0f661f24894820303ee0c8c1ad91df0e123ad42be856081ef011400d8ead1d3e07dc07b8ebd05b61c2c0d2875f0f920c8c894835a834b3a7c07b81a50b820114125827e81ef011407b87670f9e1d7c12591f28ebf011400d8ead1d760a24755832323aa3adc394c18723e10696022801b1d5a3a7c0fb8ebb1d7a0b6c3858447034a0a2475583230d1a0d6c3f38654834b3af4223804500363ab438582db0a5e3a7c0fb8ebb0c0a3adc26681a50e52112c75a868b2b891ca6223804500363ab438582db1d76002407f929f1d561a3432a887f108641a43e641a5808a006c06c824b04fa17a43928bf481ef011400d8ead001203fc03482ed08b2037c0fe901706460692022c0f71d6e011407ac3d91d61011607b8eb725e63ae41ef8eaf008a3a9c75d800901fe01a42e6837108860f0c3fe91e3231620647468ea905d21ca474f81ff1c5a54ac22a8eb51d6625cc75580f50d2628da394cea71d76173407b8eb707be3abc1b892f31d72110c1e187fd23161fec891832504de004433f40f7808a3a9c75d800901fe01a43018eaf01ee3ad4227875f1d620dc43948ea912320ba4756838d1c5a3ae474f8443065a4612394cea71d761d7c75885cd008a03dc75a86031d5e002407f80690e52036417782e31d5a3aac48987dd02e23a7a3eec32d21f21e643ff84cf23391d7e07b87cc8e533a9c11c82d10532113ca95838d1c5a1d7a07bc0451d4e3aec00480ff00d203dc7588459224a3aa416882390e52037c71682030ebf08040fe8e9f1d723ab4750875f099a0cb43c591450c0e170438486828e5301147538ebb05de0b8c7568eab01ea1a4c19088bd225643e2022c0450c070f7c75b8ebb07ba0f4c75a80f71d61011675d8ea71d7a172416c80450fba20cc75b91e105163aac377860310ce46c44008ec904da1ca475687630c0e1cfa419cebb07c20f6475a88331d611f767578ebb1d4e172402280ff0d161a3475a8eab05163a94ac88a4b0f321ffc436819f1d6e06ac9798eb907ae111c75883712879067e3778600808b3a9c75d80ff008a3af43ee8eab033e44d48d78ea500a256447de868b18121f361eb8eb4833f3aec2e482d902ea06ac0cf8eb71d3e0c943e682708fbb3aec2e482d90d1a181475b87dd033e3a7c37783252b2609c23eec7dd1d623aec346904307a6478675295911f7901167538ebb008a3aac3028eb70fba3ac48928ea91226410c1e995910b7e2e9a489c23905963aec0ba819f1d3e0c9413587cd8f2a1f348f847dd9d76181475b82cb01ee173475a83dd1d5e1f740cf8e9f099e0c948f047dd9d76181475b80f71d6a0f7475783710b9a0b2c07f91af208600dc7529591046a4c42302cebb03560f848218eb507b23a940248eb0808b3aec02283e11d6a0f644b98eb0808b3a9c75b8ebb0df60da475683210dde2f1a00dcebb003603fc30291af03563adc3ee8e9f05d601143778eb1099e03dc75a83dd12c20a04ac8942d222236a2302c2eb040203fc034828705123a947558ebb0012011406f8eb10c0a113c75a8049809203dcafd4605801201a475e88330b8e1a3475a838d07c2112475c8eb71d661bbc26588e9272e180a00dc2eb040201a400d804f00a23a94757860505123aac75d80451d620dc40248eb52a563af434695f28c0b0bac00f827a808b01a407f820100120bac06f844b1d6a116475e868b08ae3ae421983691d5603d493f86ef0ace11ac40c88690c0a01142e0891307a65642977c3d51d6947560fb82cd07b238e40768b7303063a9c8e987e50f6e0d6c17c87090d0a1dac754809123aa) (q (ReplayFast.packedGroup 6 0x6c1438ea31d763a941bc8ebd13be3aa412387711d62019c3b78ead055a186c7598093087a57d23b7c1e70416081c1078e9f202e1dbc75c47cb804a1cec3d7886700f638e400d8289050e3a8c7558ea50f961d9475489df85920acc8df47cb804a3aec1448eab00363a8c07883791d7a0a1c06c85c104ea179c2f28eb1033e49447f88ead1d52082c103820f055a3b2c74f8ea11d72181c75984d5297d067e3498eb507c20f7475b9591033d0de616787ca80f7009403d8eab050a0de4752495d83fe07f474f90ef1d4120ce100820b040e3a8c4198e9e85e703b416680f785e60accae74025804a03dc71c4025804a07fc751819112ba00940ff8ea301d601841068eb904163ab40f380c701b249643a191ff0f6e09ec7e9823f1d523a948a695e11d56111c21c83091d7a1a7475a495d81b200f44ae8ea492e7448c3a0926c804b00944b94927830638e23f3c17f1d45009607b8e9f1c721f9c71c8e9f042605f40128eb7035e249a3f3c1830fcd26de21c89668fcf036413d8ea304023ab40fe8ea1048e3aa419e822314d1009671c80eb02fa009475e8973047e3a9401e92590e7646f43f381e7040e193c80b8160804b38e40be80eb03ce1d7c01289b70002000c01e8fb11d4a0b3c16a8eab209a3aa24dbc17d004a03ac0f389b724b2002c85249b7917a01840f380eb004a4a048dc8ea105b6081c75640f7818e0364140827b1fa6258400f824b235e3ac44db8e9f1d4a006c95c81b101ee3ab475d942d041e5644ada8eb8936f3aa41058205041a068c7568ea11d723adc19e84cb179525ce06c827a92d7083410782031d3e1f3c75149279c72079c11f8ea5007a249c75682010416081c1078ea31d3e405c75c80eb099a49648ca8160924f091c75489271d4607f4a6d8ea0924f0d2c71c823f1d4a00f407592590e821e144938eb91d7608343e78e9e924f079c2b4821e923307fc0ca8ea29227210c3fd48f99d6e06140c981ff1d4522f60c88ea303fe202e0c18e9e8ebf111421d92ef1d611cae26a83c681a71d7c1008207041e3a8c7508eb901a6023c0be872b1c711d7e0f38ead05b61d7c00d82891d463aec755817f0d1a03c419182f90f661ebc8e3912921de0d6c750870b101521b639d91bd01d11d7e71c81831c723ab416d87e71d4607f41018ea11d72111c436803d1d4a0a143af80ed1d5521b60fe901729f203a23f3c7cf1d75034e103820f1d423ae404780d30e57111c1448ebb1d560b3c34680f12602277a069c20f1d72111c1038ea1011e079c71c80eb014a537c3958eb0814b034c75d40258c7a031c06c827b1fa60a0411f8ea91d4a024416a87df014a009471c47df86463ab23e7cead06461f3c75e8e3901d6079c3ef8ea5007a4a0492c8ea10e761cf410491bd0fe23ae4adb815f09aa13340098eb11d6e179c1e88fc307aa3abc75989471d691f7e3e78ebd1c7203ac75687e71d621f7c9368eb90e7608248de8833a44a3a82405c2091d711e0e71c8ead059a03ac3c18ea5007a0bcc1598ea9048e1dc43b282ad1d62170430d853f1d651f3e71c80eb0f9e3a8410480d31d5a0c8c7568eb90e1603ac0f3945b23a51f9e10985e721460db23efc0eb03ce031c06c84d5088601d40e082db059a3ad475e8eab0d3a0a1418447cf9d5a38e43c18ea5007a0c8c94047cb8d1a0be23e4c3cf1d5d1e0e109888b06d91d7e089808f03ce0c8c7d840d381b6031c06c80d31c7202cc16a82db059e3aa47568eab048e24641058207041e3a8c74f90171d7205f48268ea5007a496439d8743237a21ac14188a920be17042668eb11d6e0f44ac885ff07aa1a2c75a472b811e25fc95684cd007e3adc394c3d11d5d14f6037800901be408417582e11d523a9c7558091047249ec076896b1d7d0bd616c843308ae112c22886551d723ad475980ef23f214f4235415d8b8e55cc1e340a58402083c7518fa71d71009613a82eb0056007c00d91af004a3ac41ec83cb25e9009600f8275235e091c7548ebd05aa024411f82eb005e17042228025078e02942998e9e814b05d400d8ea302aa07ac76680f3014a3ad2012c02f0a663a7c01284d5041e3ae2012cea51d3e135475c82330056009406f844d08a63ad4759815d1c720bd475d415d86ea019c01e91dd0e6a1fdc0ae872a8c9f091c754823f1d4a00ac012864f0bce09645198eb08c9f091c754823f1d4a00cc01580250b4e3ac426a84cf1d723adc22d87810e36083c94b908b29da042a302c2471d5208fc75280330056009416a8ebd0a861e0475c84d51d62180e2f385a788b20f322a1c2d51d7a0b247558259252d135e05f80b3058e01b4004837509ae17043b282830cf63aa40178ea5059200f475580770e761fd41e085331d3e135494b87811d71135e059854309ae3aaa2a1c375017e0f0c3ff8745077202cc164926d1d52060cadf8e9e88d300242348ea901660b1c084929f1156113c2248eb11d7a3acc2e384d31c72135e44590651d49134e1448fd288d30b2416a8eab1d7a0424227929e884f114c75c4425820a38b2210c437007a424c3a2881d0e8621ac39d88010fea03bc2128ebd0d16171c712846b08d217fc21391dd06e218dc759842108a6202c75c886f0a72193c32a82d50f2d109601e90930e761fd422a845b1d663ae48ee88e90996135475b8e9f0b82036c01e90930e82) (ReplayFast.packedGroup 6 0x10e475c820f1d5a083474f832d04063a8c104901701ae15b40c0900e808b029475a80d7004a3a9c0f38e0f00f6011475181fd1c7202dc1348ead0416081c1078e9f202e3ae42b5817f01ea3adc266875102c20b643b4881d106a211c870846709f241a4319887b0d9a526207ac1fd1c7202bc07a4269814a3ad406b807b03fa38e405b80451d4602bc75880251d4e01940f382d70ea61e141348e9f041a3ae42b5821f07b2246475b4269804a3a9c03280a51d6a035c05b81e705ae479c90180af1d620cb4139801107b23ec4102c1811d6d02de0528eb501ae02bc75880251d4e023c05b8ea1040a081c1048e9f1d5a3ae48fb84cd24fd07f60228ea3014a3ad406b80251d4e07f4047800100163a8410282071d3e3ab40be91a301cd07f60528eb501ae01ec0128ea703ce1d3416b8ead0416081c3948e9f1d4206c6936873b237a4c7a022c0a51d6a035c0128ea703ce01140ff82011c723a7c9828eac81af03bc07982f280f717040578eb1014a3ad406b8e3900363a8c1e983d91d763abc75b856d00f602bc7588fc3014a3ad40128ea700ca079c06c8eb31f0e0dcc2338819102e20543f9880310a2251c1fa82d11d4a181c47e8ea881af035c0128ea705ae09a4756872912e620ca06bc5c101ae3adc47c860100021f2a06bc0af1d62079c1e88eaf007e259c03dc09300f502be0528eb5004a3a9c21b80af1d3e082c0ff8ead1d460b5c07980d71c72580c29040d7814a3ad421b80af1d3e0814750808f03ce0094753806503fe3a8c079820b1d5a0b5c3a9884323ce478c1068eb901b6036493a868503fa3adc2659069078e420c38485c10d023af2057c0a51d6a10dc0128ea700ca079c0578eb703623a8c07980d709aa3ae410782091d5a3a8480b82d7065a023c8f38fb123c605f471c81fd87be3aec7418eae81af029475a81b11d4603cc21b81fd1d5a081c75080d702fe25fa06bc26f014a3ad40d88ea303fa3ab41078eb90ad610dc07981c11c7202bc75b80251d4e079c06d82d905a23af475483df078e3abc3fd91e3108620642a4846708d61c247c3868501ad09be01296031d4d07f60528eb503623a8c21b80f3004a3a9c16b960323ed06c60528eb5086e0094753804503fa080c1008e391d423ae475680ef09aa22d2057c0a51d6a10dc0128ea7099e02bc751804503fa080471c8ea11d5a03bc45a40af814a3ad40f380f30ada06049198181004a3a9cad9876f06ad02960578ebb014a38e40128ea703623a7c1058ead072e3b220d8c73d014a38e400d80af078a3aac75d80251d4e055419281b1226a3a9411a839704dd1cf605283e11c7102be3cc87ff1d76029471c80251d4e0f841eb83dd1d6e3ac475785cd233a132c26780af1d710f1675d80a51c72006c75180251d4e079c16580f107c20f5c1ee8eb71d623abc2e683711f521ec422187991d721ffc10683c5099e3a7a1cbc5cd24c902be1068e9e814b3aec0128ea7014a03ac75181ff03fa080474f8ea11d5a0cb445e895d015e448c002937c814b02940128ea703ce0e5c75885cd1f520b5c756872912e61dba1cbc8bd072d1ca6100820b1d4605f474f4397872e3acc049819f1d7202943008eb70e7a495c394473d81260094753873b23fe46f48358ead0416081c74f931f1d4118060128ea7033e3ae4936873b23fe46f48358ead0416081c74f8ea1099a405c4644397804a3a9c05281e707aa0f3c47c8eaf24da00fc39e87430fe221ac3008ebd0f960b441658ea91d56186c1cb81ba8f9723e40128ea700ca079c8dc808f1d42081410387ca8c030b64aa843978b820f3c75783d51d6e4d242078479262e1f3c12095910c024dc41cb47cf81b20ab2052c7cf1d7a02d40cf8eb908863ac4052873b24da0f5447c419f804a3a9c0f3820d041e080c74f819f1d591f3e05a80bf004a3a9c0f384470ebe3ae4106820f0f974a4c75647b1817e009475385cd088609c475c820d041e3a7c1abc32d1d5902968d891bd017e009475380a50b823a3413682711d5208cc00883571d3e0cb47568201041e3a8c75c88a9099a0f5475b435781b2083475c843f01a7579c75940a5816a009475381e701a63ab40528eb9041a080c74f819f8f623a8a069c20f1d72029621f807b9f863aca012c07b004a3a8c00d81ff101638e2012c07b004a084c0528e39051205fc74f820b06d902960c8807b804a079c3e591bd033e3aac14482851d7638e4069896b00c201ec7568eb90e8247fc3c288671d4603ac10f87cf06ae15942b48e9f1d6a3adc1028ea1011e28cc34e8ebd014a111c8f34a3381b6031c24683d507b6103c7588eaf2b223e62433c1ff01fe25720cfc19f0c9f03c407682f39d46006c71c40d38f9646f401281e70416081c3b78e9f202e3ac406981611d7a193c813419f8f9646f40f382f30f661ed48ff88690f0a01ec71c801b1d46087c433819f1d61219e00d8ea30ede3ab44338eb90ad215ac75b83e11d69219e10682091d3e405c074419f804a3aec14387cb1002219c2e085e7033e3af40698e9f041608347568eb90e16111c167865490cf036c06c95b885e70bc4012886705e63ac414b823f204e3aec4efc3791d790bce4338e3900f647fc03087cb237a079c06c876f1d5a0b34179867b1d7617044b58eb90886479c00792a685e738e41798ea490cf1f2c8de802501b2)))) (q (q (ReplayFast.packedGroup 6 0x23c093812503521d4c2a58437086a3ac4759841d1f85152e0928127038a1d040918ea103e6023c0d480b71d4e019411587530052008c012843301be152c75c87b50f2a00bc75a92b31d560be434296131d6210f475985e10b823a34af38ea88bc319f434086170e2a1b222a5c4390886584c758422b804600a401280e101ae037c2278eb4838b048c75081f3016e3a9c0d4810d004600a401780251d7a08ac07080d701be3ad4225844d08923ac475c8eb30ba61c2c289854b09963adc0e2887f100e3d7c45b85478c0e0ab475441c581ae3ad42268eb908923acc28980b5236e210c0e285470aca08648938ea28a97421c489854a84573af411581231d42023c0d481f3016e3a9c032864d243e21143b78eb90bc21e862e48eba8bc31c2c0d48f5f0c0e17823b7c0b71d4e01940918ea1011e06a40f9864d23ce478c90f918b006239b475885d3064209ce7c282728c9b1114220961e84573af405b8ea700ca048c0118029004a170432686e502e217841158433088e10ec75c8eb521da1582115c6070b823af475081f3011e06a490f8753108a1e1432b870b1d7254cc0ba81f3004600a401280df0ac21594115821f1d4517860918ea1016e3a9c0d4802f055a3aa419085e08c9b170475e81231d4207cc05b8ea700ca049c09281a9005e1b242ce82ad1d5208e419e864d054e182c7598fd70e5b00c40118029004a10cc21d840725163ad2326c08f035204343d091eb236e1d3c0e484450882144475891331d6517860f98065011e0cf44e28c810f2a480c3f191e70c9a0d72234d21f0fca44da12cc445043638e40b2872c816f049c092802f050602dc75880f18bc217a436440b7824e049401782830bfe3af42e0827b02463a840d483b904b202dc71c876f01e207d475c8453089a3acc75a84692b951dbe222802f01ae3ad4224844d1d663ae475d83750a260f0c40287f71d52200c399d60907ed03c62ff80b71c723af422285c1011e1cb205bcebd088a019c1dc808f003602dc7518eab1d7607a4078921f0bc71edc1bc4259824e049401782830bfe3af413d80230052009406f82591c72086c0818eb484b300a4011802501be03840938125005e0a0c2ff8ebd088a17040918ea1011e06a439680290046009406f81f503d23ae4751902920b6572a0d4c02f058e178c0d48ebd0506096474f8125024e17fa12cc029058e008c012825903523af401785e3050619b406f866b04f61ccc75880bb021a1dbc0428e3903061e6e012905f02c23ae426785611d6e15ec2bc830102151e2e012867f02be059c75c84cf0ac23adc2bd87e68edf0b1c012825903523af401785e3050619b433585c10e663ac405f80b3006200743b491230ffe1d041e1872b078e001c1ba83711d72133c03b8eb31d5e158c2b08eb71c72147c2918f3928f625847d6473d9d6a40a40818ea31c7205f493641a98e66178c05982c7005e18f41678eab03523acc234ceb1050609ec44585c1016e3a948328e3883530b3c75582d51d520b6c756863d0e663ac412c85e3058e00a40178025050609ec44580b71d4a38e475d95451d9611a43ad95171d6a0c0421081a88e67178c01787331d5a180c75e82d50f263aa2301c0310c051cce2f1803105b6180c75e42598bc6096475e82d50e531e6c75442598bc60b1c017828304b219d4163802f004a0ab475482d3060b0d8c75642598bc60b1c0118029005e009406f82ad1d520b24755830504b218064458ea4860b19f4182827c8bff177ca8845e39d4e0b5c75682d121ae3aa227cc2d91d7a009422792a089a71c7435e861e88db065c75b43f5887611747598f8704d2182c1b995ae85eb172416c826d0f3220743f482f4878b0b6426a85d30f150e5e21d844508823ad47588eb3013622aa1abc0251d7600241cb8301253d004e0fb91ff00c6035caf08ea90e761fd4005801310a20b5c1668ea71d56134c71c83570ec90e5e22c84211d610d5e2e085e711363ac2179c1f700c6035c0008007000600f40af8ea50ed2471c85187ff0b82226c75885e71d7a10ec16d91e684df3ac40b28eb106e210dc1e191e310320ce487042219d5e3ac41b8843700ce026c06b802508a6088475e826f1d46494c03481012bee4a7c3fc82e11d4e3aa475685d303da563caf0426f9d6210dc06b80250036041471c929f1d4e174c16c85208443114c22e802505c657dc1f341938ffe3abc2b680d703263ac4033843721b60dc411086850d1e0f0c2658ebd0b823ae43998f211d523ab404881ed2bea1dfc95f41938ada05e475c84392bfe3aea0bcc38308a201bc2b684e301ae11740128ebb07da1a4caff846d0876103c75e9349220a064c28f8ea50b4e178c337824501be02140bc426981ae11747598f87086a119a0c9c21308ba01bc178800904d2576c0c942699d760024129806f07a63abcac882691d5a582c3c042698d2615b406b845d24a21ecc3dc8869103a17fc23685c11f863e1a0c9ce390326476a0fec459004a0b8c00495f683cf035c7538eb1046a290c3cc881d00363a8c19c90da833f0b8c907418181d6064c92c40f58f3246c43ff873b0786001c03c40b7851217ba057cebb08423a92052c1f716e501ee01282c7059e57dc7554045a3162712012c0a51d6a035c02284391d7200940cf8e38804b02bc758927f004a3a9c0528eb5008a) (q (ReplayFast.packedGroup 6 0x3a8c75083bf02520a820cec6031d7903fe05180fe8247480c97889c481db1dcc3f28326814700c40ce8ebd060a1784051819d1d7a0bb475382ef1d5a0ba47548e2f0146067475e82ed1d4e01940918ea105de3ab41748ea9067a08e41718eab0c9e03b406e808f035204340188791240647ac8d691e7054e072421e860703e90c16051819d1d7a0bb475382e91d5208e41718eab0c9e0bbc75680dd02463a8409381250352170420e8eb10652490c136419d8146067475582e105ba0b7c7568ea91d4e0c143c8833f0b820c844e2433f860a1e44051819d1d560b7c75382e11d5a0b74754833f1d620c84459433f8146037401883cc860b048c75080a3033a3aac1708ead05ba3aa419e82df1d4e08e407680dd0352043401891eb235a0a9c0e486070c1607d6288840d1d65067605180dd024e0494018819d1d4e07d475882a181e20f320fac10d02463a84051819d1d4e0bac75682e51d520cf4076864f011e06a40fa8e3900c211143a991b7039214443f182f106b2406c384870b1d6a0db48838eb883eb028c0ce8ea705d6006c85d419d833a10ec3af84450c9a3ad475b8eb10b820f3c1eb8eaf1c723aec34682b92bfa1d0a0cec0650c9e03b40918ea1011e06a490f87b7033a3ab40fa8e3900363a8c92882678d1a3aea0fac0ed02463a8404781a90146037401881f51d62174c85641f5879a17043a6419d8c9e41fc75d40ed8146037406481231d4206a40118029016202f40fa81e903e63ae47518ead0f02006c1758ebd1c723a9c07691831d6103b601280b78a7a3aea051c0230052009405b8ea701da037c070819d1d7a0c1475982a11d46041c2128eab0146099c75d40a38052008c01280ed01be0a847519029033a3af42128eab087603840518ead016e3a9c0918ea1011e0cfc72842a1860a3acc0ce8ebd0052008c01280ed01be038405b833f0542111c21d83970c9a1cb475c8eb51d56167430395dd2a024a2c244909a8543048c75081e9067e067475e80290046009407680df01c202dc7538065011e06a4017921f108a0a847eb85470cad0cfe0ce8ebd016e1e8475342a18e120a82182c19d1d7a00a4011802501da037c07080b71d4e048c75081a908820c1475885d3067e3a8c0f48fa8867f0384197c01b230638e2182c2a10e12067475e8441004a03b40518ead016e3a9c0938125035200c41e685c10dca1b242ce8ebb2b86195443e92030ec609b2150c02501460c120cec02501463ab41b180290046009407680df01c2028c75680b71d4e01940918ea1011e049c09281a9006200bc38b871b0d923ae40fa81171d6610fc83c85130eae1ebc404819d055a3aa47eb85c10cfa1a148a482f91d550676303859d0f95045e30b87b481db02dc75380ed022e3aa4219806502463a8404781a9033a3ac422b845108b23ae47598ebd03ea144c3a3860b0eae1cec40482a0833b02dc75380ed022e3aa411c843300ca048c750808f03520434707819d1d7a116c22a8eb91d6607d428983750ea6479c3ab9189236e478c40485d10baa27ec47483f7067e134430490fc833b08e421981231d4206a452185d30f323f5c3ff81f5065e3ae41ba84531d6503b60518ead016e048c09380d704563ad422684490a5a067471c80ed01d63aac236c3691d45067675080d71d6a1124759844d1d72144c2258ebd0bde006c7518ea701ae3ad42258eb10ba62e0410c84751b6d045e21980b71d4e048c75081a9022e07d40f48eb91d46116c22b801b1d7a3ac491d8e38822f10cc05b8ea700ca048c750808f0352487c3ab88451012071475e819d08a211247588eb508da181c08b8eba88db00bc156432f88660f0a0cec1231d42023c0d48433016e3a9c03287571012071401782ad1d663af4219808f035201943ab880923ce47fc8f186070542144c75c84571d62174c0ce42a188660fdc1ba83731d623abc1e983d11c7211b493641c5886600bc22c845b08aa3ac475c8eb30a260dd439940a3816e3a9c03281231d42023c0d4810d005e07cc0e2822b0a9646dc051843308b2116c22a87571d623ae475988090a2627ec1ba833d0a8e0fda051c54b236e071411581231d4207cc05b8ea7011e049c09281a9005e009405185c1083a3ac41948ea9055a0a84303861b1d723acc22185132bd90ca60f981a9021a00c411c833d1fae3a340e4843d0f22144475991eb081a181c15342a1855a186430d86c90a561f3a051c0290046009406f854b236e071411581231d4207cc05b8ea7024e04940868031005e122c3dc80a31d661ec415691171d52144492a40a3806207143dc85a71d6208ac0918ea1011e06a40f980b71d4e019409281270052008c01280df09161d5c404921f2496152c3f191b7021a00bc1ba876f055a1a0c75487090e2a08e419e835d05421b2405181c9065e0ca42c4862f0a291dbe03280250c0e0fdc28887cf0d9218643b747cf8e2a158a3dcc1c50456048c750808f035207cc05b8ea700ca00c409281270052008c01280df09161d5c404854b236e04340178eb90f723acc28989fb067a3aa415686070f970fdc1ba85e08f733a843d887b58a4e10323d8c0650c0e186c3b7d4bb1d51122e2458eb9088617862d38eb0891700942d38eb1086e3ad4245843d1d65122e2f08483091650c432d85608a97071411581231d4207cc05b8ea700ca) (ReplayFast.packedGroup 6 0x72630d8f48838b193c0518e9f03f2001475884d50352174c07641618c9e028c74f81a903f22dca076c7551f420f2205bc0051d62028c74f80630352023c0f881c91d56071432785c1016e49c475c40b784d23af405b8ead0e36072475580ed004a0d8a05bc1c91d5602dc75380a31d3e0cb40b041c984d23af405b8ea701463a7c0f881a900520094171822b039257dc5b98e38839309a475e80a31d3e07c404780051d62018c0d4843308aa116c3ab8eb31d721ffc1ba84d5078107160518e9f016e3a9c1928eab01da02dc75380051d62028c74f8023005200940b08ead038a10cc21b888701be40a471c88a31d45071675581611d5a193c1348ebd01463a7c0f8808f000a3ac40d4810d004a47f426a84cf1d723adc79094ed0d4d0586076864f04d23af405b8ea701463a7c0f8808f000a3ac403181a9004600a4017802503921d3c90f88b502c2200c3f284d51d523ae40e282ad01be181c30d8eb306ea0fdc288949b0e120d6a0e4c0051d62028c74f802300520094219843701be3ad408190291c723f8475140ed8c9e09a475e80b71d4e028c74f81f1000a3ac40868031004a037417782e91d5a3aa4196833d01da05840e48443087a144475c8eb3081a19cc2b14269816e3a9c0518e9f03e2001475881a90ba6111413b82bd1d56193c135832d04d23ab215ec27701ba001475880b71d4e174c0518e9f03e2043401282dd05c23aa4756823913ee0cf419683c5099e22cc1358eb91d6e1e4406b91ad1d6a41dc0e44277800a3ac405b8ea70ba6028c74f8277064a039a13bc0a31d3e02dc753832504d70014758844501463a7c0f881a9011e018c3ab87ff243e462c05b8ea70ba609ca073c0051d62028c74f810d004600a401280e101ae037c75a844d08923ae415e8eb2816f00bc05b80e70c9e3aac0cec2df0505039e05b80e701463a7c0ce82e505d63aa4756832302c1067605b956281cf0014758802f088a3af41768282816f00bc07382eb04f606e40518005016e09ac75a81b901ce0bac0ce80a31d3e07c404780051d62018c0d4810d004600a4012844f2a56037c751873d02061cec71c91bd10a205f4221879b0e363ae2135c26b1d5606e407382eb033a028c74f81f1011e00147588063035210dc90f87b71d761a4c17c426b8372039c175819d01463a7c0f8808f000a3ac40d4802f04d63ad484a888b04b20a247528ebd06ae38e2135c1b9000a028c0118029004a04240cf80b6833b0014051822b016d05860518e9f011e07c40d4806308d1039e75681b9000a3ac40518e9f004600a401280b705da039c219843701be3ad4814810902063a8c7558e3901e305f43c140e7814600140dc80b705da08ac2e08e9f03e2023c75880630352043490f87570ea61f943ff912301fe19fc75c845b07860dd475980e70e121e2a073c35d2be102dea8b959b0bd61b0c0964005800a02dc07f8eac816f028c74f806302c2039c0ce8ea701e23a840f881a9011e3aec2f38ebd016e09dc2f485c1004600a401295c304d50a6e2258eb484d70d8c384871d0caa115c3f480df01c21d5a078c129025603c2102c0a3064a3a7a05bc00501463a7c10280b684d30b841738eab1d52193c7eb420582c2039c0518e9f00c600bc2f390951fa609ec75e8ebb1d563aa4175868d0c9e3ab40fb909d03eb1edc7f8419d81463a7c192800482c300140518e9f0fbe058471c843301463a7c0118029004a583406f82ef1d7a0f5cb08416181463a7c0c18161016a49b20b0c00501463a7c0b08eb5033a02da0b0c433021a02f40518e9f0e7646f40b08071000a00941ea8eb71d76133475c81931d5607d424391b30ab615840d78ff3221a552c27284eb15c907d63a187b70e7646c405a843301ce07d475385e713bd07d607385c1000a028c74f8023004a0cb47468ead20423aa20c9c0a31d3e008c01480250325039e01880e70799064e3c681091d5a4a7c1968ea681cf00140518e9f005e037414180b7864a3a9a002c0a31d3e018c0d4810d000a10cc22b84510896116475c8eb31d6a3af40fc809301ae1d5c8fe881d099a3adc1e88eaf1d761a2c51b4005814602dc8918741032638e40028ea701ce3aac0d3818507a20ae475741a78c9e49b20cec43b0339039e01280e705be0e5c0ce4005832638e405b91230e821d9c8c581a90246001475580b501cd064e05b8769103a00a400d83d707a60f647518eb51d5e3adc2b6826903263aac07381fd145d00160d4800500ed048e14d8005800a09aa05bc0a31d3e00c401281a71d5a048c05880bd03f207ac0f88eb91d463a8400d8129025638e40fa8ea7079a081420e9029016e3af2102c0e71d5606a40188025079a170420e82711d7a1e64347881d0fd211ac32a85652489048e0518e9f021a057c0918926834f028c74f81a9021a00c401181f702be0f342e081231c7206140be83d107aa3a8c7578eb51d76273c01f80d701ce069c7558ea70d26179c4b386a31309069e09891c28247006c1ec82051d45039e0518e9f00c606a40868031034e0b8c16f82e105ba3af47538ead1d5207dc048812323ce035c75a83d51d7617244e2918b07ae1d9c71c818501cd0a868cc89c4834f028c74f81a9021a008c014802501be57dc07081051c723a8c0be81eb02be3ec48918001034d07d60518e9f006207e40f581f11d72))) (q (ReplayFast.packedGroup 6 0x55475b81af0ad229ca011c109033d001e71c80b5017a02fc0118009004a001c17192b2804701b4b0740079d4638e475580231d4e00a471c800701e100a67518e39000e00a40128433008b1c6c2b04029804a43b2011c0b5017a02fc5b9400785da0bbc7538fe11d59001601880051d6202dc75081290256001c2198445088610f421b8ebd1d723acc75a8523081a101430b86c90e2a11e459b4007808a039c75c80af1d7a034c07f807501463a7c0d4810d000e3a8c0f5826a800f01140578ebd01a6039c75c80ff00ea001c75380051d62028c74f80630352008c014801b2a4a38e4755931301da1ff43ff918b0e8a048c0ab926c81db001475880af1d7a039c75c801b1c72028c74f81a900c601d402280ff01a64c4c47488e31d6502be02280e71d72001475880071d4e174c07f807501463a7c0d480ed03d60cbc751404580ea001c75380051d62028c74f81a9015e01140ad8ebd0ba647dc75682e105ce3aac7548fa51d1a3ad43cc87ff210e5704759855d1d5d011606e8075000e3a9c0738eb9000a3ac40518e9f021a02c406b864f1d6a3aac0c982e305ba059c75e8ea90ece174c022415b80ea001c75380a31d3e06a408682ef05d23ab475481f7065a4aa2057c075000e3a9c0738eb9016e3a840518e9f035204342918eb3012602bc0ad8ebd05de3ab40fb928e82b702bc05b8ea101ce3ae42918eb30a2201d40038ea7000a3ac40518e9f0352174c8fb90971d5a182c1738ea8815f037403a80e71d72028c74f810d0162035c3278eb51d56064c17182dd02ce3af47548761100602ba03ac0071d4e039c75c80051d62028c74f8025099e3adc03a80d70c9e03fc75a8eab01ba15e40c982e305ba156c75e8ea90ba627147a080ae80eb001475880a31d3e133c75b80071d4e039c75c81a900ea07ac0fb8ea31d5a006c0b28e3923063af203ac0a31d3e001c753832502ba3ab40028eb101463a7c2678eb701ce3ae40d4810d00ea056c75e80d302ca1f9c7d8415d800a3ac40518e9f000e3a9c196807502b63af4069960301463a7c0d4806323ce480c8f180071d4e00141398eb082b701d40038ea7000a3ac40518e9f00c606a42e9815b23ce478c901827282b7001475880071d4e174c31e80e71d7202dc7508031004600a4012809101260d147548eb308a6148c20680df293618742fa4075800e3a9c0738eb9016e3a840028eb10062009406e80750122024c7548eb305d2148c2068ebd0ac618742e985f5068901d60038ea701463a7c03181a923ce480c03a8ebd05d256ea03ac0051d6206a42e98270800f039c75c800705ca3aa41768ebd012206a416f8eab0c9e028c74f806305d63ab40fb8757101202bc428877f243e1f9406e810d004a01d4751826b03ee156c2b185650e12087c0ad835a815f02dc75080051d62144429188b71d6501d600382e51d5202440d482df1d56193c0518e9f00c60bac75681f70eae20241768ebd01ba039c75c80b71d4200147588075099e3adc2bd816122263acc28888b680eb006c71c800705be3aac32780a31d3e0bac75681f705ca3aa404880c901ce3ae40d4810d0ea205d496d8184800f02dc750812b025200bc102800700ea039c75c80ff000a3ac40518e9f02ba38e40e08ea3015e17041e387ff0e8a028c74f8159830649b2057c15d1c72001475880230052572c85180af20b5001e03a80e71d7203fc05b8ea1000a3ac40518e9f035200bc2678eb7000e05640e28ebd02ba38e40be8ea30af6058475980930e6a09642e0827c838b02dc750812b025200bc0e2400780ea02dc750812b025200bc0038e3902ba081675e81c58bfe0a0a0aec0051d6200bc10d827a800f001475880a31d3e01d40738eb901fe06a4017815d000e07ac0fb95d282cb116c38d908a82c3114caba415d81ce3ae405b8ea10062009404980011d6649642298523080a1d142ad840f103a4a6a003c0630eae4ab43ff80070506170444d407581ce3ae407f80b71d42001475880a31d3e018c0d480230052009475a838d089a3a8c06f81eb020638e40be8075099e3adc2bc855b0a463acc04988510e761cf203ac0051d6206a403a40ff804600a401280e101ae037c2268eb481cf02dc750812b0252001475880a31d3e00bc26a81611d4e039c175828304f617fc75e80ff0c9e3aac44582891d4a3aec71c803d0306057207fc0b71d4214bc073802f02c23a9c1758283025604a42ff80ff1d52024475e85c104f6028c74f81f9000a3ac426a80630352043401187510eae09643ff8eb511623acc0bf896f1d4503fe49c875a81cf058475380051d62008c01480251d5a03fc0e280e101ae193c75a8eab033e0b7c75e816501cd071675680051d6204340518e9f01fe19fc3b487ff238e058475381f909aa018c0d4802f23fa57840078ea907920b942e0828282c308140b08eab000a3ac40e28ebd0ba608ac0518e9f03f213540d4810d01ce26348fe422b800a3ac40518e9f021a0b741708ea91d5a0cb4150867e838b058475580a31d3e07e40028eb109aa06a408682e30456034c8fe81c5065a580475140d3805e024404980d31d5107160b08eab05c608ac0518e9f03f2001475884d503520434135416181463a7c0fc80051d6213540d4810d0c9e058471c801b1d46071475e826904d705fc3a84269805e02440498ea91d66) (q (ReplayFast.packedGroup 6 0x3a941c1804f006901260048069004a04043fc95f71d520b8475683211d1a1e444018005004a4b3c75091730a22148c75984412bde22e2006c04901ae3ad41eb800d1d560094004808505f657da042ceb1001a3aac1458ea505123a9c0128ebb001201a402480d71d6a008c75e85c914961e643ff80b508920692024c00d1d560a2475381011d76002400d8ea300d2001401280492bee10cc04280bb09f20b6416b82d11d6a3af47568ea903fa086c22d927b1d623acc75c83750ad60f0c3fd88432c2e15242a287090a261d6c75040859d760024012800d1d560124afb843305123a9c00d8ea3010a3af40fe845b1d623ae42e681ef1f51021675d8009004a003475580492bee10cc1448ea700ca0a2c752801b1d4617245259203010a479c0f78eb9089a4e6c22b8eb503ce3ada042cebb1d4e172431e8093068a3acc22885ee8093003475582891d4e3aec00d8ea3058e0b8c17082dd1d7a3ab475485c903da3f5c21d844529d100360068eb507ae003475a81030c9e002400d8ea300d200140128eb10092021475e844f01be0bb417482ef1d4e3aa47568091047207b475f843d08863acc75c9063234e3a82042ceb1001a3ad475d868d010a0f7413f4085801a3ad414395e91d4d01260818ebb001201a401285cd0b8e3a9c75e82ed241d003600d8ea3001a3a9c1158e9f03d605fc04280491d61021675d86930c9e006c7518085043e1e1c3db8ff124a204ac754408580363a8c2b6927e80930034753801b1d4608ac74f817f03d60a1c752864f1d76002403495cd00923af475682590ad63ae4042878084b310dc10f87892bfd08ae04380ec801b0014012800d1e0d05e632782f881730b2c21b85cd2bfe20648f1920321190036165864f1d76006c75181eb001a3ac421b91ca801b08ac93f800d00363a8c0f582cb00ca3aec349864f001201a493a8eb92c1a0f4c05c843b086a3af4759878102f23ab480e881a81730b2c0329084801b0b2c75d809301720034759838308a257fc40c920325e209b2115c01b1d4600942b2856b1d7208ac049808f1d663a8422985230ab508ae00d8ea30ada3adc0f582cb00ca3aec349864f07b20be4758922b0f5d086e22a82e32bed081675181ef03d2571a0eac01b1d4600142b5856d248e3ae20e2c43711bd058e00d8ea3086e116c0b140719d623a9c16580d7086657ac75e845508b63acc75c80712c063ea2038c005004a07bc0fc8ea31d3e006c0388e3911d21ffc3a2926d038305d40b641a985e23af422a8eb308b63ae41ba809300ce035c2198005004a08fc1238ea51d520b240d491e723c6585c1e041a981ba009486940179d561a4c327845908a23af47598283047e091c75280171d51067e0c98eb90872035c8518ea5007a067c22c84511d7a3acc75d868b00ee28fc3a28eaf103a11ac2b396208327115c0c9819f8012056a0c9c4571d560f341bd8eaf007e0e0c7598a3f0d263aea0adc02502b64a7a0b3c2f1211d058694287b282bb1cec8de90ef015d056e0828ea30322428c752803d020a3a8c0848eb501c200148e7876506ae3aa492c8ebd252e1d1419c8e9f103a43849308eb88257091c3c98eac81ff001401284cf1e0d03d63278005004a47fc936817502da0612078c45d0c9e5752069ce9f03ee4a4a059c5970b7902c68cf8e3880e3001401284cb02da068475b40038012193c75580d71d6a009403880e711563ac405a80b31d3e202c00184d51d724acc0368ea70b9a0c9407a82708007202c74f80090c9e3aac06b8eb5004a01c407388ab1d6202d405880b300063ae4959806d1d4e1734b0396050785000e4058e9f0012193c75580d71d6a009403880e711563ac405a800301a61cac03685cd1d4d000e3fd87ff22461d14001905e816f00243278eab01ae3ad4012807101ce22ac75880eb1d4602d41b48ead01e202dc75340f18b9a03d476440e79c72193c75580d71d6a02d4002802505c60b7c16e8ebd1d4e3aa42e48e8d0f321ffc0738eb11c4a03d41b881751d5e05b41ed818481cf38e43278eab05be3a9c1718ebd0b920b747548e8d23621cec06b8eb501ce03b40ba8079007e1f22076c005004a05b2073ce9f0c9e3aac16f8ea705c63af42e482dd1d523a348d8873b0f2a448c1708ead030603a4001c00300f1034e01280e101ae3ad4004864f1d56067c75e88ab01be3ac42248e2506ea3aca05bc0090c9e3aac06b8eb501660384012806d05be4a7c0cf92b31156112475e8eb91d623acc38585c706ea38943fe88451ebe181c3058ea9048e0ab2057ce7d1d4101d6004806f004a01d475e8023052901d603a8eb300de3a9c27c83cf1d5e00241ea844b004a02bc4558294815f3aec75385c908820dcc71c803f004a032429e8ead015e3aa416e8294815f009411c8e8d0c161e448d891eb10061cec153924d00f20cf4288818503aa3a8203acea71c720f3c75780751d7a028c05782fb1d5502be75d8e390c9e0ae42f1874281470f3c757803f1d760024225806f08ba009406f88ab251603848148eab269201dc751868d0c0e1cec3a188010f6e1cfc9288eac80eb0e0c0378009079e3abc71c802500463aac15c873b2362028c94593490c3601d2051ce39079e3abc012800900de008c75582b90e7646c417480759d523a342e085a68053001c75c84431d620f547518e3902fa) (ReplayFast.packedGroup 6 0x3471c80250012000c2e0800f1d4e01b40ad90a31d4a006c75885c71d7a008c028401b801a38e40cf829a801f000c00480250b92173475e8eb105c64bb2001c00f000601b40068e391d4e01ac74f8183064a246c4664003801a38e40368ea700d6000c74f8ead05ae0292007c00f1d7a00240068e39004a006c0228ea68037006c0078ebd0012003471c8005004a4a7c1e58eb100923ad42248eb306ea38943ff874511163a9401e806500f20704001404981ae0194300401b8012003471c802500923a9c0ad82df21463a9400d80651d6222ac0cf8eb480cb003471c803d0a7e3acc224805188423ad2024c00f1d7a00240068e39004a011616c80450ff2037c75480e71d1a46c439d80491d6211142904049801a38e4936807702ea00fc0768eaf07a20612022c2d90012003471c802501ba10cc00d85211d6222ac75a868b05ea08e4754904d046a3a9200dc00d1c7200140128003038202da007c009004a0b8c06f80250012008c75a800d1c72115475984591d6247743ff874523c6024c22d8eb90866035c0078ea700ee003471c803d0c01003e0068e39000a0094835926d1d5a586c236400d810a1704007801b001a3aaa00dc00f010a17040328eb100923af40048069000a009400d8eb5089e0f7406f8eaf05da0ba41778ea71d523ab41f08eb70fba3c1a00dc00f010a17040328eb100923af475d800900d2009421b869300e20bb406f845502c63acc40c83752b1d003e04280491d7a02d475385e50bbe009400794cf1d3d003e05a8ea71d76040475581031d6a1a4c0328eb1086e038404285c100ce006c7518069000a07ac02295ff1032206c40a91e30f6e0f0c0e283c724a2003c1ba8eaf1d5a214475980510c0a53aa022c08500923af40818eb502023aac07080cb0b8201947588ebb00363a8c01285650ad63ae405c82cd008a3ab205cc1eb086e019c05c87f510a2003c1e140b98d2647d205ac0651d623aec0818eb5086e040475580e1010a170400d8ea3059604ac05c408580ca3ac475d801b1d46021475385cd016a038408081031d563ad405c82cb086e04ae0ea8edf1f5102d60328eb11d76021475385cd00923af4004801b1d4601a401280b500e23aac01182e304363ad406f8eb3086e116c1ba8eb90786442c87040719d4e01940248ebd001201a4012812b01be113c0388eb482573aec0328eb10b9a012475e801b1d460ba41778ea91d5a3a348959250816b01947588ebb010a3a9c2e680491d7a002400d8069004a003475586931d6a113c06f82ef06d900360328eb100923af4006800900363a8c034802500460b8c10d8eb501be3acc06b843708b60dd475c83c303de15ac3fd91e30f0a206410f846702ea40cc02891ae810b012475e800d1e0901960248ebd03fa3aac03281031d6a006cb058ea280f700d41bd8383010a3aba032c0491d7a07f475584591d76002400d8ea300d2009406f82c705da0ba41778ea71d523ab411c80650b8209b490187b324a21a4c3e6406580363a8c0248ebd05de3ab40f682e91d5202440fe8eab1d760bb47538065058e193c1eb8eb50d2649443d78851086a3acc1c185a68093003475d800900d2001402485c10b92171c7538eb121563aa41eb8eb501ae10ec345807b1d4a013c11f803506de0dec1c18eaf2b623aca03dcebb0092171c75885c91d4e1704006807b01922dd413e407b9d76003402485c10b8e3ac41eb8eb50d1610ec06b85c91d4e42ac75482d50012006c751802507a60f647578eb70ada11ac1fa881b08a21edc94f8eab05660bda024c07b1d6a01247588445001a0f74757837107861ff48c5812b1d4e040c03480252bd23aac05a8e8d1d5102d63fc82dd016904ae095800d21563aa48e791ab1d563a941598ba8825701247588445001a01ec75a83dd1d5e0dc41e191e300ce18f400d8ea3000a00942f7812b02e63a7c4458fd322f607ac7558ea91d5a193caf0412b8c7a01242f7800d00f63ad41ee942d1fa63aec006807b1d6a0f74ac88103001200945d3929f05be02d623b830880f701ec75b80491d623aecae68eab0d16035c00d8ea307be3abc0e2826f23c63ae440c8221010901ee05a834500923ac475d868b01ae1114033800900363a8c86d8819103a478c1e183c706ea132c2678eb31d723a7c102845300f61d5a05ac0491d623aecae68eab02021a2c06b84450c7a002400d8ea3004a17bc94f80b51d5e0f7c75b90db1032478c1e183c706ea132c2138eb2816b0124758863d0bde3aec00480252b9a3aac080929f0d16035c00d8ea3038a09bc8f18eb91032114c042ca371d65012602483cb00923aec2258eb50d16006c75184571d7215ac0428dd707b21612042c63d0092112c34f4049801200940248ea7010a3aac080929e810b00340248ea70496006c75180851d5a07b41eb8eb508763aec34682f10c7a003475a86a3124a248c80d4085801a0bac13d40499d76002403d801b1d46012475c81ef016a3ab40958eab0c9e1a3404292508257012475c801b1d4607bc223800900f601a401281010ff23aa47eb80d70f9902d62238ebb0012006c75180252bc63aac17095f680933aec004807b00363a8c0128049017a07b40f48ead1d42570caef40499d76002403d80491d56193c3468179010b01940048069000a1ecc3d792030e8e09b45258eb30466)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc070800500263aac1668ead02ba49b2009c00f1d4e00040328e9f0006004c75485430c01004e0098ead001e3a9c0328e9f001a38e40058ea302fa000c0708005048e39f47509281006e00f4752828504bd004e00181091d6a003c75380651d3e003471c800b1d4605f400080bf0176038416d82f31d7a496439d80131ce5003e000800505ae3ab405780651d3e000c0068e3900163a8c0be80e10361002e0008003020a3aac1668ead05923aa41678ebd05963a9c05f80651d3e001c758800b0e76585407f84d51d6e059475c400b8006003471c80651d3e03840ac400780020b2475482cf1d7a0b2c3b88ea68003019474f800301c2003471c8001017a001c00b9028800f0004006801b0006042c0038eb31d46002c75880651d3e032471c800f1d4e01d424380a300523af2003c0651d3e0034220843f000d003e0328e9f001a38e40be801b1d5600040058eb1000603840128ea5047e409c75d8ebd02c2003a012c0651d3e003471c817d00363aac00180e101ed006e00080bd00ca3a7c00180e1001a38e40848eb5002f583c0058eb1001a38e421c843b1d723af42f38192801f000c07083788017019474f8003001a10dc22284431d6a40a4003cebd000e3ae2000c0651d3e003471c81830016019474f81f11d4200040028e7c801700040078ea7002e002c755800301c2003471c8061237200dc01f803d00363aba00bc005011e02ba007c00d1c72019474f81830002003c39d91bd00ca3a7c002931f015d003e00180e1001a575a005c0651d3e000c0828ea303d603840068e3900c24972000c0651d3e000c070800d1c723ab40fb80011d560414751817d001617cc753400b80ca3a7c0068e390006000475581051d4605f475680e111163a9401e917924b2002c4364001800603840068e3900c2019474f8ead03ee00048f3920310a21cec0078ea7065a048a007c0651d3e3ab40fb800d1c72018400180e10002214439d800f1d5e005c01b803d00373a9411f800301920314061800d1c72001414185c1006a53ac1bd8eb3236a3ac200bc0651d3e3ab40fb800d1c72018400180e100024762007c00d1c7200fc00740019d5a019474f8003018a003471c80050122024c000800b1d523acc00b8ea504822654757800f0e7646f40c180e8801f000c070800d1c720014012805124b240a400740179d5a003471c80651d3e060c0068e390016019474f81f700060384191815f232a498a00ac23f06fd000e0068e39000a0094001801b1d62005c75a8071002a115c22c8eb91d7a07bc0fc8ea31d3e01240228eb70ace070a024c07100363ac400a84571d7207e474f8005004a070200ac071002e3ad400d8eb100de00547538003001a38e401280651d3e07dc0f881f91d5a3a8475c9021012e1e047548ebd0d1e01dc0248fe680ef006c75880151d4e01c40328e9f03ee3ab4012806f20423aa403b873b236224aa03bc00d1c72069c001407180f63aa404c807100363ac40378003002a3a9c165800d1c72193c030802500ee479c0498eb308a2037c1748ebd010a17040984085802a3a9c3d0834480f701c400180151d4e0b2c0068e390c9e018404891e700ef003471c8003002e3ad48ff80511d5e006c75883d101e9014601f9092802f01c400d8eb100de000c00a8ea70596003471c864f00c2009422580770012037c1748ea90122005c8f391ff00a1005e03b801b1d6201bc22580250012037c1778ead05d23aa400a8ea703e607b400b8ea11d4643e48c995d880ef3af400d8eb10006003471c864f07aa03d475d87b306f101c600d8eb100de000c00a8ea70596003471c864f004a10cc032807701a6061475690211d5201c475a807b1d7a0f3c757803f24b21cec75d91b10b923a3203dc07b1d72000c00a8ea70596193c0068e3900ca01dc0698ead00363ac403780090f0101ee00180151d4e0b2c327800d1c72019403b80d31d5a006c758806f004a10e4223843f1d6a3af475982ef239901de00d8eb125de01c60068e39017a006c7588003002a3a9c21a8eb301e23f0a032c005004a05ca028c2b90f91006e002802500a202f40b9801a80a30054753960300060b2c0068e390c9e1482024c005004a05d40ab9618808b06840b6401b80060054753800d0161005e00a83211d4d005600b82ed1d7a000c00a8eb50d1e10ec1728ea901220bac75682c7019e01b4327800d1c72001401280451d4a08fcae88eb100363ae40c985c102e63a7c0fb86508037003471c8061000a07ec4db8851006e205403d4015802e000c1768ebd04ce0b1c1768ebd05ca3aa41758ead00920374327801b002a1ebc7f840158122193c0068e3900c2009490387eb10022144afa865303f607cc751870906a23ae4750857d0abe0a9c59b8511002a4934759401b85da3af41728ea9001a38e432784451d620f3c00d4049801a38e432786070c163acc83d8eaf007e01dc3a187b704ce3fc2022c03d05660a9200dceaf057207d43a14017802e006c7584017802e3ad403680250896002406f401b802e3ad40368ebb0006193c0068e39004a002406f844f1d7a178cae4401780da000c17880251d76002406f801b002e3ac4ae681a90505006e75d801b07963ac200dc5c1001a38e400195cd1d7a11543368eb323ba1ff43db94590e51000e75580031d75003eb0d8ea28007) (q (ReplayFast.packedGroup 6 0x161636786d3178115f68128e9b251115ee1d790588af3094cad3456d8a063e8a25cc11f09720b1a2b5c56b03b607647aa456b8002075c7714569837e383204bc09725c9159e2a092b48ac7028400043638e3a0d8a2afc29f00dd15760fe813f0685152e78990c7082a43022a4c08f23ad147e28f845329cd0e4e0df946686e31d843f8839286531b4419440af86e2111203bc0af00ed1116033844523c9151e18a84c089471294251803482b73b0c0ad8ec508323f222a2c71f0ac5150e27384f117d914fe09091148a7b161c101857e8a43165c1cb81c080071c842c080030afd145688a95ad0b79144e10b8b648a171bf43818d2489fb357c6ee8db109ca363227cc18302f639320c6cf31031a3962274c45512f5135e04c923689a3167c2d0831489970c947dd448b8916132c55584e71539132e27484f51975122e54d8c9d09de32aa240d0d90d1a429a236ce011c1217dc6fa446b985a0ccc54944698e3e549439041ef977a2f1c2788bb683d707bc0f544678122023477d445188fe1a9c21680fb00ad111e9ec81e48887062486684be80af10b402b8428888311046a3863b18c1110631c8637188d10e6a3b8c610c5e37b2133c2671d26140c20380b9248110de22a8a1c886b0ffc11e443389420522213d53b0d863dc2212c3a302d910862819022883b140c80544138c623f021fec63102ad001e24981bf0e06001c7b5856902010fd6232869a879319649bf43c789e246921e2c58911210f0e1d280b28783115420243bfa5fe2a1c09a8b7a872f19bc11e4395930e41721c1cb45027e31da05bc0b7027e2b621bdc37b026a55aa1bdcae5027e29821bcc33716190dbe1b78b5d0272294a1b7c13f026a2ac21aec3a500150d6e5b1813f1a010d6666e862b19d50d5e3b2828305da03521aac9a10a490d0e8cd831c867f081c49f4339892e150426c432f869e1c42196c34f11090ca636986cd19790c9ea4e86df19e90c7e50c8dd0862b05140a38034860b18dc9d34003820e000a17ec6d727250be61fe9586857f18bc15f42f78c6249aa17ac6fd28f10b4616889e4859b036416642f38bce0d5210dc09b04350b962ce950085c318e49e342df80d2142a16ec63726c90b6637f848085ab18e48f442d19c9251d2166c35f28950b2619a94b2808327fc3ae8040858f01648b2405b8292053402d9008858b088c1b641f780c607dc90f42bd85d2186c47e42b988f250e2125c58b0bf2139c12542a7871e13c47e742a5a85603d20d4c1a9068d0a862c581790bee4c84062429b8b16164c3f742898c864642143c8970fa24172102cf9104090a16183955e84ff14e413ec34f2375092e125904884f70fb489883ea84ef18cc497427390f64dea138c9ad1e9503c631980f084df26f418f84be84db061c0ca8f9a84d70e6425e4269837e510a133d00920f63a4a12cc635111d000e227800284974c842d6423986d6160a11ac2270b0508ae117858684430ebc481421f8aa615448a4871b1cf208bc1b64205a02611ecad383a50b36097c02a843083fb04fc25a41f984aa26ca0fac5af239206920f9c33519c907be0f78dfd0c96380a0f7c6410c8637e20f5ce011c1218fc70341e98aae14a429282070d7e1c92021c0430a51079e0ea80df0aae54e20eac5550775074e05090f305890716335823c824b049418a41c38b2e404a0e0c6250c3e0ba434041b1aac21a9a0d4c0912415069e2ee9114834b0c3418e41a185d60a0a0a1c2390285067e27e86fa83330d3c61b41939fa618820c2c00d0d863ce20bec4f3027205f409c849482fb1ae47b5417989ca003a0b6c49d07fe551c261400b8b2e0034059890b0482015400541658dca154433a871c82c722fc3e9883929060d0a0b0cf791eea3cdc72a8f571fc23d8a0afc1cd03a60824292415d9d02104c73f415b9d863efa0acca5d027e04d456f40f981f202aa0abc70310f504c6372872080f316ac03c8f2d072904ae22484048247024c76b410b853e0192082c60f22c60d02080cf1d22d102a602980a881ff28646f040f787fe1cba07ac4f112ed03c6232869481db18ac8ad40e98cb61c7a073c2fd1b01035ea9a93bf1dc20784a1440d38cbe0662062c38f138d030e2ca943a817f1ab43548f6a817b016402781b2817710c4216837d081902e60188021029102de09c813516dd02be4f080af09ea13dc6ac406d813601b41769366816b026c2299050815f27840578da0816311e421840af93c213cc6b040a5814a3cd40c68e5c814b05ec0c18e52814714c46d940859b2614e46db407b9b7236546e7407780ee2c2c57284e515e901de03b946f15b501de278927c802b01b400a4075861a18ac12a9557053e47a40ed831c80e318ec7f4406f8c7602849b140658c525052028c6b70b120ebc7b884c30093094c9d840458d7a3c3201bc63d01a900a67188a00804b18d4383401ba0e60cb47ea4017853e4b0a009c4e7001f12441c784ae801b0ffc312400b814e032407e913f0559001e38094b4800b397c0c381971c8d000e17790608003019474f80050fbe003c75380651d3e0004001800711163a942a18ea906023f4a003c00f1d4e019474f800d1c72002c751817d000202fc00180e11d56042c16782c9000e3af47548eb10eca135c2e085e51d66073c76595e4800b019474f800d1c72002c751817d0002) (ReplayFast.packedGroup 6 0x1c0c37f8d1c92c30534000495d8142251e09f800092571ac42574925827e4d42491c9251245249e25181cb0a55248e640892316a92496492862f124d24964928c18924f246448d8925967a248e186855c92370a7c85a86b5145124661c193509227002418186a70d420db416286648c9f1c0c37f8c3486ab1b0c2a683550c9d0e7e1cf85b691fb0354231867108091e263c48551000522c646f88b091eb0ea427d80090b7e23d425e48f99eee16fc47ac49f11d3128445e48bb91760bf2471c3a9010e140c3a585990b6d0c6624884e7063242d42c4931491bf18a431a8c6491ab18a43198d4a919b1bf437f8dfa91931bf437f8e04917b4efc12e803491471d0445148b9845a06da45bc0d9018e0c2245ac50f04f50fb628783ec91672eb43178c0c916337dc3178c669157032406e848c9153116c11c48a3862a54b2434c54f0b050ed600e83b510d21f96a8980090b6e1b0c35e87e4913713c42738d30912707843b185b68fd31fa4443c5a70d3d151e1d485030a8d22166b984eb1ac521fe9a28b7090fb029c91494c490db4ba402a8fc3085521ae31d93508a8f544c00485b70d86166c2a34869801216fc2dc83b50ec5219e1d790152a752146a0e8560908f066c29344838012544c1d7857b0b6e166c18a4473890611cc06f4819a7062064228484594b62b2c0508a8c908705ac02583ec906b121428493a31e3644c422b857e90671c0c85a481da5920e8c40dcfc327c210c240cc63d13211f362818ff30f9a402240bc4910a7248743cf88ef025e055446a48158fea015a405c891105e170c85044df8a721bf4043934b10f6496c109882d08ba06d426f93a2900f13c45f148058bf22ff42788be4900708b4a5246918e061a421c6c38d06d9200628193a28ff31fe486747ff97de17e45f8424f849e188a3fec4ff1fd91fc600487f08ff71274aa347f988a61274866852a8fef00243a3955d01bd1fd6063944c8fe7196434f47f18e8e1a9a026c3ab07da0134262448988ee122406f47ebaa3e22fa2a1c5430fd51fbe6ad8d6a8fd72f742758be08fd30fac9a391ae8763127c3a08315076213123f3d2d5097d1f9616384c28fc70f2c2f744df8772055426f47c9893a1f223efc20f01bd08ae2a987430456037a3eec7dd1b3e13bc58447dd89ee13ac57941d38c76074a3c4c509044a1d0c3c447cf8d8617b23e6c39906290dd61ba84448f9719dc33a80de8f934ee494e46878a721a1a3dcc63328b91a1e4c5868710f51ede37e86ff1bdd1a4637f8d128d0f1a4434393fc8687124409f834309611ed61c587b388ca23ea0b1c34f2a3a14d40df81628f6311fc2c347af89c6543a3cdc34f21d21f44442852f0f3641723d0c53523751e6e0dc90ce8f33075c4494797837e225c3e888928f230a7c3c840e981d20d7c1b0865b0f2a0d94044424d8cb609340744795860e457220ac58d0c721f543eb88590f5621d42d882d5082a184a3c8c3f3092e06fc993851c844b154c112467f853e40f2126c24d0cfd1e3612a81a48f170c0417d80de8f13556406f400380061c723c3cff30a9a016e955805a88d30da4234415d82ba390c20884191c811e16004875a8f07154c33e87228f031c8485b871e8eff3a640c18fd48eef0ffc0e24771860e1dc23b9c69d0e451dc63a38751292912e607d80aa8033006425c44d78032135a04bc019012d128e00c84a28007006400145478032151a268c01909a10b1e00c82c688d30064234431580320c5210fc019043d079e00c81e6836300640d8476f80324e0205ac0190169034e00c80d28ed300648e6437f80320dfa3b3c0191329008e00c802281130064044476380323b823b0c0192a711d7e00c91588ebb006484c4665803219923adc0192a451d5600c952e8ea700647474751803239e206bc01901ad1d3e00c94ea88e30064238474d80324a2a0f0c01903c10e3600c838c8e8f00648a4474580323e2206fc01901bd1d0e00c90ec806b006401a47418032439a39fc0191add0b9e2a68f4481ef196c1ff80f71c96093c35e82e701d11cf62c586db292d1cee14f86528e6b006437281652a710a9e1c782a70d561ab491089c6860b0c14962473385aa3e5c3cb472f85321882126c2e7049e0eec126467f8e5e19fc48244d38032196c34f803b1e9e134c30f878d0d7a03a2253c02f094d1cb6aa2910503890eee35f94e70a3e0eea395c0ad0ac51ca62ce866b0c4d1c2e9aa831c8def02b40b5805309851a56056816b00aa02ca347c13f0e711a2e1ff8e670a5112b600c84ac818b0314990800e8cff167c4fa4037853200da337c66b127119b638f86bd1c95197e81680f08caf0ffc7a28529094a073232ac54d0b01194e37281310e3a0d2c31e83410d6e183a2f2c70122010e761ce84bc82bb057471f40198032179437d40198ca600647b3465380321ddc47a46518dca193e2a6871c8c9b1aa4358873880d312447b5401980d2006230ed22d01e214bc30bc63d0e39182641b916680d31424034406b8922488a034c06b00d208b40da460584a638c2301c51108091806380888e8beb0e2c80445f38c621c1c35785b08bd318bc77f42a78c6e0a9a2f3c6370b16550a2f2c50d0a0e1bda265c4cb20ad178e314863f0d290a6e2c8829a8bc3162c2fb85ac8bbf12747f145d590aa217c3e887ad0f8a01d22dec555219d))) (q (ReplayFast.packedGroup 6 0x32a45ab813f1e8632e2305c45d0c1617f43a78479066a33846668cdb05d632ca3a7c987107a13ec30585fd00fa31743a7889721d2117419a896b19c2336c659838b0c8240249fb8cc0907b261c30585fd00fa426c133833519c233346488cdb107a33024c3c60b0bfa01f462e874f066a22166518b51110a0eac659460b8c1601f43a78c5d08ba11e43dbc33519a633cc65c88b52a11182e03e874f0f6e52c419a8c5d115a204c44b90e908ba30ac66e8b57192e33ac6798255014201bc20f860b07e61c34663852f04cd1ede37787b692eb18a44ba474388ea121c3ad87350aa64adc3a149198bfa4f2a45accd309d632e23dbc07d26561d3c03e8677066a1fbc5ab83ab197119de03e87b686c7113422783628bdf0cd46518cdb16a232cc37f83ab89224d3a175c64127f9000e27d80090dca000c2a987430cee4adc17583ab0bde1b0c1e78f76915311e42a68266910b328c2738cb2908f1b443698cb2900b1bfca1a47ff836e046c0da47f18616320a133ce930892099a3f7cca90bfa328a3dbc62b28691d3e03e88c90bfa1eda165c2cb1c451b161d18430875717bc94885ed079e52ba18ac3ab00b21312135c503097e140c1358314825b1b0c36286bd025a0834105872088ef1b4c3678cd8871b13c42758d5c843f139c6584111910a13c46d140bd967e0a5203ec07d022222a40048303043e02f478682850d4e039c35e875b071a1d8210fc4770cce1a8a05ec0bd140204464548111285e087a088c0bd00fa1d3c48c811109d61ffa3a7cf0d0752166c4fd85be822302f403e881d022101f6454942f043e01f20eececf0b9a025e71e81dd1db23f6a03ec7ef115201f4a178009050a1d6c05e814d0e9e035c18180e7130e0db410181ff012e545c3b047ef80fa02f4403874e8fd31c0c37f8bcc8e9f094419a8bb717362f0c5dc86ff0c5e0c6211ad3710fdd01f605e8a0100f9087e24280090d4e4dac3a3821f046901f605e807d10062542128c6cf132101f605e807d100a044203ec0bd11521ba423d937f25c250bc87d830700fa143c45a93a10fd101f6454847b017a53eca1792e104c21fc418383610446015c7e1807d014e10c405d855704a205a60e58169042109460a892b90e9e0944423407d874e01f41f344f5954213d46504085810a14d46cd4a2f89264712491d34920f60fa2454c0bd12461214353936b11524922512c6a707c225ba500c80712a127fe19b8acc92a30cd419b8950903b11ec40e49fb876a097a088c3351a8604445cd49f7999e13c465249df966218b459c49cf866a137a43ec05510f9201e043896e900b201440389189247248c18180bd050a3ecc353844f0d06538c06c8987860625bc1b68087046125be1818297052a19ec17686a0924702f4690833517922f045e18bb31fbe2e6a48ccbfd17f5244e63e84eb18f11f3e2f793490f9d21a666b84f119591f3e29286bf0f9d1c3e11388688d6b255c54c44df89be30943158c2889bf18bc31c8cda87db0e3c47d42dd8d6a16c205ec0bd1f5a094c481838b00120b4498b93f507da3ecc181863d0d4e4bdc22e8d2105ba274c19a84df16910b7619a8d2112de0b7426fc4f112450b7660e88fb191102f619a80bd05ba24646a183ed09be27145ad44df8e1e2d3c36686ef066e294428184df169502f619a80bc8dd70f2c2ad40bd87da27141f682dd12321bac18180bd27951c3e1818009090a13ec957853d2a321a8c11789868dd71bac1818337017a2a02375c9ad1a861bac1818337154e02f60438503122604f414a8275144a02f413146eb84aa225442d903b07161c1c3e288970fa21eac03a88ad102621ec45f83030dd21bac19b8c75014201bc4e7834b13be265c38783f3218a332c4f0c5032011277e31e860b26bd273e4898a9685bb0b7493c83ed138a0b749bb82dd12324dd419a94a7183a3224653806f053e31da4e3d3cb12bb0c0c09e42dd92ba246419a8b4716a22d5459e825505b9257619a83ed12ba271633089e51282083c004830306be26de24486a292bb24646a183ed136e0c0c4ae49b78dde26544d6c6fd0dfe33ba4cac13f111e4d3c8a5939492bb094c09f8337027a0a5c54c814d12ae483400049199f220fb61f693f5262e240c7d6816b034e210c19a8b2d176e25745da43ed87da210c317833517850fb61f68843866a2e6a088c1111785206611692ae87db0cd41f68bc30dde044695d86ff111e208c42c826102222edc2818663165a2efc5da87f784aa02847744663a2a2210a088c66316562d440888b468cc72efc5da838f03f90fb619a8bc300120b443fb937f0c7a1ba444b886f1232198c245937f0c7a2f0c00482d10fee225c43789190cc62edc9e083ed10321ad49a743eda6fe18f45e1800905a21fdc44b886f12322edc447882307da0e2c0fe43eda6fe18f45e1800905a21fdc44b886f1232198c23d86e9132a10ac87283ec9233265496447f78dfa1bfc6084663a6fe198c97083070fee088ca4986e9176e07bc5e186ff26fe18f44d6838b123624624d6cbc30dfe225c437937f0c7a11ec214899587de265c308829f18fd264636886d31969263619b8aa493170cd465243558d7a0d524c3c66301bd0cfe2a6833f0e4125fe0508f0092f70cd44b9c3371551194e14f852f0ca525be61188fb191d25ae6128cdb16a2324437f88fa92cf) (q (ReplayFast.packedGroup 6 0x13c415240798e06040201ec03d00f1048e033812281db1bfc07641178712045a33bc63b27c5194eac1875c86b30d64318862919b5193e43f84f109d62db2305c7fb080e036c0a987f8867f1b1c19f8f268b571c0c37f864f1c362d8c0508cf689431bfc1f889ac89030cdc54c43b5a916524218cc64105f90bae6f985f91bfd09f60b78f09094212fa133c4970a8209a2105c52f04f902168b8820b036901f63698bb8809b14247f6400380fa17ec00189a5000601f42fe85fb010a099c47a957a800701f42fe808504ce13ec001804d05d64f2cacf8595008a42c203ec33500fa0bae042826709f6000c7f6408586320bac2fd898b0bf60cdc04289a50bf6099c00194a1278a17ec1c588c9027e1bfc31486ef26a101f603e89728633120419a8319262e0ed44ba8b2d176e2f0c09f86ff111e208c7a18bb8890301f499983b586324c5c06180ad076a4f0c0a68337290e0cd435a8000876b021c13385090632030c11688b90ffe0542061c25d01850c6617585fd066a336c3f2862911090bae30582eb04ce0bce116949285d701f44bd426784ce0c642fd800305e60bac4d283a90bde0ed2179c26727ea0bae13383190bfa000c17583a3279617bc9e442eb863217f49e486ef04ce0c642fe800325460cdc175830101560cd46668c2519222a8c05084650a063c8a175c5fd00fa0cd46668c91154611942818801010e1204179829484cf16ac13382ea8b570bac18c85fd262e16ac314938c85d70c642fd865305d6235419a8ca516a627dc67186ff12490bae19a821f05d513d627a84f109ee2a6a10fc677043e328233bc4f109d63272175c07d188619dc1c582eb16922d5437f941b16950bae03e865318860c642fd82eb1942334437f898685d701f462183190ca617ec17587e5130d19de481865285d73224232874f05d5194e03e8ee50b570c642fe833519b61bfc442431986321d0c18c85ab262e099a2d5c07d1abe01f419a8ca916ae325c6758cb9027e18b437f80688633000c18c85ab074601f419a8bc5066e2aa42f7c5031e3516ae19a85ab063201f47728ceb0dfe223c42c8bc500060cdc55485031e360e2c81d8255185516ae03e932a863301f499586ef00fa19dc402888f066a208c6548b57063216ac0fe4085866a2a92001c653010a17bc001873b0bf61d3447a89a48e9b17f42fd80850bde000c454807d08f21ba4884912d1b7a2e2c6d2849721e206fc688473b810a17bc32988a900fa11e422e8dc718860cd44568c2b16ae325c6758cc71026028479946538ca617bc39d85fb0e9a0cd45e0833711c62a923dbc12f1f991d362fe85fb2af51cee329873b0bde1d0e03e83350a8e25ca39dc07d03e707cc2fc932a8ca71bbc32993170bde1d0c2fe83370e761bfca2b841d16211cee32993170e8617f403e8c5d08fa11bc04286e508ba002419a8ccd0e76496a3a1c07d0ca64c5c62e847d08de0214372845d00121d6c3b092b70a5e1d342ab8dc7066a496c66946538dde17bc9fa87430bfa01f462180850d220cd444b8c91184a336c6668c7f0fa221bc329892e8e8701f494185ef27ea01f44b3807d18860cd44478897112a4cac6158ceb22961f443d5807519051cee29787608bdf1bbc39d84790bde099e3a182670bf617f43db86ff11930cd467147b7866a1edc2bc8cd884cf01f440281f304ce0cd42fc82532b4e33723a1c07d0e0a317445895a70bf6094c13345ef8e7611bc23e847900fa4c5c62e8009010a1b943b0875b256e1d342ab8d090a5e11742f7833524b6522239dc6ef0012021439d860b0bf623243a193c4919301f4042873b0c1617f42fd8c43119a232419a8ca5124a3362466c009010a1d0c39d48c98dfe20f619a83f08e771bbc39d860b010a17ec03e8c43066a1d3e6448ca7194a328460e86ff0dca24bc297872118ee0d2ca68473b8dde182c2fd807d188602143a783350fca2d4c59e8b4716aa2d3c49788970a5e2d143e8886f0e751d3e03e8c43027e0cd43a787e5132a4d44129838b0b7d1f9638186ff19011d3e30585fd00fa310c2f7460b80fa20143a7456799ba17e467243b5866a2632042c60b010a0e942db859900fa11e4ad3931708fa11742b3857b10ce120c3f283b509c6029c99792ab0a5e34844bd85fb11be496ca0345678c160214ad3825300fa11e498b85670bf6237c46687b7866a2d4c65289f71329159e12988c904cf50d49418267066a0c666698ca909e22652133c62f27e5021603e8c430c160c6413387b71b96225c8748837066a021447a8bb917762ed45e18567179102161948dcb010a33bc6688cb709d61a1a042c085197a335c64d921b199502162fd940927ea02123dbc07d0c160c64621845d0f6d099e1d4849d04ce3ddc84d47b780fa23243db807d11ea4cca28dc509010e22e218cc335065225ac41e807d1886182c22e89ad0a362d2418c8b4a8a3726b44568827065217ec500851b194e32dc2738924940332f465689fb827e3d0a28dc8950e6e225c87485fb0c82146c34c834b05e21bbc19b89252b562a6a4b5c33512d52646987904892d701f441e85fb1886182c22e82eb935a25ac4c38b4f16b62d2c1758b54930f22b4413813f124a3d0c2788cb092d732846568ca705d63272492c8ad104e249409f899507163d0c129942d196920f603e88c90e9f310c4568335104e) (ReplayFast.packedGroup 6 0x328230bc6170d1f0ca44bb4617866a26b2306c617066a25dc30686ad19124d3c5a346178e021aa435886ff284e1a3c5c1460d92ee225441e86ab0d5a1b2ca40887522060fcc29786170c1926e67d689b90606039c9df8b6e9ae70cd464b4d6f8dd250126b5c2231ad535b63c2836c9ad708a46a24b9f973e18ec5e941ff836e06cc0ff81728d030ffc72581c10d02113c02b492b925621ea675d3ff185218d46754d638c6e18e460d4d5d9c62000a635c4ed18d5356e32c936a9ab303547a982ab01ba2872158c0c72889081e10382b09a9b2a2c85c4d4b8cc2083a6a4c66b01a93516ac18cda9a63036c2034d29818e407a693c0f922a2161a690caff07e62b4a68ec44f089a1c8a689cb3b17b202845d74d1194f611945354d0780aa242a67dcd471b860fcc6f64c0185ca30023f1c6750fc533de6878d0309ca341266dc6730ce2037a222c30f2aa90dde1bb8444998f0a7c32291ed054930ce36f8c32994f212c444861c945701545154b7d8dca19ac337871f16fa5532375ccdd199a1874648420f8dca24e438f85eb041e1baa633c62b1f8131961af92b698c7353431b8de4988f0a64622c3ef08c53106615863b192d0cfe24e8355067d30fe6278c5509ca316203ec6d100f92df622981c4910b221427b8b7c974b2e9469e4c39a69a35ea2f3c38f0bcd30d631b8631192d30ce934914696fb13bc5be4c11982232ec36d8ce698231b7436f8dac881b3f2c2064c0d98aa028469a4c09a68635b25fecdaf1bb613946c44bfb875202ca545ca8b09ee13ac5444a8b951613bc6294bf58a862ffc5f984e517d12fc63818412974b139469a4ba38e021c0c6194b9d974a2e8c5d0916717392fbe5c48b7909ca2dfa5f6c5310bc92f9673d80028f07036406d83610f0510a62148c470c6631ba5f1cd9d09de2c1a5f0c2cd0f1d2ad69a0868d057d11c63808703156910b6238842c88e711cc3534bdda4ce18ac9634bcd8cb64dfa0e5c557039652e25e5cd611ad2459c6b84bbda8ca223a5d6d4b704f52dc65b88b24975336a46bd890f1ba52a465488d548f1314243c44ba79b5a360c2728dd88f27189430f86730f1d1c9647e837d08c509366278d2d01422de2095c4d3049a04ac35e890485234de425c920d015602b414880c9003e0a0a2a2c7030dfe347a132d0fb04ca1c7a103c2ab0f26036406e86730a8a1c920e8c1d1040e082439044298c7618d46aa41e983d2010a029d32f00a6485c053842901964c8a4fac71513ea187a5c5c0d30c4129667b48a58859f0b3c8c64b8188f6015a3f0c58908d9178e2f191750fc12dd62c585d89433485c21443e587ca10a23fcc63918551a2e66e85fb19b104ae32d803b0d3e53d4019812a8bdb1b9433585ec849b196c126871c85cf1534173868b0ff113e627c8a1896e718dc3834a8d8c6e18e461f4a599a9218ec6314a298dfa1c046e846c588f61b12058c0530161205605091d08bdb1674310876b0bd90c7e18f8c6f0c6231823bfd4fd0d411686284955a8133168404c459fa98e45c227cca590c622a32256d4ff10290266256859f013228a2136c26d0efd063627c818c96e32c743218b2896df0a0c14745419b1215046814b6796de4c0c6bf4b3196622d9c6f846818192032c340459f8cf212b430c80cf0b3d2dbe6c78d851b152db637e943696cf18c431b8d5496c735e46c6419d852e06741494b4596ce33ec0508c3888db1894174861e85d70bac2364b3f8c723dba59cc5f716492cc631986311a8d2c4e326898695a3532c30f424b95a2092a571c5f718d1092e5798b1b15c6092c5894b2b8e021c0c6854b038e021c0c68342eb85d617ec2fe8de88b3f167c51491210d012a461c78d8c950f0f7c2184a5d94ba18d431986311881297652e8c5f0c76351252ec6370c72311252dcb030bee2c1250cca5915210c7e31a86391be103fe50c80ff063e14c46da43fd98e2318c1fe8c3894b318d431c8b1294970a7c5b24a4381ba032c1844a3f8142535251bcf871efe3df2519cb3b178e2ffc5fb8bcf02c6305a00dd0bd003653823bfd02f02fe3f520cbc77f032e061c7314a1f943e39bc2e38e7685d30ba41554a298c42188c04d84ac943f172474540e581ca493a4e5c9cb064a0c847db49cb9396414a118c25112ed028e06480d9046101ee051807a94032bd46d0821716fd27de05082c08a830a7c627407b9b3e377c2a0807a81473654051807a820f041c24649958e063daa4c6c6ff0c52261a47cc3a911f1103682a83af2a064cbc02a80a7019603f42069140870f0e8c1c3498b893a22a41be852a930f02fc4bb49758da213ac4bb49738b124c2a4b5c2530585259e9398894925f568482a8f71124b05140a3876291eb06dc26081b303fe26f2182c4e70609237e12995a491ab34a42758d26867f1b9419f86c8876356841d7953b28460ec21f2cfc307c9233637f858d0b5a4fe439848c98dfe16348c748a9893a5364867488594b213ac52a487f875e4022402c16f1cad20068e78f050d491fe635f87208f9b30748d28c208ebb0a7c325903c8e9f18bc07a474d8c5e18b460d474389121a9a1c3c4791eee10a41c38a1e854f13c415343278da20c9a19cc6d70671045e36181168d8313aca06433f8d820cfa39dd1970f99178631885e0873f16641cf4389893e5212134c70304d10a9637f8a288203)))) (q (q (ReplayFast.packedGroup 6 0x2b2a1bcc6cd0dfa00ac05f8195042a297443d897711120ed409e82f126560fd496e4215817e271c0cac2150dde0854015819506f234fc2758d3686f30654015821506f204f425c8335185e179c5ad437989c60de427b84aa859f09546a84195842a0cd40ca84eb191608540ca82cf017e297427183350dfa21ec44483fd027a198c17883f516ae179c61543fd8056085427186e90cc635342f38884832b0cd40158c8f0056274c19a86fd280e308c12a81d305e204f20c7c195031e0792167c02b042a0b3c1fe83031a7e13dc09e8ad487fb0b3c01582150606138c1fe84f7027a12ae54a8a6304aa02843318eea87fb0c0c19b813d16190b3e10a82cf07fa13dc4ae833515310ff61678303005604f425542cf8606085401586e9059e04f46a642cf8dfa18dc44a885b0e0e1f1410a84e302220954476933f07161adc18e812f0989085610a85f90bfa0b3c6b9800312ba48144ff42cf842a17f408880bf066a0a9c4ae830116ae30ac05585030fed0a9e001873f03f1085627a80bf14b208546248255140d085627a80bf14b200ac3c48a0704aa31c462d8b43129a253c153821507fa212c44483f501e23d9416747898606281c12a8337027a2a5227ac461017e2974968446188c24b42255c3371591118618180bf027a3002153c7b90aee1aa489c4111805602fc27a8111054e1bbc9d986fd066a4cac666868719650a9e05f82a7022200ac11a42a7822213d405f8a5d25a22e446be813f1625044627a80bf02221bbc52e85fd28fe35cc37e8335112a22b43f7885b104e0e3c255411180560a9c27a80bf14ba0cd4088846105e21e2444d8c888f13225439b885b0f1222e41fa8c4d10062dda45cc9d31896200e12a81d282231bf40884461827a11823c4c4f1071e139c4768c52854f00ac27a80bf14ba281c9688255054d13d64ae8461817e11840fc8461005602fc6b793cb066a13d461a92d088c302fc23080030e7f3ecc32c895088c300ac6b78461066a13d49684461817e3002182d2d128d6281a13cc0870525092e24b8268848f095499f402b8056200c05f8247279217f499942478056200c05f858103f324644bd402b900607e412588b9045a0c1427f87fd26e611342cf83dd097a0f5c35f86c30e7e147c2f585f1005609e4123878908c10c1612580bf27920cd403e8bb517720c145db424b849622e4306c22d09fe18325dfc34b05e256aa45cc0bf2796200c4bd8335066e1ad454082551416138c6938eea8497200c05f824b14ba0cd45df932b184a2d4445c8c90977f092c112880304960cd46bc80bf14ba35fc5df8cac9aff200c12583351af202fc52e8bbf19362d6c617838f027e09549aa93d7223d35e66548c9716ae30ac1c7813f04aa4d6c47648b9814204f428484b91c3622e25dfc6fd25a2138c45cc22d027a021c17888b90ffe4014ad6845d1e35092e401897b017e4f2c3188335066e2a64680838f1abe24aa0fcc1f9257a02fc12584ff1a4e0cd44218bb5177e1e1e59685e784aa0284775447189fe40241ee859e849707e405f833517362edc5da8bc1177e095471485e683f3200c05f824b08e2138c6bc84e314ba4f2c0fc8787066e0cd45408aa5153e09542c58701267d07e69e58a5d1ade0cdc37e888f10b20cd454081f9154911c61258803017e13ec2388d79845a18369b980870b3d11c652e92d11ade1e1c128833708e225da125c60d0495357e37483350915340619a8a9a8497200c05f8a5d0b024f2c0a6833704a2092c5058977063638822c0c22d010e14242c0430181020c0414b4c7b86ce1c8a620c30105f6002406f4803ab3a200c95e4927861a0d0a40bc3351ac5033600e80cc822f115408b439d893e0e72022c04522d91e5e36b88168d0f1b5c34345f38e061e5a060c7010181152642f85f284ff1b5c13f40cd819a249a20ac255082903a67a780e883e307c42a4452181ba148202dc05b1fe5300619b8a848ed308a41b641938dd2000c0958c03180219ac2ce81928257134c01d865b05fe0c1c34f876906c248c42ab812a97c72f8c27584f715e12da61b5853c967f2b2c5b48c6b1a650a9e62d8c49054e31424edd58b13b52a16ade8b3f1509017e31e805e925724ac44f86f10d5250aa495c821125530a638186ff1a012f46248953e97073c8428f861e82a305440db437daa923fcc804837d0c15145608f851496df0ca47e649b989fe4dcc3fe9549252920f641e8c40931b1c043818c7a817f02fcad28335176e0cd405f8fad1c622cb45e18bc10b0a04fc2c78bb9176612447a1953f103d20f631a863318351dce19a8bb88e9b1d345e145878ee254c42a987728a7b1a942c3853d06ab08bc06943298172182a148c70317a102fe4dc95a51c62357414883550652357c6218d73066a2dbc19a897719522d5c09f80be86530ca4ad283550c2f0cd410f4329ab4a0a447188c431aba0cd44c68b6f12ee0ca46ae8e31052256946218355066a26345b78617010e0a5c178883d200a11945a74b6f8dfe386c61480a116a9185e6ae86e9029a143c822831b1f150896116850904490a4605680c305210d561aa95a50c1b1ba419a84e3091608b404385818b3e1602112c087044a45c21aac3551c62310c6ae861686ab38c462195a51aba18341aa85b8931b2d1c6448c95027e263241ec97710f61ab43658ca7269e) (q (ReplayFast.packedGroup 6 0x95423fc13f06390de6488889f02da0cd41aa8378807b0c0c23f86a50a7a18f401e84e328262232238c22d26e611c43fe45d5802616ce17992bc82db16cc19a80130baa05b4271900a82db05b41aa92d08bab05b41aa821f25a116ce19a816d00260d5496885ad89c6402c1798d5e86ab18c43fc416d802616ac95e816d06aa0cd42d184df0dfa1b3400986e912ee138c80581ee86ab11fc1aa822d1fda18f42c184e3219105b619a80130b56083c87f86cd0dfa2e6c31c80f52236004c0b68bb68b573e4400945679de6174c78a4551a01613ec13844f58b164e4222fc3c9103905b624e83ff02da56141c5802f0fc216b2115c66f18ca0594115445188fe2da43d843f187e233ba1dac47f076a42cc11383690ee10ed69c3847f0cb642cca9885510f2a0bfc06f437990f642bc12a8ba286ab11fc38791430f2a1a9402b83f90e8d017ea2a805f11b109c61ff849d07463a4c79c820910a1092659e8c23183a308427883c721aa075c7fb420f87fe1142009c5a3002507e63bd81e2807b089c1aa4013802600f42fe85f91ae6000c015820f17aa0cdc4038acc807b00f400981f9066a00ac1298c8f192e282c2758c8a83f30cd4009802b04a64d0464a81f9240a064a0fcc193100e0de201ec03d0bfa004c6b985f900060cd46499205176900f6009802b04a60ed41388013005607e401e8335192e092464d83cb98ca1e3caa74249866a0de460d802b04a61bf436693b7111222fc1e582490d6e4cfa1e5c7fd26e61174297869b177e4462124c3350056094c1248494807b00f4138c0130056094c13883b5866a2d1c64a8c1b18ea0a9e2ea8fae84e300ac0fc820fa40a09820fcc0130056094c1bc83351926205c63a86cf0b1626cc0fa8855025e0f2c12440138c6e004c1da85fd0bf20cd437780030c0e00ac12982a703f24ccc2b38985130216742c08cd3197209c4679866b05ca083c11f85b30e760d0c65442718dfa14e49a588bb115e496c16d845f04e10a9e0018261054e12069028806876b16ac01582610cc613d431b802b04a6281c9a08335076a120466884eb28e11206372872d0f92087a1dac63704a6281c1da84eb09011bae2758a9c89eb089401582532b3a0cdc19a897b1502282c27184f5152d198e19a866319ae18dc0158253140e1a8e2758cbc8cc70cdc19a802b04a630bcace8cf31416138c64384f58e060c3412c911f22960e2c1c7831d025e13d2328c9c5100d16ce18687f08b571bf431b802b04a60cd419b8a07223a4cfc44784e307160e3c35b914b063a04bc27a84c5043d13d62628a9b0b022eda009c013000617f42fc84f4802700ac0098335066e2944596860d169e18dc1298a0709d62d2a009c6370056094c19a8b49071e16cc5a5885d104e004a27ac33509672cb45a9920516ad12ae1f782990c49063e050818e883f0e3c25943cbaa7e123ca96430581420b52124cb47027e3222088c66b0ca100f619a8c34805700ac01e80bf279100ae01e802b0222064c1248703066a2eca124d33321fe17f431b89750ee5044601e8111060a1b94632866113ca0d8400484890d461d1c1e587e317ae0922182c03d032618dc01590ff022251f437e887b115a204c18280030dde1fcc92f937b08ba0fbc20f8ba101422cd2182c03d032618dc18284e30cc6210c19a878686031bf44474193866a2ed2088c03d0056044405f8193102e43fc19a8b9b04aa281c27584aa822300ac01e90ff102e044418284eb066a12ac5cd41e78a5e2db2088c5f9134900f608884e3007a1e2427a85aa822300f43c486e50b5602fc088802b138a297400481e70e7e4b2c37541e78dca3194001830103ce1cb2375c88910961cfc36986ea8f1302fc088802b0f121f7696e84eb291d1e2605f811108ee1e2439f868b866a1a2a39fca5d12ee1c0c39f478992ba16aa39fc33518fd16ae08880bf279511861f98f1e832b04ac0014111807a04440ca84e308c213d600486e5010e04f423480850b3e04c2230c02b007a065408889c508c217f43ee4461832a00ac2718663280e13dc2758a8b110a179c56341f3866a2a5a088c03d017e044400185fd025607ca088c461017e0654275811114ba12ac19a8c1e8957095419a848198f21c0c99f858b1969118608880bf14ba00ac1dad3ab04aa0cd466783b518f90ff60df81e287eb095419a8a97154a0ed6381939882230c0c09e819509c600f405f811109ee2a14331812b0b56225c38383350fa21eb43e28a8114a22a5c03a8aa686f30cd42404195807a02fc0ca80030bfa04ac10a86e50cd619bcaa2871f08ae0d84620813d12f508562fe81f2832b00f410a8195017e271452e8a0704aa0de4618870312ea30f21bcc0bf138a297450382550dca0ed4381887b066a329c6154195817e065452e8a0704aa0de438183b5866a30621bcc33512ee1b3c61341e98aaa10040f44215805602fc5468a07066a3eaa0cac95d017e30045038255283104460159406807b02fc0ca93b306f21bbc37e8379005602fc0ca81110952085452e88ad03f24cac40981750602021c28180ab052e0bc419a8c91199a30945a884650cee028447d81d306e600f47224379805606541bc80bf14b202fc6ea8d190e0625d46d54379817e06541bc802b1a761bf41da8a5d12ea34ca1dac02b017e06541bc8d3b08c20c0c05f84f7027a) (ReplayFast.packedGroup 6 0x94c1738cf50b3a003414c823d0c7a0e5c4c4854f111a10b445f809d0f4e484461641e785ce083c34086c30b2e3d1466f820f19e218c41738cf5110a52740f34111985a18d40888fad19be223c12a914b05e62aac09a8521834a3212088c6fd0e0233d40888cc886e3118c290878e82ef124436a853909ca0bf4219949f117e23044628821105e213c48784d90ae2011c0bb83bd06e1228e31e864b0e7633b244dc255165d2236297949d0e19221631e86410c8633b421a8ce6910313ec811486d95260a7c56044a7894e0912100c20104064a2242aca6514d2299c5358a71209629e2429c63b11751d063a084c090a3415405f4845aada2a4a421c02f003a098a40dd2b90b6d205eabf8b248ad715ac7f2856b21a23d1a401cb8916f22e649868b7e8ff31bf44ba93ed09d61a2489d47f78c524d3a3f8c21715f51fbead380be8fd71bfc7b047e588ca1ce23f1c4ff11461d041d084bc8fc3211400042b9a62e0ae23e6d20d09724de414b47638ec62a4a15cc47905720e9440d476395a605341bd80ab0ac6298216fc47b262e0e94ad39013073e177436186bd0ec60b7c436456d9e1a24942b647b1982618d45d747958c9618bc5b645e38de2229439b85e2806b4efca8a839f00691e261ff95848f0f1e3c5c540e381c610e23b8cc4f18aa2d044938c36839343ec30c81c929a51cfe1ce842711d254ea39dc5971c951ce629c856f10a64c22396c263145a4dba387c8b30c6a18a45d546ed87164a92069c0d30d3d1bae463871081c70c3436b86fd037e125c81591670c7a20ec42088810fb6162407146b7972a04fc6c446ad9b0604fc5c946a3a41a0f9234dc12f0841198e09f8be88c13313c09f8b408bab06945e7416d8c7205b22d9c6fd2696062c03445ad921e458463542918dfa0a422d5ca6b071e29b22d4c25514c9150e0df8e1c8a7b2b8c6374535834a2b0226bc25502f913469ae9040871302e41c440b189f602c2259c7030dfe2af2250c64116d911be31883b4854f095415342478c72091a22cc58b03e9114637e950888671fac17e42898dfa0a22217c055242d0fd63818d1a87e312449d280688793124436d9222878f47bc2f043b58dfa190c45d438d943210ba1c1cf451c96003479c87f50412135a0b6c6fd02d902c61d1822b0162408a1bcc89b11a90c5e1ff913f121611b400f921682db09540b641c187fe44fc23781c10d863ce47a2820929fd092623d913e845745bc2199022843f18c46314215871a30220b6c88f279e4cfa074c5552a4d01ee22b84590e4500f62aa86751271004e01e80030026168c03d8bcd0bda085203dc0e9002600f400186ef0bfa117c999897b05e60e8c281842122de10742f7855900f6051c247845d242e38d4861842f0b520fbc92d85e51b7103a619a803d0dde000c2fc85fd096603a46798355195204fc37e8069197103a601e85f90026000c7c883c91349017e2f68386807b0cd402f803d02da08ac124821f01d20e0c18b84eb06f10e0e009803d04921bb42718359131a223c8a58913061a10848b78b7d025e123c0d28fc104aa309a1acc3ff2a91087e02f821f045509263518cd68457092411580e906b2263450389770da2095460f43598492004c20e816c862f168c6688c7d169e3eac1538c2281d3004c2d1835509be03a4372881c8457017c01e8cd7190e08ac38189751979092602f8249062e2634503888f1046095418d87cc862f18e46118c19183a2cf4610813f078e207c3048c1e8493004c124831706b21f944bb86d106f332dc9ce8c1e86b30ffc0e2825104621c0c35883830e7231da18bc5a309be18c4382801307fe03dc65c81c5190632a44cd8b5713f61244672830d25f1092601e8b5b190e32b4381813f130e08ae31c8c2e82db017c9f4853d06f2017c0b6898d062d05b6009816d084a1f9418b416d82da2634115416d82da1f9490c862b062d05b60a6803d1ade004c37480f712f6143c124863112ee1c0c1b78e1e80bf004c0b6805f05e60e1c6af405f807a05b41f8862b00be263400982f3062f25dc124c6d1066e2a72115c9770d5a0cdc680934f14a105b600982f3002600f40b684e3001211441aa8d6f04560cdc1fa8a8082db004c179800900be263401e80131ade0ed42f683550461017e00985ad007a017c1f8862b0942004c0b682f3002505b66b7854d1e9a26a439a823080bf004c173947d0b0235ba01ec335007a05b41ac805f04921b3437e888f115a225c4bb8859107e138c18b8cc516aa33446409167196d0c5e9a0831711990d6602f80130b4618ac19a8bc31f220d6202fc335002605b4124803d0a6a4b442a180090dfa22b441f888f229621ec45f84e30b4610848b7812f09a2244c24781a51f56095402f8c208a6b00f400986310c7214d445a8f91173514d631c803d02da0d54488889d21d23084611853528aa2e6c89d863d08ba4e222a1c03d06f24fa4968853d89ee1baa1bcc639066e2a0201ec24900260e1c19a8013007a138c004845102da0d5417993ef0dfa0cdc5288a9704ce2a7201ec3350492004c1c380130b66004c00486cd0dfa00f41aa8976849314f41bc854302da14f44888335114e213c44f883910421bf49db82488a7b17541bcc3790c2e0cd40098f910a790de62d583788a7b0cdc00986fd06aa1c1c3e282f315362a5c5408a51061a))) (q (ReplayFast.packedGroup 6 0x61c090838b0bc221743bd81ae830f3cec0c38f8a8d370ccc88792bd178d19ee199833716b10b2695e82c91555148e63285228cb30f0c05f465387522f92327d32f014e4ce41c641c98da20ebc5f286c10392188e22e83ef228117e631486412805175e37a856b8d7a404a29fc2992a9d148e2ca8d490f1e16e21c2c96f2579079e35391350b6e514c1c281e68a3f0bcc11a44cb8c6a18c49c244bb8c624f2a25ac3bd0b22175a252c0330042098a075c0eb1829085610a8bfc8947128c650833313d22b6a251cd71066a3282244c303144a1bea0c0c39701a503ae3218641180d0186030917f030100fe03080eb22fe00fa21bc4371ab100fe01f8180890b2fd40438076885b116c06f441b883655bc58a441b8bf22ce2090c14d0292048425e440b8c62225a1fac00905a10dc61b88e30878f43ec3bf437187fe0dc21cbc01327910dfe3b7847286df2ccc09a8a6c857b18a415242498492339c1998c0b100e2c72124c2bd172609246ec8c6919ce37f431a836f1a9e0284232830b06662c74605837f1bce52b41cb831d025e0fd447380870a060e2c47a439798d237f431a87c507ea1c1a1bfcce706662c7447182bc86df0af4673836f1bce0fd418594ad18d237f431a888f22960ccc18e869b16390dbe15e8ce714620ccc6058b1d0a061cfa15ecd83172609246348ce706161ab46d68ba706860af46a7863b07ea01a215ed4ad0af2379a148c12f110109266738333163a160460542438c7a1cbc96140978db2025a11cc299188a1472119c333179108461998caa83ff2d6409f8caa83df14e499882fc8363190c31989b483470cd45f94199889a1f7a0c6c4bb2a1505ee00f90ca82535504265412799e2004c66e411f863e2db2069d4ab1809029631983b48137190c36c90e910c2419c1908b74812f005c1a79234805352cc5e340158136047c98d80150816101406580db01a5005608f86a72636049c0bd8015166e00a404b888b29ee101c22a87ce812f00a45158253002a049c0bd8b3705e2047c8518097060e0dac18181a70d3e066c31e89a10b6e206c1c5913502521bec27181990dfa02940c64199877e066400041299cae4af43b14097823e1a7c4d08f0c8053047c2dc89a10d3d00560d885b9036216dc98d8127023e05ec04d805d0d3e00a422a90cf0a4e101c25284a30fe622f41198fc30d8e1afc00a869f0c7a068c3a386bf14560dac29f86f5042205bc0ba809681df193c5f74097871603bc1ef8129012e3b5419081ee825307fc11c8bf5025103be1f584e301de07fc0948239a8fa2e620ffd0ff171103be2b58097139203bc16b8321202104a6094834f169610cc5a441a38d7e28ac3a3836b0a7e1bd41088edd02aa05bc401864f21fe51f47f589dd03462e7c3cb8b3483634c6c36185972862149a0c6c1a7031a09220d7cb59185a4e7c64c419983322d143818bdb10d62ec20cccb7b18a2028469740a5835e00040d881990d6a029420d81ff041f2d3c0508c2283ff1bf445d817d193906c6504830b069e0c743e18827096a33fc29c8cfc835f293c0d7834f06dd06be37e81990c7606bc45d81d3169506be96b8ca08333322c6478433191105860cc8c2c82532d7c5ae843316c100a6291851f0052049c08f817b01361a7c0d8863d134216dc15e8f95256204a4106830321021b2437386fb13d23c341ef814d1cae0a44124412988a6049c0bd8560824f047c04d86a70d3e11544d085b7143a08e42a78746823f121408f4125974a34b208fc1af0b2e39ec107811f07b63c341ee8125023656b2092ce310b2e0494364812703fe5122092c2430249047e0d78e7b07b6083c3798e3102c2112450e85971e1a0f7402e809b023e128c094852686bb4134350411f9cf638c408f825b047e06cc03b89cb000a299a08fc597023e56b2107c1af1cf60f6c1e78e3102f6083c83786fb0dcd09265358a7314ca29bc4298a7e841f222c11f920106ad04a6364824502521d9a0d7d35720f645aa0b0c1610b2e026c797848882c3112473d8a1d0a4638c402e85970a3e05ec06c8203041a153c1ee83db1e1a083c35086591ffa19ec37d86e7048a1d9c08f81af21d601dc0b08ed506f60cd4528420f9c62165c34e878f0c4105ee0bd92310cb6114c73d869f0d4228742ab865282f74c6c203943108aa1c8a0adca3702f6056a0f3c88707cd0726275933a822318c45de40fd8222335407e8cf101ee33d41ff925f19ce083c66f873b08c60724451802f03ce1e22107cc2d01fa33c407b8cf50dfa0ffc92f8ce70b1618e412a92a507160922088c0fd041e33c207ec68506ba2d640888cd519e2337c31880fd19ea0e5c65d848f093a32ac09f84e5132a321207eccdf0c62044466a83ff110a079c7a280fd0a5e0e2c1e382991e7206e41bf43c788c6189466f859d19ce0f1c984439799e203f41c58f4507fe071467383970e2a10b42318cdf1fea18663818c84885b3ce47a282090c3226621cbc3ff19e23ce40dc873b0c46337c14c863106fd03f679c8f45041214bc0dc83ff13125074005913f1216337c22e80fd0c62037c1cb8ce705ee33d4339862305320dfe7068c8483cf12746558cbb0a72139417e8433118a0e2c4278ed1227d04461ff898903ce167492f800d19e20444120842d0a4a1afc36384a509460dfc683442d83ce0ffc92f8cf10222) (q (ReplayFast.packedGroup 6 0xec1999157160a3c3ca778171204a4b7c784816f01b2031c06d802f003a00c414183cd0a4e274c96b80a703ba2c047c6405f80760ccc00286f515d62b6c24886fb09c61af435f9157160a3c3c586805f1612190ca4f8b0102b62b24809838314b619e47ec415b9e1e2c3424886fd0c664d3c4e9405f800a00ec199818b14e500ee002805f00760cdc66a8005007632c47878cd70dfa1bec02f8c2302b6333431c938b0a02128a0adc03b000a017c6588f0f19ae1bf40ad938b008a128a0adc63b0bae323a01dc05f00ba00ec0be815b031e18e45cd83551f22358a0c7c05f00ba00ec0be815b0df61bf40c78501193a135c60f418f80be00ec0be86fb09c61bf429c818f0b664f7c5a4418fa7a605f20adc6fb1966056c2808ca282fb0174115803b0dfa017402f8cdf02fa1c1c33d846b190a1f1409a878c82fb18e461640fd81fa332201dc05d031e0644115898904660b440c7805d045608cc235819102fa0c0c642803b19da0a7c02f896f25c208440258cbb09da0f1c353867b07c225fa119c05d031e08ac678805d031e08ac66f863100be3214381830d0e0e1f14148823306390a4609a867a84db337c119c255185908ae00993ca832335bc67a418f80ba017c7878ce122ae1bd437d8ce90d96162c65e8501195a3b6c248881f2a7e321a0c5d157091105fe1818a2482fb017c0148f0f0465017602e817d0dea1bec35e83db0b6d05f602f817d042200a402e83371312035c00e8ffd066e11ac31d867b042e04d4050807f11be111a02ec05f02fa0174014921504220cdc2358cf1107a11946428703225e1dec33d818f1305017602f86f50df6011435e817f0b7216dc353805d07be0c0c2ee814f02de0dac72b417f8df6138c02291571e1e05f402f826d052206440bf818b057208ac16d833f08ca056c65c433f82b6322a15cce531e123972148cf0f05220ae216dcc89195232943f28c9c852320f414842b9993632b46798cbd0aee45848d042918dfa21ec9a5884b191615dc65c426d8df61bd435e83df0b6d08ae64d846519e5084619b8c9882fb08ac02f8f3d074a569c73d85b704a61af437a867b005200d413683370422384c67686ff02f909b610b83a50b6e39ec98b839f0af6219c08e805309c6433c297829119da1bfc136429184a209f6001932c84db384c9ef422b8bae06be7c8802882b713cc29c86d72342056c410817f213d056e46591a080bf2a740d78aab000a2a840ad805f154e000c37f897480bf06bc555801315463c6402f41afa7a6017a0adc05f035e2a8c0ad8f19154d056e3178a8080bf233c0028aa11536017c5558f0f155a2a74079815b154606be31c8a8082b714e424884e502b615bc4258849104243a4257838b120639ec55293af154d056e2d184e502b610cc1c58417120605dc552415b88ba18f4344869f155103ce36b85390922139437e934b00d211444568b6d237607b4079883108760b6c08784da80bf2a6c0028aa100262a8c0ad805f155206bc5f283a514a2053435a816b128d06be0098aa309e24b444958aad071639ec55386ff10f603d436586cf194e2a9498b8a9880bf1ba41648013154600145508a9b09e206bc287805e835f0c0c353800317ca165c797920502bb0f7405e415b8dd20b240ad897b1f222a0431d8a9882b718d4540405f95022aac71b805f0c5e18ec55381c31531017e07a81010d9e0e2c4818aa4800b00140ad805f221e2aaa02fc15b000a017c8878a6080bf443c002815b035e2c540ae8ad305923e44592830b108a08ac1368af504fa2bfc38084970e7a017c124427d85ce0e1a136ca9316522c9437e830b04b2452c148831c8457056c00282c91f222c94318837b063a1f043e2885b20820924115938f165108ae31885ed09661c1a0d7c00502b6057415c8ad282bb056c002815d221e2a4a0aec15b000a057488781af2b3a2c920d7c15d0142056c20787cd221e01fc00281af04a6569442241af800a056c18580a100fe23dc31d88f9162a2bd436f81af0456386c88e422b832e1a4c2a487ad147d06be03f84fb071613147bb9009024204bc2478aff062a0c743808eeb0f8a169435d41978c760284211880f102221649ed85b082bb056c002815c830f29f40c1cf0f14fd05768878a7c82b71ba4009800505924f2c19a88d102b600ac54c937912ae23e4528814d128e2a6a0adc01305724f2a093d14b04b101fe1bd896080534af4014400586660cdc002910f0cf6262409a8bc700fe049c47c8cde824f056c0938c850f8611ac3bd805f19320cfc05083fd1991056e235863904aa33d437e888f2296148203fc337221e19ec09a8cbb1956245c41487c500fe337c093cc85034a0954235407f829a0cdc8878bc70cf604d4002846b01864c5c3958c98800b0cdc199910f0cf609246088cbb026a01fc245814d1956245c40f80051c42049c0aac30d1909049e24883430e62094c2c7858b19da38c466f4005a21e092460883330cf601fc245814d197632ac2488917103e20ac414877d000a170ca9f8c84800b04d465d8c1109ba05540c1817f03ca02740938fc302ba00141e983d702b6061a0aec3d507b20f440ae818788563262093c09d1f06393c1f083df1f023dec20c8431193101fe887867b0d360ccc09a8989049213ec47c959d04fa337c09385f7032e09b403f82130456) (ReplayFast.packedGroup 6 0x4124533838b06160f142db43fd866629fa1eccbc1066629da1e6c2e3079a143437d82e2879b2f141998a7a878f1b6c25a43878c72226a1c2c63b26d905f60be805e81a31b3c0684383ab421cfa1bfc2511821033601780cc86d71bf403443638dfe246a1aec7011865039604680e486ab13ac34343538d862e0a192c6bd13e90c6631588c884cf1c0413342ef8dfa22ea173c63b2b2d02662ce809885c74ccc60941df826a077a044c96f0102022411187508323064471842db84461992167c70104b10a3638181ce80e301bc255807084e70e6c48140cb8b2e537498d840501ba032c06d878684c718d4456422f86da0b1411487ca844f19fc8f694f2839f07e468789e9039d07e619a8c7c83cf0d4c34b41cf956e0ccc63e40a78ace3caa036cc0d16fd00767a6854d039e079c11682270eaa08bc02180df25121c84391806d0ce60b8c35f8f2700e600bc00e8031014e101c0fc857f04c60e94218426384c62a1c146802883f3073c2a681e7044e010c7a687550e4608bc06f86730e421afc7938073006211e420341e7839e1534a9081e70e46121c3c241e7aa42121c0f381cf1ad9079ea908655039e15347a6869d0212008c39a87850ec21e0c94486bf05ce3c9c0558a0d033654dc1ed83e11cf6053472b8763002625e43f041cf8a9a036c0e795210892010a0e7c0db0a9a010c22a8c7a832f19040f740798a02027403c9324824f094c12a95a71b8501e6271850109f602740e7870110f6212c0cb813500f2049a0e7c09d039e085c280867a839f140404e84fb2815065e5c48d0d16fd049e6828d0d1a1d027628185010632038404e8b2108be038418c85010a060274590812709f62bd458584e3032e04ac59441978dfa09ca04ec5030a020c640cb8845162a049c27d8af516161bfc2c6809d0dda073a04ec5030a020c640cb8845162a2a4c09380e10d8a4b2404e83ef10da39aa0e7c60714c206840e78fcd025e02e429a88a90f8606e40fc41cf8c0e2bfc13a849717d9065e2818501063203840b8cf0d2b4a4fd41d48f192a2620742cd937903ce05c49ab8b6f05dd049e18c85010a062a4c31c862f162a3c6459040e18632140c28084fb064a0d54070852f1d262c545928a93108a065c2ef83ff025e2c8429a86ff024d065e5498a611d260fbc24e8b250c622c2c56988170dee19dc0cb88110716225416d82ce81c30d5424e83190a0614045928325162a18c427d8a6116162bd447b84e315260d74590842515a6205c0d086f7245a09dc2288e191c2e212c42686a90d622ca42ab855511560f841ed880d105e136406f8e1b1c16385433b843d01c217dc0e7435d95262c9458a863116161bfc12c925b2296205c2ef812f108a14d21aac3190a0614045928325162a18c453084fb16162bd457f84970a6209a456043258632140427d850316162c9457a84e307520c9457f8701092e14c413b8ad306aa18a473d8b2086ab1c042f2862324b50c961d483190a02140c5928fcd025e0c94425884f0f7a14d412980b316421bfc975432587523f3424e83190a0213ec2818b0b164a138c19293b905b60524297811d245a14ac56983ef262e09240058b210dfe18a44b3432587523f3424e83190a02140c592942d0166092459086291582551c1f795990cb90c662818319064a25ea19fcf71017d0c96281822b2b4a4fd41d481e707c20e1218cc4fb0a02140ca9e850306323c6411543198632140c271833f15ee0d545778325158e4c5c1154325864a1b4c54e43558a060cfc578800309c61b3c49b863f113e229442b873701e20d8c5768a8904aa3eba19fc50309c6000c36886f1113e0cfc547863502ae2af219fc4e300061bfc3148976864b000c37888a7109e229439b86e50c390c6628184e30d9a0c9419f86f1113a43a41aa835d06c60c64a1f8acf262e2c621b1c3a90a06138c5638af1262e178c577435d9e320d5600984e30d9a0cfc378889d21d2227c41c8709064a140c5658aed27da0c64a1f863d16222c3c11e855107de4cda19fc5030bfa194c9e543258a06138c192833f0bfa0cd4551433f8c664b42192c4e308ca140c1d48be5227617e429c8e7b15e10bd6455848d01b60d8c68e42ef9642068413a886d1df90b6e24e85271f9a4ee499442b98cce1d442ab876085233c3c01442799362529400242759a422c82119d4f10b71084634e836c83bb4c6c88b40d18daa1b6c6da40cf819e034434141b18c76223a0d0cad320e229820c8c35d01a9063e120817082ff16a453a40e781ce0dfa0b8c2ad281e4a620b7c6fd0dae12448fd415b84ea09e20a7c29f061e1b742c7863f02164eec082408986060db435386a106c20bbc38b81030111017e01d800500be0ccca9e405f8df6140401d8333000a1bd45758f0f161a1bf437d84e30d96455c5828a7306162b6c248815b00be0c94191814f02e22c1c0b78b0102fe419c3898fb5161105fe45f880b118105c637e830b0b1e192c17a87591182219438984d50bb5053e01d8333000a2b6c0ad805f06460c9437a8aeb09223c3c58686fd0d96455c582830b029e05bc583858f0c96172a0b7c03b0666001456d815b00be0c8c37d86f50d961af435f9157160a29cc7878b0d07062b240d8817f1611053e01d8333000a2c042ac9075217e068400f802f047e053c823831b1f19056e00286f50d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c8ab86851bda2f7425040cd823e05dc0f78249032e4f44066411f82ee0d1404c80450a721b5c08f829d1bc5047e34285390dae1c2437e863125b22db413f884b16ce31ac07940cd82ee011429c80cc813305dc02281970a72047c04c80cd847622fc196824681331a14384856507fe070434083a70d8602647a280cd0959047e08f86e3032e167410b800d0ed60c5c2f883d10df1085e08f86e30b3a011410b81bf22ce40ac41d863d105e17ac1dc92d30671085e9f285390dae085c660834f27ce1fc447742178a721bf431889e704fe085c9f38a9e848f33643188267198508ee0bb80450dfa20e496c91671b79047e0cb817703de092402286850a721b5c08f823b117e0cb466f863104ce332211dc1ef0dfa20e496c91671b85047e21a863d023d05de022819703de1a142e08643287e11bc45f88c50fa6208441c884f22ce31ac0bb823b048e35ec6e1809d06b1091e1238d6515f624cc35f814a848f1c242a8868115ba1af47dc423ba87e22fc41087d308de190c462884f02ee20e48b38045032e07bc1648d771b7e4f446f64045832e168c12381c3008a404c35e829b0476190ca1f88bf118a1f4c410884f18d605dc1648fb915c10b2631483b484774c5c0e186fd04760bf445f88c5109e31ac164862910f50b264f48b18847714443428709262e070c33c8641047622c413f429b832e070c98b85390dae0a6c16481bf02c640ac3208ce28593371414ec62909410a6e0cb8247038601142d186fd0c8650fc45f88c521d2225c3e988211072213c314916702ee359a123c197262e0e942d181ef0d0a1c241248643287e22fc46287d31042213c0bb82471cf619e2123d31703de0924a1f88c5109e31ac45f883922ce1f4c29c86d7048e0d3c961829901aa0a7414d8540853b372431491ba8537027443f424799922aaca548caa8477330c39d8ce2832f091c11d85390dfa065c14e829b06590a7629c86fd053a13b410b89e719210a7664993e715310a6e45f88c525b2213c6a093e7167d091e11d8539032e091c0228d2b13d22b3483e8c92848f08ec14e84e50536091c4258c6b27ce236a14ec045053a1c44462884f18d64f9c562429d808a0d3c644423b83de26ec11d819704920a6c9fa8d2c853714e436b84e5048e212c45f8c6b0ade1c34344832d01e5091e4108990847707bc3428b3104fe32620f7c5390dfa0d543fc41978dfa190ca1f846f117e230446287d3104220e4450884f22ce065c635817703de34e45698d47295234b20f7c64308de50fc45f87d310422314427817718d650fc462884f03de011479f8b3e82ef14e4272849102ee12c43cc857083df27a456241978dae13ac1aa86f082bb133c1e9903e801f07cc0cb8ac304761b8c55d800f157e013c1238ab902ba2af4325858f03dd091e0f9823b0dc62aec0078abf009e162c7da81ef84762a5c0cb800503de073c5618ab306161b2c37e82fd117e2244248809d156108ee37a81f2808f162c123400f800a073c0cb8ac3001e14e4559400f832e2b0c32186d503de138c00281cf0dfa003c46b88d3261222fc46088c3118a208441788630e6e213c078809d15622acc4878571092241241e385cf008e527c14d88910bb208ec195918083df1bec0f94187813a17d2007c1f3001e027437d400f83de073c0c38abd001e2afc3148ab11566124425981f3111e0a7455d858f28be2a5a0f7c187157a003c55f862915622acc24884b309ca4d3c529400f95662ac40078ab904f2073c2728187157a07cc2eb8aaf0c5a0b2455d8197158614e43258871086610440f741979e1e07ca007c1f3001e065c55f400f830e2af42c684b3156207cc0278a9715661244a3688270df63e44271800f155d0b268ab81f2830f0b2455c8ab103e6061c55f857515862a5c18586d91566443c0e786fd092213949bd882111221694824418785922ae42fb818703e50b26164804e86df139421942c982ba2afc5598ab109222a0c31a81f31cf60e2c9a981f3216a1bf47878ac283e707cc56041978bee061e8ab8aba830712748b7837c82bb39ec2cb8f2f240a0c0c0ae921482ff109c05f416f869e508202ec13906dd013e164804f27a62932027c02927a6013c53a802922ae29dc2c58a6f14ce0c2c115805d14da16ac0b7818680bb017453e81830dfa017453e804f14ea29940bf86390e0e1f14533830b063a04bcac68a4c80bb013c0098a74809f0b24887804f0bae0b22027c05d0d0a29cc688804f09c60b24537839f14fe1ce40cb81ef14ee29e431e8e7b07a24c1a1cfcf0f059101761648a73009e0174537404f87b229b41648a73009e0f3453786f3221a124427286bd14fe4dec2db88212031013e164804f22221a145398d1107b229b453784e5059229dc39c83c4809f29cc1ec8a6d14de139434282c9222244340e183a514fe569c1cf80eb0cf214e43a590dd009e1fd48d743d9808a0b221e2d10d14fd01761e691570a1a0f64286805d09c6143436d83c5080a1704142841707fa002437082b90ebd105e2eb850d083215d4a0b8416883329fc6c38bf8882f1b8420b80090ebd105ea7d82850bae1434a17857d0cd20024a86875b0ec214bc77b8854880b0a142eb804517d62edc4908bd30dc215d43af8be70c7a0ae42c7958917bd0f1602286fd26f60f145368333176d0f1641084912342) (q (ReplayFast.packedGroup 6 0x22e04e902280a3022c028808f01220cd44c28955125a18d4706408b80a2022c7c88205072d022e028801303b201440458285017e4d8404992151f66096c06b8031011a000c5f28597240a0f3c5688c3b014d024e028833512390236049808d01223c7c2748f0283b30cd44b840b38e02098a02ec7db0dd50146028910f00a224540598a3904f2290402e89d50c521bfc047808d1e15017648a8949016628e4028805d144609e45208629011e024c0468091134e555c3eb87ab102221d40f882c312e6184a02ec0b3147201744a440b3922a2524028808f011a02444d392390fae1f643d588110ef60b547388a2313aa09e40f88a41016618d44b5405d811a024444c8f9705a9014602e805103b2280c04981f521c627ca0fac05100ba076442087db2472269a0ecc6fb13d207640fa81c10a0223720fac093011e1db442087db1076208c8d4923911ad07664f481c111c90176028808f012627e44f184970a3a21040e787db247101460fa81f700ba1bec02889ab0dfa07641018501131d080e047808d1e1624220ecc6351261014602e8051011e023404892390fb21dec7388e0d0c6a2402028c6fb00a2128c28281d880a3017402886fb24721f5c40887a30406141413881c111b5080e91c87d10e060174342808f012226bc706840b06e218d449d40518126024410192390fae21d402889cd1eb62762028d2390fae20443d187db118e21d43ea914b0126024424e8209147a26fc31488990c2601445134209812602447ad897d065e27aa101c0930122286c507923922c63d6a02ec20300ba291450889a3130a023c048830f069e0d243ed88c70e2227ba02ec6fb0a0214340c5828500ba0ffc5c0405d829a0234055800100ba013a053c345011a0244053820f1dda3bbcafc85c71de9029e1a28209011a024478195f9014d083e04685c90b9a3c5c30d84668413024c0468f111de1080e10180930122082450d81cf141e48e43eb88750c2a083a104c2091356267c4aa86d922ae264c1a285390f2a24c2104c209011e0244706420fa2ae0d12104c209147a18bc4a742098df6138c104862f24721f4c9bd89ea84131bec27192390fa64dec49a4203811e02444d18a351c1a18bc4a241f7922a07d452486fd011e02344a481f70e0e22b4785877d0f5a204c4ea81e303e21eda0fbc9490c6a18ec31c8a411376081451141f5811e023478789a724721f5c3ec87ab10221dec48a8e7103c627540978fcd129207c61c58093011a024416a8a23070a0ebc4dd41d991d607061998175007506a631083c10c49065e31782a4831316546a5417789c61bec03b414b8e06340a09cc203085904d6a4e83271b69048e521908904f5047e0c487e7265212fa08cc49d25290456abe813502722d22042c3670109040e12a84d081371bf404d840a818b033401f80c526e608b42718115020608347c74103819a00fc06293730ffa113411684e3021e04641b687850206167a08cc0c5007e033408a93730ffa11346204115818a033401f93730ffa08b427184710b3e48341ee84bd0d86127c997802b0b6e0982087d3730ffa4a544dc933d06f90336066803f018a16043b940cd807e03142738581283d00fe30b80c5019a13ac01f410d873a10341d781472012193a066c0c5019a0ea419a8bb91206238a066c013291d00fe19a803e818b000c06280050dfe1ba4066862f1a99033619a9407066e25d454e40c597c6004c0628d5f021a13bc47880cc821b27b4066c8f925f903166d384ef162102be1c4805281532d8c6ba9568813f106c58d8b0f013317f412440638e06098a030cfd305c9012e2fb858b0189011631c81f4807f00fc4f48cd4807f140c0098ccd29520ea43298cbf21fe0ec478c80870f9a17bc6478cd11246083c23040118a721b5c38486fd0aca1a14022863308ca128417786430c8e192413b82672376055c44b88ad04fe457c2768351105a1f443bd881304321e8c031801103720cec0ec81f1019a3b9c247849907de0fdc296880912ca1d5a008c539008a18cc23285650dae128417786470c921bf413b91bb04fe457c2768351112e1f44456881304321e8c38486850c861dec031804b02ae20b427284e304ce0044773842303c60fbc1c5803f015e0dcc097810f09c204341fb848f03362024260852d13861d5a008c539008a18cc23285650dae128417786470c921bf413b91bb04fe457c2768351112e1f44456881304321e8c38486850c861dec031804b02ae20b4447809f01421d240308011013202a406684c9021a066c73483d7200104367e383d71cc1033627083770e6102a637e85390c92190c36b86b90622138405781231105026624d83130231012e02580a103b240340cd8fd1002307dc7d8924b0022045415183468097103c2118f25007e012c74a4063881e426c3fa80630ac2114c22b809903b2108c1c5803f015e152c0258e8481330264054819b20060dd47ff40a99f920dd47e24099899e3ec47ff810d0399018e2078209041a02647c98063021e3ec40f18011022a02840d4409983ae07640f88f3501523b1a022c0cd013207bc29c86d70dfa011431892d916da09fc425864118d6047c67686e302962a9a08fc6fd008a4b644258c6b0a721b5c3188b6d0c8209fc04c81ef023e28e40798d88823f455c0664045819a026402281ef0a72) (ReplayFast.packedGroup 6 0x370a094c01318ae332412a830b0382003c11281290dca09245958110825309543188d0b1656484c966811110ea1f6c124822716fa372208ac333197d02de05b81150666295a091cad90666327a08fd3f11ba21bec66593f11ba21434a3040fb9cea3a242e98e9c819b05f419a800e81930e5c5e340ad9a8e36a46e18df122ce20fc897407d8aaa55dc391403f8aaa155c3a34023800603344bb4015807e0054787805717ee008c5ff8531012500fe787803f00ae00545e7809317ee2cec3d8824a80473c3c01f805700520054116836d012600245e788b700fa14bc5fb8bc716762ebc24b86df037e250caca83950b12210419187db27ba111447f84e3181e0a647f680230c4101f639180230b05015e01f8f0f00520054999807d045a024c02b808b8da20cd45dd8b9b165a2ecc4c684970c6a25dc3d7826880fb00fc9998f0f002a43fc049807d09d6015c37888a1066a2eec1678b9a80af0e5c00185fb0a46269201fc0ad1e1e00a4004808b002a00fc17f89e500ad00fe045803f058a1d449048d1d0d4902b678780290012022c5ff89e504920dfc0498015179e2fdc5e38b3b092e14c44a1858b0b1e301460780918cb60642045c22d0b0e0db201fc3070ed10056787803f0012022c1cb82050029022e01f89e50012022c00a812b012100561428015015a1d4415c85571d21024601f826101a6303c4f28bcf001202b4048829f175d02b6391808d8aaa155c04640919e0a43ec818903506422f1a045c249179e00745ff8093005211ec20e80f705be0be44008c0f015a034c1308771053e022c91e869f055e169c81885cd206d022e59d830d054e0d0c6bd403f8126007404886e50e3e18f4335808b072e43fc9998003007e1b4498b86f10cbe064a045c0910dca1c7c3358131007a024c014801d17fe02b40458e130a0615145f480bb87562cea045c0090aae319406f822f0452022a056c4e309ca060c5f44091812600a400e81c10122027c04e94a92016278424e84bf18060e5c89880d304c2411405683eb0246041c1b640ad843a05747cf409f815a0dfc04982e317ea0cd41248be9179e027c248830b0e06104c60240ad814e0dfc0498bf5178e2cb45db813f2a51029e05382e3178e17ec5e040a79806024c1718bf5066a027e5f48bcf167612441858703269e0d0c31982532b4e2f62049c1a3177102462aa87210e461afcabb408f98ca00f406f408d8e8e1a82045c5550aae57dc2cf40579e1e00a402b8223045243fc1cb858501161c8439186bd0c7a35ac01f80030de2002445287510e6e0b8c07890130325022e109852f016a444c22d8f53007e09f202bd0ff072e1614140836d0012022c2978d290612015c0c8869f007e000c22e913c80af34a41cb87510cb61a74106803f000607743f4812912ee015c3a6408b9e1e0e5c1b680290e421c8c35e85b90b6e08cc1299229209a1774045865b29921c9445b821b075e05cc71d408b85e2161401f80030fd206ec4bb86f10e1e227c33387a7107202ec0c989df147e2e7203fc1c1001d009636c9276801f01fc046849d001e0fbc749852b013a047a007c0051616003c569802516421bfc0458b2500fe02340c38882811b0014585808b164a003c5698025164218b437f8275112a20440d08ee68117022c58a807f004a2c84422808d013a3fcc804812f071651a429a408d804a003c13a808d001e0682046c08b004a2a4c5908b1510da1cca045c17100fd003e03f80251642022c594800f162a0884124858f0c962a4c4368196801f0094590862b001e1bfc53088950e0e1eac3e287db00ea2a4a045c07f011a01fc422808f164a2a4c0128b210dfe09648a58535025e022a047c07f11ee0b4440e408d813a219a03fc02516422a4c317807f06f61bfc38387c50a6a094c046407f95262b4c0a6837b14c2023c01280a10ec601fc06480fb02d645449bc80ad003e0ab47ac84111eba3dcc1598f6c811f0094590886d004a2c840478091004a2c84549862f1f3a163c7d682488123094c0128b21152618bc37f87070f8a0dec29a408fa4de2c52046d5a710890096007809104a600941bd81a522961c0c0468b2504b22a4a012c09104a629840078703011e2c540468b25004a2b4c54981a1000a2c2c031806f10260a646228ee6804b024c3e2800f0e06023459280251525024e1c4808f162a0ebc048825311ee14d4097802911d2130a048c08f162a2fec0478b150b2e4b8c0478b1503421a5403f408f83e62aac530808f1652023459286310e060244337852f01262b4c54981a1013e06fc57f801d1616205c13b88e709c617d40bb409f8dca19ac38f834b20ba1f5c3d5853f0609024e0478b2901221b94335871f069619bc2978a612a9e1ddc11e829915fe0fbc98e81bf1cb502465558249011a168c381830b164a2114268812f06f6022c2d188452082216454981b115a5023e5558051011a2c9438486fd0c62168c47992d9111222fc047859d0492027c5b8930920ce0a2402381e6811f023459286fd25b222fc96687db001e090c0b7408d83e60244594808d035e2b4c0478b150c6e1c0c5b987db15564b0c1a786d9053253944da4091835e04aa046c08f162a02340d78ad30d8616242ce800f0e0618dc9528a7d07160e3c18186a712de2b941f084bc811f06bc1428f190ec502361298e311089))) (q (ReplayFast.packedGroup 6 0x1c2401c870121f600243e580130032156c2d080c5108e00f201fcb031dca078201ec4bb12ed00665c68dc11a2a37ac7ee8c5e8017002c00c8557007a010c8cb803f00e61c5433487c908e600aa039c03d0032010c8cb808c808701cc01e8195001601f432d8661018a027c6a1804280fb002c039803d032a007400c85570aaa14bc0098847001208d496e86f1114e213c2b7845d0ea501ce01e800b01ee000c062809f0026211c4e78976807b002c01e839680c315542ab878b010208a403981ac807b00642ab85550a5e002c00e803d005601f43c58061094a210c0518a5d0796031c3ad80df19b60db438f82130026211c35f86bd0c420aa439682350d1608c4996828c818f0204114836d0e3214cc1a982c70359028e00c800b007a00ac2aa807d00c2210c82784a50aae1e2c00180c51dca22a488a809f01460204114836d0a6606b2051c0190aae023c118407d807a00ac0058a14807b0024009801900c201f4062800b03e6211c01e86f080fb15542ab878b07fe01f4114875b19b619b203ec36d06be1c6c127407382e6210c14b403d80161a4444f8c5d10f500660058019007a1c840ea83610cae00ac13088430f921e1488a81cd045602041148527137a06b201ec01900fa1c8c00586bd0d7e3d14015803d003a19bc25285a70a4e210c2528261039a01cc158836d05160f9c1db836d05160fac1f3818d01c101f600c86bf1e8a00ac005836102d2256201ed231120a0d7c3c740198012004c00586910006007400c8d4300561294421807d007a028c296403d8016004c3488003080e00f4021407d839a031c06d8761080e1afcac2401980322504009800b139e000c062869104610066009800b0d22000c62e807d0032319402141e1818a25da03ec01300161a440018939008703141184019803a002c00980030d223174051852700320d8402183f90cfa01f40b4c8430399028e24e8235108e25da03ec3610016149c49f83650bfe0a3c1cb4061801608aa00cc1310e4219f435f807c8017028c00580090111002e00c800b0a46003600180228017002400580bf01460034043825b02d22f9400185b500c207820b4c00b017e003412d80a30032021c00480d70046165c030c79306ae100414a8c410aae0d841118168801b002c00684e300c1002e00c83a5040a2f9400580228413227c41093350dd2029e04989fb283d008e0628023013f1c0c37f8c2906b61932030c1932666269419a8633126e2ecc0ab889e801b007400c86170146027c5f28d5d000616d403082110019018604f8d5d17ca16d400180090146018410887930c42100c6b5821680c3000c0958019003a018437480a6813f028c00e80190dd208242cb95831c62148c04882110c42118c6b58403013e085e45e80870ffd084629185971c6200743c983ff041f38c42cb8233247e4c6404882ab0f2622ac7e193a28413028c00c80091c6e0224011c2030045022616881d901123eca101c33519d5008e01181f78d561b2c36886d328e231e40be8c1e81471ba402dc1c10199006600c81f502fd00669dc94a9232e127400e81f51fe64024a9d83a10b6a00640bd954702920ca402d825f0396100438a87190f1603541b680a30f1d07d60e0809c83e7000c3bb868a83e31c2400980390e0225dc0018b7d0d15013e0e0804e81f7287c07d418d82ea063440241e78db62f42067d583019d07760ee81c113d22bba0eec249066a32d20ecd42f050a06ee3c2801482e30ea40488171093a3f34aa3931b040a182a0ccc05927d505c60b881990cce0a143c24171835e09e43c08199042205c20d7c6bd0b6d066678686bd0e3a1c7c1b0800904f2036469481990e8906ae3ad801481b3036406e835f0cd24822082c1a9188503ce1298d030c6a1c0c251830d24261eac43a8cab01e63624031883f10260f2c12481111af6165c3c983ef16f219dc69683ff179503ce4eb89290216191415f8d9104920d2c17886e5045e1c7a020cb7913ae03cc1688249189e094c7d98cab0c7a196c681854106163624317858f0c1e04148be887310f20d340df914b0f5a0ccc0d28041058503ce5bc8d910dfa313c12992151f221174696806f11f60e2c73d854080a3014407941a380a20e420d0c0511339065e028872683231f4441b81bf047223fa0c7cda109460d0c5c4418987ce06ac1f1405d80ba4c72030c0612a9d061e87f8cd482d71c2401cc11f02d600e40c38dcd221a14340e08afc830f047c0b580391e1e2fdc08f816b00723c3c08f8a0505a207040c1c807001d05f6317830d198d00e69fd942f050a1e1401c8171a42a005201cd3fb050a50bc3c280391f66005201cd3fb02ee08140958285018a50bc3c2802b031e4d8413c818902e21a7401c878106d9006e1ed83dd003500e634e86bd0b6e30ec1ed83dd20e642448548f291d320ad401c82ca82e305c40ca4177802652320b8cbcd000505ae08f8f0f025304a40b88d0b165605aa0b7c25b0b2e05bc73d416b98ae18d45c2816b038203340439213111e1eac8a581771c62569c14b8dc91a720bc414f89f682ef2814129825b04ba0694097813f1ad201e41d4874082e304a408f816b0fde096c0b8833502fa30844c682250c6a32fc4ba8cae82e3000c5f2859702df1e4c1d2843682d72fdc0aec335177504a6094839717ed04a608f8129291a) (q (ReplayFast.packedGroup 6 0x14c2c5830b06ba003c01f85a316621c041858fc08083019402c86e100a6010c35e808b1ad235ec69687010a6209dc6c680410b71022e384803900ca0c2c02c86e1276a014c372824900861b2c35e87010a623bdc007808b1a8e2884046809f0b261644051865b120a187c3b283ef1f86454c0a08133010e065c0e380fa814709dc6f8409f9a8e14c4380830b28be488c4fe80c0811b33ec03380c081170164021808b0dc2500435e93ad0b6d022e37080650a621c041858059276a014c372824900861b2c73d93bf07160e6c1ab9223229e0c942e885c320e9019602c86e1276a1b9412480430d961af42518dbb1a7a01942c5858f1ba6376c37080591a7a02446ee86331b76128c02193ad1cf50196380830b24460e2c1c785b71ba5016637086e50492010c02c94110ad6019c045806519aa374c1858c5904aa063a045d3b51ac232ec9c8881f096204fc5bf40658dc21b9412480590ad6019c03281550dc21b9412480590ad6019c0328cab28224ed436587ed104e07fc48740678b16163c6f640658dc20164a0893b528da20c4a2f8873109a20ec185856b0dca092402186cb0e1200e4298835d20da136426d800f02260ee403383bd00ca3e440294065881e014c37086e50492010c365808b01520192045c0870d963a1c91140659b1a35ec6c480650e7a0c6411b82570345016635e901300b21b849da86e50492022c5e68ddd19e236c46f88dcd0b161c04a36882725ce243a045c0590dc22f346c640598dc21b9412486bd0d0a01646b48701202635ec0548047189d016634286e1276a1b94124804300b215ac6e1831f0e0202069a78b8e80b31c2402c803880f30c2c20940598e0217dc318934f008e2d0202ac6bd0d7e392c38a8f4480a701e402c86850dc2010c02a805317e610a405d405580aa014e357870500a501f607e8cec80ab01e402a86e1008601f41e1825317e62f1c1858343167501f602c80790d0a1b840218bf31c2602ea03dccbb19da2d6424887f680f31b845f4405983b20f3202ac6e1180a1b84372824900861b2c2c5805500b20c2c1e6801501262f3c5f487170e061244911838f26fe2f6202cc6e1178d015637086e50492162c318805380861b843658093179e2fa438183f080871b8430b8c3f0dc2010c27e861700a630e431886e504920954820885b242633da029cffb0dc21af430b86e504922fd4809803100ee021c271825d01de00f41098019042a33dc029858f0946368462c81e70eea568a029c6bd0dc2010c30b8bf5202601dc12e84e3010e00f410980ef04a610a427e805301e6313a029c4e500da04fc22340438dc22fd43708077007f1b94403403186f2049200cc0190dca19ac1b3871e804f18cc01340299be2348ca51845880471c04a21401b84aa345a00ccf0f00b6006c00c93bf06ae35ac1148f5300460a5417d8369016a1c8a011c01b1ad603541168e7b07be083a00dcf0f0036016c11482230256002c598801905f60024620836908d2336c68e807b03d21c8c35e80b50c4e1d949d1818900f2291ca20401b80323c3c02d822d025604f42528087052a02f411f80dd115628b41c0401980160064787812b180609845ec8baf180a2cec07c85e6803300641148290803300646a28d6b040200a200cc019003607a40dd401b9ea6035416680b518f500661168290801b0f7473d400b8086006400d800b006200fc7c88599000600342da802300a61032006c055001900fe01f80188063006400d803125c60064005801b008600c402a805880e71ba4999808b012501662ca82510006031410486f080ab0cfc4978851075e02ba018c0430032006c01885dd00aa103402c8149033212dc0864055a2ee010c00c801b0062002c253825f076601549974057885e1a8a021c01b0386006201fd013003700c400c800b017e006c2cb87930776276c122820711f9006e00d82790016310c0fb805680370064021801b02e2002c0398595007d01ce021801b1e1a0062021c00b003202fc5f080310b2e1e4c4ed88fc8037006c006403d8ffe054200dc0030016006405f803d04ba096c01881d101b20c0c90a8fb300120fd42278c3b01120534aaf874311261e143b08139041a04b4062801b0b6d00f60ec800b007a006405f8be122ee23f4006403d8016006405f8be122ee23f46848003006205c462180c521fe064c999887b194d00c600c8073017e00f4016803101ae45da01ec01900e6010c13c86cb0d7a002c01e88fd020a015e00180c51a1225da01ec01900e602fc005878f28a20904174835f0079010e02b80190086002c039816f017d01ce2b5801880af0064021800b0cb22f8406a871700ad010e02181c10dd2002404480cc80871b94005803f9a1203140018203046100f61928722803300640058013045600fc01e802b04c20f2c23b880714ba1f740f8403d872e002c00c803f16fa08ac4038087007a140c8b780850d7e1e042cf8720807b00fc11580130a3e00f4265932a807f08ac179802b044a098200cc019007e010a00cc22b003201ca01fc019007e08ac039c807072d00fe0058013007d0066005801906c2004c0398043007f00fc179822a807f000c423803e80e731943308009136e0c0c1cb40198262279400c85530087031462e803d8016004c42381f080331b9438f867513ca04c400581d10006) (ReplayFast.packedGroup 6 0x35451987611ad6167a040c2f3016101ee115807e80d7338466e8ccd03de32ca024c513039d00ce0fa900a805b00cc01687e2808702e4a81403ba6e6083427f922e80730ccc007401f8076010c0358b8519920c2c00f8dc30c62012401c86fd18ae095403d8dbb06022fdc8a59325063a003c04e812f010e108447a87b51a7101ee035803b00922fdc992860d001d0126035803b0102007e01d806b17ee01ac01d807f007601ac00f8d390086315c31a8cc906162e1409481270602120c8a5847f1ad1007e035803b18ae2e14021801f1b7605ac6648333001e119431a830b023e28a418088fb22960e2c03c8d69013a021c2df804911e901e609f831d04a6021ca1694230339007e01d806b170a010c62b863519920c2c0b5811f0602452c992800f045a18346b4813f063a094c2848087052e00f414982fb003e030c141406b82ee002c08f86fd00d6002c08f86fd2752010c366942509c6070403c817700f60cd40ae8a9f0fde021c116825d007901ee36686fd00f601ae0018be51aba165c1d2839b04a606a414c833500d501ee9d48635066a327c07a8cbe80f3002c08f804300f20cd465f81ef195d01e60bb80430d0a01ce329959f075213ec0bf8315024208b42c08072808700ec02180791b9a004c6e04079808600ec03c807b01032e146648dc31ad20c2c62b813f0c72095418e87c5271e00e203ec38f05ba107a03cc07900f7010c0bb4079808600ec6e1803b18ae095431c8cc906162fdc0b5811f14521b64913888f10b6452c992831d001e04bc03c84811b9101e62c6903b21fa0e2c24784c2808700ec0218dcd040a00ec62b8cc9170a34e403c8d69165604fc199800f061606c48a58bf7063a094c4ae40798666003c502856c8087002c08f807927f601ec19a827912d232fc6108c8d008613dc2b68a9e80f709e4015800b023e1b3437e80090196000c19a8c9f197e30843a78cc480f34fec0058070808718ec32992d080771bec280850713d2048c01c80b709c61bd4365803b03822ba201dc4910962207c41580430a721e7c26d83230075010e4e98af900860452038d5a708f6404c98b83a50b2e21f4218406b969a30840378c8c80cb145400040598026528a02ac5f70131014e11a8c3880970c8ca274043826e16b2020c6430daa0c044da92d923222db4431888903f62dd434b82d7034100fe01f800b1e1e2e5435b8041181e002c6ed85a30a8a347c18682151b5e0d0c4878253104625745ee888e8083002c787807e807f00fc0e08ae0807f002c4f48d88806b00d400280350b0200fc0268034807f00242438475035500d600586e10d7a010401f8055009600d4021805300b21b8431486bd00ca404c6d440658dc21b94124830b09223bfa02cd0131bd9014e02180350096010401f80550dc21b9412486cb00a636bc248854500f1014e37f86e10dca0924365807905b2124462a4043806a010401f80550dc21b9412486bd1b12404c6bd82d9189d00d601f80530dc200d47c88d8c806b014c020803f006a01543708545008500d635f951b00aa03a437086e50492163c0338e03006a072c07340438096010401f805500861b8402c8daf092251b441386b7096101660258041007e015402986e10dca092402186cb0d7a0164317830b18aa01ac1c585b7087101661858eff09223e446d8404b808200fc28886e10dca092402186cb0d7a32ac65d807d09221bfc2c78c85061a488c1c585b718ce337a01fc6e1008600fc6558cd51932016467886e10096337c032838b1cf633b437f807a80cb18cc3708cbb0922186485a40598dc232640258cdf19761af42db80910716500467687eb2091012e3708cbb0dca09242c58179103e079c642403f8dc21b941248043007e128c6d08d3d00b23774032804b1ba50196370803f1a7a01646ee86331b42128c248830b0dca092402180651bb618140c7406586163bfa02cc6e1007e285c1998089001d00fe3708333001e016401f805280b3016437086e50492010c365806500e21244598830b011a02046f88d230b160e3c38183c8810312441508d170e060202046cd471aaa2fc467c40718dc21b941248d7b2ace313c0a5804680cb1b84372824900ca36340388d890b1e18fc2a082bc80e339ec1c586e500a61b8402180651a5a36342328e3104a61af4627804104921afc04683db16f2093434a8e1700e102361d68e3104b60d5c04682b1079e0f7404f8e2b1c6e1734719409f8f72084c8b8805a811b023402d4065808601640329049104a204424886e1085220cc67c8d23186e2d9423282e6811b021c9d18bad1f8614b40cd9287036501961c58059008639ec3708d5309220c2c37282490d7a3bfc2dd825306862e5202cc0530dc2010c35e8d6100ca1b8469a86e5049201646d7862d011a36c431f8d0506c63152046c6e10dca022e403805a80b31b8402c812b1b610166370805903fa2dfa02cc6e11a6a11943198825102201b421140418dc21b9412480430d961af49da80590082358465d8d970e020c2c03284af2446209c2c5858f1b5236bc0488db101663152032cd3507160e3c2db8da88083016437093b500861af40208cab19aa332464c853100ca12bc40f8821106e212c8718a2f245a0fbc67684d319e101961c5838f0b6e337a020c70900721b2c37086e504924ed402c80650082)))) (q (q (ReplayFast.packedGroup 6 0x4e60018d12826f000c29e4133800652aa098c00325cd04b60018cf68257000c5484129800610a2093c0031661049600185408247000c18f41218006280208fc0030a15045600184408227000c1bd410d800607aa083c0032999041600194728203000ca1940ff8006500207ec003279903ee0018a1281f3000c6b040f7800636c207ac003197503ce0018d0481d3000c6d040e7800634b2071c003193103860018d3481bf000c6aa40dd800634f206dc003167503660018b6a81af000c5cb40d380062d02065c0031955031e0018bfe818b000c60b40c38006313a060c00318dd02fe0018c588177000c63940b98006252a05bc0031bb902d60018cd48167000c70440b18006355a057c0031a4902b60018db48157000c6f040a9800633d2053c0031b21028e0018cf8813f000c61b40958006348a048c0031909023e0018d02811b000c6164089800633c203fc00316c901ce0018bce80e3000c5cc406b80062f62033c00318a9018e0018bae80c3000c5e3405780062dfa01fc00316b100f60018be88073000c5bc402b80063632009c00313a1003e001801300f6303c68f8c6d0872007412a858100062e54186800f1c0e50cc6ed8707112e1f1418e8ced0d6e058c01c401380062e540098d89007a376c0158dae807b000c02d8581181d00ae001800f1c0e015c86f40138006016c51d856c801f000c68f8003002600f400781711c05003e0018daf172a00ac6ed800f003e459c41f806318d9003e007803d800633b46d786df061a1c0c0158ddb00262e546c486b7042a243c2488343103e094c39885890b71003e00181c1001e52a4009402b800601fc0018225181d004e001801d002609546364013802600ac112807a8057000c68f801300f61944001802b003e1c0c5ca801d1bb6380c205883722ce36ba015c0030e0631b45ca801d007e004c51d802b037200f486780671c0601ac12c875b229601ec0d2812f00c1019e00989c50006007401f849d061a1c0c636824900ce0b82035c003172a007401f802b007a004c51d81b9219e155c3c587031c060444124807b0ed2023a015c003172a007401f830d0e0631b46ed802b002628ec035834b00e2380c08882590492452c03d86e50262069438f8557025e01843e540718006127400e89e50492019c9de877903be060a035c30d0e0600ac87a403d837206fc2de801e8057000c21c40138006303a005c49d003d000e19a800b002600ac115839719c21bf401e8807240a000c26f80c50d1d00f6009802b001601ac01583970b0208aa015c6e90056016c043803d00e200341d485030bde0fa42258581010e0ac4083917080e300f401586e900b6021c3f7825d04b6002c038895f195232b404684a303de3272038c7ef04a6025404880710dde2f941c5813f0aba1acc9a84071812200ac374805b010e1fbc12e825b00120234129809500e239ec1c5800b027e24ac9aa88691ff24d62038c00b135a024401586e900b6021c3f7825d04b600240468253012a04fc4478089229613c40d281f8807b00ac374805b010e1fbc12e80950016201c13c92151f66240c9fa920507b60e2c00189ad007a0b6c4b6810112bd00ae048800b123e013c5cd80730ada01c4142941f032600ac055813f0142027a039c091001651f437e80950dd201cc4478823014d027e0d3800080e70f345cd8091001651f436686fd009e0254374800d2952140c0bf80730326007ca608253030e1e84013816703a5025604a800b173618d431d933300e22ed204ac6e90fde016c04a883d127a201c90a8fb3120609cc1ed809985b6085a04ac00b00e2070c101409180260cd45a88b3d012218bc31d8b5503862d1a048c335120e4f0c0098b51165a1fbc12d825d010e02344e981c1012215b45a4409180162d6c0288b4a811b08b428487e300790226001800b0d1d0216292801e8107433c00f40818b4616242ce821f0b5d01763048541027e292c35b405393163f3200ec01d010a01ea01cc79b003d007600e8dd31a2e37d46d48039003e2e3c0718266807300e46d4801d1ba6345c6fa844104fe337a01ccdd31b52337c68b801d1bea0d3c197827f00ba22fc21c82990fa61e740c2401d8072374c00e82f300f500e600e8089001a020200ecb8f180a345c6d48039171e345c6bd813f01122cc4381801d010601ea00ecd7b003a014c03440838e0602b42c08dd28073337c04480831ba6183401c4089980a194403d40858b023012041cdf11a8e1c0c041808507de3a4caa4852f09c609da042c703225e204c33b8c6081071c0c0564081971e31846f88d7b0aca04fc68b8063104e2ea202bcced1a3e0d3c7034033803a007a006d3d3001a07d4433400d80660034115403380fe003628180810066003402b8083070643fa041c1cf0026007c6cc8b87001606fc6ea89f128cd015e040800d0026015c0058397066a3e440354057801a00cc00f850307060724049400d80660e8c2108147071a0fbc28184bd091e007c00680831f220c7c02b85e48107003401983a30842051c1c683ef0a0612f4247812f003e034c02b85171076452c2ea4057874610840a3838d0a0612f436386bf010200cc29780ff0e3a1c849b48671010a020c3c2400d874610840a3838d012a140c25e86c30d7e02040199317021a0e0c7b883fb00ae48fca82847d001a) (q (ReplayFast.packedGroup 6 0x1f44447914b02ae222402d81750142035c23281cb034a094c12a82b70576007498e86991c620d2c016800e8003012402d81750032071c045800101b200840354001a426204400586f702ea000406b83cd0043072c38187070efa05d40f2821302210006005817503963b9c00083ef028a057c0c74019811600640d480b68033006401080530066003c024808b061a052c0358063002a035414f834b21ee458ca7940538092008400c800f038e037405f94bd016a0a7c032802d1382028404e82c30f521e948a587d110de069447f861102ba06e4029409d8142003c14f82530636027417894fd09720b0477c80010f4a0c8c4378ec10c22183c0cd811b0b1216ec02995ac813b0db47d68213027a079443b810a80cb037400c800f0092071c1a594f30fae1eac43a810b027a01941298fac80cb0a7c16180a1138100b631e863f026e1c7a010c01d0032003c024808b004204f40148055016a053c05f40218032003c00e80490dca008406e80bf053e10540b5887913821eb418240218dca0994007803302ca06540a5801d009201ac031813304c240e200cc04901160064010802d00c601ac014866b032d00b601981c1019a022c3068029006a0662010c019004200b4031402180320084016c1c1044a0332010c049006607040668021006a066403581770125008627f8fed26e6113401040198382031c08480cd0092006405f94bd01ba1c0c043802d003a3c64032402d819a0954016809d01d2167c24b866f0e7a04f2084c0cd003202fca5e80dd0212007412a8111005b128c0ae802c8223021c04e859f036a066c04141098a46238c0324021806600845fd86031219019605f80dd138202840ae806481e3254c00e4065806a165c34a8064810301bc0d18676809301cc0e080cd009208940e740498212027c051808b012a01240e380f10c7a020403f912f102619dc40a81d307e60a640c1801a810303c431e808b012a071c084860110b2028c024912f1026027c346807f0cee0fbc1f9800f00de007400d81110102187a078c049038e028c0458095112a1cdc89788130212027c078807f0cee0fbc1f9800f00de00740e28054821301240e3808b0066025404f81cf00e602f60518263102601fc33b83ef0f660e2c42781b1229607040b480cd02de00740378079011e0216005819d01090126045809501461c0401981cf08ca027c37f800f0092454434a93790036389a024c07f02a21bfc00780190116025405187010066073c23280731c2e384445582b10092033404381cd021245c41ea95450179073604582b100320bd48b8809d006905be1c5838f011e140c0b741cb825e072604e81a6838f022c094401f831e50c400f40a7815a029c089890e8377257402d402d871e0c749ad87c3104e00b20d9d5a7003906b673d8e310716094c38541ab81ce04fc06c41138226029a0a9c66b0279047600e82550281040e08e815f1a62054a06fc129027a007408188950e6e015406f80f10c86011c05d41038dfa1acc05d81030165064600e813d0252064402c85e110b60954909809e832304f400e858b025216c442f87c502e505de0198497011600ec0148177037e02840c8877503c506a6045814b0799065e207830d007600cc045801d00520954372944702ca0c741a587c10f7621d43e88fef0682003c14c81970e510356019863d061a035409e8939288e148c297834b001e0fcc0a5809300c64f548aa94f281ab18f431f800f01aa0a642078129006615a40bbc14b01b504de372813c80df2254718881104a619dc623806e81df270429780ef0add04ae03f813f011d0326321813c813718f432183ef02ed01164da80b2805300a41798004805304f400e858b00760324002802900aa04dc02c8089044a0c2c36e80b3063a1bf43e087bb10b61cc41c3848f07163ddc0954029824e04f401d8029019204f400e858b00760114002803b0616026c2688255044a02ea06fc0df02ce134418580e28193300c093813d003a00ec0c089b310be1f140c0831d061603220d1c3f3001d052e2c08004811b03d403380ad002e03ca022c01d029602340228090833f00fc2a1809082a3027c05080a2822704fc038403b82a200ec097910f0a36044a0a8c03b221e04660a880da8077067c0d1812f033e06a402d87fd2a5a00ec08c41a98aa604bc0d484ff04de48ba0d4c19f00b505060a080ba834f002c25f40fd81fa02ac29880ac805f0634236818f010a00bc82741a3a6e6016a0d0c18d03250676005852f245a138c22184bd1f2a063a0ccc165038a065e4ed8602832b1444204401f8a4e007a0c9c529003d063e295801e831b0ffc00f41898a9e007a03ec557003d010e2aa801e805b18dc03e402180860084016414f8c5e053a075c70901d5061e3818286830b070c00e418381aa003a0bfce31003905de11e813c82e705a418e4171874a4c5c1f2416fa012007a045cf0f03b20fd4045416b861a089a0b4c30d061602420b3c2551d2d058e403807a80a7103c1f783f3003e1fec029416180c20314039827f012502a619980a880bb00f4006806a8007000c02e415d800655c200ec0030039012600180488053000c014401b8006006a0aac00329ad05460018662826b000c09a414b800609b2036c00300d905260018608828f000c0ff41418006058209ec0030491) (ReplayFast.packedGroup 6 0x2ac001800d000202cc175801d027a02ec02380df0e0204bc0e081c88037000409e80e101d203dc056846500aa0a22008c0110006006c01185b70d861304281804e80470ea4001401b8006006c0bd95072b49006e2a38002802f0fcc05840158006004e00680008023004409e8c03003a162c0c08261024638a499f40118116031437e800309520174049806300220604027881901b6031c0e982ef05e218f43504011803a18e403140078c960bba001c0070006027a003c007000601ca003c007000601fc047801100261acc079812d0685004e0018017025609648a581728023000c00381cf002e01fc009801b002202bc08f922710220054051808101790056001857900350046001801b04a6569c00040078006052c039400380b6001c116830d00261c0c38387c50006005418e8253002221ec44480170d0a008c1a5836d05e2047402685811f5a117471880c501d61a62011c7030026225c3e88007061a1c1c3e28003002a0c74129802329e609540bf800e8047052c03140078026000c00a8011002e02ac00380b4802b00ec0ae40118002016c00882f300261c0c456877b112e1f4441b805b02ea000c25180fb1382124c8b48569037e150c011851d03da0b4c785843f01c9004618680130e061c1c3e2831d04a600040018033017e09540d940038006016a003c34f0059000e001817500261c0c38387c5115a209c44b87d1061a010c0538007004e015c09f831d04aa023400e81ad001d001e00b8039002203e2001c03500261c0c00b88ad104e225c3e8889510ea1eac42d803d0086001c1a580030e3e007401b801500620a6409e954f001d001e000830d0c8a001c0c6800e8087030c0a4890f00cd00560098703112a216c44b801712a6162c06181e700cd000e1a58015000200f42b28f3d0006010c381801300fa14bc43d884b0f160db4109895b0ae6138c242845d02e100f6001852f006a00043818013002e225c3e88837112a216c08285190a2e09a41f780d3000e0d2c19e871f0c7a00dc00e81c3001e56a415e40378c7a03b44a98153001d001e186931d0c8a0a64007872908c603c409e4003806a00043818013112e1f44186871d0e420d2c70e8003003a001c0df80d30c8a070c00740078e06004c44b87d11c3a06e40c981172025000e3818013112e1f4401a872106964c7414c8e1d03720004001800f2a9e068409e810509ea067a001c7030026225c3e880350e420d2c70e81b9263a1c7431e889510ea181c2c6817d2382000c09280d307de001c0c9402b839e11940514017802e022c08f803704a6004c0b4802b028e1252015c02b002e00dc13081c1019a201c902800f02d200dc00b802b04c2094c04580131f6618f4022831d0292044c04b812a8057005c01581c1019a00dc240803c808b047c3df403d9f66485422783030116021c14a82ed0d06240c13983db0012026201bc02b0376005a015c01704f200f40498491002e022c06286fd00262fd408c8f6a802f02540158017016e1c0c00988ad104e04c448780f6802f005c0e082f30199005e009800101661bf438387c5012a005c00e80590262069200bc0130002005c04a808901661b6437e87070fb60d3c96180370089005e0078013000202cc37e87070fb6030400080b30112005c04a402d8db200b406489b48063095455a867e805b1b643818897136a1f4431e86412586003c14c9552804f09fc0284013802600860e080cd025203fc010863b090201aa010c1c1019a1204031401980961c42009c0130246004c00e86391f22018a009c2050026070c007862f0181004e34281290c52003c3188184800300642b28001002601dc0e38001003215940248703005a21ec42580210062119400984e3004e14bc2b98213090a167a013c0130002014c01c8019005a071c02487030aca00840188465061a225c3e8888f0f8e452c44a8737102200d438e8721019618f41a586df0d32464498e818705e206f4032813b03ae076c0138ee711ce131c266837328be0cc42e2814280cb06941298bf5090a0a5a009c00100a600e40098019005a071c02487030aca00840188465112e1f44447914b112a1cdc01a82770f7214bc29d853704321c7439080cb0c7a0d2c34c931d030e075c80381a480a7006401681c700921c0c2b28001004200c4232830d10f6212c4478823006a139424890b502f24d3c1c5801d01de1c8473d834b001e1914069403181ce00c40d58068805b008404580010056124400c856509fa012438181c7269e035a010c049000200642b28703011603e407080f700ce119489781b10ef6452c0498057061a1c0c1f688fb2b4600741c580790241000600c80490e06071c045800101c203dc8979213111e225c409885b0f56452c3e8805700da019c77383ef0042007416a895300ea0a6409e8729001d0086897884f1026020403780848003000424b80190a62012402d8703038e022c0ab888f04d21794425914b01ae036406983f3245a009c00780db09c6084c0438f19036e0074097878c803f002c28181a7097a0e64081801e8003002c024805b02ea1c0c0e3808b0002223c8a580210172072c0d282530272140c13584bd2b4a056c1c581908043012438181c7111e452c02d8175004200b40e581a4805b094c0b395a5003900860e380490e06022c00c8001112e))) (q (ReplayFast.packedGroup 5 0x564566836b202613e2003c0010006003c37a86bd13d20014321943f08de0dbc45f838b104216dc4bc890e8007000400789e9000a000c006800b0946070456f8ae715ae02942378ac515ba0e94003400f800200444f48005001e518a008c00103160022007c001038227a4001800b0df6138c5798aa916122c9c52f92fb0922207c41590e90a720062006d1570001002e7878000801300044f4804e800f00040d786f4800b4f4c0004003a21e000600a80030012001c00280070296001c0008d5b079a001c0a58001001a003c2ce8685000600240058007005e04a40278073026a0184062820b26e500360018009000e181c002c00509fe4dcc0c4810e8013003404f8009017605041c980d2801b000c0068011000e000c00d806a8023000c003801b0c76002406d80c504ce01ca004c00704f202b403380f70c6a03d407985f300ad001e004811f000e0004001800d00224fd40938897106e005c0098094802f0024001800d000e00049fa8127023e21ec45f80fd002e125c1348071000e000c00093f5001203f40068127023e21ec45f8017092e09a4196803e802f02b419680f4802703f40e780f3015e0bbc04d93d48023000c006800901fe003c07e811f0e0e225c00987db106e0fcc9ea808c8013000c00093f5000e000c00681290012002c08f80010e0e1f140b4807b0a0609ac0d3812f063a094c0ad8180800f000c006800700420584063400780024814080800f0022007401080070026095400b80910abe00fa00bc001240a003c0038017015a258c079401780420044001801302d20004902800f003a001c00b8071015e02a43c8801f0199005e0009205001e005c0e78fb505dd005e14f84152585004e05880e101ba038c13f80a28023000c9fa8000800f000c00080bb27ea000c00680bf00ce0454177863d1f66018a000c13d0002003c01180130116005c07f80110176019c00380be8023009400880130006022c7d980cf0ada016a012c01d0002005c07f80230026022c00786ff027a1c1c3d68025016201c40838304804b003c37f889710de007404580d10c962db43ae8154802f004c7c880108027016c00180130022000c01288e3000203fc011810d000604f4068800f003a007c07e8b6d002e265a012c00d0005008e00880030037183400240018022000c78c8001000a20d401440018002000c0088f1902c50006001800d1e320074093801b0046000405b809504fe0222000c003001a00040118f19024e04f400e80d10c86009c5b6813d0046190c0018f19003a0034093801b000214bc07e8539010606e401280b4804f00ac0aa82f68047000c78c800d0002) (q (ReplayFast.packedGroup 2 0x16000800313d2295409f80090dea1af4002814d20262a243e68563158d001e000800f000600144f4814d001a002c37d84e30922001c1df8aad163e298c487830b103e0d0c1298011162e38c454a85e9164500462fb8e2109e9001e0008003001e004437a86bd13d2003437d84e3000a1bf429c8277000e) (ReplayFast.packedGroup 1 0xe0800113d2017c000800f000627a4006800b000e077457b8a5511c21bf409f800515da17dc318816d0081)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41735 : (runProg 6 (evenMask 217) (s41735,get4 s41735 0) p41735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h46 h64 h91 h94 h96 h100 h107 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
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
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s41735 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z7380,(R u1 Z4 1)⟩,⟨(R u71 Z739 71),Z4642,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1911,(R Z5178 u20 20),Z1911,Z1911⟩,⟨(R (R Z2690 u20 20) u36 36),Z5868,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z184,Z3823,Z7662,Z184⟩,⟨(R Z968 u91 91),(R (R Z4769 u86 86) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2071,(R (R Z5427 u91 91) u93 93),Z2071,Z2071⟩,⟨Z2876,Z6858,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4055 u78 78) u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1225 96),Z4882,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u100 Z2282 100),(R Z5547 u93 93),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6978,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z553,(R Z4357 u91 91),Z553,Z553⟩,⟨(R u65 Z1695 65),(R Z5031 u78 78),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5780,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3470,Z7153,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3708,Z7462,(R u65 Z23 65)⟩,⟨(R Z784 u32 32),Z4685,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1949 u46 46),(R (R Z5214 u86 86) u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6163 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z267,Z3860,Z7720,Z267⟩,⟨Z1044,(R Z4806 u91 91),Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R Z5466 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6885,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4152 u20 20),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1346 28),Z4899,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2334,(R Z5583 u93 93),Z2334,Z2334⟩,⟨(R (R Z3260 u125 125) u128 128),Z7026,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z579,(R Z4408 u93 93),Z579,Z579⟩,⟨Z1746,(R (R (R Z5064 u20 20) u86 86) u107 107),Z1746,Z1746⟩,⟨(R u121 Z2551 121),(R Z5800 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3522,Z7220,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,Z7552,(R u1 Z40 1)⟩,⟨(R u65 Z843 65),Z4723,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1993 7),(R Z5262 u86 86),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2827,Z6725,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z317 7),Z3883,Z7798,(R u7 Z317 7)⟩,⟨(R Z1100 u30 30),(R Z4824 u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2186 u122 122),(R Z5482 u91 91),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2957 121),Z6905,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4236 u86 86),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1469 u30 30),(R (R Z4935 u78 78) u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2413,Z5738,Z2413,Z2413⟩,⟨Z3355,Z7059,Z3355,Z3355⟩⟩,⟨⟨Z611,(R Z4554 u107 107),Z611,Z611⟩,⟨(R Z1787 u36 36),(R (R Z5097 u20 20) u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2613,Z5825,Z2613,Z2613⟩,⟨Z3568,Z7267,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,Z7612,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4749 u78 78),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z2033,(R Z5301 u86 86),Z2033,Z2033⟩,⟨Z2856,Z6761,Z2856,Z2856⟩⟩,⟨⟨Z334,(R Z4013 u107 107),Z334,Z334⟩,⟨(R u71 Z1163 71),Z4864,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2215,(R Z5498 u91 91),Z2215,Z2215⟩,⟨(R u121 Z3045 121),Z6940,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z515,(R (R Z4334 u91 91) u107 107),Z515,Z515⟩,⟨(R u96 Z1589 96),(R (R Z4972 u78 78) u93 93),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2452 u107 107),(R Z5759 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3424,Z7101,Z3424,Z3424⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4594 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1862 100),(R Z5150 u20 20),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2655,Z5852,Z2655,Z2655⟩,⟨Z3609,Z7300,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3670,(R Z7386 u116 116),(R u1 Z10 1)⟩,⟨(R u71 Z746 71),Z4648,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1921,(R Z5184 u20 20),Z1921,Z1921⟩,⟨Z2729,Z5872,Z2729,Z2729⟩⟩,⟨⟨Z188,Z3827,Z7675,Z188⟩,⟨Z1002,(R (R Z4775 u86 86) u107 107),Z1002,Z1002⟩,⟨(R u100 Z2075 100),(R Z5454 u91 91),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2881,(R Z6867 u116 116),Z2881,Z2881⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4067 u78 78) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1231 u86 86),Z4886,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u100 Z2286 100),(R Z5562 u93 93),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3211,Z7001,Z3211,Z3211⟩⟩,⟨⟨Z557,(R Z4364 u91 91),Z557,Z557⟩,⟨(R u65 Z1704 65),(R Z5040 u78 78),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z5784,Z2507,Z2507⟩,⟨Z3475,Z7167,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,Z7476,(R u65 Z28 65)⟩,⟨(R u96 Z801 96),Z4695,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5218 u86 86) u91 91),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 Z2774 62),(R Z6395 u116 116),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z295 u78 78),Z3866,(R Z7728 u116 116),(R Z295 u78 78)⟩,⟨Z1062,(R Z4810 u91 91),Z1062,Z1062⟩,⟨Z2136,(R Z5470 u91 91),Z2136,Z2136⟩,⟨(R u57 Z2938 57),Z6889,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4184 u20 20),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,Z4903,Z1352,Z1352⟩,⟨(R (R Z2345 u110 110) u125 125),Z5710,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3318,(R Z7032 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z587,(R Z4416 u93 93),Z587,Z587⟩,⟨(R u100 Z1752 100),(R (R Z5068 u20 20) u86 86),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2572,(R Z5805 u107 107),Z2572,Z2572⟩,⟨Z3530,(R Z7225 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,Z7569,(R u1 Z45 1)⟩,⟨(R u65 Z851 65),Z4731,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2007 71),(R Z5267 u86 86),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2834,Z6732,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z321 71),(R Z3914 u91 91),Z7824,(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z4852,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2191,(R Z5486 u91 91),Z2191,Z2191⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6919,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4247 u86 86),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1473,(R (R Z4956 u78 78) u91 91),Z1473,Z1473⟩,⟨Z2426,Z5742,Z2426,Z2426⟩,⟨Z3376,Z7064,Z3376,Z3376⟩⟩,⟨⟨Z625,Z4570,Z625,Z625⟩,⟨Z1791,(R (R Z5101 u20 20) u91 91),Z1791,Z1791⟩,⟨Z2620,Z5833,Z2620,Z2620⟩,⟨Z3581,Z7278,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3795,Z7620,(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R (R Z4754 u20 20) u93 93),Z935,Z935⟩,⟨(R Z2053 u36 36),(R Z5305 u86 86),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2860,Z6776,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z338 7),Z4022,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z4868 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2246,(R Z5502 u91 91),Z2246,Z2246⟩,⟨Z3071,Z6955,Z3071,Z3071⟩⟩,⟨⟨Z520,(R Z4340 u91 91),Z520,Z520⟩,⟨(R u96 Z1640 96),(R Z5006 u78 78),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2461,Z5766,Z2461,Z2461⟩,⟨Z3430,Z7110,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z707 7),(R Z4603 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5155 u20 20),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2659,Z5856,Z2659,Z2659⟩,⟨Z3613,Z7314,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z7405,(R u1 Z15 1)⟩,⟨Z754,Z4663,Z754,Z754⟩,⟨Z1925,(R Z5189 u20 20),Z1925,Z1925⟩,⟨Z2743,Z6043,Z2743,Z2743⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R Z7683 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1019 u116 116),(R Z4781 u86 86),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u57 Z2086 57),(R Z5458 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2890,Z6871,Z2890,Z2890⟩⟩,⟨⟨(R u1 Z392 1),(R Z4108 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),Z4890,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2295,(R Z5572 u93 93),Z2295,Z2295⟩,⟨(R Z3234 u64 64),Z7016,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4384 u93 93),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1734 u36 36),(R Z5046 u78 78),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2521 57),Z5788,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3500,Z7182,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,Z7489,(R u65 Z32 65)⟩,⟨(R Z806 u78 78),Z4704,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5224 u86 86) u93 93),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2783 62),Z6579,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z304 7),Z3875,Z7783,(R u7 Z304 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z4816 u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5474 u91 91) u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2943 57),Z6894,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z447,(R (R Z4199 u86 86) u93 93),Z447,Z447⟩,⟨Z1367,(R (R Z4910 u20 20) u78 78),Z1367,Z1367⟩,⟨Z2402,(R Z5718 u107 107),Z2402,Z2402⟩,⟨Z3325,Z7044,Z3325,Z3325⟩⟩,⟨⟨(R Z595 u92 92),Z4532,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1756,(R (R Z5072 u20 20) u86 86),Z1756,Z1756⟩,⟨(R Z2585 u58 58),(R Z5814 u107 107),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3546,Z7233,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7599,(R u65 Z65 65)⟩,⟨Z859,(R (R Z4736 u78 78) u91 91),Z859,Z859⟩,⟨(R u71 Z2016 71),(R Z5276 u86 86),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2848,Z6742,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z326 71),(R Z3992 u91 91),Z7833,(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z4856,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2200,(R Z5490 u91 91),Z2200,Z2200⟩,⟨(R u57 Z3021 57),Z6926,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4252 u86 86),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1569,(R (R Z4960 u78 78) u91 91),Z1569,Z1569⟩,⟨Z2435,Z5747,Z2435,Z2435⟩,⟨Z3385,Z7075,Z3385,Z3385⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4581,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u100 Z1846 100),(R (R Z5114 u20 20) u93 93),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2629,Z5837,Z2629,Z2629⟩,⟨Z3589,Z7284,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3803,Z7627,Z141⟩,⟨(R Z942 u20 20),(R Z4760 u20 20),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2058,(R Z5311 u86 86),Z2058,Z2058⟩,⟨Z2865,Z6812,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z342 7),Z4036,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z4872 u107 107),Z1182,Z1182⟩,⟨Z2254,(R Z5506 u91 91),Z2254,Z2254⟩,⟨(R (R Z3092 u58 58) u64 64),Z6965,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4347 u91 91),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u1 Z1663 1),(R Z5014 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5772,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3446,Z7122,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),(R Z4614 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1876,(R (R Z5160 u20 20) u107 107),Z1876,Z1876⟩,⟨(R Z2663 u116 116),Z5860,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3633,Z7334,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z7455,(R u65 Z19 65)⟩,⟨Z773,Z4670,Z773,Z773⟩,⟨Z1937,(R (R (R Z5208 u86 86) u91 91) u93 93),Z1937,Z1937⟩,⟨Z2758,Z6091,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3841,Z7707,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z4802 u91 91),Z1023,Z1023⟩,⟨(R u57 Z2097 57),(R Z5462 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2902 u64 64),(R Z6879 u116 116),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z410,(R Z4120 u78 78),Z410,Z410⟩,⟨(R u28 (R u26 Z1291 26) 28),Z4894,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R Z2318 u46 46),(R Z5576 u93 93),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3256,Z7022,Z3256,Z3256⟩⟩,⟨⟨Z573,(R Z4403 u93 93),Z573,Z573⟩,⟨(R u100 Z1740 100),(R Z5056 u78 78),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2541 121),(R Z5796 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3506,Z7199,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z7506,(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z4715,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),(R (R Z5234 u86 86) u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2790 62),Z6713,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z310 7),Z3879,Z7788,(R u7 Z310 7)⟩,⟨Z1086,(R Z4820 u93 93),Z1086,Z1086⟩,⟨Z2171,(R (R Z5478 u91 91) u107 107),Z2171,Z2171⟩,⟨(R u57 Z2947 57),Z6898,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4224 u86 86),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z4917 u20 20) u78 78),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2407,Z5730,Z2407,Z2407⟩,⟨Z3337,Z7050,Z3337,Z3337⟩⟩,⟨⟨Z599,Z4546,Z599,Z599⟩,⟨Z1765,(R (R (R Z5093 u20 20) u91 91) u107 107),Z1765,Z1765⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5820,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3551,Z7262,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,Z7604,(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R Z4744 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2022 71),(R Z5296 u86 86),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2852,Z6755,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z330 71),(R Z3996 u93 93),Z7845,(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z4860,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,(R Z5494 u91 91),Z2210,Z2210⟩,⟨(R u57 Z3031 57),Z6933,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z500,(R Z4326 u91 91),Z500,Z500⟩,⟨(R Z1577 u32 32),(R (R Z4964 u78 78) u91 91),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2448 u107 107),(R Z5754 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3405,Z7087,Z3405,Z3405⟩⟩,⟨⟨Z654,Z4587,Z654,Z654⟩,⟨(R u100 Z1853 100),(R Z5146 u20 20),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2635,Z5845,Z2635,Z2635⟩,⟨Z3595,(R Z7292 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3809,Z7637,(R (R Z165 u20 20) u36 36)⟩,⟨Z956,(R Z4764 u20 20),Z956,Z956⟩,⟨(R u100 Z2067 100),(R (R (R Z5422 u91 91) u93 93) u107 107),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2872,Z6823,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z362 71),Z4046,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z4876,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2267 u36 36),(R Z5540 u93 93),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),Z6973,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z548,(R Z4352 u91 91),Z548,Z548⟩,⟨Z1680,(R Z5019 u78 78),Z1680,Z1680⟩,⟨Z2485,Z5776,Z2485,Z2485⟩,⟨Z3454,Z7141,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z723 7),Z4623,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1899,(R Z5171 u20 20),Z1899,Z1899⟩,⟨Z2668,Z5864,Z2668,Z2668⟩,⟨Z3645,Z7364,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z7383,(R u1 Z5 1)⟩,⟨(R u71 Z740 71),Z4643,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1914,(R Z5180 u20 20),Z1914,Z1914⟩,⟨(R (R Z2691 u20 20) u36 36),Z5869,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z185 100),Z3824,Z7667,(R u100 Z185 100)⟩,⟨(R Z969 u91 91),(R (R Z4770 u86 86) u93 93),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2072,(R (R Z5428 u91 91) u93 93),Z2072,Z2072⟩,⟨Z2877,Z6863,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4056 u78 78) u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1226 96),Z4883,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u100 Z2283 100),(R Z5549 u93 93),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6980 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4358 u91 91),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1698 65),(R Z5032 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5781,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3471,Z7154,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,Z7468,(R u65 Z25 65)⟩,⟨(R u96 Z790 96),Z4687,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1950 u46 46),(R (R Z5215 u86 86) u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6183,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z268,Z3861,(R Z7721 u116 116),Z268⟩,⟨Z1046,(R Z4807 u91 91),Z1046,Z1046⟩,⟨(R u121 Z2126 121),(R Z5467 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2927 u116 116) u118 118),Z6886,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4177 u20 20),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1347 28),Z4900,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2336,(R Z5584 u93 93),Z2336,Z2336⟩,⟨(R (R Z3261 u125 125) u128 128),Z7027,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z581,(R Z4411 u93 93),Z581,Z581⟩,⟨(R u100 Z1749 100),(R (R Z5065 u20 20) u86 86),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2560,(R Z5801 u107 107),Z2560,Z2560⟩,⟨Z3524,Z7221,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,Z7553,(R u1 Z41 1)⟩,⟨(R u65 Z845 65),Z4724,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1995 7),(R Z5264 u86 86),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2830,Z6726,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z318 71),Z3884,Z7812,(R u71 Z318 71)⟩,⟨(R Z1101 u30 30),(R Z4825 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5483 u91 91),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2961 121),Z6909,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z462,(R Z4240 u86 86),Z462,Z462⟩,⟨(R Z1470 u30 30),(R (R Z4936 u78 78) u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2415,Z5739,Z2415,Z2415⟩,⟨Z3357,Z7061,Z3357,Z3357⟩⟩,⟨⟨Z620,Z4557,Z620,Z620⟩,⟨(R Z1788 u36 36),(R (R Z5098 u20 20) u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2616,Z5826,Z2616,Z2616⟩,⟨Z3569,Z7272,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3787,Z7615,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4750 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2038,(R Z5302 u86 86),Z2038,Z2038⟩,⟨Z2857,(R Z6762 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z335 7),(R Z4014 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z4865,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,(R Z5499 u91 91),Z2242,Z2242⟩,⟨(R u121 Z3046 121),Z6941,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z517,(R (R Z4336 u91 91) u107 107),Z517,Z517⟩,⟨(R (R Z1605 u91 91) u93 93),(R (R Z4975 u78 78) u93 93),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨(R Z2453 u107 107),(R Z5760 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3425,Z7103,Z3425,Z3425⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4595 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5151 u20 20),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2656,Z5853,Z2656,Z2656⟩,⟨Z3610,Z7301,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,Z7387,(R u1 Z12 1)⟩,⟨(R u71 Z748 71),Z4654,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1922,(R Z5185 u20 20),Z1922,Z1922⟩,⟨Z2735,Z5955,Z2735,Z2735⟩⟩,⟨⟨Z194,Z3829,(R Z7676 u116 116),Z194⟩,⟨Z1008,(R Z4777 u86 86),Z1008,Z1008⟩,⟨Z2076,(R (R Z5455 u91 91) u107 107),Z2076,Z2076⟩,⟨Z2884,Z6868,Z2884,Z2884⟩⟩,⟨⟨Z386,(R (R Z4068 u78 78) u93 93),Z386,Z386⟩,⟨(R u57 (R u26 Z1239 26) 57),Z4887,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2287,(R Z5564 u93 93),Z2287,Z2287⟩,⟨Z3231,Z7003,Z3231,Z3231⟩⟩,⟨⟨(R u28 Z558 28),(R Z4366 u91 91),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1712,(R Z5042 u78 78),Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z5785,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3489,(R Z7168 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R Z7477 u116 116),(R u65 Z29 65)⟩,⟨Z802,Z4699,Z802,Z802⟩,⟨(R Z1973 u118 118),(R (R Z5219 u86 86) u91 91),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2777 62),Z6435,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3868,Z7770,(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z4811 u91 91),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2145,(R Z5471 u91 91),Z2145,Z2145⟩,⟨(R u57 Z2939 57),Z6890,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4194 u86 86) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,(R (R (R Z4904 u20 20) u78 78) u86 86),Z1355,Z1355⟩,⟨(R (R Z2346 u110 110) u125 125),Z5712,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3319,(R Z7036 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z590,(R Z4419 u93 93),Z590,Z590⟩,⟨(R u100 Z1753 100),(R (R Z5069 u20 20) u86 86),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2576,(R Z5806 u107 107),Z2576,Z2576⟩,⟨Z3531,Z7226,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,Z7572,(R u65 Z62 65)⟩,⟨(R u65 Z853 65),Z4732,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2010 71),(R Z5270 u86 86),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2836,Z6733,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z322 71),(R Z3984 u86 86),Z7827,(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z4853,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,(R Z5487 u91 91),Z2194,Z2194⟩,⟨Z3018,Z6920,Z3018,Z3018⟩⟩,⟨⟨(R Z488 u78 78),(R Z4248 u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1553,(R (R (R Z4957 u78 78) u91 91) u107 107),Z1553,Z1553⟩,⟨Z2427,Z5743,Z2427,Z2427⟩,⟨Z3378,Z7069,Z3378,Z3378⟩⟩,⟨⟨Z638,Z4571,Z638,Z638⟩,⟨(R u100 Z1797 100),(R (R (R Z5106 u20 20) u93 93) u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2622,Z5834,Z2622,Z2622⟩,⟨Z3583,Z7279,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3799,(R Z7621 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),(R Z4757 u20 20),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2055 u36 36),(R Z5307 u86 86),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2862,Z6787,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z339 7),Z4023,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R Z4869 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,(R Z5503 u91 91),Z2248,Z2248⟩,⟨(R u28 Z3080 28),(R Z6957 u116 116),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4342 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5010 u78 78),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2463,Z5768,Z2463,Z2463⟩,⟨Z3441,Z7112,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),(R Z4607 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5156 u20 20),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R Z2660 u116 116),Z5857,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3620,Z7320,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,Z7417,(R u1 Z16 1)⟩,⟨Z758,Z4665,Z758,Z758⟩,⟨Z1928,(R Z5190 u20 20),Z1928,Z1928⟩,⟨Z2744,Z6047,Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,Z7697,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z4782 u86 86),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u57 Z2089 57),(R Z5459 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2897,Z6873,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z398 1),(R Z4114 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),Z4891,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2310,(R Z5573 u93 93),Z2310,Z2310⟩,⟨Z3237,Z7017,Z3237,Z3237⟩⟩,⟨⟨Z564,(R (R Z4387 u93 93) u107 107),Z564,Z564⟩,⟨(R Z1735 u36 36),(R Z5049 u78 78),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2522 57),(R Z5791 u107 107),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3501,Z7183,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,Z7495,(R u65 Z33 65)⟩,⟨Z811,Z4707,Z811,Z811⟩,⟨Z1977,(R (R Z5227 u86 86) u93 93),Z1977,Z1977⟩,⟨(R u62 Z2786 62),Z6639,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z305 7),Z3876,Z7784,(R u7 Z305 7)⟩,⟨Z1077,(R (R Z4817 u93 93) u107 107),Z1077,Z1077⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5475 u91 91) u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2944 57),Z6895,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4216 u86 86),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u28 (R u26 Z1397 26) 28),(R (R Z4911 u20 20) u78 78),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2403,(R Z5719 u107 107),Z2403,Z2403⟩,⟨Z3326,Z7047,Z3326,Z3326⟩⟩,⟨⟨(R Z596 u92 92),Z4535,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1757,(R (R (R Z5088 u20 20) u91 91) u93 93),Z1757,Z1757⟩,⟨(R Z2586 u58 58),(R Z5815 u107 107),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3547,Z7242,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,Z7601,(R u65 Z66 65)⟩,⟨Z864,(R (R Z4737 u78 78) u93 93),Z864,Z864⟩,⟨(R u71 Z2018 71),(R (R Z5278 u86 86) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2849,Z6743,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z327 71),(R Z3993 u93 93),Z7834,(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z4857,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,(R Z5491 u91 91),Z2204,Z2204⟩,⟨(R u57 Z3022 57),Z6927,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4314 u91 91) u93 93),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1571,(R (R Z4961 u78 78) u91 91),Z1571,Z1571⟩,⟨Z2437,Z5748,Z2437,Z2437⟩,⟨Z3386,Z7076,Z3386,Z3386⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4582,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u100 Z1848 100),(R Z5138 u20 20),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2632,Z5841,Z2632,Z2632⟩,⟨Z3591,Z7287,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3805,(R Z7628 u116 116),(R Z162 u20 20)⟩,⟨Z943,(R Z4761 u20 20),Z943,Z943⟩,⟨Z2059,(R Z5312 u86 86),Z2059,Z2059⟩,⟨Z2866,Z6815,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z343 7),Z4041,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z4873 u107 107),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2255,(R Z5507 u91 91),Z2255,Z2255⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z6969 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4348 u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u1 Z1666 1),(R Z5015 u78 78),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5773,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3447,Z7123,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),(R Z4615 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,(R (R Z5163 u20 20) u107 107),Z1879,Z1879⟩,⟨(R Z2664 u116 116),Z5861,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3635,Z7337,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,Z7456,(R u65 Z20 65)⟩,⟨(R Z779 u32 32),Z4671,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1940,(R (R Z5211 u86 86) u91 91),Z1940,Z1940⟩,⟨Z2761,(R Z6095 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,Z7712,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,(R Z4803 u91 91),Z1025,Z1025⟩,⟨(R u57 Z2099 57),(R Z5463 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2904 u64 64),(R Z6881 u116 116),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4130 u20 20) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z4895,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R Z2319 u46 46),(R Z5579 u93 93),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3257,Z7023,Z3257,Z3257⟩⟩,⟨⟨Z574,(R Z4404 u93 93),Z574,Z574⟩,⟨(R u100 Z1741 100),(R (R (R Z5058 u20 20) u86 86) u91 91),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2542 121),(R Z5797 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3517,(R Z7200 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,Z7533,(R u1 Z37 1)⟩,⟨(R u1 Z825 1),Z4716,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1987 7),(R Z5258 u86 86),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2792 62),Z6715,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z314 7),Z3880,Z7791,(R u7 Z314 7)⟩,⟨Z1088,(R Z4821 u93 93),Z1088,Z1088⟩,⟨Z2177,(R (R Z5479 u91 91) u107 107),Z2177,Z2177⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6899 u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u26 Z457 26),(R Z4231 u86 86),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1459,(R (R Z4919 u20 20) u78 78),Z1459,Z1459⟩,⟨Z2408,Z5732,Z2408,Z2408⟩,⟨Z3351,(R Z7051 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z602,Z4547,Z602,Z602⟩,⟨Z1777,(R (R Z5094 u20 20) u91 91),Z1777,Z1777⟩,⟨(R (R Z2610 u116 116) u122 122),Z5821,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3563,(R Z7263 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,Z7606,(R u65 Z70 65)⟩,⟨Z894,(R Z4745 u78 78),Z894,Z894⟩,⟨(R u71 Z2023 71),(R Z5297 u86 86),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2853,Z6758,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z331 71),Z4007,(R Z7846 u116 116),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z4861,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,(R Z5495 u91 91),Z2212,Z2212⟩,⟨(R u57 Z3032 57),Z6934,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z503,(R Z4328 u91 91),Z503,Z503⟩,⟨(R Z1578 u32 32),(R (R Z4965 u78 78) u91 91),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2449 u107 107),(R Z5755 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3413,Z7089,Z3413,Z3413⟩⟩,⟨⟨Z657,Z4588,Z657,Z657⟩,⟨(R u100 Z1855 100),(R Z5147 u20 20),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2639,Z5848,Z2639,Z2639⟩,⟨Z3596,Z7294,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3818,Z7652,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z964 u91 91),(R Z4765 u20 20),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u100 Z2068 100),(R (R Z5423 u91 91) u93 93),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2873,Z6833,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z363 71),Z4048,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1213 96),Z4877,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u100 Z2279 100),(R Z5541 u93 93),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z6975,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4354 u91 91),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1689 65),(R Z5020 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,Z5777,Z2487,Z2487⟩,⟨Z3456,Z7145,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z725 7),Z4624,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1900,(R Z5172 u20 20),Z1900,Z1900⟩,⟨Z2671,Z5865,Z2671,Z2671⟩,⟨Z3647,Z7371,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,Z7384,(R u1 Z6 1)⟩,⟨(R u71 Z742 71),Z4644,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1919,(R Z5181 u20 20),Z1919,Z1919⟩,⟨(R (R Z2692 u20 20) u36 36),Z5870,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z186 100),Z3825,Z7673,(R u100 Z186 100)⟩,⟨Z997,(R Z4773 u86 86),Z997,Z997⟩,⟨(R u100 Z2073 100),(R (R Z5429 u91 91) u93 93),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2878,Z6864,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4062 u78 78) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1227,Z4884,Z1227,Z1227⟩,⟨Z2284,(R (R Z5557 u93 93) u107 107),Z2284,Z2284⟩,⟨(R u62 Z3181 62),Z6983,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z555,(R Z4359 u91 91),Z555,Z555⟩,⟨(R u65 Z1701 65),(R Z5034 u78 78),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2505 u128 128),Z5782,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3472,Z7155,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,Z7474,(R u65 Z26 65)⟩,⟨Z791,Z4688,Z791,Z791⟩,⟨Z1951,(R (R Z5216 u86 86) u91 91),Z1951,Z1951⟩,⟨(R (R Z2770 u118 118) u125 125),Z6271,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z269,Z3862,Z7722,Z269⟩,⟨Z1047,(R Z4808 u91 91),Z1047,Z1047⟩,⟨(R u121 Z2128 121),(R Z5468 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6887,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4179 u20 20),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1349 28),Z4901,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5586 u93 93),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R Z3263 u125 125),Z7028,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z583,(R Z4414 u93 93),Z583,Z583⟩,⟨(R u100 Z1750 100),(R (R Z5066 u20 20) u86 86),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2563,(R Z5802 u107 107),Z2563,Z2563⟩,⟨Z3527,Z7223,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R Z7562 u116 116),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z4727,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1996 7),(R Z5265 u86 86),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2831,Z6727,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z319 71),Z3885,(R Z7815 u116 116),(R u71 Z319 71)⟩,⟨(R Z1102 u30 30),Z4849,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5484 u91 91),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z2962 121),Z6911,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z470,(R Z4243 u86 86),Z470,Z470⟩,⟨(R Z1471 u30 30),(R (R (R Z4952 u78 78) u91 91) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2423,Z5740,Z2423,Z2423⟩,⟨Z3359,Z7062,Z3359,Z3359⟩⟩,⟨⟨Z621,Z4560,Z621,Z621⟩,⟨(R Z1789 u36 36),(R (R Z5099 u20 20) u91 91),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2617,Z5828,Z2617,Z2617⟩,⟨Z3570,Z7273,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,Z7618,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z916 u86 86) u90 90),(R (R Z4751 u20 20) u86 86),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2044,(R Z5303 u86 86),Z2044,Z2044⟩,⟨Z2858,Z6764,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z336 7),Z4019,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z4866,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,(R Z5500 u91 91),Z2243,Z2243⟩,⟨(R u121 Z3055 121),Z6942,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z518,(R Z4337 u91 91),Z518,Z518⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z4977 u78 78) u93 93),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2454,Z5762,Z2454,Z2454⟩,⟨Z3427,Z7104,Z3427,Z3427⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4596 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u100 Z1866 100),(R Z5152 u20 20),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2657,Z5854,Z2657,Z2657⟩,⟨Z3611,Z7302,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,Z7389,(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z4655,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1923,(R Z5187 u20 20),Z1923,Z1923⟩,⟨Z2740,Z6007,Z2740,Z2740⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,Z7677,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1017 u92 92),(R Z4778 u86 86),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2080,(R Z5456 u91 91),Z2080,Z2080⟩,⟨Z2885,Z6869,Z2885,Z2885⟩⟩,⟨⟨Z387,(R (R Z4088 u78 78) u107 107),Z387,Z387⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4888,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u100 Z2288 100),(R Z5566 u93 93),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R Z3232 u64 64),Z7010,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4368 u91 91),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1717,(R Z5044 u78 78),Z1717,Z1717⟩,⟨(R u57 Z2512 57),Z5786,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3491,(R Z7170 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,Z7478,(R u65 Z30 65)⟩,⟨(R u96 Z803 96),Z4702,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5220 u86 86) u91 91),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 Z2780 62),Z6471,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3873,Z7776,(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1072 u86 86),(R Z4812 u91 91),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2151,(R Z5472 u91 91),Z2151,Z2151⟩,⟨(R u57 Z2940 57),Z6892,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,(R (R Z4195 u86 86) u91 91),Z436,Z436⟩,⟨Z1358,(R (R (R Z4906 u20 20) u78 78) u91 91),Z1358,Z1358⟩,⟨(R Z2347 u125 125),Z5715,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3322,Z7037,Z3322,Z3322⟩⟩,⟨⟨(R Z593 u92 92),(R Z4420 u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1754 100),(R (R Z5070 u20 20) u86 86),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2581 u58 58),(R Z5809 u107 107),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3534,Z7229,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,Z7582,(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R (R Z4733 u20 20) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2012 71),(R Z5274 u86 86),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2839,Z6739,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z324 71),(R Z3990 u91 91),(R Z7830 u116 116),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z4854,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,(R Z5488 u91 91),Z2196,Z2196⟩,⟨(R u57 Z3019 57),Z6923,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4249 u86 86),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1565,(R (R Z4958 u78 78) u91 91),Z1565,Z1565⟩,⟨Z2430,Z5744,Z2430,Z2430⟩,⟨Z3382,Z7070,Z3382,Z3382⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4575,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1817 u107 107),(R (R Z5111 u20 20) u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2623,Z5835,Z2623,Z2623⟩,⟨Z3585,Z7280,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3800,Z7622,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),(R Z4758 u20 20),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2056 u36 36),(R Z5308 u86 86),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2863,Z6800,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z340 7),Z4030,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z4870 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2249,(R Z5504 u91 91),Z2249,Z2249⟩,⟨(R u28 Z3081 28),Z6959,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4344 u91 91),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5012 u78 78) u107 107),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2472,Z5770,Z2472,Z2472⟩,⟨Z3443,Z7113,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),(R Z4608 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R Z5158 u20 20) u107 107),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R Z2661 u116 116),Z5858,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3627,Z7326,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,Z7428,(R u1 Z17 1)⟩,⟨Z762,Z4666,Z762,Z762⟩,⟨Z1931,(R Z5191 u20 20),Z1931,Z1931⟩,⟨Z2745,Z6071,Z2745,Z2745⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3839,Z7699,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z4783 u86 86),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u57 Z2091 57),(R Z5460 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2899 u64 64),Z6875,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4115 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),Z4892,(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2313,(R Z5574 u93 93),Z2313,Z2313⟩,⟨Z3254,(R Z7020 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4388 u93 93) u107 107),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1736 u36 36),(R Z5052 u78 78),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2535 121),(R Z5793 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3503,Z7185,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,Z7503,(R u65 Z34 65)⟩,⟨(R u1 Z814 1),Z4711,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1981 7),(R (R Z5231 u86 86) u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2787 62),Z6691,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z306 7),Z3877,(R Z7785 u116 116),(R u7 Z306 7)⟩,⟨Z1079,(R Z4818 u93 93),Z1079,Z1079⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5476 u91 91) u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),Z6896,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4219 u86 86) u107 107),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R (R (R Z4912 u20 20) u78 78) u107 107),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2404,(R Z5723 u107 107),Z2404,Z2404⟩,⟨Z3328,Z7048,Z3328,Z3328⟩⟩,⟨⟨(R Z597 u92 92),Z4540,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1758,(R (R Z5091 u20 20) u91 91),Z1758,Z1758⟩,⟨Z2596,(R Z5816 u107 107),Z2596,Z2596⟩,⟨Z3548,Z7259,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,Z7602,(R u65 Z67 65)⟩,⟨(R u26 Z882 26),(R (R Z4742 u78 78) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2019 71),(R (R Z5283 u86 86) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2850,Z6744,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z328 71),(R Z3994 u93 93),Z7836,(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),Z4858,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,(R Z5492 u91 91),Z2207,Z2207⟩,⟨(R u57 Z3029 57),Z6928,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z493,(R (R Z4315 u91 91) u93 93),Z493,Z493⟩,⟨(R Z1574 u32 32),(R (R Z4962 u78 78) u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2441,Z5750,Z2441,Z2441⟩,⟨Z3388,Z7077,Z3388,Z3388⟩⟩,⟨⟨(R Z651 u93 93),Z4583,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u100 Z1849 100),(R Z5143 u20 20),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2633,Z5842,Z2633,Z2633⟩,⟨Z3593,(R Z7288 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3806,(R Z7630 u116 116),(R Z163 u36 36)⟩,⟨Z947,(R Z4762 u20 20),Z947,Z947⟩,⟨(R u100 Z2061 100),(R (R Z5420 u91 91) u93 93),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2868,(R Z6816 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z344 7),Z4042,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z4874 u107 107),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2258,(R Z5508 u91 91),Z2258,Z2258⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z6970,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z546,(R Z4350 u91 91),Z546,Z546⟩,⟨(R u1 Z1672 1),(R Z5016 u78 78),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2479 u64 64),Z5774,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3451,Z7124,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),(R Z4618 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1894,(R (R Z5164 u20 20) u107 107),Z1894,Z1894⟩,⟨Z2665,Z5862,Z2665,Z2665⟩,⟨Z3642,(R Z7341 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,Z7457,(R u65 Z21 65)⟩,⟨Z780,Z4672,Z780,Z780⟩,⟨(R Z1945 u46 46),(R (R Z5212 u86 86) u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2764,Z6119,Z2764,Z2764⟩⟩,⟨⟨Z247,Z3858,Z7718,Z247⟩,⟨Z1028,(R (R Z4804 u91 91) u107 107),Z1028,Z1028⟩,⟨(R u121 Z2115 121),(R (R Z5464 u91 91) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2914,(R Z6883 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4131 u20 20) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z4896,(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R Z2320 u46 46),(R Z5581 u93 93),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7024,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z576,(R Z4406 u93 93),Z576,Z576⟩,⟨Z1743,(R (R (R Z5059 u20 20) u86 86) u93 93),Z1743,Z1743⟩,⟨(R u121 Z2544 121),(R Z5798 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3519,Z7209,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,Z7541,(R u1 Z38 1)⟩,⟨(R u1 Z827 1),Z4719,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1990 7),(R (R Z5259 u86 86) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z6716,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),Z3881,(R Z7792 u116 116),(R u7 Z315 7)⟩,⟨Z1092,(R Z4822 u93 93),Z1092,Z1092⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5480 u91 91) u107 107),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z2955 121),Z6900,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z458,(R Z4232 u86 86),Z458,Z458⟩,⟨Z1461,(R (R (R Z4922 u78 78) u86 86) u91 91),Z1461,Z1461⟩,⟨Z2411,Z5736,Z2411,Z2411⟩,⟨Z3352,Z7055,Z3352,Z3352⟩⟩,⟨⟨Z605,Z4548,Z605,Z605⟩,⟨Z1779,(R (R Z5095 u20 20) u91 91),Z1779,Z1779⟩,⟨(R (R Z2611 u118 118) u122 122),Z5823,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3564,Z7264,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,Z7607,(R u65 Z71 65)⟩,⟨Z906,(R Z4746 u78 78),Z906,Z906⟩,⟨Z2030,(R Z5299 u86 86),Z2030,Z2030⟩,⟨Z2854,Z6759,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z332 71),Z4011,Z7850,(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z4862,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2213,(R Z5496 u91 91),Z2213,Z2213⟩,⟨(R u57 Z3033 57),Z6937,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z506,(R Z4330 u91 91),Z506,Z506⟩,⟨Z1579,(R (R Z4969 u78 78) u93 93),Z1579,Z1579⟩,⟨(R Z2450 u107 107),(R Z5757 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3415,Z7090,Z3415,Z3415⟩⟩,⟨⟨Z663,(R Z4590 u107 107),Z663,Z663⟩,⟨(R u100 Z1857 100),(R (R Z5148 u20 20) u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2651,Z5850,Z2651,Z2651⟩,⟨Z3606,Z7295,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3821,Z7654,(R u100 Z182 100)⟩,⟨Z966,(R Z4766 u20 20),Z966,Z966⟩,⟨(R u100 Z2069 100),(R (R Z5424 u91 91) u93 93),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2874,Z6850,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4049 u20 20) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1215,Z4880,Z1215,Z1215⟩,⟨Z2280,(R (R Z5542 u93 93) u107 107),Z2280,Z2280⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6976,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z551,(R Z4355 u91 91),Z551,Z551⟩,⟨(R u65 Z1692 65),(R (R Z5022 u78 78) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z5778,Z2489,Z2489⟩,⟨Z3458,Z7146,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z733 71),Z4631,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1902,(R Z5173 u20 20),Z1902,Z1902⟩,⟨Z2677,Z5866,Z2677,Z2677⟩,⟨Z3649,Z7377,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3666,Z7385,(R u1 Z7 1)⟩,⟨(R u71 Z745 71),Z4646,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1920,(R Z5183 u20 20),Z1920,Z1920⟩,⟨Z2719,Z5871,Z2719,Z2719⟩⟩,⟨⟨(R u100 Z187 100),Z3826,Z7674,(R u100 Z187 100)⟩,⟨Z999,(R Z4774 u86 86),Z999,Z999⟩,⟨(R u100 Z2074 100),(R (R Z5430 u91 91) u93 93),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2879,Z6866,Z2879,Z2879⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4064 u78 78) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u96 Z1228 96),Z4885,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u100 Z2285 100),(R Z5560 u93 93),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6986,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4362 u91 91),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1703 65),(R Z5036 u78 78),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5783,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3473,Z7158,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,Z7475,(R u65 Z27 65)⟩,⟨(R u96 Z794 96),Z4691,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1963,(R (R Z5217 u86 86) u91 91),Z1963,Z1963⟩,⟨(R Z2771 u125 125),Z6383,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3863,Z7723,(R (R Z294 u78 78) u86 86)⟩,⟨Z1049,(R Z4809 u91 91),Z1049,Z1049⟩,⟨(R Z2131 u107 107),(R Z5469 u91 91),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6888,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4182 u20 20),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1350 28),Z4902,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5708 u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3317,Z7031,Z3317,Z3317⟩⟩,⟨⟨Z585,(R Z4415 u93 93),Z585,Z585⟩,⟨(R u100 Z1751 100),(R (R Z5067 u20 20) u86 86),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2564,(R Z5803 u107 107),Z2564,Z2564⟩,⟨Z3528,Z7224,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R Z7564 u116 116),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),Z4730,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1997 7),(R Z5266 u86 86),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2833,Z6731,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z320 71),Z3886,Z7818,(R u71 Z320 71)⟩,⟨Z1129,(R Z4850 u107 107),Z1129,Z1129⟩,⟨Z2190,(R Z5485 u91 91),Z2190,Z2190⟩,⟨(R u121 Z2963 121),Z6912,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z481,(R Z4246 u86 86),Z481,Z481⟩,⟨(R Z1472 u30 30),(R (R Z4955 u78 78) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2425,Z5741,Z2425,Z2425⟩,⟨Z3373,Z7063,Z3373,Z3373⟩⟩,⟨⟨Z623,Z4562,Z623,Z623⟩,⟨(R Z1790 u36 36),(R (R Z5100 u20 20) u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2619,Z5832,Z2619,Z2619⟩,⟨Z3575,Z7275,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3793,Z7619,(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R (R Z4753 u20 20) u91 91),Z917,Z917⟩,⟨(R Z2052 u36 36),(R Z5304 u86 86),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2859,Z6773,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z337 7),Z4020,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z4867,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,(R Z5501 u91 91),Z2245,Z2245⟩,⟨(R (R Z3069 u91 91) u107 107),Z6953,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z519,(R Z4338 u91 91),Z519,Z519⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z4978 u78 78) u93 93),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2459,Z5764,Z2459,Z2459⟩,⟨Z3428,Z7106,Z3428,Z3428⟩⟩,⟨⟨Z705,(R Z4602 u107 107),Z705,Z705⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5153 u20 20),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2658,Z5855,Z2658,Z2658⟩,⟨Z3612,Z7303,Z3612,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,Z7392,(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z4659,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1924,(R Z5188 u20 20),Z1924,Z1924⟩,⟨Z2741,Z6031,Z2741,Z2741⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,Z7682,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z4780 u86 86),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2083,(R Z5457 u91 91),Z2083,Z2083⟩,⟨Z2888,Z6870,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z389 1),(R Z4103 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z4889,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2291 u107 107),(R Z5570 u93 93),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨(R Z3233 u64 64),Z7011,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4383 u93 93),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1729,(R Z5045 u78 78),Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z5787,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3498,Z7173,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7484 u116 116),(R u65 Z31 65)⟩,⟨(R u96 Z804 96),Z4703,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5221 u86 86) u91 91),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2781 62),Z6511,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z302 7),Z3874,Z7782,(R u7 Z302 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z4815 u93 93),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5473 u91 91) u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2942 57),Z6893,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z440,(R (R Z4196 u86 86) u91 91),Z440,Z440⟩,⟨Z1359,(R (R (R Z4907 u20 20) u78 78) u93 93),Z1359,Z1359⟩,⟨Z2401,Z5716,Z2401,Z2401⟩,⟨Z3323,Z7038,Z3323,Z3323⟩⟩,⟨⟨Z594,Z4515,Z594,Z594⟩,⟨Z1755,(R (R Z5071 u20 20) u86 86),Z1755,Z1755⟩,⟨(R Z2582 u58 58),(R Z5812 u107 107),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3545,Z7232,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,Z7598,(R u65 Z64 65)⟩,⟨(R u65 Z856 65),(R (R Z4734 u78 78) u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2013 71),(R Z5275 u86 86),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2846,Z6741,Z2846,Z2846⟩⟩,⟨⟨(R u71 Z325 71),(R Z3991 u91 91),Z7831,(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z4855,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,(R Z5489 u91 91),Z2198,Z2198⟩,⟨(R u57 Z3020 57),Z6925,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4251 u86 86),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1566,(R (R Z4959 u78 78) u91 91),Z1566,Z1566⟩,⟨Z2431,Z5745,Z2431,Z2431⟩,⟨Z3384,Z7073,Z3384,Z3384⟩⟩,⟨⟨(R Z647 u78 78),Z4576,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u100 Z1845 100),(R (R Z5113 u20 20) u93 93),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2625,Z5836,Z2625,Z2625⟩,⟨Z3586,(R Z7281 u116 116),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3801,Z7624,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z941 u20 20),(R (R Z4759 u20 20) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z2057 100),(R Z5310 u86 86),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2864,Z6811,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z341 7),Z4031,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z4871 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2252,(R Z5505 u91 91),Z2252,Z2252⟩,⟨(R u28 Z3091 28),Z6964,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4346 u91 91),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1659,(R Z5013 u78 78),Z1659,Z1659⟩,⟨(R (R Z2475 u46 46) u64 64),Z5771,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3445,Z7120,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),(R Z4611 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,(R (R Z5159 u20 20) u107 107),Z1871,Z1871⟩,⟨(R Z2662 u116 116),Z5859,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3632,Z7329,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,Z7438,(R u1 Z18 1)⟩,⟨Z771,Z4668,Z771,Z771⟩,⟨Z1936,(R Z5192 u20 20),Z1936,Z1936⟩,⟨Z2757,Z6083,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3840,Z7706,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z4799 u91 91) u93 93),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u57 Z2095 57),(R Z5461 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2900 u64 64),Z6878,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4116 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 (R u26 Z1290 26) 28),Z4893,(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨(R Z2316 u46 46),(R Z5575 u93 93),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3255,Z7021,Z3255,Z3255⟩⟩,⟨⟨(R u28 Z566 28),(R Z4392 u93 93),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1738 u36 36),(R Z5054 u78 78),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2538 121),(R Z5794 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3505,Z7196,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7505,Z35⟩,⟨(R u1 Z817 1),Z4714,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1984 7),(R (R Z5233 u86 86) u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2789 62),(R Z6695 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z309 7),Z3878,Z7787,(R u7 Z309 7)⟩,⟨Z1082,(R Z4819 u93 93),Z1082,Z1082⟩,⟨Z2166,(R (R Z5477 u91 91) u107 107),Z2166,Z2166⟩,⟨(R u57 Z2946 57),Z6897,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z453,(R (R Z4220 u86 86) u107 107),Z453,Z453⟩,⟨(R u28 (R u26 Z1410 26) 28),(R (R Z4915 u20 20) u78 78),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2406,(R Z5724 u107 107),Z2406,Z2406⟩,⟨Z3335,Z7049,Z3335,Z3335⟩⟩,⟨⟨(R Z598 u92 92),Z4541,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1763,(R (R Z5092 u20 20) u91 91),Z1763,Z1763⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5818,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3550,Z7261,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R Z7603 u116 116),(R u65 Z68 65)⟩,⟨(R u26 Z884 26),(R Z4743 u78 78),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u71 Z2021 71),(R Z5290 u86 86),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2851,Z6749,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z329 71),(R Z3995 u93 93),Z7837,(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R Z4859 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2209,(R Z5493 u91 91),Z2209,Z2209⟩,⟨(R u57 Z3030 57),Z6929,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z499,(R (R Z4316 u91 91) u93 93),Z499,Z499⟩,⟨(R Z1576 u32 32),(R (R Z4963 u78 78) u91 91),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2443,Z5752,Z2443,Z2443⟩,⟨Z3390,Z7078,Z3390,Z3390⟩⟩,⟨⟨Z653,Z4584,Z653,Z653⟩,⟨(R u100 Z1851 100),(R Z5144 u20 20),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2634,Z5844,Z2634,Z2634⟩,⟨Z3594,(R Z7290 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3808,Z7631,(R (R Z164 u20 20) u36 36)⟩,⟨Z950,(R Z4763 u20 20),Z950,Z950⟩,⟨(R u100 Z2062 100),(R (R Z5421 u91 91) u93 93),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2869,Z6817,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z361 71),Z4044,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R Z4875 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2261,(R Z5538 u93 93),Z2261,Z2261⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6971,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z547,(R Z4351 u91 91),Z547,Z547⟩,⟨(R u1 Z1675 1),(R Z5018 u78 78),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5775,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3452,Z7139,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z722 7),(R Z4620 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1897,(R Z5170 u20 20),Z1897,Z1897⟩,⟨Z2667,Z5863,Z2667,Z2667⟩,⟨Z3644,Z7347,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z7458,(R u65 Z22 65)⟩,⟨(R Z783 u32 32),Z4675,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1948 u46 46),(R (R (R Z5213 u86 86) u91 91) u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6155,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z265,Z3859,Z7719,Z265⟩,⟨Z1032,(R Z4805 u91 91),Z1032,Z1032⟩,⟨(R u121 Z2117 121),(R Z5465 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6884,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4132 u20 20) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1343 28),Z4897,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2332,(R Z5582 u93 93),Z2332,Z2332⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7025 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z577,(R Z4407 u93 93),Z577,Z577⟩,⟨Z1744,(R (R Z5063 u20 20) u86 86),Z1744,Z1744⟩,⟨(R u121 Z2550 121),(R Z5799 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3521,(R Z7213 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R Z7550 u116 116),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z4720,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1992 7),(R Z5261 u86 86),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,Z6723,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z316 7),Z3882,(R Z7794 u116 116),(R u7 Z316 7)⟩,⟨(R Z1098 u30 30),(R Z4823 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5481 u91 91),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z2956 121),Z6901,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4235 u86 86),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1464,(R (R Z4927 u78 78) u86 86),Z1464,Z1464⟩,⟨Z2412,Z5737,Z2412,Z2412⟩,⟨Z3353,Z7056,Z3353,Z3353⟩⟩,⟨⟨Z609,Z4551,Z609,Z609⟩,⟨Z1782,(R (R Z5096 u20 20) u91 91),Z1782,Z1782⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5824,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3566,Z7266,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3783,Z7609,Z88⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4748 u78 78),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2032,(R Z5300 u86 86),Z2032,Z2032⟩,⟨Z2855,Z6760,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z333 71),Z4012,(R Z7852 u116 116),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),Z4863,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2214,(R Z5497 u91 91),Z2214,Z2214⟩,⟨(R u57 Z3034 57),Z6939,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z514,(R Z4332 u91 91),Z514,Z514⟩,⟨(R u96 Z1588 96),(R (R (R Z4970 u78 78) u93 93) u107 107),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2451,(R Z5758 u107 107),Z2451,Z2451⟩,⟨Z3422,Z7100,Z3422,Z3422⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4592 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1859 100),(R Z5149 u20 20),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2652,Z5851,Z2652,Z2652⟩,⟨Z3608,Z7298,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3822,Z7661,(R u100 Z183 100)⟩,⟨(R Z967 u91 91),(R Z4767 u20 20),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2070,(R (R Z5425 u91 91) u93 93),Z2070,Z2070⟩,⟨Z2875,Z6857,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4052 u20 20) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1217 96),Z4881,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2281,(R Z5544 u93 93),Z2281,Z2281⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6977,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4356 u91 91),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u65 Z1694 65),(R (R Z5027 u78 78) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5779,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3469,Z7147,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),Z4636,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1905,(R Z5176 u20 20),Z1905,Z1905⟩,⟨(R (R Z2689 u20 20) u36 36),Z5867,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3651,Z7378,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41735 ok41735)
