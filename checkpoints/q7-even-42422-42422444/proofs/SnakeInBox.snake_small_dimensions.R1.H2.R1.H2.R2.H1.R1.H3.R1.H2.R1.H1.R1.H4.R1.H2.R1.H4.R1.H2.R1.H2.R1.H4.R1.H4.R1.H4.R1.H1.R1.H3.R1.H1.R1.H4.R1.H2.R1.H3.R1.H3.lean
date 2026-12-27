import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s25105 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9328607284) (lf 57349) (lf 57349)) (node (lf 3825606695) (lf 1080981565829988404) (lf 3825606695) (lf 3825606695)) (node (lf 8634004080183119200394) (lf 7453376393276635529224) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 7453340380972290916390) (lf 1974385) (lf 1974385))) (node (node (lf 614411) (lf 1080973870792310856) (lf 614411) (lf 614411)) (node (lf 3288702993) (lf 1035937872303685690) (lf 3288702993) (lf 3288702993)) (node (lf 5839151123) (lf 6493929535256949604372) (lf 5839151123) (lf 5839151123)) (node (lf 3195139) (lf 936856481612562500) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 954863182198259740) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629418) (lf 8855473095452583051340) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1794139) (lf 972858890352525332) (lf 1794139) (lf 1794139)) (lf 3440955)) (node (node (lf 1279039888305635340) (lf 1035937872303685676) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8412670170696942895236) (lf 7453151213295266594824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726941351) (lf 7453313352777456877594) (lf 135805726941351) (lf 135805726941351)) (lf 3457383))) (node (node (node (lf 1597575) (lf 131950455947316) (lf 1597575) (lf 1597575)) (node (lf 10920940896786848202788) (lf 918834384642457654) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 936861435992506508) (lf 6272559594774731063308) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 7453340383171314171946) (lf 974947) (lf 974947))) (node (node (lf 112159649513604) (lf 1080980466318344203) (lf 112159649513604) (lf 112159649513604)) (node (lf 1387139475112869908) (lf 1117019159478976570) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531270608053633044) (lf 693635712783958036) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326223)) (node (node (lf 5838921751) (lf 1080973869248479260) (lf 5838921751) (lf 5838921751)) (node (lf 1564833) (lf 9150621005030519259220) (lf 1564833) (lf 1564833)) (node (lf 1769632) (lf 6125057705276382412822) (lf 1769632) (lf 1769632)) (lf 3227975)) (node (node (lf 10671579287) (lf 1080990361923141676) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 7674521149379438624776) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 7305658338692754096160) (lf 66527500755017) (lf 66527500755017)) (lf 3539315))) (node (node (node (lf 10000343173) (lf 1053942377691824182) (lf 10000343173) (lf 10000343173)) (node (lf 128654337392778) (lf 9150503894947532996662) (lf 128654337392778) (lf 128654337392778)) (node (lf 14027448519) (lf 7674521151578461880332) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 7969903263730184568880) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 1117018061242564708) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 8855392028460266979400) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 7453232284685629177876) (lf 119311441748119) (lf 119311441748119)) (lf 3178785)) (node (node (lf 5972877321) (lf 1117019159478976540) (lf 5972877321) (lf 5972877321)) (node (lf 15235326147) (lf 9150666042126304673878) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 7305766419586253045782) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244369)) (node (node (lf 12013838499) (lf 109955995090996) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745161) (lf 7453205256490795139080) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630363545429098538) (lf 909815091967901728) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 100064886702108))) (node (node (node (lf 1368199) (lf 131950724382778) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 8855419040162426601526) (lf 7449468971) (lf 7449468971)) (node (lf 14027432137) (lf 747674510937079820) (lf 14027432137) (lf 14027432137)) (node (lf 8121032793) (lf 972878681561825336) (lf 8121032793) (lf 8121032793))) (node (node (lf 11879456905) (lf 131948911886364) (lf 11879456905) (lf 11879456905)) (node (lf 3825655861) (lf 9150611991234194735176) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 7453340371076686266388) (lf 5973401673) (lf 5973401673)) (lf 3457325)) (node (node (lf 1269787) (lf 900819985864507436) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 5460866824533992112136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65428391796839) (lf 6789122479731647971354) (lf 65428391796839) (lf 65428391796839)) (lf 3539291)) (node (node (lf 125355399856260) (lf 1026932871938015284) (lf 125355399856260) (lf 125355399856260)) (node (lf 972891882211819656) (lf 7453250292487068925960) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 61030076833839) (lf 7453367401470543560740) (lf 61030076833839) (lf 61030076833839)) (lf 131950724382748)))) (node (node (node (node (lf 286731) (lf 116553870114827) (lf 286731) (lf 286731)) (node (lf 7046897703) (lf 1080983764853276724) (lf 7046897703) (lf 7046897703)) (node (lf 1679437) (lf 7674755336560062316552) (lf 1679437) (lf 1679437)) (node (lf 7584211025) (lf 7453376409769309945894) (lf 7584211025) (lf 7584211025))) (node (node (lf 1663115) (lf 963882479772155980) (lf 1663115) (lf 1663115)) (node (lf 16174686353) (lf 1117004865827602490) (lf 16174686353) (lf 16174686353)) (node (lf 14698586323) (lf 7305586274501646270484) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 7969903275824812474438) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 1116992771199516700) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 8043744303011894837332) (lf 1564735) (lf 1564735)) (node (lf 14698561738) (lf 6272586621870053474326) (lf 14698561738) (lf 14698561738)) (lf 3211583)) (node (node (lf 2214846487) (lf 1117004865827602476) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 666607518621007880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846502) (lf 7453340374375221149722) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457387))) (node (node (node (lf 1335443) (lf 136347495333899) (lf 1335443) (lf 1335443)) (node (lf 25841543503907) (lf 1116992771199549494) (lf 25841543503907) (lf 25841543503907)) (node (lf 1695823) (lf 7231790286609372577804) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 7674755355251759988778) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 1035945571099918422) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 7896125307828606435400) (lf 1499191) (lf 1499191)) (node (lf 118761551708356) (lf 6789122476433113088020) (lf 118761551708356) (lf 118761551708356)) (lf 3326231)) (node (node (lf 963857191810515078) (lf 1026937269984591900) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515697) (lf 8412697199984778100822) (lf 1515697) (lf 1515697)) (node (lf 1859683) (lf 7453232285785140805654) (lf 1859683) (lf 1859683)) (lf 3457353)) (node (node (lf 1318945) (lf 1117024657037197356) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 8781325793804024987656) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 7453277327278972731424) (lf 62129454227529) (lf 62129454227529)) (lf 3424633))) (node (node (node (lf 11074117765) (lf 1116992772206690358) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 8486457137089800208438) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 6789095450437302304780) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 7453367412465659838520) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957261) (lf 1117019160754192486) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 8486466154184659615816) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116066455) (lf 7453250299084138692628) (lf 135804116066455) (lf 135804116066455)) (lf 3260711)) (node (node (lf 5972959253) (lf 3892740140) (lf 5972959253) (lf 5972959253)) (node (lf 14161633475) (lf 9150621008329054142554) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 7674728322658879438870) (lf 57731139018789) (lf 57731139018789)) (lf 3424597)) (node (node (lf 15235080355) (lf 131948912001076) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614661) (lf 720650714149552136) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411962027) (lf 7305658340891777351716) (lf 131407411962027) (lf 131407411962027)) (lf 112159514787868))) (node (node (node (lf 139273) (lf 918844280247222279) (lf 139273) (lf 139273)) (node (lf 11879702699) (lf 9150611981338590085174) (lf 11879702699) (lf 11879702699)) (node (lf 14027432081) (lf 7453277316283856453644) (lf 14027432081) (lf 14027432081)) (node (lf 16712122584) (lf 882809987549134910) (lf 16712122584) (lf 16712122584))) (node (node (lf 14027202705) (lf 109955995041820) (lf 14027202705) (lf 14027202705)) (node (lf 8120639543) (lf 8855491107652069310536) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 882786897133862932) (lf 8120901717) (lf 8120901717)) (lf 3375413)) (node (node (lf 85232590831888008332066826) (lf 1026920777309929516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311491) (lf 7453115184498247565320) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808365639) (lf 6789140494130157486106) (lf 61029808365639) (lf 61029808365639)) (lf 3318163)) (node (node (lf 6912663591) (lf 1117004865827602484) (lf 6912663591) (lf 6912663591)) (node (lf 58829040083011) (lf 792708308187611144) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507192090855) (lf 6789194543922755797030) (lf 132507192090855) (lf 132507192090855)) (lf 9328607276)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832165) (lf 1117018059967332404) (lf 7046832165) (lf 7046832165)) (node (lf 44535388872717) (lf 8781559980984648679432) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161841) (lf 7674755353052736733222) (lf 7584161841) (lf 7584161841))) (node (node (lf 42334217805837) (lf 1080976070084001868) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 1117009263874179130) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 675621314274443284) (lf 14430134419) (lf 14430134419)) (node (lf 3195149) (lf 972886378143219782) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 136347495383068) (lf 46732801187861) (lf 46732801187861)) (node (lf 1432179319744348190) (lf 9150548947436481200212) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 120410617757850) (lf 7674539171474529533974) (lf 120410617757850) (lf 120410617757850)) (lf 3350935)) (node (node (lf 4228112411) (lf 1117009263874179116) (lf 4228112411) (lf 4228112411)) (node (lf 118211393167559) (lf 6124994647185017716744) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 7674755346455666966554) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391))) (node (node (node (lf 1089541) (lf 900819990360948790) (lf 1089541) (lf 1089541)) (node (lf 58827831861283) (lf 8043681236124437119030) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449747535) (lf 7969660049559096819724) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 7453313364872084783152) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 1035947767908483083) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 8633995070778330677320) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 7969714097152671875092) (lf 1761367) (lf 1761367)) (lf 3195163)) (node (node (lf 2214780949) (lf 981902372551442460) (lf 2214780949) (lf 2214780949)) (node (lf 104465954111648) (lf 8634103164865969160278) (lf 104465954111648) (lf 104465954111648)) (node (lf 15504023779) (lf 7453277321781414592534) (lf 15504023779) (lf 15504023779)) (lf 3260747)) (node (node (lf 1319071) (lf 954863182198259764) (lf 1319071) (lf 1319071)) (node (lf 57730333745223) (lf 7453178234893030866952) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258185) (lf 828750299346173984) (lf 7047258185) (lf 7047258185)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 112159514787898) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510409228) (lf 8043744286519220420662) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901283135817486237712) (lf 7305631306099873546252) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130743) (lf 7969885253729721565240) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288604689) (lf 1117024657037197323) (lf 3288604689) (lf 3288604689)) (node (lf 135801968320663) (lf 8412697192288196706376) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 792714905257377812) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457321)) (node (node (lf 3825475593) (lf 117653515960364) (lf 3825475593) (lf 3825475593)) (node (lf 55530505150531) (lf 9150621013826612281444) (lf 55530505150531) (lf 55530505150531)) (node (lf 1603338648727093284) (lf 891795196571336726) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359063)) (node (node (lf 55528357404707) (lf 963880277192015924) (lf 55528357404707) (lf 55528357404707)) (node (lf 114912455614601) (lf 7453223270889304653832) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857656139946) (lf 7453250307880231714852) (lf 130857656139946) (lf 130857656139946)) (lf 117657073008668))) (node (node (node (lf 900799099506311300) (lf 954873077803057163) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 8855491097756464660534) (lf 11745452199) (lf 11745452199)) (node (lf 132505178546321) (lf 7453340366678639755276) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577847487) (lf 7969903271426765963326) (lf 16577847487) (lf 16577847487))) (node (node (lf 1812111379) (lf 119852807651356) (lf 1812111379) (lf 1812111379)) (node (lf 8120639541) (lf 9150539935839179931724) (lf 8120639541) (lf 8120639541)) (node (lf 136903762043093) (lf 891794096388620308) (lf 136903762043093) (lf 136903762043093)) (lf 3506485)) (node (node (lf 119857371897994) (lf 125351036928044) (lf 119857371897994) (lf 119857371897994)) (node (lf 125908377215173) (lf 5903624711100845686792) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808136231) (lf 6789149501329412243482) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)) (node (node (lf 1035923583015338118) (lf 1035944469373550644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 7969822176946659196936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 7231952430489609371686) (lf 16175194287) (lf 16175194287)) (lf 117657073008684)))) (node (node (node (node (lf 1335429) (lf 126453166161972) (lf 1335429) (lf 1335429)) (node (lf 3825606665) (lf 1080992560946430004) (lf 3825606665) (lf 3825606665)) (node (lf 1495239061920055308) (lf 5682263784414951669772) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175186096) (lf 7453277332776530870314) (lf 16175186096) (lf 16175186096))) (node (node (lf 81000834017453136398098442) (lf 981901276328181844) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12282388643) (lf 1117012562409111610) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 6789095454835348815892) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 972888576495386698) (lf 3211535) (lf 3211535))) (node (node (lf 116558232961156) (lf 981894675969933340) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564831) (lf 9150566961834990714964) (lf 1564831) (lf 1564831)) (node (lf 1576312102153994270) (lf 7305631311597431685142) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3227973)) (node (node (lf 6375858207) (lf 1080983764853276716) (lf 6375858207) (lf 6375858207)) (node (lf 8486430125394151096454) (lf 7010438362724686807048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274597) (lf 8781559990880253329434) (lf 7047274597) (lf 7047274597)) (lf 3391859))) (node (node (node (lf 2483134469) (lf 963870385144250422) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 8855337975369133785142) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 5682272791614206427148) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 7453376415266868084784) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 1117012563684425818) (lf 1433759) (lf 1433759)) (node (lf 105015777091763) (lf 8043735289215570313288) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641372183) (lf 7305649324896429572116) (lf 52232641372183) (lf 52232641372183)) (lf 3440925)) (node (node (lf 2214780937) (lf 1117012562409111580) (lf 2214780937) (lf 2214780937)) (node (lf 5033746499) (lf 8855473100950141190230) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 7674674279463350894614) (lf 15772475619) (lf 15772475619)) (lf 3457357)) (node (node (lf 2885984291) (lf 1035927976698888244) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 6493974564656153624584) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032777) (lf 882793494874718240) (lf 8121032777) (lf 8121032777)) (lf 9328492572))) (node (node (node (lf 319495) (lf 125351036928011) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 9150548930943806783542) (lf 4228259887) (lf 4228259887)) (node (lf 14027448525) (lf 738667311682322444) (lf 14027448525) (lf 14027448525)) (node (lf 16577781975) (lf 7969903268128231079992) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715085) (lf 109955994976284) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 9150566955237920948296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 7969822183543728963604) (lf 48934106603593) (lf 48934106603593)) (lf 3244331)) (node (node (lf 10330428900450144256008) (lf 128649974415404) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 55531042086981) (lf 8855491124144743727206) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909249589412) (lf 8781559988681230073878) (lf 125909249589412) (lf 125909249589412)) (lf 3391835)) (node (node (lf 55528894341157) (lf 1053952271081603124) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502109321) (lf 6789149491433807593480) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 792723701350400036) (lf 1957999) (lf 1957999)) (lf 126453166161948))) (node (node (node (lf 1138699) (lf 981894678989979720) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 954873077803057210) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 5682272796012252938260) (lf 5839167571) (lf 5839167571)) (node (lf 1949886) (lf 891820485338775620) (lf 1949886) (lf 1949886))) (node (node (lf 12013707411) (lf 131948911951900) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 9150566957436944203852) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 909808494898135060) (lf 16711885013) (lf 16711885013)) (lf 3424567)) (node (node (lf 18143888236557) (lf 954873077803057196) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182341) (lf 6789068426640514777096) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 6789167515727921758234) (lf 131407143526599) (lf 131407143526599)) (lf 3539301)) (node (node (lf 3288653861) (lf 981902372551442484) (lf 3288653861) (lf 3288653861)) (node (lf 129206375243971) (lf 7305793433487435923464) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040943791) (lf 7969822193439333613606) (lf 16040943791) (lf 16040943791)) (lf 136347495268359))))) (node (node (node (node (node (lf 155653) (lf 109960223064116) (lf 155653) (lf 155653)) (node (lf 3288653833) (lf 1117010363385823284) (lf 3288653833) (lf 3288653833)) (node (lf 8634058124478226456714) (lf 7674737322161552801800) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7584211049) (lf 7305793449980110340134) (lf 7584211049) (lf 7584211049))) (node (node (lf 1155211) (lf 1080973871060746312) (lf 1155211) (lf 1155211)) (node (lf 7583703085) (lf 1053952271081603130) (lf 7583703085) (lf 7583703085)) (node (lf 6107586627) (lf 6789077440436839301140) (lf 6107586627) (lf 6107586627)) (node (lf 3227907) (lf 107759119614020) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 1026920777309929500) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 9150621000632472748108) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 81370840547348) (lf 52232909840411) (lf 52232909840411)) (lf 3473723)) (node (node (lf 1279038238836817932) (lf 1053952271081603116) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670172896167501956) (lf 7674512142180183867400) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143297191) (lf 7674674281662374150170) (lf 131407143297191) (lf 131407143297191)) (lf 3359083))) (node (node (node (lf 1204363) (lf 131948911951883) (lf 1204363) (lf 1204363)) (node (lf 10920940896786177097736) (lf 954863182198292534) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 114362968260748) (lf 6493920523659648335884) (lf 114362968260748) (lf 114362968260748)) (node (lf 974931) (lf 7453367404769078444074) (lf 974931) (lf 974931))) (node (node (lf 647185) (lf 1117009264881107028) (lf 647185) (lf 647185)) (node (lf 11363446580124630417428) (lf 1117021358502264890) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531272257522401300) (lf 693635713455046676) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227927)) (node (node (lf 84023517546408279781031942) (lf 1117002666804314140) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819308721) (lf 8855491114249139077204) (lf 12819308721) (lf 12819308721)) (node (lf 1704096) (lf 7453223278585886048278) (lf 1704096) (lf 1704096)) (lf 3260743)) (node (node (lf 12819095707) (lf 1117019159478976556) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 7969669054559328321544) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032807) (lf 7453232291282698944544) (lf 8121032807) (lf 8121032807)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 1080963975187660854) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 7896161326730020814902) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 6051225687487578062860) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 909823888060923952) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 1053968763756265483) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 9150539933640156676168) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 7969741118750436147220) (lf 135804250415303) (lf 135804250415303)) (lf 3211553)) (node (node (lf 5973155863) (lf 1117021358502264860) (lf 5973155863) (lf 5973155863)) (node (lf 13624729795) (lf 8855464095949909688410) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 7453340372176197894166) (lf 1876069) (lf 1876069)) (lf 3342673)) (node (node (lf 15235063971) (lf 116553870164020) (lf 15235063971) (lf 15235063971)) (node (lf 99135754527527676485877828) (lf 7674566185375712411656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1630363545428901930) (lf 909815092638990368) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9328607260))) (node (node (node (lf 1630343) (lf 136348502523962) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 9150566945342316298294) (lf 4228243495) (lf 4228243495)) (node (lf 132505178579145) (lf 6789167508031340363788) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121032761) (lf 101162049847352) (lf 8121032761) (lf 8121032761))) (node (node (lf 14026940553) (lf 136347495268380) (lf 14026940553) (lf 14026940553)) (node (lf 3825655861) (lf 8634112164368642523208) (lf 3825655861) (lf 3825655861)) (node (lf 8120901719) (lf 7969849205141493235732) (lf 8120901719) (lf 8120901719)) (lf 3522861)) (node (node (lf 32437673631771) (lf 954863182198259756) (lf 32437673631771) (lf 32437673631771)) (node (lf 97926681115943860034904068) (lf 5903588682303826657288) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616135) (lf 7305631313796454940698) (lf 61029942616135) (lf 61029942616135)) (lf 3162463)) (node (node (lf 125355399856260) (lf 1035940071326974004) (lf 125355399856260) (lf 125355399856260)) (node (lf 972891882211803272) (lf 765686709752250376) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 110620845065368920025317422) (lf 7453376408669798318116) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 136347495137291)))) (node (node (node (node (lf 548875) (lf 116557561364532) (lf 548875) (lf 548875)) (node (lf 7046750217) (lf 1117012562409111604) (lf 7046750217) (lf 7046750217)) (node (lf 44535388921925) (lf 7969903241739952013320) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210993) (lf 7674737338654227218470) (lf 7584210993) (lf 7584210993))) (node (node (lf 1155085) (lf 981896878281670732) (lf 1155085) (lf 1155085)) (node (lf 131953275027600) (lf 981901273039798330) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916739) (lf 7453160227091591118868) (lf 14295916739) (lf 14295916739)) (node (lf 3514795) (lf 909835982688829510) (lf 3514795) (lf 3514795))) (node (node (lf 3557007381) (lf 109955995090972) (lf 3557007381) (lf 3557007381)) (node (lf 34638576148527) (lf 8412679184486756958292) (lf 34638576148527) (lf 34638576148527)) (node (lf 14698561690) (lf 6789095455934860443670) (lf 14698561690) (lf 14698561690)) (lf 3244351)) (node (node (lf 4228128799) (lf 981901273039798316) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 5682272789415183171592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 882790196339834906) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506539))) (node (node (node (lf 1597587) (lf 136348770959412) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 7527172402059630149686) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 7305577262904345001996) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 7969903260431649685546) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 1035945568885194763) (lf 1302673) (lf 1302673)) (node (lf 34638441930791) (lf 8043699260418551283784) (lf 34638441930791) (lf 34638441930791)) (node (lf 118761551708308) (lf 7010483405318030360596) (lf 118761551708308) (lf 118761551708308)) (lf 3408153)) (node (node (lf 963870385950048390) (lf 1035944469373550620) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515681) (lf 8486484176279750525014) (lf 1515681) (lf 1515681)) (node (lf 6913040483) (lf 7969741119849947774998) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 2214846493) (lf 100059450884148) (lf 2214846493) (lf 2214846493)) (node (lf 48933703852103) (lf 6272586614173472079880) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584161893) (lf 792721502327144480) (lf 7584161893) (lf 7584161893)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 1116992772475125814) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458404) (lf 8634031089679745056822) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 7305604284502109274124) (lf 1712209) (lf 1712209)) (node (lf 2040055) (lf 882806689014251576) (lf 2040055) (lf 2040055))) (node (node (lf 2214731785) (lf 1080992562758418538) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841239) (lf 8634040106774604464200) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004270019068102) (lf 7305703368091958116372) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3309863)) (node (node (lf 3825377289) (lf 109955995041836) (lf 3825377289) (lf 3825377289)) (node (lf 15235375299) (lf 9150639022727563657306) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339076) (lf 882787997316579350) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3473749)) (node (node (lf 12013887651) (lf 136347495383092) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 6125057697579801018376) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407411765419) (lf 7453232293481722200100) (lf 131407411765419) (lf 131407411765419)) (lf 116553869918219))) (node (node (node (lf 598025) (lf 918844284475113544) (lf 598025) (lf 598025)) (node (lf 11879702695) (lf 8634112154473037873206) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579089) (lf 792710507210866700) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712122552) (lf 7453376422963449479230) (lf 16712122552) (lf 16712122552))) (node (node (lf 7674638256168252833928) (lf 112155286732828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639543) (lf 9150639012831959007304) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 7453376399873705295892) (lf 8120901705) (lf 8120901705)) (lf 3391797)) (node (node (lf 85232590957989897477251082) (lf 1080963973643681836) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125908377182403) (lf 630578721601978376) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365607) (lf 7453223280784909303834) (lf 61029808365607) (lf 61029808365607)) (lf 3342687)) (node (node (lf 88859811120685952352403462) (lf 963886874261880884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 7305739390291907379208) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194347) (lf 7453277330577507614758) (lf 16175194347) (lf 16175194347)) (lf 109960491499564)))) (node (node (node (node (lf 1106053) (lf 125351036878859) (lf 1106053) (lf 1106053)) (node (lf 3825508361) (lf 1053968763756265524) (lf 3825508361) (lf 3825508361)) (node (lf 1495239061920104516) (lf 936823495592640520) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129454063665) (lf 7969903258232626429990) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 80999653353768227677749252) (lf 1117004865827602443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557187619) (lf 1026938369496236090) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 675621314945531924) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 108858631241798) (lf 3293453) (lf 3293453))) (node (node (lf 10000416900) (lf 918844280247222300) (lf 10000416900) (lf 10000416900)) (node (lf 11732412989545260630046) (lf 8412697198885266473044) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909938767) (lf 693636812295585814) (lf 52232909938767) (lf 52232909938767)) (lf 3547567)) (node (node (lf 6375596059) (lf 1026938369496236076) (lf 6375596059) (lf 6375596059)) (node (lf 127007486189767) (lf 6272568599774962565128) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243941) (lf 7969903251635556663322) (lf 62129454243941) (lf 62129454243941)) (lf 3309935))) (node (node (node (lf 872488965) (lf 918834388870463542) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 8412616117599299239990) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 666609716973174796) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 828759095439196208) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 1053962168901124186) (lf 1433739) (lf 1433739)) (node (lf 93696104730989123407855654) (lf 8855355999663247949896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775721031) (lf 720657310548230164) (lf 52232775721031) (lf 52232775721031)) (lf 3277083)) (node (node (lf 1543675913) (lf 1026938369496236060) (lf 1543675913) (lf 1543675913)) (node (lf 1597507) (lf 8855464093750886432854) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 7231952421693516349462) (lf 15772459235) (lf 15772459235)) (lf 3342667)) (node (node (lf 1319057) (lf 963870381587218484) (lf 1319057) (lf 1319057)) (node (lf 48933166964745) (lf 7969687068957837836296) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642313) (lf 7305766425083811184672) (lf 66528037642313) (lf 66528037642313)) (lf 3219847))) (node (node (node (lf 1105927) (lf 116557561364538) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 8412679167994082541622) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220432) (lf 7453205258689818394636) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023655) (lf 891813888269008952) (lf 2023655) (lf 2023655))) (node (node (lf 5436088337) (lf 1117024658312331376) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 8486484168583169130568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270018969750) (lf 7305739396888977145876) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3522857)) (node (node (lf 5972959241) (lf 119852807651372) (lf 5972959241) (lf 5972959241)) (node (lf 46734412161093) (lf 8855491123045232099428) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 7969903249436533407766) (lf 125909316706469) (lf 125909316706469)) (lf 3490135)) (node (node (lf 3557138469) (lf 981894675969933364) (lf 3557138469) (lf 3557138469)) (node (lf 119310502125705) (lf 738665112659066888) (lf 119310502125705) (lf 119310502125705)) (node (lf 130857655943338) (lf 765702103586127908) (lf 130857655943338) (lf 130857655943338)) (lf 119856096296988))) (node (node (node (lf 109960357789828) (lf 954873081494143048) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226795) (lf 9150639002936354357302) (lf 12819226795) (lf 12819226795)) (node (lf 16174948497) (lf 891789699013197836) (lf 16174948497) (lf 16174948497)) (node (lf 2015470) (lf 909831584642318398) (lf 2015470) (lf 2015470))) (node (node (lf 1812127763) (lf 125351036878876) (lf 1812127763) (lf 1812127763)) (node (lf 991289) (lf 8486466156383682871372) (lf 991289) (lf 991289)) (node (lf 14564384969) (lf 891794097059708948) (lf 14564384969) (lf 14564384969)) (lf 3522869)) (node (node (lf 119857170497674) (lf 131948912001068) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111478853765) (lf 6124985639985762959368) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214782563847118798918) (lf 7453232287984164061210) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424613)) (node (node (lf 1035927981061849222) (lf 1053958868151468084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 828737104535552008) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 7305739406784581795878) (lf 16040943847) (lf 16040943847)) (lf 119856096297004)))) (node (node (node (node (lf 1597573) (lf 128651921014836) (lf 1597573) (lf 1597573)) (node (lf 7046897713) (lf 1117021358502264884) (lf 7046897713) (lf 7046897713)) (node (lf 114912724082885) (lf 5903624713299868942348) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507124760752) (lf 792726999885283370) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 79174300680324) (lf 1035944471588290644) (lf 79174300680324) (lf 79174300680324)) (node (lf 12282388627) (lf 1080989262411497530) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 7305604288900155785236) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 972888577166475338) (lf 3244303) (lf 3244303))) (node (node (lf 116558232961156) (lf 1026930672914726940) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819292319) (lf 8855464092651374805076) (lf 12819292319) (lf 12819292319)) (node (lf 12913148743045081579550) (lf 7453205264187376533526) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342661)) (node (node (lf 10805829787) (lf 1117012562409111596) (lf 10805829787) (lf 10805829787)) (node (lf 8486466154191170060422) (lf 7231799291609604079624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 7453223284083444187168) (lf 66528037642343) (lf 66528037642343)) (lf 3424627))) (node (node (node (lf 4630618117) (lf 981884783653765174) (lf 4630618117) (lf 4630618117)) (node (lf 95668988559498) (lf 9150485880549023481910) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 6789077436038792790028) (lf 7449731143) (lf 7449731143)) (node (lf 135255098540210) (lf 7969885249331675054128) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1695903) (lf 1080989262411497483) (lf 1695903) (lf 1695903)) (node (lf 101717107957927) (lf 8412670170690432434248) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 7453223277486374420500) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473693)) (node (node (lf 3825475607) (lf 1080989262411497500) (lf 3825475607) (lf 3825475607)) (node (lf 13356277955) (lf 9150621006130030886998) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 7969822184643240591382) (lf 15504007363) (lf 15504007363)) (lf 3490125)) (node (node (lf 2886000675) (lf 1053942375476805684) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 6789122469836043321352) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 7453376406470775062560) (lf 1925227) (lf 1925227)) (lf 3489890315))) (node (node (node (lf 581639) (lf 126450682773515) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 8412697182392592056374) (lf 7449485359) (lf 7449485359)) (node (lf 14027448521) (lf 6494001588452941152268) (lf 14027448521) (lf 14027448521)) (node (lf 16577781943) (lf 909828286107435064) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456909) (lf 116553870049308) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 8486529204579442917448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 828743701605318676) (lf 66526426882133) (lf 66526426882133)) (lf 3260715)) (node (node (lf 10330573028833030750228) (lf 131948911951916) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 55530505150469) (lf 9150639029324633423974) (lf 55530505150469) (lf 55530505150469)) (node (lf 125909249589412) (lf 936831192845123606) (lf 125909249589412) (lf 125909249589412)) (lf 3440987)) (node (node (lf 55528357404677) (lf 1080973869248479284) (lf 55528357404677) (lf 55528357404677)) (node (lf 119311039013001) (lf 7453232278088559411208) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856929895) (lf 7453313358275015016484) (lf 62129856929895) (lf 62129856929895)) (lf 128652189450268))) (node (node (node (lf 106507) (lf 1026930675532202056) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 963880277192015930) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 5903633724897170210836) (lf 6107603027) (lf 6107603027)) (node (lf 16510730430) (lf 7674755369545411149892) (lf 16510730430) (lf 16510730430))) (node (node (lf 14161191059) (lf 136347495333916) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115739) (lf 8486529206778466173004) (lf 34638576115739) (lf 34638576115739)) (node (lf 136903762026697) (lf 909808495569223700) (lf 136903762026697) (lf 136903762026697)) (lf 3522871)) (node (node (lf 15944730714125) (lf 963880277192015916) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172896167502018) (lf 7010429355525432049672) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 7453250302382673575962) (lf 131407143526567) (lf 131407143526567)) (lf 3359079)) (node (node (lf 3825524773) (lf 1026938369496236084) (lf 3825524773) (lf 3825524773)) (node (lf 129207314784459) (lf 7453367386077380771848) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911055) (lf 828753597209968678) (lf 16040911055) (lf 16040911055)) (lf 136347495268363))))) (node (node (node (node (node (lf 548871) (lf 109960491499572) (lf 548871) (lf 548871)) (node (lf 7046832167) (lf 1026940568519524404) (lf 7046832167) (lf 7046832167)) (node (lf 8634058123378647646346) (lf 891787499318853640) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856913489) (lf 7453367402570055188518) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269899) (lf 1117002667811340360) (lf 1269899) (lf 1269899)) (node (lf 11216124826914795126800) (lf 1080973869248479290) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107586579) (lf 7010438369321756573716) (lf 6107586579) (lf 6107586579)) (node (lf 3318163) (lf 1071964470836527172) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 1035927976698888220) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814563866) (lf 9150639015030982262860) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224209946) (lf 5903651740395191353366) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3506491)) (node (node (lf 1279039888305586188) (lf 1080973869248479276) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 56630687899719) (lf 7969660047360073564168) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 7969822186842263846938) (lf 135805189808295) (lf 135805189808295)) (lf 3391851))) (node (node (node (lf 1335435) (lf 131950724382772) (lf 1335435) (lf 1335435)) (node (lf 10920940896786848186376) (lf 1026920777309962294) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 112713499443340) (lf 6789068428839538032652) (lf 112713499443340) (lf 112713499443340)) (node (lf 974899) (lf 882798992432857130) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 1117009263874179083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387137825643986964) (lf 1117024657037197370) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307530437) (lf 6125039689778361270292) (lf 119311307530437) (lf 119311307530437)) (lf 3277079)) (node (node (lf 118209782145171) (lf 1117004865827602460) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819308705) (lf 9150639019429028773972) (lf 12819308705) (lf 12819308705)) (node (lf 14497218720) (lf 6789149499130388987926) (lf 14497218720) (lf 14497218720)) (lf 3293511)) (node (node (lf 12819095703) (lf 1080992560946429996) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 675614717204676616) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274569) (lf 747685506053357600) (lf 7047274569) (lf 7047274569)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 1080963973643681803) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 8043735279319965663286) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 6125012663782550487052) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 909823888732012592) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731789) (lf 1080990361923141643) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 8043744296414825070664) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 747678908983590932) (lf 119311441649815) (lf 119311441649815)) (lf 3244321)) (node (node (lf 2214764553) (lf 1117024657037197340) (lf 2214764553) (lf 2214764553)) (node (lf 14161600707) (lf 9150612001129799385178) (lf 14161600707) (lf 14161600707)) (node (lf 57731139264581) (lf 7305793441184017317910) (lf 57731139264581) (lf 57731139264581)) (lf 3375445)) (node (node (lf 11476983971) (lf 117653516009524) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527523827993837576) (lf 7969714090555602108424) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1630361895557480490) (lf 6494001601647080685604) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 109960223064092))) (node (node (node (lf 1122313) (lf 136347495383051) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 8486529194683838267446) (lf 7449468967) (lf 7449468967)) (node (lf 114912724066449) (lf 7453250294686092181516) (lf 114912724066449) (lf 114912724066449)) (node (lf 13872496543862660726840) (lf 1071957873766760504) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11879587985) (lf 100059182432284) (lf 11879587985) (lf 11879587985)) (node (lf 66524279136309) (lf 8855473093253559795784) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865737) (lf 855765300040679444) (lf 66526426865737) (lf 66526426865737)) (lf 3178801)) (node (node (lf 50031738724379) (lf 963870381587218476) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853827) (lf 6124949611188743929864) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 7453205266386399789082) (lf 61029942616103) (lf 61029942616103)) (lf 3244383)) (node (node (lf 15302172804) (lf 1053954470104891444) (lf 15302172804) (lf 15302172804)) (node (lf 1663051) (lf 6789194527430081380360) (lf 1663051) (lf 1663051)) (node (lf 13503521126143398363182) (lf 6789167522324991524902) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 136348770959388)))) (node (node (node (node (lf 286739) (lf 117653515960331) (lf 286739) (lf 286739)) (node (lf 3825606693) (lf 1035953265466703924) (lf 3825606693) (lf 3825606693)) (node (lf 44535388921869) (lf 909801897828368392) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 7969885243834116915238) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 42333143965709) (lf 1035940071326973963) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 1026937269984591930) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 7674521155976508391444) (lf 14295916691) (lf 14295916691)) (node (lf 3547567) (lf 909835983359918150) (lf 3547567) (lf 3547567))) (node (node (lf 5704491029) (lf 125351036928028) (lf 5704491029) (lf 5704491029)) (node (lf 11732412989545260630046) (lf 8486466160781729382484) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14698496154) (lf 7231817313704694988822) (lf 14698496154) (lf 14698496154)) (lf 3277119)) (node (node (lf 6375612447) (lf 1026937269984591916) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 5903633718300100444168) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108012517094375590) (lf 7453376403172240179226) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539307))) (node (node (node (lf 1597603) (lf 100064886734902) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 7822320307239519846454) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 7453151215494289850380) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 909820589526040618) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433745) (lf 1080981567373705302) (lf 1433745) (lf 1433745)) (node (lf 34638441930775) (lf 8412634141893413404744) (lf 34638441930775) (lf 34638441930775)) (node (lf 117112082825364) (lf 7305631310497920057364) (lf 117112082825364) (lf 117112082825364)) (lf 3490073)) (node (node (lf 963870386419851398) (lf 1080980466318344220) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1450145) (lf 8855419057754612645974) (lf 1450145) (lf 1450145)) (node (lf 7181475939) (lf 6789167513528898502678) (lf 7181475939) (lf 7181475939)) (lf 3195211)) (node (node (lf 2214830097) (lf 900819985864507444) (lf 2214830097) (lf 2214830097)) (node (lf 57729796874311) (lf 6789095448238279049224) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 7305739403486046912544) (lf 66527500738633) (lf 66527500738633)) (lf 3473785))) (node (node (node (lf 11074183301) (lf 109960223064122) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458380) (lf 8855392018564662329398) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843418185) (lf 7453178237092054122508) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130791) (lf 7453376419664914595896) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473609) (lf 1117021358502264843) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 8855401035659521736776) (lf 105015642742935) (lf 105015642742935)) (node (lf 972895731106496662) (lf 7453277320681902964756) (lf 972895731106496662) (lf 972895731106496662)) (lf 3408169)) (node (node (lf 5972860937) (lf 112155286732844) (lf 5972860937) (lf 5972860937)) (node (lf 8338874188302428700867) (lf 9150666044325327929434) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603338648727339044) (lf 7453376400973216923670) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490133)) (node (node (lf 15235113123) (lf 918844280247222324) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 6493992579054663139336) (lf 110514274869385) (lf 110514274869385)) (node (lf 129207851638955) (lf 747687705076613156) (lf 129207851638955) (lf 129207851638955)) (lf 116557561364508))) (node (node (node (lf 79174032212100) (lf 954873077803057159) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819243183) (lf 8855473083357955145782) (lf 12819243183) (lf 12819243183)) (node (lf 16174948553) (lf 7453313345080875483148) (lf 16174948553) (lf 16174948553)) (node (lf 136905708208312) (lf 891817186803892286) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1204243) (lf 116553870114844) (lf 1204243) (lf 1204243)) (node (lf 466997) (lf 9150666034429723279432) (lf 466997) (lf 466997)) (node (lf 12691900403601495457864) (lf 7674737328758622568468) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3424565)) (node (node (lf 85232590957989897410068490) (lf 1116992771199516716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747322053) (lf 5534689829625983565832) (lf 117111747322053) (lf 117111747322053)) (node (lf 56631493189671) (lf 738675008263716890) (lf 56631493189671) (lf 56631493189671)) (lf 3514795)) (node (node (lf 127005875298467) (lf 981901273039798324) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 7453313342881852227592) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 792724800862027814) (lf 16175194343) (lf 16175194343)) (lf 112159514787884)))) (node (node (node (node (lf 1138821) (lf 126452897726516) (lf 1138821) (lf 1138821)) (node (lf 7046897701) (lf 1080990361923141684) (lf 7046897701) (lf 7046897701)) (node (lf 1495239061920104460) (lf 936823496263729160) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507191877809) (lf 909818390502785062) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81000833945388945089052676) (lf 1117004867103031372) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187603) (lf 1117010363385823290) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 5903651739295679725588) (lf 14698569875) (lf 14698569875)) (node (lf 3326221) (lf 7969930299621600002122) (lf 3326221) (lf 3326221))) (node (node (lf 116558232961156) (lf 954873077803057180) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564855) (lf 8486484175180238897236) (lf 1564855) (lf 1564855)) (node (lf 12913148743045081579550) (lf 6051252714582900473878) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3178821)) (node (node (lf 4228112407) (lf 1080981565829988396) (lf 4228112407) (lf 4228112407)) (node (lf 127008023060679) (lf 6493929528659879837704) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 909811793433018394) (lf 66527500755045) (lf 66527500755045)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 954863182198259723) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 8486403093894271664182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 666609717644263436) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 7453340386469849055280) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 1080983764853276683) (lf 1695883) (lf 1695883)) (node (lf 93696104730989123407855638) (lf 9150503904843137646664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775720983) (lf 720657311219318804) (lf 52232775720983) (lf 52232775720983)) (lf 3293467)) (node (node (lf 3825393685) (lf 1080981565829988380) (lf 3825393685) (lf 3825393685)) (node (lf 4765294659) (lf 9150611998930776129622) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 7305739397988488773654) (lf 15369789635) (lf 15369789635)) (lf 3375437)) (node (node (lf 1335331) (lf 981884780365135924) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 693629115714191368) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121098345) (lf 7453340377673756033056) (lf 8121098345) (lf 8121098345)) (lf 3416479))) (node (node (node (lf 73735) (lf 117657073008698) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 8634040096878999814198) (lf 3288719403) (lf 3288719403)) (node (lf 12396716465226540187664) (lf 7969714092754625363980) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023639) (lf 8781541992974418231352) (lf 2023639) (lf 2023639))) (node (node (lf 5436219409) (lf 3490021404) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 8634058121173113978952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 7453313349478921994260) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162411)) (node (node (lf 5973155873) (lf 125351036878892) (lf 5973155873) (lf 5973155873)) (node (lf 55530505183301) (lf 9150639028225121796196) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369781444) (lf 909809594409762838) (lf 15369781444) (lf 15369781444)) (lf 3277145)) (node (node (lf 6778363941) (lf 1026930672914726964) (lf 6778363941) (lf 6778363941)) (node (lf 119311039013061) (lf 6272640657369000624136) (lf 119311039013061) (lf 119311039013061)) (node (lf 129207784521898) (lf 6789194542823244169252) (lf 129207784521898) (lf 129207784521898)) (lf 125353654517788))) (node (node (node (lf 109960827576454) (lf 963880277192015879) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040452267) (lf 9150666024534118629430) (lf 16040452267) (lf 16040452267)) (node (lf 8855378520966094717072) (lf 7674755338759085572108) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16510730430) (lf 909831585313407038) (lf 16510730430) (lf 16510730430))) (node (node (lf 10134659219) (lf 126450682724380) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 8855401037858544992332) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 7674755343157132083220) (lf 16711885015) (lf 16711885015)) (lf 3359031)) (node (node (lf 981871590588432522) (lf 136347495383084) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377247941) (lf 6272559592575707807752) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798886) (lf 747682206847385626) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457381)) (node (node (lf 1035927981531652230) (lf 1080980466318344244) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 828737105206640648) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411994831) (lf 7453313359374526644262) (lf 131407411994831) (lf 131407411994831)) (lf 131948911886347)))) (node (node (node (node (lf 1204359) (lf 128652189450292) (lf 1204359) (lf 1204359)) (node (lf 7046832137) (lf 1117024657037197364) (lf 7046832137) (lf 7046832137)) (node (lf 114912724033677) (lf 6051198665889813790732) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124760752) (lf 7453313361573549899818) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 918813498284261508) (lf 1035944469373550603) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100067571941522) (lf 1117018059967332410) (lf 100067571941522) (lf 100067571941522)) (node (lf 1531272257522516036) (lf 7453178241490100633620) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260687)) (node (node (lf 14228299908) (lf 1035937872303685660) (lf 14228299908) (lf 14228299908)) (node (lf 1564857) (lf 9150611997831264501844) (lf 1564857) (lf 1564857)) (node (lf 14564335777) (lf 7969714098252183502870) (lf 14564335777) (lf 14564335777)) (lf 3162439)) (node (node (lf 10805829783) (lf 1080989262411497516) (lf 10805829783) (lf 10805829783)) (node (lf 8486466157489772093574) (lf 7305586267904576503816) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243913) (lf 6494001599448057430048) (lf 62129454243913) (lf 62129454243913)) (lf 3473779))) (node (node (node (lf 2483200005) (lf 1026920777309929483) (lf 2483200005) (lf 2483200005)) (node (lf 1053937981793255562) (lf 8633995060882726027318) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449862223) (lf 7231799293808627335180) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 891809490222497840) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 1117018059967332359) (lf 1695919) (lf 1695919)) (node (lf 101717107957911) (lf 8486457146985404858440) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 6789149498030877360148) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3490077)) (node (node (lf 5972959255) (lf 1117018059967332380) (lf 5972959255) (lf 5972959255)) (node (lf 13624713411) (lf 8855491115348650704982) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 828744801116946454) (lf 15504007331) (lf 15504007331)) (lf 3178833)) (node (node (lf 11208532131) (lf 1080963973643681844) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 7231844327605877866504) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076604459) (lf 891800694129475616) (lf 61030076604459) (lf 61030076604459)) (lf 9328558108))) (node (node (node (lf 1122439) (lf 126453166161978) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 8486484158687564480566) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595529) (lf 6789149493632830849036) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577650871) (lf 909828286778523704) (lf 16577650871) (lf 16577650871))) (node (node (lf 14026940557) (lf 119852807585820) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 8634103157169387765832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 828743702276407316) (lf 5973401685) (lf 5973401685)) (lf 3309867)) (node (node (lf 10330573028832359645192) (lf 136347495333932) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 55531042021381) (lf 9150666050922397696102) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369535652) (lf 972859989864153110) (lf 15369535652) (lf 15369535652)) (lf 3473755)) (node (node (lf 11074289796) (lf 1117002666804314164) (lf 11074289796) (lf 11074289796)) (node (lf 972891882211819716) (lf 7674593206973476683784) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129856897071) (lf 828752498369429540) (lf 62129856897071) (lf 62129856897071)) (lf 131950455947292))) (node (node (node (lf 221195) (lf 1035937874518523976) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 981894675969933370) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 6124994653782087483412) (lf 6107619411) (lf 6107619411)) (node (lf 991345) (lf 909834883848290372) (lf 991345) (lf 991345))) (node (node (lf 10403111059) (lf 100059450884124) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 8855464088253328293964) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 936830093333495828) (lf 16711885001) (lf 16711885001)) (lf 3359035)) (node (node (lf 18143888187405) (lf 981894675969933356) (lf 18143888187405) (lf 18143888187405)) (node (lf 7822338331541218279556) (lf 7231790284410349322248) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 7453277323980437848090) (lf 127008828350631) (lf 127008828350631)) (lf 3408231)) (node (node (lf 2617548809) (lf 1035945568885194804) (lf 2617548809) (lf 2617548809)) (node (lf 129207314800843) (lf 7674728314962298044424) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 828753597881057318) (lf 16040911023) (lf 16040911023)) (lf 136348770959404))))) (node (node (node (node (node (lf 155659) (lf 112159514787892) (lf 155659) (lf 155659)) (node (lf 3825524745) (lf 1035947767908483124) (lf 3825524745) (lf 3825524745)) (node (lf 8634058124478159274122) (lf 891787499989942280) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856913457) (lf 882796793409601574) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1400971) (lf 1117002668079775816) (lf 1400971) (lf 1400971)) (node (lf 16174686383) (lf 1117002666804314170) (lf 16174686383) (lf 16174686383)) (node (lf 14430150867) (lf 7231799298206673846292) (lf 14430150867) (lf 14430150867)) (node (lf 3326211) (lf 7674755370644922777670) (lf 3326211) (lf 3326211))) (node (node (lf 7748434236364146507923) (lf 1080963973643681820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414162721943142426) (lf 9150666036628746534988) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558295504352788506) (lf 6125012669280108625942) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3522875)) (node (node (lf 2214846491) (lf 1117002666804314156) (lf 2214846491) (lf 2214846491)) (node (lf 56630151012419) (lf 666607517949919240) (lf 56630151012419) (lf 56630151012419)) (node (lf 1108016365720846534) (lf 828747000140202010) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3441003))) (node (node (node (lf 1597579) (lf 136348502523956) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1080963973643714614) (lf 1400875) (lf 1400875)) (node (lf 114362968211596) (lf 7010429357724455305228) (lf 114362968211596) (lf 114362968211596)) (node (lf 811091) (lf 7453376411968333201450) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 981902375839809622) (lf 1187979) (lf 1187979)) (node (lf 1387139475112755220) (lf 7822338331533634011208) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311307415701) (lf 6493974571253223391252) (lf 119311307415701) (lf 119311307415701)) (lf 3293463)) (node (node (lf 819742003734659206) (lf 981901273039798300) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819243169) (lf 9150666041026793046100) (lf 12819243169) (lf 12819243169)) (node (lf 14497218720) (lf 7305658333195195957270) (lf 14497218720) (lf 14497218720)) (lf 3342663)) (node (node (lf 855771900802187414) (lf 1117021358502264876) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 57729259987013) (lf 675614717875765256) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 7453250305681208459296) (lf 66528037642341) (lf 66528037642341)) (lf 3408249))) (node (node (node (lf 10000375941) (lf 1080963975456096310) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 8412670160794827784246) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 6272586616372495335436) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 7453340390867895566392) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473613) (lf 1117019159478976523) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 8412679177889687191624) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 7010528441314304147476) (lf 135804250415255) (lf 135804250415255)) (lf 3227943)) (node (node (lf 3825475605) (lf 100059182432300) (lf 3825475605) (lf 3825475605)) (node (lf 15235342531) (lf 8855473103149164445786) (lf 15235342531) (lf 15235342531)) (node (lf 55531981545509) (lf 7453367393773962166294) (lf 55531981545509) (lf 55531981545509)) (lf 3391829)) (node (node (lf 12013854883) (lf 125351036928052) (lf 12013854883) (lf 12013854883)) (node (lf 99135754527527676485861384) (lf 720650713478463496) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131407411962059) (lf 6789149506826970382372) (lf 131407411962059) (lf 131407411962059)) (lf 109960491499548))) (node (node (node (lf 4899020805) (lf 136348770959418) (lf 4899020805) (lf 4899020805)) (node (lf 7449600047) (lf 8855464076158700388406) (lf 7449600047) (lf 7449600047)) (node (lf 16174948557) (lf 765688909446594572) (lf 16174948557) (lf 16174948557)) (node (lf 136905775325369) (lf 7453367415764194721854) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14027071633) (lf 3892740124) (lf 14027071633) (lf 14027071633)) (node (lf 466999) (lf 9150620998433449492552) (lf 466999) (lf 466999)) (node (lf 5973385289) (lf 7305793440084505690132) (lf 5973385289) (lf 5973385289)) (lf 3309873)) (node (node (lf 85231410240267290920763402) (lf 981884780365135916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289283) (lf 6493884492663606050824) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 7969714100451206758426) (lf 57731273252903) (lf 57731273252903)) (lf 3277151)) (node (node (lf 1368103) (lf 1080976068271767604) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 7453277314084833198088) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503516619794991923246) (lf 7453250308979743342630) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 100064886702124)))) (node (node (node (node (lf 548899) (lf 117657073008692) (lf 548899) (lf 548899)) (node (lf 3288637449) (lf 1080989262411497524) (lf 3288637449) (lf 3288637449)) (node (lf 42336231399437) (lf 909801898499457032) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584161873) (lf 891803992664358950) (lf 7584161873) (lf 7584161873))) (node (node (lf 42333143932933) (lf 1053954472319729740) (lf 42333143932933) (lf 42333143932933)) (node (lf 3691421747) (lf 1080980466318344250) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 7969669061156398088212) (lf 14698602707) (lf 14698602707)) (node (lf 3178765) (lf 936857581124190278) (lf 3178765) (lf 3178765))) (node (node (lf 5704687637) (lf 131948912001052) (lf 5704687637) (lf 5704687637)) (node (lf 1432179320012783646) (lf 8855401042256591503444) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 120410617757850) (lf 7453178242589612261398) (lf 120410617757850) (lf 120410617757850)) (lf 3309887)) (node (node (lf 2080595991) (lf 1080980466318344236) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 6051207670890045292552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 891797395594592282) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260783))) (node (node (node (lf 7158066364012550996100) (lf 900819990092513334) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 7896107283534492270646) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376005711) (lf 7674512144379207122956) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 909820590197129258) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 1117010364392734806) (lf 1695889) (lf 1695889)) (node (lf 31339772698647) (lf 8486421118188385828936) (lf 31339772698647) (lf 31339772698647)) (node (lf 118761551593620) (lf 7453205263087864905748) (lf 118761551593620) (lf 118761551593620)) (lf 3522841)) (node (node (lf 7896026205551422750854) (lf 1117009263874179100) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416589985) (lf 9150566962934502342742) (lf 12416589985) (lf 12416589985)) (node (lf 7181492323) (lf 7453250300183650320406) (lf 7181492323) (lf 7181492323)) (lf 3244363)) (node (node (lf 1297054836638056464) (lf 918834384642424884) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 44535120453641) (lf 7305604282303086018568) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032805) (lf 7453313356075991760928) (lf 8121032805) (lf 8121032805)) (lf 3539321))) (node (node (node (lf 13221666949) (lf 109960491499578) (lf 13221666949) (lf 13221666949)) (node (lf 1351104630041640972) (lf 9150539923744552026166) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396576851988690042896) (lf 7969687071156861091852) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130775) (lf 7674737348549831868472) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957257) (lf 1117021359777448042) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322663) (lf 9150548940839411433544) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270019068054) (lf 792714904586289172) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3424553)) (node (node (lf 5973155861) (lf 116553870114860) (lf 5973155861) (lf 5973155861)) (node (lf 1613893) (lf 8855473108646722584676) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 7969885235038023893014) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539285)) (node (node (lf 1351717) (lf 954873077803057204) (lf 1351717) (lf 1351717)) (node (lf 119311039013063) (lf 6789140484234552836104) (lf 119311039013063) (lf 119311039013063)) (node (lf 130857656139978) (lf 8781397866791225835556) (lf 130857656139978) (lf 130857656139978)) (lf 117653515763723))) (node (node (node (lf 900799099506311300) (lf 954873081225707592) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 9150620988537844842550) (lf 16040468655) (lf 16040468655)) (node (lf 14027399313) (lf 828739304229896204) (lf 14027399313) (lf 14027399313)) (node (lf 16711876792) (lf 7674755366246876266558) (lf 16711876792) (lf 16711876792))) (node (node (lf 1543675923) (lf 117653515960348) (lf 1543675923) (lf 1543675923)) (node (lf 8120639541) (lf 8855392030659290234956) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 7969885233938512265236) (lf 14564384981) (lf 14564384981)) (lf 3473717)) (node (node (lf 86871821664394) (lf 109955995090988) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840344261) (lf 5682263782215928414216) (lf 125907840344261) (lf 125907840344261)) (node (lf 65428391780391) (lf 6272640667264605274138) (lf 65428391780391) (lf 65428391780391)) (lf 3375461)) (node (node (lf 819750800901554310) (lf 1026937269984591924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 7674674271766769500168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194319) (lf 7010591501604692099110) (lf 16175194319) (lf 16175194319)) (lf 116557561364524)))) (node (node (node (node (lf 1204357) (lf 126450682724363) (lf 1204357) (lf 1204357)) (node (lf 7046733833) (lf 1117019159478976564) (lf 7046733833) (lf 7046733833)) (node (lf 1495237412451287052) (lf 5534689831825006821388) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175186128) (lf 909818391173873702) (lf 16175186128) (lf 16175186128))) (node (node (lf 81000834017446539126980612) (lf 963886877818667092) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 1080983764853276730) (lf 3959873587) (lf 3959873587)) (node (lf 8043744303020015894674) (lf 6125012668180596998164) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162383) (lf 936859779476357194) (lf 3162383) (lf 3162383))) (node (node (lf 14228299922) (lf 963880277192015900) (lf 14228299922) (lf 14228299922)) (node (lf 1564847) (lf 8855419056655101018196) (lf 1564847) (lf 1564847)) (node (lf 1576312102422429726) (lf 6789122477532624715798) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3195205)) (node (node (lf 6375596055) (lf 1117010363385823276) (lf 6375596055) (lf 6375596055)) (node (lf 7896134315035445444742) (lf 6789077433839769534472) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498697) (lf 909811794104107034) (lf 57731273498697) (lf 57731273498697)) (lf 3359091))) (node (node (node (lf 1409392645) (lf 954863185889493046) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 8633977046484216512566) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 8781316788803793485836) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7453367408067613327408) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 1080983766665396314) (lf 1302663) (lf 1302663)) (node (lf 93696104703966975552176150) (lf 7896161336625625464904) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 47834326425623) (lf 6125057704176870785044) (lf 47834326425623) (lf 47834326425623)) (lf 3375389)) (node (node (lf 5972877333) (lf 1117010363385823260) (lf 5972877333) (lf 5972877333)) (node (lf 5033730115) (lf 8634112172065223917654) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 7453313350578433622038) (lf 15369789603) (lf 15369789603)) (lf 3391821)) (node (node (lf 2617548835) (lf 1026920777309929524) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874309) (lf 6125039683181291503624) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161865) (lf 7305793446681575456800) (lf 7584161865) (lf 7584161865)) (lf 3383707))) (node (node (node (lf 188423) (lf 119856096297018) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 8855401025763917086774) (lf 3288719399) (lf 3288719399)) (node (lf 114912858317001) (lf 7453223273088327909388) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023607) (lf 7674755362948341383224) (lf 2023607) (lf 2023607))) (node (node (lf 9731940489) (lf 100059182366748) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 8855419050058031251528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 7674674278363839266836) (lf 1777753) (lf 1777753)) (lf 3195179)) (node (node (lf 5973155849) (lf 126450682724396) (lf 5973155849) (lf 5973155849)) (node (lf 55531042054213) (lf 9150666049822886068324) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369781412) (lf 909809595080851478) (lf 15369781412) (lf 15369781412)) (lf 3359067)) (node (node (lf 6778429477) (lf 1035937872303685684) (lf 6778429477) (lf 6778429477)) (node (lf 114912455598217) (lf 6494001586253917896712) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071985919098699946) (lf 7453277329477995986980) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 126450682527755))) (node (node (node (lf 109960827576452) (lf 963880280480464968) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819226791) (lf 918844280247222330) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 909804097522712588) (lf 1728595) (lf 1728595)) (node (lf 2015422) (lf 7674737355146901635140) (lf 2015422) (lf 2015422))) (node (node (lf 10403094675) (lf 128649974415388) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 9150548943038434689100) (lf 16644513974) (lf 16644513974)) (node (lf 14564368585) (lf 7969903248337021779988) (lf 14564368585) (lf 14564368585)) (lf 3408183)) (node (node (lf 18143888236565) (lf 918844280247222316) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311429) (lf 6493920521460625080328) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118569510) (lf 747682207518474266) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3506533)) (node (node (lf 8486322024707295297670) (lf 1117009263874179124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 7453340364479616499720) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 7674674288259443916838) (lf 16040943823) (lf 16040943823)) (lf 131950724382764)))) (node (node (node (node (lf 1335431) (lf 131948911951879) (lf 1335431) (lf 1335431)) (node (lf 7046897673) (lf 900819985864540214) (lf 7046897673) (lf 7046897673)) (node (lf 114362968260804) (lf 6124985642184786214924) (lf 114362968260804) (lf 114362968260804)) (node (lf 16174940336) (lf 828755796904312874) (lf 16174940336) (lf 16174940336))) (node (node (lf 112159850864778) (lf 1080980467862077524) (lf 112159850864778) (lf 112159850864778)) (node (lf 1387139475112869924) (lf 1080990361923141690) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522515988) (lf 7969687075554907602964) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3293455)) (node (node (lf 1237015) (lf 1053952271081603100) (lf 1237015) (lf 1237015)) (node (lf 1564849) (lf 8855473099850629562452) (lf 1564849) (lf 1564849)) (node (lf 1769680) (lf 720658410730946582) (lf 1769680) (lf 1769680)) (lf 3211591)) (node (node (lf 12819112095) (lf 1117018059967332396) (lf 12819112095) (lf 12819112095)) (node (lf 8486466157489704943750) (lf 7453160220494521352200) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584161895) (lf 6789149504627947126816) (lf 7584161895) (lf 7584161895)) (lf 3506547))) (node (node (node (lf 9463472261) (lf 1053942377423388726) (lf 9463472261) (lf 9463472261)) (node (lf 128654538793098) (lf 8855355989767643299894) (lf 128654538793098) (lf 128654538793098)) (node (lf 14027448523) (lf 7453160222693544607756) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 7674755358550294872112) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842271574581133446) (lf 1117018059967332363) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 8634031099575349706824) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 7305658332095684329492) (lf 119311441748167) (lf 119311441748167)) (lf 3522845)) (node (node (lf 3825393673) (lf 1080990361923141660) (lf 3825393673) (lf 3825393673)) (node (lf 14161584323) (lf 9150639020528540401750) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 828744801788035094) (lf 15772442819) (lf 15772442819)) (lf 3211601)) (node (node (lf 11476967587) (lf 1116992771199516724) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 7305631303900850290696) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545429098570) (lf 7674755349754201849888) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 100059182235659))) (node (node (node (lf 1237127) (lf 131948912001035) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 8634058111277509328950) (lf 4228243499) (lf 4228243499)) (node (lf 16174948559) (lf 7453232280287582666764) (lf 16174948559) (lf 16174948559)) (node (lf 2039929) (lf 936849884542795832) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 125351036813340) (lf 10805715081) (lf 10805715081)) (node (lf 1515577) (lf 8855464086054305038408) (lf 1515577) (lf 1515577)) (node (lf 66526426882121) (lf 7305766418486741418004) (lf 66526426882121) (lf 66526426882121)) (lf 3440941)) (node (node (lf 10330573028833030733832) (lf 100059450884140) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 97926090784102505085681668) (lf 9150666053121420951658) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 6125039693076896153626) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 15302172834) (lf 954875276826345524) (lf 15302172834) (lf 15302172834)) (node (lf 972888033719779464) (lf 747672311913824264) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030076833871) (lf 7453340379872779288612) (lf 61030076833871) (lf 61030076833871)) (lf 131948911755275))) (node (node (node (lf 352267) (lf 1053952273028038728) (lf 352267) (lf 352267)) (node (lf 3288719405) (lf 1026930672914726970) (lf 3288719405) (lf 3288719405)) (node (lf 5839151171) (lf 6272568606372032331796) (lf 5839151171) (lf 5839151171)) (node (lf 3187075) (lf 8781560013969997512772) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 900819985864507420) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 9150611993433217990732) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117012018962530504) (lf 972858889681436692) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3391803)) (node (node (lf 1279039888305635348) (lf 1026930672914726956) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8412634141899923931268) (lf 7305577260705321746440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 7231952423892539605018) (lf 135805726941383) (lf 135805726941383)) (lf 3424615)) (node (node (lf 7046750245) (lf 1053959967663112244) (lf 7046750245) (lf 7046750245)) (node (lf 8043708269824413548682) (lf 882780300735184904) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8855513644349823500462) (lf 8781478932684030279718) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 100064886702132))))))
set_option maxRecDepth 524288 in
private def p25105 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c03f825901b23cec70a86d70f661a643514f3b80fe020c11c81b91e76372a353c1391b450c4e79081230d4e3ebc1894f218a263c841894f69827204cc6d18e2d9e92330236ccfb11eea098c03e81911c5a3864363c20317c10e1e7d683871f6237ac6f38bdb1ae634a462f825900fe0bf406681910066091411b86d70dba1ecc3b486990d26024c0bc8da31c2a1a8e02a82591f3a38440a0869f8a3a384a1c3cfb31f5a3da403e8191070e37ac6f38c5f04b20bf4122870b046d0e1e0c8807d00b2098c34f8be71c3234c463482fd037603cc061803304721b6436b87a30f661a0c35186c70d32004409181eb014a0ccc1c384b10abe10a471c839f80c60e7a34fc263032201f434f8e2d85fa06ec387c2390e171b5c3d9870906251a7e6978be1019a38b4079826300b2064403e83110e161c3c3d187690d461a7c091851301493da67b48fb39ae63dd65d882031af93da67d9807d03223da40c8807d04c63dd470c8d3105fa06ec0798fb782da3dee35982389eeb098c101819100fa2f845cf82fd1ef603cc7ba816c9f6b17ac33c4fb39f6635cc1588d0e9f6701f40c88fb11ed337ac6f38d2918be096417e80f3048a05b411b86b39ed21aca7d8c2b11a62080c5cf4faf8ed21c3a7d6ce011f5738d47d4c20317ed3e9e718820317d93e963188676855b3e9469482ad1be93e9615882ab1a6d1cce38887329f47067405f4f1b81c23c6a7a1cf4304713a8e0438ea29f43017402180709f3f1e443b385169f3b035421780a48d3b1a740524eb9807e3ae27cdc0431d713b160218ec49f3300fc7624f9781d2110405f4f95803e00640364f359e6a025a7c9c127002e3c2a03bc04500ed3e46236861e9f1f1e643be4f7f86723dfa7c6c1a90a451cb63d9872c8807022420144078112101a7c5c60d08a93e26030826b017d3e1e1dc844e9f0b119c30f4f838516180422a4f818066025a350c6a101493dfe2de83f28d2f1a5c0524f219e4202923ccc7b50f3218b27bec04d02253dee17e830c9e431a74386c7910e191a0600880a51e421a027bcc7690db91c663d187189eef03d416047278e221c9a7bac70f0ed21ad27b9cf011e953cd679a80a49ee306fc0ee4f6f8d320292791c2fd014a3c8c0b34eaf814a115475786969edb021407681729e5306f47944f1381ea017c789423385fa08ca78ac0611e291bae3da86ea8dff1ed437f4f6b86123cf27b4c7910db53d9e02e8f6580823c2a7a6c05d1e993d8e3a187110d293d8611a8f5f81263d7636e87690d253d6e04180db1e751a2634487429eb309ac0f74f578dde1b463ca86d09eab02ac05b8f2e9e2b09ac78a47598f6a1d623d4c7ab0f513d4e34f80a48e8f1ed43a34f5185220a827a7c29106053d360708f2e9e970a4414f4f4981b23c627a3c443017d3cce06b8f329e8b059479e42c180be06941604f3d85223cf27a1c0a51e421b5a36ac7b10da93d060dd857103d53cfe3d186c68dcf015c05286e702453cf614f8ef906051bf63db86fc8dd71bac14f46918f661a4278ec62d1e3a1dba79dc04901353ce63d986d69e6f061c0bc80a5012a3cd634b87b10d1d3cce041803f01351a2605286890d411a6e34d80a48e431e8c3904f31867212e41c746858d0a0292797c04100d93cb621f80be9e571e8c35146e78d461e8c34d46858d3e0a1434286e69e33020c78c4f2984ee018415f81ee9e4f1e4435946b18f661ac238ec7b10e3919fe216805b0326029434b867f1e4b1cf42274f238d623c863d9869882e302140b84f1f81ae01b2364c0f5024d1a9635287910d913c763db879683cb021c0f246cb8d0a1b2a78dc03f00d91e163da878485830b0409341e584e608fa0efc1df003207920bac08501fa05d278cc04701353c5e03082771e2b06f40f74f13834a049a788c05d00e53c3e00d802d03b93c360228ea69e17037c0364f098bda19d237dc36d09511a3634686fa9df33be437e4f07838e072431d4f0589f619a2781c16502fd3c063d38eff8f6a1baa77ec65105ea19b277dc1c1005d1bd63db86f49df31edc3744ef788f6127a77ac12105693bce14781e905651e6e3cd862c9de311ac30d4eef8d721d263d587488eaf1d5c3db86b69ddb192c33a46ad8c9619aa345c68b0d593bae32586689dd301ac2708ba29dcf119c30b475f8ebe1db43824ee58e8a3b8e3db87569dc305941834d4f8242353a76fc7450ea31edc3a845418a8218ea76ec2a11db71ae4376c7ab0dd90a1e1448287017d1506014802b0a813b66139823a9daf09c411e4ed586ea107a769c62f1da313e43344ecf87f6107a766c4d91d9711e424e4ec9802e00ac1be4ec7837e08ea762c05d01c201b2269c34309a53b0e04484450686101a580c0f502252bee57d8b010b26169c5814b01960e16545804afb95fe2bf42cd8afa9d83018c1cc8659072d01be02e80df00dd3afe3918ebd8f221a920e0c1c1038618ea75dc063088a0e5a75cc0df1d6f017403647638f621d8a337c4fd0cdd3ad6325866c9d67017407080709d63113c38e8eaf8f621cf2269c089088a0ffa266c4d30c621332756c4cf099a19647554ea581120cf47524eab8882018c1e4833b07313aa602e844107a20e62753c05d01c60f5c0374ea5883610fc1ff4ea384ea08fa750c1c504753a7e1f585c28ee31ed43b84e9d87d6141a1e1c3850785) (q (ReplayFast.packedGroup 6 0x82c72246a79e6608dc36382371e66000c7d482a90376095c1018bb105fa0644186c70b04710b6e07887a085a70b4c31982da846f000c1548d731c02379c6f582fd04be06441868c5f048a1c2c11b430d9ae638040c88de704be0bf400182a901063ccc5ed8f691a52017c3d88da3061a05143848cc11e72011c07a8239036a06e40178dcb1e76028406e86a68f6335cc0c882fd01b2097c3858f3a86270664189467f80fa19fa353c01b0d4d1eae03d8f348f47031479b47a184be348a119c07f04651e7e0678f868f3b10bc22a479b81023dfa28dc43d0a351e5e02d8f408f2b10d4798479380c63e5a3c8c07b1f011e2602681dc812f01ec04b423580fe08d20b4c07d02d105b603e816c8717016c1c5409380f6024a1f8c08107e10e2602d8388871f016c1c7438d80b60e320b5c07d02d507ae02c81ea8247015c09143ef81020fba04ac07b0129026603d8098847301fc11c43f381020fca11bc07f046d1dfe02f8f2e8ee71eac3cd476d8f561dfa37cc7ab0df11b3e3d586ce8e6f1eac3b9472b8f6a1cda341c7a30d051a5e3d886968e271ec439547078e261c1a379c7130de51b8e38986e28da71c4c36946bf8e261afa357c7130d5d1d4e3b687528e9b1db43a6473b8eda1cea35ec76d0d791e0e3ca87888f031e543c047398f2a1ce2394c7950e511dd63ca87748d0f1edc343477b8f6e1e0a3b5c7b70ef51c46388876a8e871c443a1471b8e221c6a3b4c7690f251d9e3c887668eab1e443aa47178f661c5a316c7a10c591c3e3cf862c8dbb1e7431646878f2e18b2008c68700211a0e34180108db30bf40c8825f06191b5e0c38fb68d6b01847ac46b38c9a3c1234cc0871dad10160438ed88803021c76343ff81120ffa050c083014107be03081ee873b0224200439b811210120fbc06103ed07ce03081f283e301840f841f580c207d211dc087047508f6043823c847f021c11f4399810e3a82120c08704810e5e0318398824f017c093412d80be04b2097c05f025d01d602e8074813b020c04e409f8106027a095c05f025504a602f812880e30174038416f810a05ba0b9c08502e50e1e031839a869b018c1ce431180c60e5a0b3c64d0cd102961a18eba80e7010c759406d84f63d1a001c06d0006380471a8d891c42016412b807d0376059c6da818701a20c44638824502f208d436b86dd0f661da434c8693014a024c0188033007601cc5fb43119c6a1c3c7d441679c4206ec6c4807d1c6a095c3648ce102ce31c40638245006e05ec7b041679f56017c188400380da1b6471381671afa2f9c6f58e1918d201f40c8826305fa06ec06182390dba1da435a8f5f1ef636a40bc8fb7000633341238dd7069a3ee20b3c1670d660e1c78586c6869b013407a805f024e04ac05884c50982131c08c81c1094e078c017853506993c2e0dd820304b22f047858b68870f01f412c8de717b6368c62f82fd019a05e40198245070d059e7d981670d673eb46b941678d92067412c805f03220bf40b3812704b206ec0768d2304062e040bd8b6882cf01fc62f8cc1048a03c40bd82370d66059a364c19d00be1b22713c6d900da389c6be8be71bd6386403e819105fa015413181bb04721b5c36e87b30ed21a6435a8f931b52032c0528fb7199a03d402f812b1c8610e471c84c51f73054c7204fb780fa03c40bb81669c4f1b647138fb38d8e379a7d8c24f1f3b1bbc370c7950dc1389e36c806d1f3a3ec47138fac9f6301fc12c805f17b635cc6d180cd03220bf40a28cc101ea049c09580ab1c2a3ec43d986d71e753ec602a8699014a10e470484c502a6384a7d6c20317613e760368f93833a017c09380171eab036404dc08301351b66036805f0db235f46f58e1900fa064417e8263037608e436e87690d6a1c3c6348f5f1ef636a40bc8d2301e23d546664f7b80be06740934f5f80fa03b407a816702f6333236cc06d0db23d7c7ba4f559eaa049a7bac2051c5d3d9632786689ebf389c78fc2051b2d3c2e063824502f2000a753c0ed01ea348c733ce6702f205dc6164e6798a605ec6574e2784b201fc0dd82fd04721b5c3d9870903220c3a001c07f05fa08e436e87690d26348c00180929a4701fc0c882fd1ef6059a36cc2591bce35cc03f819105fa1b646d180d10e1e317c1228179046e1b743b486930d6a3d92387c03f00be3c7a36cc05f033a3e4a1c3cf5f046d01b61c3806d1c0238d46c48e211a86016412b807d031e06ec36c8db501a23ccc638824502f208d436b86dd0f661da434c8693014a024c018803b00e7399c02e80731d4e0f34737842d1cd51b660fc8f9b1bbd0c4601f8f0a80db01b46be8deb1c3234c403e819105fa098c0dd82b10e1d01b612c8f330db201641888d7b1a5e319406381f91ba2010c7cd8da7027a38ac03e805d00da01cc07183d907a638a47118e27082200ec2168f368623096403f81bb0622343c61f819105fa031c12282390dba1da434986b51a46346c0bc8f658126000c0b34d239f3607e46914311837601fc12c819505623d946268245046a1b5c3d9870906213d961588195037601fc12c82fd0e1d1b6612c805d1bce35cc6948c5f00fe064417e80f3048a08dc36e87690d6a059c0bc817b1b463d946604387870e3eb2353c02d0056078c76a811a8d4701f47db4387870e1b646f58de717b635cc69482fd0322) (ReplayFast.packedGroup 6 0xa2a36acbb10daa09740c38e388d47061c12e81bb00b201fc60486a317ee1c2c5f6813b173e03d40d28129181a12c42178f6f0d2e1a7479c86c10ece08e428a8165035d1c2e60486a30dab0c8c5fb46a3830e06ec02c87a085b72f045c08f31028e34a416d467f8006038400687b504ba19fc7628d65193a35ac7cc8c4d02fa365a33fcec504ba06ec33f8f331cce1a8c6cb8cbb1b36051c6ed46a3985a31b40a38c528cff3b1402e8f1b1cce1b54191870a855b003412e81bb00062f6c156867e862703cc15883130d4519fe33f8c75176134a61918bec98eb0cbc19382aa8cff19fc64e832f1b02053c28e8d9298e3195c3394c5f9c8e053c7384bdb8006003412e81bb17b60ab67b382ad17610aae5f6825d03760aac5fb42ad864e0ab45fb4bdb800600340dd80590d3e2f6c5d88c0d064e064c2178f4317ed2f6e001800d065e3b145ed8d3097cf07ec6b54bdb8006003433fc32f1d8a3ccc193825d1e6a1ec4638867f1bbd1ec60dd8e1903f639023d0cf5f18191c2e6388d971bbd1b563d08e4101e2365c616469f837630246c88cf51d720c9c63a870b1cdd00360018d731bd62f6c02a869f1b460544065814502a604e46fa8cc11c2634a407a8f771c0238540068429085e10e47088e09098a0f3c0958311068f0af41638345868e0d1431d400d9b46061c7a1800d03723c8c6e58f5b0f611a7e6f58bdb0daa033c0618e1118be38b40a6869e8dab000c6f58bdb1eb233046078df502ae04fc7098d2901ea067409484c51c122f9c6f58bdb181e37d40ab8e13027e34a40018f59198203d470a819d0252131470484391ae6064c25880550daa01fc12f8f430d42003c39383889ebf10bc7a14f5982960cbc6fa4f2380fe097c7914f4380fe097c17e8f429bd7000c07087b500063b146e581b901c235cc66080f11eb2368c0a3813102ee37d469487a11bd638027acc0031d8a372c6608d7303723ccc62f870b0da93c7e7cd8f1f1ba13d061a0837c9e7711041cb4da9879e0d3263bcda9018a31da79bcf3701e21e8463880c51b693cde65780c518590b6e5fb82db17013cd665d81fb19a93cc65c0817717813cbe2f786729c5f082c7174f1f83fe38ba782c77f19913ace21786969ceb008c0934e498caa19da722c20b1ce938fe6348e3e8f63399c3d88c3f02f2346a3d8c7b118ae05e46cd4e199c3231b2720cc570e1632ea71fc25d1c7306ec718c2fd04721b6c38682fd061d38663858cd49c2f17dc3394deb8582375e00b8eb69b8714cc2aa4da99b5e08246e14d7d8bd6174a63bcc6d041231da698cd6b03f63602156c2fd04720ab436d4ccd80be3e8a634c191030e36d2155c2fd03220aac18642ad8e1a0cbc36c82a90d920ab2607c32f00052f9e1da8e168dab0c9c70046c7866a0e2204cc4b1025101b60d2805f00d9000e04c8deb000638c41048e448cff05ec6cb40998cfe000c04c82011c3908d629985d4813319fc00186c70cfe06ec12b8099048a08d47bc80c700fe016400186d5030e05e47988f5317ce00c401d820117da39247868e57085a39341e68f108d8f08046c040998cfe000c607820118d9000e0018f2f013237ac70c83250d8e31a46f5825d1afa36a40bc80c51b2e375c03e8059008633347bb8d311d6e3c440718e3f027a39041ec83d31c6e38e401d8eb2999b31a46f5825d1afa36a40bc80c51b2e375c021807d00b2333401b81491d6e3c4472080e307b20f4c71f8e371c723ace208842d0f45365e1238d969d371a746abc7670a312f9e01980c317cd026679780030cfe3c1478f820301310f56148830081333dd479b80991e6a00dc1028cfb1eee355a04ccf37006206ec0c3807d01a2095c02c8131027a3a6c5b48b81181609140bc803b046a2fec79c8f79094e3dbc3498119013200ac204837d07aa3acc6044e9b827a00c479a803b040a3c4474d83d91cf93cde12b81bb1e623cd61028c769e6303440bc824517cd3c160018f0500061b541928da68cff35cc33f8de69e5f3ccc60786c71bd53b662208310981f3ccc7d98f33181e3b62785c33b06f9303e1018205181d3c161928d649db319fc6b94ed78972048a763c7070c593ace2178c0c8dab19fc00182050daa370c1028203040206ec7598f67181d3aee19d839e9d6709541928c6d19aa0914063817b006e2f9a36ac2030daa0c941008eb91f4d3a86258855f073d36fe6df842f1b8138d634386e89c4f39742b38e4c9c0b0cd41c547b788820e7a36acf331781070e0ee81c30ba919fe00186d51b4619fc3db47538ea61c3a33fc67f1bea086c70b467f81a2061c12a8f3318be09140bc8d971b96010c7888eb701c6384433f8cc11eee34a402b813d1c260f641e98e051c1200ec208842d0f5519fe1d081491c260f641e98e051c2a3824208867e9b2f00e40dc8be781263d7411a46d584aa2f9c62f8245018e1edc06f8f67198205ec01b80930d1e1b5411a81b90f66372a1a0c341067e18ea691c1930d2d2f9e79987b797b6087470b46a78caa19ca11bc6f50dd1000e00182a9046e1a9c71a8d7d1c32097c17e819103760c323dac0411d6d1c2e0bd82da8d4f08dc7ba8237040a365c11b8003055206ec12b86a70e16081436d870d0db239d2385c2350e16091462647b380863ada3d8c0f51ef91c2e11c823505fa091463846a7846e3ccc35386c797ce))) (q (ReplayFast.packedGroup 6 0x15c41c64d65810210d434b4d59843a08646fe4d5581ca354e0cf80be9a9b142c7524d4388920d3210cc21917d2081c6f642198436080410c8bde9a6316b42d38ae48b37166c2d0859515bd332602f8cc89a5f14b42a74d29881a102c6144d1b9862050460b4d0f8c9e338627a86689993018c2664cbb889219ca657c50307dd03be07780f318313276028802e98ef14ec32d863a98eb10ec2b1838a98db02f405781f1003201c2634c1a101fa04ba604c4451811319627784f306f9317e62f85b50b56284262fca1d0b5e283a62bc52b0a99314e328866a989b123c285411d81ee05ba08bc11d002e045a61fc4890df5304624484a8981f09d42004c0b89fa231a604c343072d0e0e2a587370f0d0dee1bd801b07052fde06e809c97cf0cf41be4bdb8de60a7a463c489095523161fd81a691871d1c3b8854b0c4e1272458c489095922ae1ba84ac913b0dc4257488d88da149a19fc6350aae1554028833f06f9216e24384aa902f0dd42ad47d79df23d423d8c7490e011e8e29985ce8f270fec284473586e212a2385c537005d1a7e29b8535005d19fe2448508830306043b0870700fa01fc38545e3834605ba182c5f1017d060634f87d70302178c33c878b0cfe1cd437e83048f170c8429141818d3e1e2c39d867f0f1a1afc03e807b0302148a33fc08100f619fa3a9c27b0bfd1a7e3a988b1118a1e4c44e807d00f61a7c33b83050e0a205c3eb86bd0f4304440c14181835206023cbc1a300191e4e462869f0912142c28486770ce6068c13d84470bfe171c31d8789820605ba3a9c07d010215bc283889d08ee11f4455865509de132c28f8eab09511c3637e86b6860b01f403f8309060a216a385c85b102e1b6e14883068dab06fc11e46a3810201fc349469f8c9619f446345e3810201fc2ec85eb0bc51a4e29685c48cff112c20a84671119178e2e188c28adf11ec283456b8106036405f44c9853a131e00b81dc868f0cec1e5831086273e3c2ba430d8d221c7a17cc05709721e5475f812285b714e42e742ab834203f40b742398c0a158c2f141278342049a0d3c48f0a11055607b8069833605ba01ec0c90076104404b400d82de05c408285088007000c0068de7007a38bc5f0403d9af6038478f8da7007a387409d81471e0a34ba01ecec51ba2038402e807d00b23d3478d8cc91d6e01d46328149026200f400b80451c5634bc1608e2307b60f4c7108bf71c52098c20887a2801b055403481550006069c0068bb11aca01740628f1b189900360d38155001a000c11c80c11e9a2f040628f1916d108e60dd82db04723ccc63b423980ba3c6c73383231e6d069e11c81a71ece2ec20d3c1a70473303c006800304722ec46c08ec517cd08e6607800d000608e4193851d05563b1479987b118be3cd211cc003064e0554001800d0d3e032460782ab1d8a0be411c81fb18ad0be60068c0f1e660aaa156c3db00e9069e0068003065e0c9c0d342399cae032463641a79ece0aaa0aac00d04ba016403f800302aa0ab40d38d6502a205140a981391b0232746c98d0f01ea3ddc6c48d95031608e46c8830d01720be46c684391ea61b2c18982a9098e04aa189c0e904ba1e5c3858d9885f313141e7812b068e3b6211cc1511b02051464e81391a1e3ddc6c4818b02a6364c6ca825d0376016403f842f1ea61a5c34e8f790ed21cf43b3823905f215ac6cc826f061a02ac604430d81ea049c094865d098207f43518d6a834f0ab40aa800d04ba06ec02c807f000619fc0d38207181603d47bb81a5024e04a472d8daf0f420aa4262818d1c9a10e47a986cb1c4e07aa0d3c003001a05541568e450daa19fc18981a701ea15bc0a98c69037601647a1830d055204ac26484c7898e19da264ce9908721324744456f98d209740dd80591b6a370417e8f43087208e46dd86db0e1a1b64154812b0993132433b431398d206ec02c831301ea049c09482a90cba15bc0a986931e8639c426081fd1bbe1a8e0e087888d270c347388e73098a10e4735456f84ba06ec2b78db4862731a4074825d0376016435182fd1e8608e42148f790d260c4c0a981391aa6355421e84391ab2353413786150f260f3c0418475187e1024019817901290c4e17e825d0376016403f8d1b0626370236ac6d5040e1d4c0d28bda8ea71b54103867f04ba016403f8c0b01ea3ddc0948e5b1b5e395c258818d0ea5302e1038bdb97b604e41918d3697b70c8c6d747a19b5e054c72c46d58cfe097402c807f18d21b5405c80ab0f4203d45ed8e6f1ce610bc34b873d181301ac7c14bdb837601647a1830d1b7e0aa40a9812b17b613145fbcbf7085e10e47434bf79d2e10b47454bdb9d2a10bc74c47a18cfe069c36a457f8af215fc31d46d598d2097402c807f0daa03d40938129055212c41868e6f1ce61d4e2178e9a861b09740dd82fd06191b5671f86a39b6a04e46a1467f8376097435183230cfd1a8e351814b028a36ba351ccaf02a2335233fcc691c6219fa187c70d061d19fe67081451b6915be17e82390db61c3436c82a9024e005c75380db013515ae0cc85e70ae215ac2b785170a3211f43a984bc855b0cb40014155801a09740dd805900fe000c156867f17622f040c382db0d4603a436a8bed0556055409d826d18162e7c07a81a5024e04a460682a9098a300421c8f530d961e5c608870b8c2a) (q (ReplayFast.packedGroup 6 0x7bc6b748378ffa02240418015010e009404282351182108c2ea84610a72221c46485971056078c0ec8d6c906736ec05980890106021c0128085112a0244419822d119e380445c81650fee30e40fb48338106021c0428e11188d202e18488078ca63c22400c3090ce91fb604280830fee357c6b082af100231e23f3c083010a1f9c445886b0a062e2c68883b91a191f9e3f38c41081630f23f3c40d081e35223f0c64d0cd51f266c38d13055e35d23e0c0b3004a07ba0e1c1e1109605646dd87e1038613e475a41c3906e1f040b287e7014e008c00a80850386192c33684fd022a01c40868b6f027e31e21ebc4f51b2507861eb81e10f821f243f0ce0110751f260b28083010e021433e88471afa21041168c4701221ef441941c38112020c00a8087010a35e4624822d048e21040e18d6883c305641eb87c903c11f662438655099d1f263e4880b0fc219f404180850fb2201c3de889101221fb46ca8c48912335f444748078112020c00a8087010a22dc41288cb02ca0b940e18c49048e35a23ecc67d010e02143ec88b7104a05941728d788fb31ef43ec82e51afa20723ecc083010e02146bc8c6301221f623f0c67d010e02141168bad0fc20b946bc81650fb21ef445b47e1904a1ef440341e187ae1f840ac8dbb1c02078433e8087010a1ef45d988b7119605941168c0a83c319f405980890106021c012808503c2224445b809102ca311c3fb822d03ee232c61cc5f30ba507866be8c43187207841168bac9887021c04287d905d2223c1168d78987302cc0418025010a02440f787f69767022404382350106009c00a8bb28fc305643e447d38bb219e23e4c67d0fc21ef470087c90fa630e46be87da98730224043822d07d60ba470e4c0b85d235e25d6c083010e02441748c628fef312461c82af18891fb66be81e08e1f1c3c3f5c74d09391bee3a6870e87af1f9c0ac83d705d21ee437d87ed0cfa1fdc3f5816518151fae0448083004e00540428c491b02103c2068d7f1b0611b41be46fb8f7a19f43fb43d78fce05646dd880b0fe60224041808505d61ee40b28c491b02342c09087f1090e13bc2548d8509d605043f58bad0df60f5c3f6840d1b05302e70087f29767109421184610701225e27b84a890b7153441cc7750ddd20c6147810b0541206614782a0902313bc42d480f8bca1da47a9480583b2310a400c17d1a091f663e48165111505660ac82f68f7b0224041846708451ace0ea82b58a5a15320f0cd990fb5057e1f585be82b302cc01281ef1b7605640af81e1056a042c3ff42b5802a029c75b880b010a042c400881102ca0ad409081370266203c2788bb2856b02146838b8b03d201ac40c86b3100907860118015022602cc01281ef014e3adc3e087bd09f23d943e881211dd21f1c44e86b30faa07843ec81d703d234820afc1590046005408982df1b76021c042815f0f821f0c3de829705421ba437a84f9056a3d943e842b5852e0ad2405c089010a37020afc15f02b2008c00a8113016600940f780a71d6e36ec0418085101613e442d8855024231f45b68e2904060cbc640480b9c56057e0ac8023002a044c0538eb705be36ec0418087010a20b43ff889705220a84378868b0d7a202c0af813909f22e120afc17f02be0594035883b181620c2405c4d7027a231c0bf81651075056601180150226029c75b82df1b76020c04380851016056441687c10ffe20dc14882a10de21af43a68897190a38b470a8839011211ec0d3883a990b1f040448085035205fc0b2883b034e143c41c84771c25225e7138e29064a3212405c897021a042c40548978f7a043c3e6415982b2008c00a811305be36ec0448087010a214c3e6880b052e0a8437486f51c42069c44b82b58c92048471382b482b3008c00a8113016600940f780a71d6e0b7c6dd8087010a338c3e187bd052e0a8437486f10dea1d340ac8cab19862db4090813d0fa2127c23d8d970fa5330e14b813902a6389c15a8623093d32ae6528b7118f60ac41018cab0646329a0acc29705be1ef415086f10d16008c00a8113014e3adc043808503520c940ac806b0f8e13f46618e2299c7008c00a8113016600940f780a71d6e0b7c6dd8e2b10020a3c15086f10d161d3471781a9065e0c940ac806b109e13f46618c7d04063202661cce302820ac4661415982b22dec1588b729c5f022404180851c52048442a81a710ae11ec716c49f027a05045b84e2b804600540898e011c4138a663c8c1702f231ea710cdbb05be02cc01281ef1a1e3882711ce271909338e5bd814119c5388614b8087010a388c15086e91c42389c09082b1114e059464b4e2798fe0bf463c4e23810a20444078165024231e2710c2970dea1bf41818165114e38663248ef49c2b11e4709c4dd093d38460b28e099172380604480850a1937ae324812109ba043425d8edf093d379e296822d07d617126efc49f1bb70a846e8c6f30e9d3706244850e9b7f16ac2a64dbb816239d26afc083010a357c64b817d188936d611683070b82369e3c187029b471dd42a54d9b83aa315a6ccc1651165365e0448085091e14426bec089010e35f26cac2e905de1ffa6b0c083010a3584624817d1931364e327866c90c319f44304c5582f631526c8c271038a07c26c6c26b1ae536260e581cd0c7535ee03f82551ea535ce0de81f09ad7) (ReplayFast.packedGroup 6 0x4c41958bbe99a318d42564c5180c601746688c5117f133465fe8bff07463052628cc03076e301a604c51d1791095e03d8257018e1a82344cc0900c601743448ce316fd2df603180610cb21632344c68918122df25fec3ad17f92df6628805d074e338c5be4c5180ba338c5c4401f8026007c0ee4c0998a20eec6048063003a004c0898cf29987092404b4c659a2639da628c0630d1230240308e0304161a2460480631cf130261da83af07521a2474083b507521a246048cef07521a241da851d027236e2604c05f1a951a266778d090742017c010801318a21a241be84a718120ebc1da8c9319fa147409c8cb4981301741d0802100260df4253805f16da2e2425c8c6509f216e4457468999de34446848c51181201843448cc319da0ed4662820306523342676c4b9032e10e4030805d00a62e0c5b98b890836159c5c087951aae1c8a661c05d00be32ae5b683b519251a26628805d075e0eb45c444538d12114a628c06300ba31446558d0b19d932ae6888cee98a333bc688806300ba147402f8b7f191204e46564c09981201740318c5117d5302602e8cef181234445bc4c099956302402e8cef00c6129c6618b789a0f211c3324d0186561482677c06300ba338c6778b7f1a0e2e12677cce319de0ed41d98d0099df018c02f8c89028233ba684cce31a11348641c85509a2f17cc33a4d13877e39e2688c4a71811342e5bf83bf19e53426684806319e1342668483b51a05342602e8b869a0f0ec45c44d058cca1a1c3d24ce3803a004c0894bfd874e2ff25e6c5310aad163e5e68bde8b17163c317858a9987334c655c3b519b9322e64583c10766394a645ce51076a3982628c06300c237cc1058e529897312c6b1817b18a1312e0be81771895321e0ec8550990b018c02e8beb075a2fd263fc06300be01745d383ad173931e6031805d17920eb45df4c638a56152a605c05f00ba302a327c65105ea19aa268c64f09a1312671a829e988f005462b4c4580c2017c02e8c451722053463e4c4580c201740a0813716e5310614781d70a56315c3238f1c89a3018c02f848709a1302e5f48c0b18822de4621c13b16d9310602f805d028e30f60988b969817017c5f4805d171a2dc409a8bba98130074009811497d32fa40a88139028a320a5f4cbe9195204fc63d4be98266052c68b4be783d61a940914bdb829604cc69c4bc780be01745d28bc702622e1a5e6c1f917d12ece77f82a0975b0ed46ad4b9b80c601841da820b1c152e4e1028bcc947f2edc1028bb892d7082c10e8d9c919f043c7a886f10e9a3852465cdd11ea1230610181fd1ba922ce0318061114f14c42c642d380c2017c18a82d29133172c2e6858690af06842628128874b0cd41d28388807f00fc42b48958a72175a448cdab04063692447c33d07fd222e78381ee82db140c0b64889831e03cc091486b869618ea433c25d03d521860ca812290bb0fd40d3485781ae01c242ac379009a156a429c1b310a9171e22385c706960e723ecc6a71c9213bc40885210fb2147c36482cb090e132c2548eab0af218ea3aec7830eb91dee3bd86e8908f18fc32086430c4a188433e88470f1a1c1c4298e490d4e0c243f88a6d144e17cc1808a71045a25aa423c84710a71fc452b48479c921a9c2ec827b10a61fc418c8a6d108e210c2fd85f3017e29c40d985bf07d628fc42ac4690a45214e72483150d4e17645368a610be6069c538885187ca16fa2a2c6e90de61a1c3d785450cc9212e425810b021e24a2425c8f3021a27ba41dc5ed0f6f194c33943df87be1edc1f1483780823c42416c35709461d2c3a787750de6153c31482a28fef0d5c3f9c52d0a95188e31186251bbd1fc632b87ef862a19da3f6c48f0a12302426a47e98a6608d43f2cc0f0b9d1f6e1fd84248fab14c42aa47d18b2e14ac2a587cd88261f2639d87768f87155c2aa805117cd0e0e29683830b7d1f062ed852f0b7d1ee602580a08cdb2f646f883a91be5070e17481e91bf90566296854d002b2f6c3bc400380060054433886100060054433882d05d205643f480830f7a1f0c428809118de168c2dc885d109e02ce23685ed0c2d009e70f8c6f048a38ca00ac003105a05646dd80890046005404283d70f86215401384f910a6045423c810d024237ac63c8c8b0a06143442b402782b23ad2001c1591b76070c05983d700061fc475a87b90112008c00a808509f204543f78479021a04846f58c791916140c28687f2800705641eb8dbb00061f4401387db045a3ad40538023002a021c27c84fd022a01c40908c7f1a5a052c5c9402787ae1f440538089004e008c00a8087046a192c3ea866d09f213f43e681150f8e01c41c0812106ae321c5cd814b1a65000e0ac87c107ae36ec3f2850102ca3ad404280830fee02440118015010e13e427e81150fda14743e480030fce223c444822d024234223f3c0890106108a001c0a7002a01c40448027010e02142dd82351766000c1c0888902421f9a3f2c15907ae20cc3f2822d106e192c33684f9176636ec0418023002a045470088a71132222c048810d0242305a41bc089010a1434459483386121ff632586768fcb0f5c14b83010e021d243258e010cda229c27c889903c3043470a40b3838607840ac8dbb0ffa1f944198e090ffa1f940598087004a02140b28837119e08b46bc8d09055e)))) (q (q (ReplayFast.packedGroup 6 0xb424b4f77894236643f94f7587d6104a7b4c1d91c9d3d961ac87ea9ec3191423c870e9ebf04040954f598ca619d27a6c3e5069e107a733c28f03a6399a7a1c5bf1e73176471c487f803e21fa722c10f1c893cde1a98ecc9e6b17643394f318bde117430b4f238a62156278fc7390e953c6e23d8e9c9e330064016837c9e13168c2dc8abc9493190c31f8a489d5b0a0c12546c98d923ab2782c5a313ad200e00f88029deb286c4f483eb14153ba62238e389dcb14bc2ed85c09dbf190c32089b29dbb16d42d18a149d730c2433b4dab9b561092755c33d07393a9e0e9829e8b1b16342c4844906213a6e0e081dc9d330cf41cd4e979d2e169c2d98adc9d2f2d4c2d68ae8802b189400a4e95887e365c1ce4e8b81223a02744c26b0c313a1e015801b022539ce3768737054a39cc2a74e81851e042c1718edd030539de3c3876d0ae539d62368cfc852b0a543414e73869e04242564e7180a2013425647eb8fd61fca3fbc3570fee1fae3f58776965f11e45974d7586b235d2737c35906ae2ac2735c10f093d399e170829e9cc30d644614e5b897230ca6edcddb094539660888e0f1a5d382e70587769caf135c7754e51851e191c343470b8aba155c1bb870a90df007c4374e4f851e0a7a726c839054d391e32d82d89c8b376c6424e418cc6153271fc4670a4538f6233851e9c7704843a786af02b5118e23186169c73192c33947c9882e1f242a74e318bb2185a717c2df0d5938b627e86689c5701240504e29851e0b9414f486b869221aa713c091082d388e23686169c43111c05f4e1f8c62142a70ec01f0f89384e41c82a49c1f1ddc3bc86f30e9a383c1524e11887e147a707c62b0941383622586169c171d342514e098bb20c2433c4e03887e0e726f5c3591d95377e32c85869b830f7402283e09b2b365411e47578eae15ba6dfc6550c7536e632685909b57101c21f84269b4b169c2d48aea9b430554290475f8ebe0c1a6cec0e300e1119623280be9b370d2c20343d59df20f526ccc74d0eed365e1a5833d0aa936560e681bf0aad364e1b787d482eb06840ba4d87839e156a6c2c7a71dfe1d1c1508d838c56127a6bfc5311afd36062968c7e9aff19342c34d79892218ea6bac47b0ade3b9424e47578eae1e826b7c6db1df23d2a6b6c3850ae535ae3b987870b8935a61b7855a9acf0b9440c4d638ee61e1a6b0c707060d357e777817e9abb1ea435c4d598b26311a6abc0651ab125ae06f8074912325ac44841c38b46070a3e8c3550fa13556217851885f3065c17c4239887608e25d6c44b1759330e01c8cc29183081c4604bfd876a2ff20b6c19302d9352621d8d6a9a6316546984d3384da3552119c25f04651e76069879c8f3710cc3cd451b8332146a40ac42b102933be01b8cee9a5b067409447d98caa1f6242bc0fd10ad1e462c98c56824f03f409340c381861e42278c2730801134627884d0873309c41cc4d1388060e74244833d0959344642c8d0b80fa01fc36d4d0983b2093a67ec4f70a3d33b60de81ee991713f47754c85821e385263fc1d71b7d31e6040807f0c16170a62ac4f708c2147a628c5991b35304e13581f4981306f40f94bdd8a66155a5edc0dd013d219e0dd8866978f013408d4bc386b234ba0bbc17718aa359a0a7c14f16d92ee62d4859d0b662d425d6c3af18c92e6e2da859f15cd2e3e4ea8abb0222246a5bec5b70b6a2b825b1cb2106b22c0a459c5930b52169c573459b95c2166c56d48a98912142a29ec53d005d226e19d8ed8902b0cdc20583ee8d33071434c47958a7e0fe42e7412f8b16161c1688659025d1a260de81f6878309ac0f843b384b203543098eae8763012c04d4257970a04fc64740218e82113a00fc05f0782008400f825707660ed46ae425780be01745d183b1174d007e01083c10d12095c00f83b50a3a017c0a28d1e883b140c5cf401f80ba008402f806117222e6c00f8b8f03f20ca45ca425780be0174010825718fe2e8212bc3c10042017c1d78bac80431a24099802117b61a241e0805d02621074225851d04ad10760108c5084af30241d38bbc80a711ec24e402198f20e845ed8b9b07821a24084806100ba322c0998c09102a00840298bb70ace204445484b9178d014e030805d0a3a2f742b38811115212e46094021874200840098053190a0dfa029c55f02660424030805d00a60cac5db8bc3083a106c5b18bc1178e0ca42198795032e2ee43938256902b00840098381102a14c44598b7d0cce13fa40ac06100ba302440a856717ba14745db48159136043c40a4c0980ba302460a4c8b82621a22642c653116531e6344813107822e6c1d7832b18f1313e1d48e8082ef05f40bb8c4e97b734045cdc68900ba2e6c5ed8133026e2fc25edcb9b0782017c02e8b97076634ea5cdc6890212302c02e83c100be2e6c5cb83af0a3a2f6a5cdc05d0d1204cc0848c0b0a3a32145f7441d802610745fb43c1973633b403183c119fa394c1df851d1c9d2e6e676806319160f0667e8ced00c60cbc5cd8d091c760f0471e4d09973633b403180611a160f046844d0b80c601841018e0c973733b467e851d065e018c0308b9b1c1e080c71e4b9b877e2e6a632cc6507720eec7474cfd99da33f403180611b42082c6de4d098406383a67ecced028a1a22677c17d018a0252676c05d00c61a2402f8b9d17d6) (q (ReplayFast.packedGroup 6 0x1a5c7b686e507322dd412289970b660a1281dc3b519cb04e46494cdf96f6337c1da8ce49edb016c0c5869d0ece04e45c38b7309720ac428a86e70a023db2755c17902fa328e5b78c9b076a328a20dc1a90836260e253852087930f2444d441b9f1a05f40bc9035069e204482284ab09ee13e44c1846706ea106c2848eab150e261c4ee8aed15c240ec64c829103b20c746ac86770ca62b9a755c67d159a261454289db15be2b5c81d86411ea20a440ec8e1308fa1ba46b78ae90d0e089c29485d4930705f40bc903b19320c74820867d208e260c4bb8a77139a3d4437486fd1f6a1b6c1168ab09307112c1a7809112de252c7a886ef0e723ed42098eab13060fac284897ca097190c3208a2ea09302ac05d8474a08f2acc0488984a08b06a42528520a08713e42904eab887e3aaa820c98701222ad281fc16f2073005c81c503d852e0c0a64cd03b18863fe464c503b85be05446218ff916dd40660a38c42972b40645ca8b76988706a45f48c43177540d60d48045206a038c29384f71e2140e6015837ea06f00b4015829d068104ee098813b184940d60d480451e1a01c41ec85268e371c6c34a42ad81c60ab2819c04303b907160e2827103dd3fe607e8ff8a06304b409580ab002e01c2817c44506860e7a2f3c43d0bcd40b607a812aa05709e40fa41a5834a04b25d9c10f1765384670885088c43044440c40158c420052344c2790d1140a614782e51c8911462158450a04f01440f14d1d80a23472796c5710aca394a042c19b010a039c796502384ea172c11f43a588720e92219c43306720e22078c0f1030e05a20e6c23f047607342e74ed7832e3b5a80cc1450272320280bc5330ba140462f586189fe717ac2e8457783d215da7d3c1d71f4d3eb60eb8d589d27172c1ce4e918caa018c02f848f09a93a36099813117913386148868699870a3c7d682b694e3017c02e8c9304162db2535ccd10ab5297e13a8d89047929562c18ff0818f031c6614a3d81ea34b21e1c3c3202e148a420cec9022920fe325867304f61ff21e1ca55078628f42348459108220fc80987fc94ab0f0c51e846720310f0e1e1865514aa29c433e8ce114e5295642090290786392441f8a4b88e6404a1e1d0290812112c52a901108e611b451b902b09c217b4535834d070a297c325866909f2292c1a98f370e961ca42d283c294bf295451b84e1202e29cc8118e911d2636f427f8a5f024e354409c81311fe633cc6c7c04100e1297e7498d8f1152297c20185031d1940468138a71202229c452a90290812112c51b847509c219f40568a730bfe40b427c8a4b078f0d4c79b874b0e5216dc03583c6a05b29c433e816714e540466459010a057409c33c84732052210441f9012a053110c22f90279c7240622fec6530bfa19d2812c6150cf1408e2d0883b14d540860888f50a03f013c1be501d81ce3d1a80bd017064219da781cf031db63d4280dc1b32025405e190864b14e606c40d98841107e19e480b83058bde0c1280cca73202f19f45384eef88f6043424f8eef1e05405633b901386320c5c05f50118cfa29ca5f8c25719b22fc40998d3aa01f17441cc8590a01b18c4319810686d714d41b58554972b05140988b94a017160431d5009809e0462803c5370aad30f6116824a97772fa45dd8c3d16f11dee1168ff70ef61702802c6f30f5e1992801c36b091612b268ec0891a3940061ce85350f853ffe134823e9ffb08b41804ffb808a3c427fcc1a102512e8e17689be84af095c0a5813517453fbe1168d6e898f00a42634fc580a2155268ec33d005d2e1668e8cb1170a04e46474d1d978a2e8c0a28d1c978b04c40998bc49af335e44ae42d986920ffa16ac2d905aa06940944b2f9f8a2cbc58c4be58cb63fbc31d48c197ca2f3c4608dc68443074c1104ff783a63d2a7fac1010c7535e64e5822d1435197632e8d789fdf0a647fa4be59fde2f927fac29b005d3fce5d384b9180d3fc613c81f09fdf083c0fc8bd89fdb2fd471982031bf92f966f488c117c93fae14e863a8433086410f821b04122f5a07cc0f901f618ea7f4cfe91bd2082c5f24fe9840a08745ec449389260e727f3ca0109be276a7f2cfe509ce13745674fe5962213845614fe39a420a7a7f0c5950b4e28527efc67d14313f764d181d9142d3f6e19d83869fb314b42df4fd78b2e2d72442c01f11093f563d386649fa7048469d4fbd89e63ef27e4c3591f9120b6087882c9adb176c6b64fd189e6147a7e7c72d0e7d3f363268e2c9f2f14b40ec828f1f2d3f2e78e87909f930d5c55a4fc786b20d5c5554fc588f611f45884fc388d2116405f475d8eba3a727e0c2ef05d626da7dfc62b1d4d3e9e7d3829e9c2707647098d2e802b00542a6453d8a7614f22a2c6430a890d9e1b384ac9f7b0e541ee4fbb8b2a3c7462b468f8e261a3a2a2c28f05ca1a1c38785450f4a0a7c2a4866498930a3c1728c489f7337442504e359c6a0a927dbc35906ae2aca7d9c28f05c639125e1cd9917853eb611b82a09f573bac3bb8fa989ae1d340294fa7907234ba3f5c34f0fd53e8e03582249f331a743b385149f2f1a1c3b782b49f270a3c171810f05411cbe14786490ee510de34184370e5e0fba7c7c52d0b813e1e0ec81589f070b9c4d64f819dfe1aaa7bfc52f0c8e176c7bdc1e90ae91196223886b080d115e22b84649ef3) (ReplayFast.packedGroup 6 0x327266fcc250586305a63ac38b18ea157c2b38c37183e3e547f84cd181aa0e8c3a084510c2630d21d9c3a3185201141d94ccf983a130e1088c22838f006401681c9038e130c06f80e30a49130e1e984c3062202bc0384ccb887230ca663cf9503e132c610a8c24995b035430984548e4b081461a43b387423c420c9cc19032630ca11cc42d00b60eb410e821b040a08445b08c25183e30747cd8f291836309c0c5823918ea002c1d942398422307410e8b61043630947cd8c1b040a307c7948c270316035412d842d00b61c9439087690d3608e403f85bb19031a646104c7b864a309a62dcc3517af07fc7628c1c979f15c419a843b071d1f5e3eb8f4e8987130c25f863a979705040a6815318f523565e588db021e23525e5c10b021a253a5e4cbc919ea103c6174bc98822102c61643ab885a0eac22a4b6b80360e5a5b3c40b08a216f45b2c73f0e5a0fc2228c40b08a107f65b28ddd1bfa07f45fa4b6596ca082c0ff8bce96cb371c10b8bd8947f28fc6e6821f179528fe109821517bd24ae495810f11e9051e0a38a3f16ce08145b24a3f8416087462d414798d6051c5b5421984323fa47f64891912228fc5e44b93855a163e2c78bd719022e4a5f4c0e31b1d2f5e2c78211042e07fc5eb4bbb97d22eec80c8b71026a2e325ffc3af07462ffa655c0e100e9057e297815e994705946da4ca18a5a31263218c48993f11e426d849e858f11ec086849e82ef05dc163488d89ee223244ec4f71139326e27b84aa99331fc4001489588da3f42043c089010e225264bc6330c6e161a20cc0910831322623e8e5098cb0ed46324c818416087410b8dc498973fdc7ce8c3c850b312c1424c43983a15246144b9397262f2a606c72107152306329853911810a76016802b053930161ba8cd1102d2fce043808904692fb64fb835913d12f8e314829e8dd71bac37b4be18a562ed678e854a976339243538baf8a3e148418b831920392eae560867d15852e96088892297330c143534b95925e043c47d447188e2187a5c5c29116df08b41834b5d8c8e3dea4c1c5eb1c7125a68158c130c31222e7ab82208ed70a3c32381e905c23a9c2ba876b0dd1164629c85f30ba114460eb82e1051e0562164c59111160b2431d44d58a220aac26a488b84ee222a44dcf07113523062f98586913709dc16481ee8f8f17cc63846e586ea12a236bc5f31c710ace0f4829705651b162ce8d6c8b1f1b142c78bd28d8b1b1410181fd1bb11b166e6820f1bd91b0e40884ef009e12a2360c0f701f6142a2f4c5e905b51a0e59d84dd164116ce13a823c841b11041a64201841a16cc1008e3303f237f22d9c5b3042207fc6f445b39baa08146e3420d841a086c10a82091b89083610081fb041a37b2289c219118108066ec8dcd0402377220ec3550a950f9e31584bc81cf147c0738520850b0a1461541b5836a307a185c01b00e10b1e6188c9f02f232c2142ccad02f2326a0dacc9702f232920d7c1b5035d08ae0e981d5142108a611489b703a625a2114c1d703aa251a0dac5a30b5e16d45a741af835e2d5c2cf8b50835f16642d58b5c82fb16c45ab414784063182079c1a90a4103c60fa81f1058a3c1a062c0f9022500de0d489830352148425284f701e6051c062903502fa04c414281a9102201ec291889b006e2e945ce8bbb031a016c21c81af0d861b0435887630d2e03c45c581b50f2e2e6412c8329172906d60c68ea5030f140428b40f1974a05840788d4d083900de27b88110352148c44d84a501e6051c062903502fa00dc142807b1ff235340da8187035e1b0c36086b10d2203c436b8095012608ac163805b0d2e08a45f6850317e50b1e6028503180108ae1f38c0d08723002114c253045608a45f1850317c108a611d80291b120b1c09541b5818a40d44088ff901e60a1401b817d00f62ed45d78bb1031a016c19c81af0d8a1b0c36086911aca024c1298ccb0d0606d4114823b17550a160a280f282d3137c32085b905de19947808ea681e706a4291881101e6061c0c682851ff23282079c0c5206a05f40d480f302d200cc29084f702a213e44918811122e226c252813900aa01ec0d786c30d821a4404a80930cfa248422f84730b663fe44548d4d12320c2c66d8cf906520f9c667827f0d2d0c2e3e387c50a261a5c12987f120263ed447f890b047e08ac1858cc68b6732446448c4308720ca434b827f190105a60d488110a422e1c27b84a51136245c5bf84b916da3fe45b788a91a9a328c48c40f3818a40d4408817d01e63fe40b48285035e16cc3608b6d170e1d8c21c84b90a3116ce0b483b51ff233920b4cff90742226c5bf8139191103ce40883a11136031481a817d0b66061c0d786c10ec603cc4548cf11d4a33ac21a86e481e703140be9035102216cc0c381af0d861ac466f8cab01e605a42808ea51931337e062817d206a20442d98187035e1b0c35888a91d4a32640b48ccb81da1fc40954c9999320ed45c38ca38a062e0264ccd030a0633ea372c5030a2d16ce1d0889b19450a160c68189192105f62d98811206a0a140bc817d063a32622d9c1a91305106e6c48404850b06a44c19035102205e40be8c99065206a429084ef206a3e3420d84f9094e0e8444d8eab1ff205f466f828516fe33cc10e8cca850b062c062807b00b640ec5b68b8717122ddc21c84b904b2))) (q (ReplayFast.packedGroup 6 0xf4c6bd8c1a8247016460b805704ba03b4015830f04d609b41348c1f184e30840ca807f02461a6c0778c2f07e6115e1e783d11a362d821f9c311072e12c42af8861073f1a94433430f80b2305c00e802300620b4605f8cf901ca0afe5b081938272306a0b6c26b024b00a438f41239e563cfc0918ea110cd03fe15481f280b3016407f8c3704f2307c13781018e4a308a07fc05901fe308c1358c1f18b6085207fc059017a040407f802b00521c9460f816d18560e6c1cf812503e505b607e8c1900b21c9460f8277184e09c461082fd02da033403e825d03262d8402a843b061e1a720c9c059015a375a0b6c0fd0325016602c8c27057e307c3928c2318b62d8410380a38646309202cc2bf183e016407e8c1900fa097407680290322028c16684571e4e15f42148449088e1a846158c33185a1ccc281816d06720bf416883f28afb0afc60f8023186a146e01882050416308c67c8b6088af028c16680fd1832064415f8c1f00b201f412e801d004600c434e8429017e30cc2178c2f01d2371461142cd803a008c01880c101de02fc2218c2e814703f460c8191057e307c12e801d004600a40188c37059a030407780bf185e110421f8c2b186630b42b8850301461e3c39885e70f360b462dd823d1841028e0778c2f186610fc616850301463e7a166cc3701fa30640c882bf183e016403e825d059a3b1434e869b0ece1c8416884b108ae30ac5e78d4918520e847fd8dd516c1115e25880fd18320644015801d004600c4619851b1aaa14042818c2f185a3cec22b84d285a303f460c807d04ba064415f8c1f00b23b147a987690d9630cc68182bf183e097401480310bce16ec11e8c2110ce0aa409642cd8062200432c865b02590afe07e8c1900fa040407f825d14be0aa416882cd058618ec6138c25032215f4615805b057e15ec29c8c370d3210ec61085831ea63ebc36c4583802e030475b8c9d16c115f652f80ff02020b4431d80290afa07c21cdc57d0b0a18ea14dcc2f01d2038c44c8c2284bb0a6c61b839b0be6097412982bf805207c214dc39b04ba094c01485d905360b6c0f8429b84ba094c01481ef0736098461085cd04ce309c2ec829b04ba094c01482cf0b0e07c214dcc8105360afc613429b85360e6c12e802b04ce097c61b8c210b06172432e8716857f320412e82cd057e305c6ef8b61065e04ec60d4ddf990209741668c17057e04fc6124c8184ba094c52fc02903dd0e6e12e839b186e0984640439b84ba094c07680290736110c2248447185e30ac6198c2d1d5607dc1548f1d14be305c25c8ed71d7e10ca52fc02904ba094c75581f702020b441668c2714be377a78ec3af07662d82755c5fb07370974129801d004600a401880bf047a308412a825f1846309c67c8b611d5630d460e839b1e2915ee2bd900a84bb307c1318c2704ba308401484049e0319c42e4863a9d5319cc31785ce998f0c8c6114bc9806204a25b2c431089630b45e48cc70b7a0cdc5b24dcd831a3732752c2af05623094444c323184d099613284b90ae222226efc25f1841181e61586070ac630d2303cc2b066a10b41d0838b0e421d04303879c999b32b461a4cc781de112c6168bc90856113a52ac26f1e8d1ece071807483ff07fc1028c1d00e6308a077c0cf01a603ba10acb61041630d208fc3a30d8d00c60188c1f023e377a0f6c4b31865066e1028c1e823f30d401880d18416307a066c0d1019a03be60d832f16c100c60188c17015602e40778b611d6e006402181ef183a0b0c10a8c2481df00c460b819d183602e40a88c251d4a0b0c67640318172047c154803116c2333409c806b186e306c752819b037a35cc0778c3314aa157c6158ed7097210e435487270719047e05580b903de00640de8eb71d4a2d82018ccc7015607b408f8c350062308c10887b31839331e05580b9198d3a967528c1c9bbf2d840558eb7008630740ff8c34999b30d46ef8c1b033a305c68d813f199a30926efc15102a630946188ccd8bb202e41058c1f1d52305c16181ef03ea33340e484c51bbd3aa609c8c1b033e1f4a658c4b9071931d60058c21071e157c6c84899843a2d8238fc2a903dd1c5e224839e87370afc10f8c248063038413581f11d6e196c60b832f18363abc61a801b0062010c0228c4319620afc6138ea9185230d461783b7065e306c069805701c201d429283d3185610b419a8c750e3e1c8c39087170ece33d41b08c2108122f2444c839b1866140425c85149d530cbc60d82ad1af704f46184cb1808632c460e4ccd83de00a40954be781ca333222ac60508a9181e3028c34842b085461a432f986a0cbc61282150c0d0cbe61a8f9b183a08441978c2297af0f441858ea8901f307c61a872517ae308a306c2051845181e7cd8c1c8bcb157c1388c2104d6308c13c8c3700ae094c6bd87690bca181c61a400984e2308403f826b184609e461b805704a60354218860d101d001e003800917cd22260f586a511113b1621e8c329d5f06240c58c17059a309a755cc35015e02ac05680a71d4a2d8467c84c29d4b085c61a4ded81fe3fd26eac3b5186937362178eae9b8b30bc0718d8f96c235b610e8c349a9b03846118c35040a086c1088c1f184a3ca460e4d038aca30d267dccab184533e602e80e1017d33d603f825f0d3533ae2178c32993b087c61a43418682) (q (ReplayFast.packedGroup 6 0x4be0228eb6824b033461b82791fe235cc00c8c1d1d6e30d407084c2824702fc13c819a819b30d464c805d000e03342af85650ac6307c6158d911842048c61780ef086218140978c1d008606f46b9802f015a0ccc19d8343024a30a461683a116cd04be61a80cd0ac630ac2b28c1f0abe04bc05681c703e104be61a80cd0abe158c6158123185e159460f8d9118423264018812507420f346148b65088a3e24261412580e231b45b5412381c62f5a066c80f025e06040518c2b087630d40918c2f1e1a30a41d3833507161c9c02d832f18363644610826102763abc35080cd18463634092413b986a304c6048cce825f028c615843b186a048c6178f0d18520e9c19a838b0e42016c2ec8c99065e306c02e80070062162c09d8043037a00bc29d8587025e196c60b8f15038a3c5c0c48c231842309c0668cf482771764051858b024b30d40918c2f024a038c64c8031199e3e24135845d0515049609187b3185d048e0518c2b186a0eb430280ef0876048c0928c2907b230c41d587410e4207b41c64125814630ac091832f1836181c6194123986a08e467d40a3986a048c0578441088a30bc61680a3184604941c9807300ee30a42108d291e46310c1db8aac824b048c61a8441065e14941e981ff18da307a051c12304fa02bc05e8c35040a084460f8c1d01460e4c7d04123986a048c61182050422307c60e81bd2065048e64c803101c23e2462d8c1e820b111c1378cf88207001c5e440998e4202641c4410180863c42078c42d07463812076c42d07663332051cc2303e206f41088c1c80b304e40a88cde8047304c6c68c1d01ca306c01182131849008e1618139182d003e299855a801706346b2400981d22952003c0091856332c6198029000e307c01182770e3e001c60f802304ee016460b8197001230ac25c800f18320414081825d01da00a476b86a90e4e028c373807f0102002c6108c2d071e157c34c81f70b9a0b3c31d40a3805203c2011c007183e00a401180a3019a308c13580f18246157c0f840a3984e028c0048c2b01da016460b80231dae1aa43938f2b000e307c0cb84b9001e3064081805704ba00a43738cf5001630841c782710abe07dc32b82d68147002461580ed00b2305c0118ed70d521c9c7958007183e065c25c805704ba028c3738cf518e9028e0078c19020a0334611826b01e2157c0914023800e307c0b68c23019a0aa402c8c17032e00a40f985e503dd001e02c8c17000e0ac40518c26800f1c9461180091856008c61b85710202016460b8197097209740768123000e1b9a051c7251846016460b82af014504060048c2b00b2305c076826904da308461382b1073e3b5a011c7251846016460b8197001230ac25c825d01da09bc16680230dce04041588c1b064e309a011c02900fe02046108023185904063928c2304de0b3402c8c17032e002461584b904ba03b43738125027503fe2e585b28047172c11e400f81fe003c61b8059182e0074011803104de0b34168800f186e016460b818f00fa0024615805704ba10a422384430d4230b46198c2f0e4e0ce425c8f1d071103fe61180cd00b2305c0c7825d00fa015c0ca86a10e2230cc0048c2b00b2305c25c818f0a31003e07f8c1f0202003c0048c2b01fe307c02c8c1704d209b46108c2703760ac41328c32801f002461580ff183e15c402c8c17001e03340918ea51845003e07f8c1f0202016460b80ff183e3a94007412585622222007c009185610ec02c8c17031e097403e80570d421c9c7a986cb01fe307c2b881eb0e4a003c0db8c23071630741d0806b00e62d82091c0091856016460b80ed003a008c01880c101de02fc617843f18660be461640ff8052048c07f80cd0782308a07fc123032a00a407f8124832b00246658c2a8247048c61a4125801230ac02c8c1700fa063c076825d1cb61b9a091c161001230ac02c801d004600c40918279024a10a4216829b017d049602c800902c2048c13c82cd182e063c03e8c2b00ae0974076869d1d7a049476b8c328247403464b85870c6a041a004c195183e016460b81230562309c1578c25198e00241018b60832b00245b08123055200a435a830e801306542af81230552016460b8029065e306c0c483cb184e0ac460f82bf03de0f440048c2e87970afc0ca801d004600c41c98d4d186a02fc13682770336308a15fc0171e21065602c802b032a0e5c15f8457185d0afe225802b032a0e5c15f8b61065e0e6e1e98524857f048c1548059182e04fc09c8c2518360afc60f82b118f50afe01481f2832b048c1548059182e005c01480bd015e07dc60f82b1055e309c612819500e20c9415f4195982e065410a412380b2305c02b825d01da00ac0918429088a11042248c33185a30bc61b8197010203bc35086e70e8612c425a8c3107360e1c1d083cb185230d430284508737048c6198059182e10a40cb8441185e03bc12e8445185a020402b86a10e86112461b80af002e0e4c0388b61186a0efc22a4123802e048c1cd8c2f07e636745b043f3873630bc02c8c1707e604e428e8c1a87e700ac091831109223b0402c84ce873730cc077802b02460e5c2af8311092212c402c8c1704ba03b40cb842f0dce01f40038c19183e040c1cd430f9ada308a091c059182e06545b08d1b079e30bc61a8ceb024608746114195865e) (ReplayFast.packedGroup 6 0x199234ccf570449108e233861f0846036c1d8467b86b2382c0cd43b188460ec420f46698cfe0e747438d128cbb112c291412383ae16ac091441d8b2e14ac20e465982c2142a306c6e50c6a205a2cdc66909ae166c33546078b320d222fdcdd11ded179e8028f508bcb14bc5ae45c986de003a09ec13d16d9115e08b845702250d7e0b290211db60d7a2e3c9ab11fa044451145b3890e12a22cdc2df0b09162e3398587975e19da2c2c8cb1ded160e5ca810d021627da2c0ccb516e20874653457d996a3a3468f45418f1215040b7403f807e3fec15684268af72a3c2bbc90f02222722131c26304be37922b2c5c70a11146e6e882d689fb374415244cf891e313432a86771b7e130e0d1878889831fb41558c4c88eb17ac35344718c6e18cc31c8d890d3216cc2c4426184c2143a22ac43919610eb61d68bfe8407080c22a411f885a047a1d2c4b30749117632a8f2e88af121c361445584fa355a228c13717890cce1998fe48853013477d440b886a102c40a8fcf0f3d0fce13a85cb0da908163178637040909de230836f083d07d613b81f4870314ac2ca84db07010eae2d283aa8797191c15943c7851211c21e2c64d1afe229c5e6827919d90e061c08eca87831b8412843b382c2143a1d5c649070a15da1cfc2971c310e3e298881687170e3c26b838b1432206c40e839f143613f427c87fd107e13d44ec89f313fe0eac1d983c713ca0c647e143b3873e286c3c587fc87570e7c50d87fd08961e2a1cfc38b1fbd0e4e2718fd2871f0e2c50c8eeb071d034672480d10d4d0e3e33e8a1a87170e2c1c78eeb14350e2e1c5839f13e50e2e26b883b14260e4c4f2838b13b20d4c1c78a1b09ea27fc79b83850e961ca403585a507890c3e18784a8873f13e41c78a1a8727206c40e8392871f207440d838b0726276441d8a130b421fc44dd839f036606c41c78b990a3e13ac4ff820d025a0e146a7439f91ee279441d8a130716276440d881d0a46117c23990131c9227fc1068959013e0e140488c72871f14740d9838e8727119c71f8853071f06c4182832d0c350e2e41d8a13071613dc4f98c8b143623dc08b810d0fe20bdc2d182f319b90e2e236881b103a14947c8861701ca06c418243819b461d2a073c0e708ea147a1b6c11109450d7e088817e8693153441c82d6868b003428642db8be60b6a1a0c36f0aa90cce27584e309d22ada197c4c7178d0c3e28f86c90a410be62cf8f7e809f013c253884085af0a4415242d19c9a1e42167c1d71c9a31fa166cd9f1a4a04e45ec42c584ee07da161c3eb0eba16fa15fc2970f310ac601d835f0e360252157c1d90ee23bfc5f1854c83fb0d3c0848e1283f707f40fd429b9f6e2b041aa8aee84e314ac322862c82470a447f141058a66048c00787db037e0124082426ba0263922134c6530bf619ca132c595188d0986284817284bb0d141884257805200b478c870b0701090e4ea89cd06b2273a11ec92b021a042c4f8423981b2027a10fc5eb18e108563298676842710fc1ff4211886a32ba104c22d1dc9081e0238bf682b7042c171815b1f022062102c345070d07f60fe8209147d00c60188bb903fe16b42d08b4e83ff2ee40ff8b5683f707f451f820703f62f4a0ffc54317723f5a0f6c02d0476090413a879483d717ac1fd8ea8831f063c33241c786b23e9a0ddc5eb0ce9066e1ac854a8333089c180418f831e1904321863d0d4e19d418a8a50831f063c2f68846832b109c211833d080d064e18a8e48831f18fc32187f114b906260c4810d021e23e20c4c92d021627d20c0c181124e042c4f64181821a043c478417b8112018413c8e20819b03346358c590486319a0a5c9450216287209ac135191a34e40a58ba0826b04d45c1813f19ad04d609a813317dd03be5f880ef02f6320c0a68b9682f7050409b8b7882db0a440ec8b8b045a34240bd82a482a3121c372414f8222232c251414386da12ba09dc6310e6904961478e4482470fec2ea4105813602b406e8ecf0479040e06e809a81df095c0a18157029d03b621781990d2d034613d8d52819b033470d82471bb1033612482451ba501660698eb28063166c69888b315d9008e1fb82da800f001c5b0830f0062001c5b08023182e03940c9402380620334081800716c2034460f80230cb203b461884c11e0e1ad401880cd01ca306c0688c1f000e01645b040ed8062001c5b080cd01ca054c60d40d1800e0852066c007061e2d82051c33b062100c601880071b1d00c66118c35000e2d84018806101a100c60038b610062082c10b821f183e30746128f15058a3ca433d4031993200c413780bf0bf6001c5b0820b042e307c6c68c1c800f04142af8007014603bc61140a3800e033461b8c351932017401880a3185e110c09140a3800e04142af80a31856033461b8c3519320174018842d075a04ec13c80bf088e03b4616874106723032003c1050abe028c61580cd186e30d464c805d000e02b407080e3184630bc21683ad024a307c2c0821104363074612804319da06f415d802f0af60d04199834918520e2c616872119a1049661a80af015a326428d4105986a32640928c1f020a02b4057851a82771c9460f4105814630ac61a8125183e159c30680ef814630ac0668c37186a326402e8031001204146178c2d01de10b41d6833907161c843a0844f1a52))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5c572811b18c504de0ba83591a9612ec1ac87090956046e3bb874d08f6014c09b84a08143028416c82db0142046c23b829b155a2abc1a5c64f14561e2c4e6429b8142046c23b829b15762af43278a2d0f16273a14dc0a102360a6c23b81cb06b20d2c5728eeb09ae0e6424e434b86b20a6c77584d7093a1ab43a582df0eea1c2409189d685f700a47bc429b94fe0a6c53c411b85f6046a1a4c66f15090bee46084d305b5046e2c5811b17550b760b280910305046e050803106f609cc1ac82d902360b7456b42d98c62385c16c42439b16090c5768ae505f618fc2958e69176a0c5414b8a388487362c33e824315b10bfe2fb86a685370d6453e8a8515023eac38441cb95a2192c2cd411b8d8a12aa050c1cb09a60a6c3258ee907fe0d2c31d828d0236028453b8ab3154e2ab455785930a5625dc4e6891303b204441a4411b8c9618ec2f98db911363bb2050cee907fe006c016811b157229e44bc8abb122a02844e781e301220594402411b87ca046c5688ad715a63f1c38487770e76105c4be80911231046e1f282ff02360d641c9873087331d2c3ba854a87270d6477584d71aea014c0b2874b0eea1c2448e411b9dd20ffc00d802b12fe246c5c7811b014213f217fc47b14fe2a1454083590b2614ac3848bb50eee191c3a68a1f00a6135c77e429b8b16072c26988c10396134c2688bab072600c41bd847b07322a145768ae515be0a6c31f852b1b16389417f8bb4873300c41bd827306b2362c1218398897719f4573439986b22a1c54083810e1229ec3bb86551f52132a1c9c5cb0b9a2eac018847b07262bb45728adf05360e04295863f159a2ed41468dbe872700c41bd827306b2362c73c8e850732381c2b88a810487059434641cb86f6072c61c83930e522aac53b8ab3154e25dc5568aaf0b2614ac25d824303b2043c1a4472998721ca45688ab915ae2b4c7e387090eee1d3477584f50ed22b12394cc3906f61ca43c48a7915822af44bc852b1dd613d455b847d0c8a273c14881d91f951e261ac84bb0e6326145728eeb09ae014c3a5877518a112ee23d8eeb09ae014c3a587450eea1d4438484f51592192c3f88a350cee192409081a5097634342818d468e53192c53f8abb0b37275427dc10f0b350e4e0e5858b187213ea0e5c1cb0726192c7768d890bf208ea1c9c58b039613441c987258ca6345a362c35905b90bee5428aed15ca0bec31f8be08d1b19f4491466f8cfa2a1a2c5cab50cfa2aca27dc39309a32b5c255c67d15b10e4e018837b05ba091c1c983fb8cfa2b021c9c35904e50b767418e7d0a06362a139cae10cfa2b7a0e5c273047607340e58f0085a702843dc804709590a8e05087b90092003a142c1d91ab109461fd87970a19091e5618fc915c108ce47481d9123506e61f28e26836b192c27c815b802638042c54125974a2b0a08cc3fd068904562fc8674816f13fc32a8c4d024e1fb2054c653042a19cc18485d9060218a42e040938be61eda01cc039048e06e40498f5d046500f625c803c80c703d409440619bda04a202fc52f0d89017614782a2803f13a4086867a8027004c16f86ad05a6007c1738848803f0bcc009401d81220942009c01f02321ca433e812500ba21dc44086411006017c271811519c6007c05b80a900c6018400e80130f8a05bc195831d0136213414281b5100e179c2b3887c822b042c70e405f80ba0464394801f024a21dc00f82d3105e017c26b8803003a004c09081150226302a08ac1a902b61f1202fc05f0725017608c87290cfa049415988ad022a138c27b806100be017400e8013104213443ee8113021612ac0778c8f0c6218e4192812105ba210a268c11507af13dc290411582321ca433e82b3024a22b444f806100be007400987dd022a04343f88843024229c463e42b388da148c1968f90824b1c9408c87290cfa007c440883b1d22392435387d910fa21e44268309062a17ac437863f08f620bc43f82970a5e18b434682b2823304941eb81250cde1344092886f003e21dc031805f003a004c08c873110050496268801f05ea343c645887710de20bc092880289a313ec268801f00c2017c00e801310ee1e2443e84f91dfa20bc09081e91a56044c62247898c9a3b4227dc4fb1dd51ca6442872909ee1e223c5c59918811e26394888509e622bc4518827119e218a2a5c52b0b32152a394c729199222ba3b4c4dd1d951ca63f888490242340439447679da213e431884aa8e6b14041ff47338bb60e2a394c06300be1ca2398c10f1906334c25c8cda8e5334d469d84b31a791c962798cc88e3f11b430d471b821212ba38bc4db1d951c2629585930a9505b63b787790dfa1b8c379816c8dcf111c33945a58b4a2d442d88ae68b4b16942cc8ae0875b0eb460a8c4f1d1d0eb65d683ad180d079e324812103ce0ada0dec1bd03e508de11b82b6837b14dc0de85568db33a5c5aa8da516bd1b2e3718c3c82fb05f42d78b7d0b722b7a0bec6cb02fa2bb2365c5ab16f913f604880068877277433e89da88570db408884fc871b10ec1c64097885610342278f63012d1ac615a87750f5a341a0c8c4f7095d05ae0c886d905fa1c24358816a886310c47c546c989ea147a361cbc72012156a35ac4730c351aa62538116861b111c749403d823e0c3401e46a580fa348a005c42b01a6002c792469d9ee6) (q (ReplayFast.packedGroup 6 0xfc568897d1232274c0ec8111052210ac16b834f0de2109c35e808b030a06a471f403f839600fc570898713ba04940ec81b6807f11ec004801f0396090c0e187f1007e1514172852b0b0a0444161c83b123900fe4b0803f11fd070e23388e90fe226b477781c303520c242938e4909fd090e4ea8b8f05de16120e5ca7f14fa2a1c4b7890b138200fe0ec81111dee1d2c3a787750de60a9415386291c81007e00f803f14f22aec4e78ab912f20764148887303f22adc23e891502ca042c15286e90de61bf41388b8b06062af455f83090e4900fe00f803f15ae2a1432584fb13b500fe00f803f0d5906de2fd82d682db11ec0b681b7021e0b8c2c241b791d220cc0e1416d92c226b40ec810f0a3639aa01fc009003e06dc0e582f50006077c17a82df03f205b4194831d1dda17cc775902b007e163a0b6c243119e25ec48b8acb02da3602121c8e912960e2c4e8810d0b56075415a8d991c2907e600984f51761071e4d688cf145d070e0b282c70f6240f20dbca7f12de27040e18a83021e1ab40ec82df036e0a9c16885290dde2a0414186e10be6092c11385d0838714b408786ad036f0b7c1674137814a403a050c2430569007e5d5817d04e60d2400f8ad915da11ec4ee8291130e076409b80a10ced04de31e865315ce14ac7e540a18fe228ec0ec8309124604940b282d71df240f200fc273069219f456b89db003e1fc451c401f88f6190c172801f0a8a199434e87a70a8e230a00fc0131106135c26d8bb1159900462c88ae6801300240088983003e2ac45558a77154e2ab4050864f1455028623d80a110762aba050c11b0a5a070c32380a10bb23bb41848136803f00440048983003e2aec55f864f145a07e42cc819b8a22273a00fc0110012260c161864f003e066c56a8a31052e1ab416f81c713a5066e1ac837b0336193c51b419b88f6066c0db42c395a229fc56e847b07d620ec3f88adb1466070e29781c284871b2c3bc41f990762af20e1c2970c8e1dcc3c38f42836f20ec571419b8a560a5c3238e570e1d007e53e837b150500460048011155629dc553883b003d04de29687730e02066c050401f823611ec5568ab5155e14ac2ca863f003e2ac434380a10f4a17646388a2b026e19ca0cdc5bd060104de32a8aa909b6199417289cc82370a5c3f88a2a81431dcc3c38f8f045a25da00fcab5155e18fc556852b08f6087c51582970ee61c0410f8a2b052e17ac7da8673061218bc0cc8ff280230024050883b026e004455c8ad915a614ac2ca801f1231004609b81c303362afc5618abd0b2a18fc0088c71145a0a5c1a5852d0ee61e1c6f389788023004c55f852d07d621b443988710bb217bc08d8fd908060d441ad87870e6e1db462b85730aea06dc1c9847d090a2adc008826b0e4e0a241c4843903f2390a0cdc47b03362bac573852d04860b0c2ec856118e228ec4c382971ac6379a161c52d07d63f643c387f114760a5c3238772848714b423d83590fe6090c3b7863d0cae1a1c14b8a3a833716bc23d83590586046c7b282430bb2136c32b865503362b22161c35915c614ac31f8381176a2b2c14b8193146d070e2f581c305860d2e23e86a7156d0b0e10f8a2d052e2b0c55e85950a56292436e877518ae07544bc41c3843e0d6423d81c315ce28ec29582970c8e16945da41c3843e17ac2d7847b06b2066c51a82970c862ed429485cf0d4e0f9456484db1aea059448e419b86b214ac31f8381176a0a5c3538a2e826f2b4455d813715ba066c41d8ada83370fac23d8ae10a5e18fc0cd85d918e228cc14b86dd0f061714116897e83370fac2df87870fe21dcc14b8a32826f20ec56d821f14662b844b490110652070a08dc3eb070502860048a7f14f229f4543835902362a0c05083590702165453d86550485046e53c85eb0d4e29ec1c080a190762a02004c0a10012046c5558a7715662ac44348aa7155a14b409b85ab122604340cd84d71d6a0b7c16789cc833711ec0868f7706ba05942968ef71dde1d2c3a2874f035a06ac3ba87831dc61bf435f854d0a0e060c0ea83ed0f5608bc054411b814200241a5811b15722b5c56a852d123216ac0868e570cf5046e1a580a10012046c0cd852d06f624540b282c308fa343c55b42c385863a742ec87611dda31c43838309207a28b21c9c773052e1fc4516437b87d60d6477584d700a61d2c3c18f391fb1066e1a580a10012046c55f8ae91cde11ec2d5837b123e0434250874b0e8a1dd437e819b0c5220cc181437b82ca247a1a5c0a10012046c5688abb15ba0d2c78d87610e0e0dec2ec8eed18e20c2481e8a3286f73c6c3b087070c9611ec16186291d720c0a1a5c1651235046e5418a7f14f229f454285ab06b20fac79c83828013162c5d580a106f6046c329827300122b5c574817d04870fac1ac8242801312ac00980a106f6046c13983590696326436c83eb04d2100c30786110c0639ec71b8e7f209200221a5c35906960fac3f983830c121f321a5c67d15d5090e79a8382823700c41a5827306b2046c56b8ae915da2b941f5838107062b342ec86a6823712ac25d847b06b21c2408d81610485046e6c5811b02ea352a1a5ca8314fe29f45428a8107d60d642ed8382826f2ab4557847b0695028605081370ffa0a6e0d18170826f024c2c58bab014200c40ba837b04e60d646a5813706b2) (ReplayFast.packedGroup 6 0x764172826505d62b4a09bc5eb0ca614e409b85e885d712242858fb502c23daa0f5c5eb13a6122428581eb1f6a0aac0ad89cd063a0244175812118750b0e3ec904b135a28c40ec83ed1076135c51a84170b2a1a72119c01111d208cc47f829105ca099416142db8fb2412c4a588d912fa258417283ed1076135c4c0859504e3042c2f341258fe20bc4209800900221f6482582710976049416d816506b611f44e88acb03b20b947f7435b82ca0a5c41d827307162b8c0ec82e504c90b6e47489170466247c23e8ca0824b104c00882f100121f6413884bb052e412c16d8165024a11f44e881d905ca099423b8f3c824b059400487d9002220ec175829706b6076462481251add0d6e1ad84c113ad0b6e00885eb11d2245c11982e508fa3124132852905b6247225dd04b135a28bc14881d908fa20ec51a852b1f7509c6825894b12f6258423e82e510762604295859504e2394426b84ba899708b4244850b0cfe05841f283071b4e1a4a139c52d045a09ca260c52b0b2a341225dc7a50cc912ae1168d6a8853059423e842888270bc4004801112de1f6453d86410826138c41d8a810b2a19943d3877118a10bc64ea8a7f1236002400887d9158e19041a882f10216179c41d84958b462b6a249c3eb08fa05943af850684e31904148852b0b2a09c223bc80b159110a63ae8de684e73584316401180120044018c4f91dd50046004801115da248442387d9159a138c21d82f102161fc451c8d6704e61bcc3d78665042a00c2139c7d9159a0c24542839f0dee1bfc81e816102ca22a456b401184e6002433e892308761fc451d82e3051e10a437786e90eea1bf4543846b060e089c4c3834b17161e440088aea88d705840b288a915b10b6e16d8653026d10a64ee810b03ae0a9a20bc2f11359104e17587f1143d004e009867287db12244638da10a150e662f98795062223021c9c19d025900f67298c6f1cc6397c69f803d1c950e261488f8687070c943564381862a000c0e3437b8bfe19e21aeca8706963cf21adc9dd09c627421a8cae109c62b1a138c271176a1bcc1a7871b1ea10d2e1a589dc84bb0a7412e434b83b2261a1a4c289069109ae22e826a8693066c33c43138cfa28e2182c67d1599004e00985868607004c21440d18026034212bc01304ad0bd6009853c84d7004c13542cf80263472143c0131761090e0098be483f3004c34f41cb802640520e3c013202506de009901a8337004c182412380263f0a08cc0130e1502fe0098286807f004c05f402f802600ba00fc5eb0ce5006e3c2877c8013007c004801b007e004c3258f2f1c0219dc41d8119010a119c71f8d330c3d04660d1816f092a1502042c50b0926143201fc01f1306006a016c74d193d006e004801f007e004c08c801f0012380441d87f1036e11cc22f9013202a19e431885f10c2a142c2848085073a1484016801b03ee078c5c94119803e002408c812282b72f6c04f80db0c35048e0098d7d0bd61edc7da8a4b036d046605d811882371954260401f8012056c00f8e010335007e0ad864b003e002470081f90cee1fc40d2811b15822aec55b8a2d024224544e781170b56042c649411b8c9619dc18480e709ae1fc470081f90396048c554811b1456244c08681c71c29048e70081f906b2090c56686ad05be048c4e8424386b2192c33b83191bd61d2c39c83450026192c33b8e0107ca3ba4209901b0cb9072e5638a3308f20a5c48d810d093e071e3a286f505ce38620adc01f001209cc0ad81c700261fc451d8297110e214c0b68ae7036e14ac22c9013202a19e431889870bb2142c3c981611b6a2baa0e3c67d02b609cc00f800900261fc451c82971106214c0b68ae5036e14ac22c9015202618c433c89850a161e4c2ec81611b6a2ba20dbc7f1016e147a0adcbab04e6002407384d702b62acc5768847036e05f40e1ce611fa906de3f882e91471056e00480e704e619f455a824702fa135c0ad87b70126176457583831eca0f9423b850882b71fc405b40e782b6039c3188e1082db004c32982692029007e0b68a7f10762a042cc8a7f02da007c00481b714ee29e4009864b1e5e119c0ad883f0ffa07ac71f86c909ae2a0c0cf8a7b0ad611e43f58426836f29e43258e3902b620ec2f584d709ea2a045418a7b08f216647b2416d803e29e453f884f00122a140b68a770337004c32587fd10a60c6480a8ee9068905b61ac864b109e07e40ad8a7b09ae11e4765874b0eea1c2454086d7150616ac7b2401f80120d2400f803f90761fc405b8e3c803f002453f834914ee004c53c8359150e213c41d87f115020e0453d80b7176100260098009003e00fc32780031076070c0b68ab9157628b455e8599036e11f455b845d04d611ac144861b0bd6066c55f416d8386002400f803f0c9e05b40e541c3838629e20b6c83b02da24644e98ad303ae0444295860682db11ec3de81f91076071c121816d05c21e2c088858509ba2b220b6c9d109ba05b2121c8e90f1624720e3c9ad05da071a0e5c9d505da21ec0fc88cf158d070e00f803f14fe29f441d847b150227043c5864f143d06de29582970c8e07a42cc8f39062500fe00f803f157229e455d8ac312f224544e7816503b20bbc14882651e7a202c55e403f8012007c01f801309ae1ef45d88332824b14a41138ff2807f002400f81cb08ce))) (q (ReplayFast.packedGroup 6 0x22421045af8ca609a42c38677036e149a203ce551bfe159c73240dd980a0dd48018dab0092026c05780dd080e3b522d2c02b02dd0bd63b887850fe63d347ec424398ee0bd412145a18a52361a2c9c1cf049d163e52184df1459161613c86748ae3189c250454d89ca276a2a2c4290c7514f61ba88b0898739d4004443183ae393a05ac4f3050e02d42ba43a997d20ea45fa4413821a043c47440138caa004a06ac4130b49009606a84308033009400c4367885e130a08cc367023110a631984288a330b8c41843698caa32ea1b3c53506d1095e24583668033006412b4059831a0162261c18d0a3111ae235868280bf191402f445b9c96394c1d18e5e889303dc1ce80bb023a22a21efc67d07bd10a631c84c30a150f9e05d83e28247048c291439189c611f4682436582420f9c70c435d852e2dba009c4f3002507e627b8c11187e1224708857106ca0e7209dc4e9149901b61c884491dba0e44036844903f2197c62f8531085213dc44e813b06ba0312214c449072207e43f8867d022e197c17b89bd13ea0ba40c484e919b213cc50081211906069410a43dd8e2e26ca1c8c39103f213dc036851e872319f4214844903f21fc432f811707221514177854d05ee062431086f10e9a327c1ee84f309d233621eec5a316710e463f88449085201b40fc892d120e0624172828f09d240a46ed89350aea0d3c279839107b910a633e87f105de197c17b811703f2112422d8429125a0624274902919b213cc49a44298fe207e4224865f05ee0bbc22d8847022e10a40c488310de219843458cd909e62c3c090815d0416330a214c7f103f21124214865f05ee0bbc22d828f031219846ed834f0fa9116e08b8a4d120e06242748cd909e6295c0168a26885319f433084490b1e0bbc03681f90b5e0a3c58d893b022218846ed86f1069e1d347de8c9f16650f7e27184e9161d01b622d844903f2161476e867d03f2116c2c28c99089201b427b846f08520dc444e84d107be013475b4429889207e422d85850a7a326403684610cbe168457d828f0b2610a45a9859516b1164e49f8595127510a62148595166626745a18011153510a64d08b39168e2d3c2148a9e88b707e4230867d089207e464c859308b6161c76e4593889207e464c85870a89116e0fc8449193201b43318bdb08b616cc2c385928b67188408886f10e9a327c4ca8af50ad702442b5445b889207e464c85870a9901b622d806d0ae916863f88a670b2a29b22cdc111193d164e2d1893e8a9b1fc42a6458f8fe216bc533458b89c628022c3c46f02d9110e22186728b0b13dc64c8653002514f6230853c8aeb39243a986a680db11bc1ca8e490d4e13cc03684cc8a9b168c53643df89ee0f7c24588968a970a3c513453d8cfe10fc33444fd8c8618fc53244c18a5e0fac17544ab852e36d2224c2b303f10c4e026802e85d70a5c25541f986261254189853d0b4616e4189891d130207e455780910fe22b8c51a828f05d62a040e98ea7045a3ec20fcc1f90b72002423383751f0a109c7ad855c87f704446ed432f8c5e152a0fcc661062614f42dc83fb051e0b9420984951e12326422481110c42376c378834f0e9a15742aa8ef7098e0cbc31a862f03f23cbc0248007099e1304800809104c225f2267c467084d0fee3f885a314690c4e1fd85b9107600242678531062619f45748ab31242194c13487d90a9a2b3427e8a8515ae0a5c2494573852e08b477043138b721fc441d83128ae303dc463454d810a0ecc261c4c30ced133e298851a887731945fe8bf9076e300a1fdc83b087616e41fd443b8cc220ec2dc854d0fe2197c21d85310cfa28e449082e502221884378874d1dee327c56b84cf159915ae0c48565822e001a2b0ce4910a6071a016d021022200b4378454d9076197c0be454b8c6a1594339436986d215522a3d017046a17dc1ff45458b462c7a2a0c531114e0cec2c6453d8b723c1228dc3750aa9143e4ed85a1142914364f3838b07d6282227ec5b50b722ba4542822d130913ee22c852289a3156431a84a8851702e4055828a899703a414544958b72197c5cd85a315c90de61968522861f005c1bc830f092913062d18aae8893168c48e430f86d632642aa86350c5e0c3a15ec2bd1e810d2e224834a83e307c47f88e88897703d4089804d092b32642ae855706f207e2211c1011ff6157218dc657063619da20bcee7082e108a243c4e3152511de27184e9161511ae27484e31619105e2ec8850882716bc2dc8494839b07342e943e3916240fc45440f78912098407b850e87c306c429143b3891218ea1aec37307c60104257435b869e3b2a1a5c3e11b823ada187c30309590bc627484e313d50bae51a82e513ad0b6e40884ef0b6604240bf4233835208ca139c48704e50b0e27785b284e72044277830e82ff05fc01b81828467119c29341eb87ca069a008c22d092500260048031002104961448ef0802304945438ae1002200243ec87f1159e28ec4c38297124611ac4ee834b03d6201c573852b04662b642448e731f6a1c045c58aea84670a5c324847d04e63ed457541eb93ba0c24171835c826f0f941d9412585e2104c09287f10012004416d823305860a5c09b81eb052e0764172829f04ca1ba437e883b15c62b4c5c584890cb107ae1c584cb13a504de3ec813705d607ac4e842eb852e) (q (ReplayFast.packedGroup 6 0x15dc01e81e505e239d4341822d1ba500f626b8003007a19e421d8ea30d3e03320adc94d02b615dc3ec84d70386253a0adc94712920a5c1c5852d12a207e40ad839112a507e64a3894912ae25444a782970a56134206ac7f100a612743f8883b00a6128c06a84fd03f21f64107829104c2074c7fb869d0dd2135c37e83ed04e205a4261427192662cc45298573165109863ec88df0c0609c2107c7d912e22894243820e83f307e424983dd04c2139423b820e89cb264c016898c892715dc26b884b0bcd07e64b88a2503f2083c26b857681ab014c251895513c223cc1c589b7138e08b414b80d50fb227ec249815b14090356029865f0946271c4db82970716283429784fd13de13444fd857709e60bdc06a44d189b611e468244a38fe2014c18f849d893a19f4029899d15fa299c49d81d30122083c62c84d70079127633e8a0e863f17ac30c832d063e1a7a1eec903148e00b4529426191be24a449984db041d07e64868a8d1526136c0f5415b891207e4224826102b50f1e1aa8008853b0a7443540d5822e03546ee8cdd1096075446a436d8cfa062204bc0c9012d0d2e0998d1884d70b642e741fb89fe14820f9c0f90d85056e22488b080a71fc4029413b85ee3772029c2f303f6198c09d8bcd00a629240ad89b103e6135c1a585770b1d07ce4b181d30d3a288a0adc1f302b6135c1a5813a83e704ec0ad84d703f6161a0adc15b0cc62f340fd8053149219943d38eff0cf6198c33287a71dfe14620adcbdd0cc604ec5e681fb00a6292433287ad0f02401c0f989f1071607a42f285d913be23b44a7815b01223182029c05309b6139426b84a302760d2c26b8577145d07ae088826a80a7014c2518bcd0cc607ac1a7855c84d7188c6c2866483d707ac3d386650c4a18fc1fd890483d73bfc3a3836d093a3efc46b4053894604ec02984d709ca0d2c4d64053894626bc09d88e5128e198c5e689b90c7e19943d387470e561ffc02989ad078e1574135834f07b9014e1a98ecd00a6389c4d981eb1369128e268813b094623ac5ee8bcd11ea190c331838b0a1a19943d387ad0e8e1e042a685e511d217641a98ecd0d4e23ba251cbdd0cc604ec26881fb0a1a190c33287a70e8e1eb43c0854d07162f3431089e313ae0d4c11e84a28c4317942ec8621069e156c31786751e5e0e0414486b48c430434251454d87162f34236855d0696185c1a784f30bb23b2c2f289fc8a1b135c27284db069615dc4e8434b88da155c1e386170c5e0d2c28644d1827607ec2a686630c8619943d38eff0c421d1c2ab855d069e014c19784d0869711b41a5454d8a9a135c2c3c65f066615de72486a708ba000c21d838108e614922a6c557078e18bc798850d870219da09dc1fb0cc619f42868a4d137a241c0888847027619943d38eff0e8e19fa286c1fb0cfa2f7428689f515de24b4591898f1cce02440e986ef0dc2093c1168a8e8a1b190c0fd867d0cc61b2c4f3850d0a9a276c33283530f4e1d1c0c484a28a1b19f43658bdd07161b24321866309d219943d387ad0e8e1e042868a150a5e17942ec86a7140211e464f82bf0aed14367918587069e1432365c67d0d92190c33186210de61ebc27486648d8b11ec36246c98cc623e447084e9041d1b160888fb90c41134673388dc87830f04377420f8c86401473341fb83f60dc427b84d083f70bcc1078cab179a083c32f8c1305ee07ea34fd0250a451a364fc816511dd1a0e4e084df138910ee0d8843a841f198c32f82f70d06083a343c291144d083e6ee8e33041e2fd2341cffb106e29aa224ce87089119fe40c82a11b0629322a6c54d13e914364f38a090a1a3c7c029450d92b6143471344eb89d6138c566467b91da236c73389008cdf1b6c1838297137919a627584e91581198e5ee806c8cbb2bc404889908c0f3a8c303424185f63c1a08ac115048117fe2f990168bfb2fcc247403d84722f6c2934027804e00f226acaff168a0fac5aa448f8bf217dc01f4369862e17f213dc8c504f5006e1f5801a84f7195424786a70cee09ec2ff8369088e13522b7c3070ade089c32cc3e50469161e70085870a460be60d9816c80371f0400d82f88a7b14f452c864514dd14f63238649167507263cc81c881bb14f406e462d8bd6388a308c09115f1180e271899283931df417c41c583e607140e48ff288b7370c036437b817202ec18c837a87cf123c6df43a99ca6392c1d4845a84c30f9c81c8260848f180c12343f987f22d522e9c7e50ba916162a3833d046907de0fb82c50b09174675181e50ce914fe0cf8676822b08ec2028114883f17442e9853f07fd068e0b881a30ced040e6d580470206026c20f80af1b350d4632f84eb06a1183e0b2850684a31e4c1288fa48b7b2bac55a83eb15b115f62be85bc8c13350c10686168c0f3ffc30c40739f4201cc239861e87f32a74116899e87cf3a641f38d1283db14fc0f683f88c07180c58e835306ae2bfa301c35506ae2bc21fcc3f90ba917a61ec84268b9b13bc290457d8afa051467245bd8b7a2e222dac5b5174d100e79784028b7b3a345d345b98c5e072a2dacd5b0772352a0abc5b517b104fe09f8df90282349209fc157027e34aa2dacdf3075e37da13ac275047510ee0d9819a875b10ec1d64147912200dc0a345b3864a19da210cd431c7106960d28676811301ac0ae40838106) (ReplayFast.packedGroup 6 0x444527433796322be41a98ad8812b0cdc20782110d1e02521c3c4a720110c2e154812107420f541858fdb070e0834015812b0b690f566a88393205a40c4176cdbd19e6051460342798fe200b212ec5e107e108de53a802d14cd08ae0f3822b03ae25720f3c22b133d06e633e80e6834f1fc41768f8281cf24844ed80e7034e09e40f38aed0fb206e437987af09d6341a0dcc1e704f22bb41ea8261039e042c15341a783ce2bb41ea8261039e1fc451c8e290dde1ce4004806d1b860d3c2998ab3130a06e42e940e783ce2bb41ea8261039e09e45608111054e1bc43a6859b0282039c3f8806d147200242998dc30f860d3c0d3823681cf079c57683d504c2073c13c8111054e1bc43a6859b028207ac26b8e4901ce0c2412e8ad687ab13641ea81e715da1364560849d15be1fc4331842b00d9136624e8adf03ce2bb41ba845b093a2b7c13c81e715da211c25080dd150a1f6408484eb0bcd12861ba8dc28857370c51c81cf069e0a3c330842a87ab09e40f38aed158219a40f543cb845a0b7e1ea8f5084f3079c57687f105ca28e212ecf45150908de3628ad684470a3c0f482371ccd0876298864d0b1a33b405e8279062235fa0f3ca850fe228e44ed864b05c60a44004821d0dd21bd41118ae504d2343c12e814103ce229a111c1e90c8e0f2c15b8309024239240a0421d85c63fdc4c2414193a205043f88a2e82830874567897b14f60b7c5648647051e12840f481d31cce168c37586ef0d3a0adc36881410445087624e8ac709b22b344bd8a7b0552128416f8ac91c7217642f585f12056365456581e90a5e08b424984230ed608745ea44d992f6128416f8ac909a3167c14181e91116399a24ec54300110c16141849285bf25ec41d8acd060a2b3c4e887e105be0a0c24e85f31596124c53d430590760c1225dc6cf0dbd128e0eb8ead0dbe1bb439b8ea70c5231fa24ec83b093912863f882e1145d12765668e390cfa2b3a249c1d31895121e7af850a89033ed46cb839d088e19e2231c4c5025511465a481e914c510e621c83a707762efa12ec25d0621050e27b814281e3104475880f085f70bec0e0419f833e1ff209ecb85179604f42288149171904f65e5813d16e11176034850a887336dc1da8bbc83eb07d48158eec886f07a40908c7c86170d341c380af061510c66a1867287ef301402943f59be610e46fd43e395ce136459042ef8cfa0bba0a8c4ef02a10f86308899a85df0bbc50743b185da27a20edc65b03b50e260d78dd886cb2c84088894086bf0bb450e435983ae07544a942ff82ca282a17ac1651e9d095e743825685e30fd41a242d597860d62145c5970465099626c8f60846711e426c87f6839b0fdc0e641db9c8e03d416a41d185160cc20c4c1df007900b6179801587ba00b400a41378bd6118a016c5430b5a002403685950b4e326415f862d08c2024c7f08a9f127e2ce40168cfd163d035609b8692802b06240e887d901aa1904321801512c9035633e826507ba074417880d483a30f7413281890fb2150c62a80090cfa08cc76f852d08120bc4411895b14023f9c40f89c91a0e1ac411682970f4e076c0e887990f0a11fc240847d0b8210dc34942f188ce38f426b86650f4e38c417a42339dbe251c4d984df06c906260018189093a06241ee800304ca0ec4178851107ba08cc7c381d905220ad42e38e4c8467259c4af83e312c60d7c26b823285e3144446b838911f906261ee800304ca14b42dd82f1090e341c0c487a70f0a214c0b6837b068a0f941fa85bf038e1f4a178c2650a5a0f7400182f105fe3b7c21883b107c2253c4e189eb13da0a5c0b2847d08b90f862968493052e25241f089c4892713444e2895113f21a3423d845d9d8e0d72218cedf128e26c44d983e189b60d9633287a70ee21aca17fcedf11ce239447688ef052e1342178c2870ac2135c22e885d03110afe17f856084cb0f841ee84930a860afc13287d918aa0024178867d13490bc6157867d0f4e2cf426f8d0684cb1f64132867d12e62384178899484cb076433e83c704ca024c54f893f05e22ce215fc3e109260e2c3ec82bf0cfa162a15fc3dd04a21f6476f8d070f4e1bfc3ac867d086227244de8a01141211f40b282bf0a0e19bc2948364802b076400a449387c2000c249849d893a121c33e898f03d6238224ec2af0f4e211c24386648927000c1f083dd071609440c4848789ae0a1c1ef41898cfa341c4fa8a090f4e11ec3a38189093d10c633e88f887c30f74001834988ce38fc30f81b1064e0d221d8c467076210ec29143b188ce0f843de81250c360ec41fa80be87c7235c0f5896287bb150c1c843c78522152a1c8c1df04c109ae31a826a86cb0f9411385d486b30d64250432383aa093a178c10b09c619042f3427189120cbc2a2426185e600f2114c61d08e6117c1c08678841f150c1e341f985c210c20f2c64906c9070e25d811681a7034c6e6415b915204741f1413b8b4a380a01ec053027600f20acce1f0ce504ee32f806d063e024c0d740d583ae14443438158819b05944e4403d8fe200f432f80d503ae04ea01ec65f007a035406681d50275033633e895a807b0354029803d0c4a190c31f8229019a0f0c0ac883b137100f606a803d03ae197c09d40cd9f6a40441918ddc807b20ec18f838b01aa014c0ad86b303aa1dd43d6866509ae)))) (q (q (ReplayFast.packedGroup 6 0x3492052c0e91bee02b42e580a5018e1b546e340a588121044186833d1be1025e0c680e91bee10bc16980c1015e01643a08765089e102420684111bea37c40c3888e80b301940d480e91bee02ac3908153059a05146fc8cbd01ea018c258811f004b0e1c6f8400b80b603a46fb842f05a603046ff80251bd203940708d9f17b201646fa8339081a113c00587410e7e025c396825c80b337fc0128de901c22f640728d9f00b60b4c0748df701560164052879d0e7a1d8c1b382cd028a12c413940a5804a37a40728d9f031a03845ec80e91bee10bc16980c1015e17740788df1012e1d043b2844f0a2e1024280888e812f0b4c0558721071a11542588d25028a09ca02ccd9f1bfe01ec0748df705a6034c3028dfc804b01ec02d80e91bee10bc16980c104b6009439e869701da1a940cb8def1ae2349407e85e2805f184c6fe400581b60162000cdfb000200146fa802f18ba035c06d8de904b609546ff8de507e6144a017cdfb01d237dc21780970d2a1d0c02b8de901ca03846cf802f17b1025e6fd8001000a37d41a180a7012e2f6407080df1bd2367c12d82551bfe379418685cb08123b0c0638cef1b8e32f436081bf0625025e0028df5012e37a40728d9f005f00bc0a28cbc812f0d0c12d82551bfe3794186840904fe030a017cd9f00ca02ac04b400581d237dc21780ab000a1cfc3968691005e37a406d80e501c231746cf8bd9081a33bc65e809782a60b346fc84c500c500be0748df704b2096c12a8def1bfe379404b8c5d081a031c6e381bf014a37c4028820317b2037c01781fd1b3d029640a85010a060a6c6b8402f815e029c19d83cd005e0e5c760857901f1025e13e805981ae0862002c2d301d237dc060844f081a317406d80051bd100060748df71bf610bc169800118ba035c06d80d91bd200145ec80551b3e03a46fb842f01821cf43528153059a35c442b8df880af0b4c07480051bed00060748df71bf610bc16980c1015e01ec0008d2500ae065c34b86a10e7a1c442278409082210346f88df509a6140428a84b1096a0d1c6fc4001815e02b405380011b3e037c5f382c2800b32b46fe400180f603a46fb8dfb085e0b4c05681a905c612c4183871300b20154000800517b203846f480a51bea103404b83f1049209142dd8dc70daa3792052c05517b203a41cd80a4860f0b4c0748df7018202bc39e844f082210346f88df5068e02946fc83cd02a62f62171cdfb031a01ec0748df7085e0b4c06082e30d2e3e6439e8501089e1024206830685c706a416980e900aa2f641cd8875098a1492169c0e91bee0b4c6fc83bd1bf90b4e1d080e91bee02bc1698dfd077e0edc5ec8df101c2035c06f833b068e37a462e8d9f072e12c426284bf1bf6184c0c68d2500ae0d9412d8dff05c615fa1b2c0e91bee10bc03d80c108a63e64204840d0a020c1e2698df485c709546f285f308e10b4e1d080e91bee055c6f983a31ff637c2161cde903ff080c5ec40e981c62f6407481fe84e7018c65e41ff840637a20feccef197905fe3f8802d1f81028614181d50b5602820a7c02b207222c41ff40f38506399c0e983c081ab25043f88a6f1192285c0798b511fba053c5ad80d5164239641ab8ae71f66004c59d40d5829e2d6c0798b5113461fc45378a17051e05fc62a8ae703fa2cec0ff8b4901aa2a820fec81103fa0b0a0ffc52d0c9211f43978f970f0e105c0ff417f81e62d440a78b5b0a5a3f743f88a6f142e0a3c4d18941160602440bf8b4907d61f241a78355093a2b9c59d853d032211f40848e3482ff0b4c0a7c0f316a23f744d187f114de285c147817f1606053c1718b4904e610a2171c9a31282285c3f88a6f07ce05fe55080f316a23f743f88a6f142e0a3c4a082e3060e2d240b28365054a05fc378847d0d7a0b6c59d436582162502183ca1713461fc453788c5085105fe15286e90de23b8c35e8507030605fc1f2808b08490b8e0798b511fba1fc45378a17051e23245908365054a1bc43a68251057e2d242358ef6829f1024590836516c60a9470786f10a9e1d342b840f3860e2d244a087f114de285c4d18aa102ca13641f18b5b01e62cec3f88a6f142e0b8c0a743e3860e2d243f88a6f142e25044d18aa102ca0d741f1870081e70c1c5a48a1712821fc4537810b05c61464378874d089205445908aa11dee3c0c26b80f2889325043f88a6f142e0c1c5a489a307cf2c0c0488e8102ca2a82183ca171282268c3f88a6f060e112462688c507cd13667458b0288930c1c50b89a30fe229bc214cb3b12821464378874d03c22c8424482510a160f9e58181611d150c1e50b894113461fc45378b5b154208b41f38307167610a406e80f705c614641f286ef0dd21e0c37a85c31c120e7a214caa116b6268c1168429060f1fc45378a17051e25046268161060e1c04376851888532c843f88a6f142e3ecc59d42d3934625045818091142e122416984490216001a1f3c9a312822c0c04887f114de285c1478429065e0f9c59d82e31d0239140b088a9164112761a782c316c50f8e3768e6681ab268c1168a17051e12242968fdd1ce61c043c380d506b9053e4a0849d069e0dbc1ba8b2107c6053a24ec941001e04140e78b491e96059423e86e91ade3b8c215c2270cb2141a209c84b005a160a1eac3d511d204344e743d58826042c48a43539212) (q (ReplayFast.packedGroup 6 0x204039806516e22e1c0d581ad086a010c08b858316f211cc053805b0c020c74194809f0c0e2dec5bb804716ea097c12287f90d090336053805b1d2a031c0398065019a033c2e681170b062e02067c0a700b63a5406382b301ae160c19980ce81af01cc053805b1d2a03340328bc1019211cc06382b306d60c3c76c809d18022da406983a7006e2fea069d0411245033e08b84ff19ed0336053805b1d2a010c03280a91b5e051409c8cd5038634da064c0a90191032e4a1893907d62492064c073014e016c74a80c700860acc0328bf51b6239740a28cdd00863a1c08b820718de1484277804f1db2392c1d4840f1569031e06385ef08be185a063c06500e6029c0298e2b01920acc1c08e490a42031c27f40c988e60a2407540c7814e014c0398e2b0fe220ec03285230006117c23981c7039619e434f862f0d12051c2aa40c3806e001a060cb1909ce2b6205cc28f04c902c67e2855680e70acc03280730aba3c3429140ad88da148a054c7f105ed029e0328e3e814b0d4c4df40998a5e1dea04bc3790c3d02561f58cc080cb0cb430c8c990875016e02d8f85065a0194299805b012a3d6c06d855b06ee026a04ac05b08ce149c26783750a660d0423a85eb1c7213fa032cf8500b7016c2998bdd090213c47f9405b8bd61e8a02cc22b1bb9015e0ea8a6880a30f9422587d080971bec0f040478b061592021c2e71c5e1fc41798ba28077324c2b38c7c80731d6c380856e802b00ec00a803500721fc44de403586d200d201cc2a9002a00ec50a8edd037a07a45ee89c90072282447c8165098e05cc6bb401585e60e2c4e4803914121fc44de88f902ca0054380835d12b50056036801513ea1ea42748d06808317240294039807600e4029895b13ce005447c8e2b0ad500e612889c90fe226f414b864313920e2c00a89f5104a256c116885302da285413d837b0a5e28041a2847907ca35aa00ac0150fb2162a00ac7f1002a00ec01c8a09137a211c1f687d9065e010427b8a0113b60bcc33287ad0f4a1e0437a875100860c2470c81e5051a0e141d986531429010e33c82150bb20eac50a4039802a098447c87d9140211f41ee8a0f00721d6c3d4804105e6341a020c06d08b6024c1b8850e8073279c01c838b019a3a7200ac015007709e4507401582a228041ba8015020a282423e800f11f2211c22d82f30b1619943d3875900731fa44e483e50c1d00560a880150b1600e200ac2f3002900e6423837508b60bcc01c8d5d0cc900e650480dd02120dd447c82571b56022c0668182802b00e450787f1002900e64ad848906ea1b9408288b109ae272407b838b00da341c11683e50f4e1bfc3c285c5015214bc50a40358a6217fc200855680671f545e683c500a23c2a017c127090d00961488ca2800300047968406801713141e4400580da0352000c0051b3e002c0008bd9027e37e40a68cbd147a03d422b400b801637dc002851d1b3d00060058df7055a000403a8df9001637dc7868df1004a32f424d8dfb07420f446fe8df309660e9439187550cc213b2012c0051ece367a010c117022603ec254400b804237cc216800b089600146cf81b11e662f640ab80cf1e9208e47aa8cbd0812005c0258133089e37c46928741066a0262010c00b1e66002c0028d9f00423d2465e4021800a367c5ec8133029a34946fc819d098a0082005c0051b3e0cb400540218fe204b2005c001001637c409782c28017000400583a1077201d45ec400b801600141968d9e80170b0c62e802f002e010c0208dc7197a37f42a48025082200ec0058033004237cc38c83d306c6126c6fc4021882203240104033882200ec0028d9f066a0d8438a871d1bf6047c25c84b11a5a3492005c42f1bf50016000800517b2002c69281310f6a32f2017c0011d6d002e0028bd9001632f40a48df9035200941ed8522804b000403a400b800a2f64000877e800b06a4032814502a60b3465e8df901ea37ec002800b098a118c0948ff903b602ec6b88ebb205e0d346f88df5079e140c2058df6801701940d481531bf237ec0a28cbd059a03d40658df3001635c408b8499094e22a46f8866d006a0cd40898e87008e31740bc8095056210446fa8409042637da005c0650352051465e82cd01ea06840b7400580ca06a40a98df91bf606340a28cbd059a03d406580550c7218cc31b800518ba01ec019802f05520b2c14c8def070e37c402b80391be60fd4012800b055635c2005cdfb031a032c0bc800a804b02e412980610d3612c439086c6801705846f78dfb00aa009411d8de504c6002a01cc0f5098a04a47fc80b11ae205e404a8df5068640bc18185891b8e03fc01c8de480af03d41c38df100ca0e8433683b9098a37dc7438ed8805f001462e80650352054c6fc8dfb031a051465e82cd01ea032c7898127205a118c6b884b11be60fd40bc8025070e19b2012c0251ae237bc019807b1bf6015404a86c71bea1c8467a869b1bca099c8118dfe800b01940d48145000a32f2005c2fd00fa3c840b54005808e2c0416640019bf600046f9800518ba002c6cf80e51bd2037c0ff400b80f6016c0748df7085e0b4c060818d0016034c34d805917b203840178de88017002c0748df7085e0b4c04b8bd901c237a412a8de500ae1d0439f87210e5a1a440528df506721034219821107de12e46b8850102ea) (ReplayFast.packedGroup 6 0x27e17f89ca813b0a7c034409b93ae2af47d98a34812f0e4c290405d85c2017200ec2830039025613c80970cfa025204bc09b012e31541c8409b812e135c0108072812f025c13c8476812f002c1ef409589d6002c1a8408f84ae040a01fc4610a4600fc32586570286023c1968f84811f06bc047403f88c2023400087e7012a3cbc01f8523026e03640ca40959c5a050c0d787f1011f010c17b841319b9023629f8522807f066c01f867504da186a014c6ab02b9006629883690c9e00bc2ac8029003207ba042c52b03f2075c2cc885a80e718340294071851e0a12011c023073101be17084d080d3005450e40238bea008a033c8950169019608881651d721f5a017cf0f043900ae0058008805319342a08558804f0fac0b28f030fae3d440c586ef0dd21bc43c18ee30dfa1af474e85050db6060c3138483090a08bc118808f011a16fc21e8680802f0b84249400d8506074c34c8ea6800b0d542d881d71a4207e2000ce01000200140d881b7036603441a2803f0ffa19dc33c817b0bf209bc318850b02aa01a401480170056026c1ce800d0a3e009c017805b86de109a017c1e3065617a4289402789fe12b406e902706560802006c001000a06c41a28e01036e19e40d9803f0bf219dc318850b00d200ac1ce801702aa1fc4068802f0a3a1184680807101dd001600085210a46001471c86a70ce6056433c863106320e04284816f023a214c2378029001a101480b814f09fd00162918001004e02ac42980050126003404240058a46009c237811b10a6001429087f100b613fc138867105ee0cc202dc523004e11bc02d80ab068a214c19781b50f85016e01380ab0a4611bc08d885301c614843f8802f02b6045c05b87fd063a2eea013c00107021ff400280a906610016291861504de132a000c0bb0002148c21f8344800309a405d80af017a1fc41788345013e10fc1fe8447088a3ba4373851f047e1a9c0ac86790c6211746348325064e00a400b82c5000201bc0024001800a0f640004005898e144a000c043004e0004002405785ae1fc451440558e662872027c05712d901363c58b34808f205c029403b86e2116a010c371113a13dc02680208067192c32a84fe801b04ec006400b80ca02b4019800b014e00ec28440339b2e00ca01dc489067d00ce053806500b6380c291400b85660194005804700aa02c401990430016015402382b3014e3c640f880c100b63a640588097013a019c687807300ca013c061803b018e0ed45718ad3155e082c04a40c7970e12e45b6403b8ace00ec652813916e5030e0a083b517022dcc2b380c88183029c159800b008e01540588f19006607c4159800b008e0154058806500e6343c0538097018600cc04e806702820ed478c80c70ace158c0608131176d030e03380c3070a031e159800b008e015405880330479030e15983d4813b015405880a7008e002c03982b300ca013c3b3857d012f3b24687812b18a6194415e406780aa02c4023800b1a1e01cc159806500ce00cc304804f05d900ce68780a70fc2059c32684f90a823d0415d803280cf0154058800b014e011c68782b31932019c3f081670c9a13e42a0833f00663b2415d824280cf002c7758055014e0acc0058d0f0c12013c3b3833f00ce025c333863b013a0ae43fe409d80aa02c405382b30016343c304804f0ece019c02380970cce40dc1be409780e6010c0328dad028a2faa027c0470566029c032804f0a41019e039800b1a1e0acc30480a7008e1d9c5bf8f1903e2082c65f4055814e011c00582b30c5e3b4c3358ec900ce0154023800b1da6029c1598535203e14c468782050aa614dc039806500b615f404b809d01862e1c5b684b90192159c06340c9966e2cac1f58af2818f07c45b940c3842e082c0f88cb6813b2dfc10b8cb8812f0194039800b1a1e14c41598205012e02745df8131173902760a2834a812f019405382b300e6002c02385531da614d480f857d013a05140998096813b019405382b300e6002c29b8531008e3b4c29a901f0afa02742b38563018204c40f88bb681832ea47f88b90813b002c76985310479025e10b8d1480ab002c159862f0cd6011c76980a71d9214d480f85310aa614dc02d8e9900e6019403380550af9019e16087fc80ab0154105821703e2372a02acbc1170204c45cf404780161554317866b006f0c743fe400b812e031c053805b019a032c005810b1de9002e02d80a70566031c06685bd08e60324005830f013a01942e6836b1db214840398037008e2dc43548438808f002c159806508e6029c187809d0a42011c02780c2808f11cc64c845f0b72155201bc05b014e0acc06385bd00ca148403980370386013c1dd83b5087204e46a2403780ca029c06380730566001c021803719520ca42c0403781a600dc1dd83b519cd002e02d80a7018e033406580730566019408b8583019e030400584ff027a05d45ed81768017019415980c7019a016c05381170b06033c06080cb019211cc02184b1008e06ac09c806715b20cdc02a83b519d233fc648800b19e1019e03383eb00d62ad2033c06b15d5015621a805501022be45a58a0b15b20cdc58c851507d2019c1fd876505260a52023c583022e32cc04f80470cba0f842818d5f058d03060608bcb02a605d465985031929033e0638583022e016c05380cd0196))) (q (ReplayFast.packedGroup 6 0x3df406e403b9e1e007402080150042000417d81dd06ee01246d5401d8fe201045ee801500822fcc00e8001004200ec15f82fa80770104299851b0029007600a80410a66146c02085330042000400e80410a6600ec2e98491059e155201dc0410a660084264863a802b0084020800100a600ec00a85330ba60b6414e81c1022a151a00ac0150fb20254020800b00da00ec02981cf00e50056020800b00da00ec02981cf00420054221809d0a3d005601d80410016014c0e7800100ce15d400a406780ce0104005806d0076000c02981cf050e027626b807380860342033c0410a6200ec02980210002007200ac847002900ee18a80210ced007626382fb01863faa00ac0950cfa00541e38067016a00ec172801d1499019e00a809500da197c039869d0af50086020806700a63c3c02080670016195c32986550002034c06b854706f605c4096809500da014c01081cf001618bc32f804300e6042480684230139035e020806701ae014a069c04100ce014c32a862f000202c40218f7101a5035e20081bf04ea0c5c33c40d380a6073c005865f0a8e01b404a836d00e5027632f82f7008612540588d3f17ea044c0998cdc80cf195404a804101a6010c0e7800b0cae194c31e862f00ce19943d38eff0cfa197c04e40d3808218bc2ab40b5802a0b94483406786821252020c17f0082034c0c48093007d010606d80d300ce00fc020826080cf1fc406d80d3005a019c05a80d680cf00b406d806d01a631540bf8067012a036206dc06d01a6085418a802d1076036c04a80d718aa05fc06c40db872a13cc2668dbb09e616ba06bc06d01ad036633e893b002a07ac58d40d7812a0bbc13081cf01a1034e3f8800301a6035c21d8229064e19e206bc0d302fe38fc0c440d382fe1fc401680090002197c33e823712762d0c4ce8015051e2a6c0b48b330caa1f640328b1a81a3197c68387a70cfa3bfc04e40cd84d2194c2f687bd0199033e134865308d2072a066c675024a071a04ec09d0029032e7278f4b1441032623e807a818f010c77940c590aa0312061cf0f098e125a01ec1011ff6156a013c03d004d030601e8f6e817f2c144c4822d151101ee37e8ee302ca10ac36d402983a63fba00ec1110bf60a9200cc1d30039005e03d801700260e847758d0f09f200a450289f90032281c2db83850fe20c2c4da40299dd613e4687807b002e02fc589810f002e2ca40218eeb09ae004c327806b14b60a3c0908028817f3bac00983a10032108405f87f10742291452e8a51021e16dc0358385180e20dc67940bf80260e84210804309ae192c15481a503ea02fc5848b2b0b6e01ac08781e9198a20dc5ef40bf851e048405f810f17661aac04440bf962a07a41c28d2680f7004c50480430c9e29841478eeb1a1e135c27c806b165a2c5c090810f00532ecc01440178062150c00b807b06b2004c2d483570aa21de436980bf12a60a0c0218fa2817f004c77584d706b20206021882c802f00c40098a09162e26641ab85b1190e1de437987f11cce2982009c017002602045a68c8b01cd02ee00584c28103005c009800b0012322c5a28e7510763cc444a8f91165e035450588b90f16298c18d80be8027004c005800900160104130883b007f00fc62a81168083002c0ef401381ce1fc4504803b116e00b45a18013008100ee3f882e514c1004e01d8013165900ee54b8a09039e3d2c37987af0de21d34271818f0076116c1ad8b168083010404080530c6e18bc13b84650ce5005e05d80b7018219f43f8899b0506180453180ab01aa00d45a580171531030633e899b00fe2d1414184a30b56089c15786cd0442030453184510a2216445a540c195320a441828fad16961f1c06a40bb816e19f450540b7991600240188d0f00322b4c3f88a3113a601bc4be400d8b6e0032057c043044902b648488e300de2512055cb4d14c601bc4cd409d878e0272040cd6900a501fe3f88a6305c2282a03ec7f114520b844e5407b93da2c4c545807b0fe20b84522407b8522075c33e8b1900f62ae403585ab001a262a03dcfcd1ab22c5203cc9e911f602444ae40738cfa01a44239005054d00f603e807f00e600f405687f10176204c6b78858807b01cc05587f1005a02ec0e7807b00f20d2401e407b810202ac05b8073801602bc02180ab0182198c0408001116a208c68387df09ae01ec03988a08183010c040807d00fe073c00588231ade217a05dc0ab05d220f2057c081015e1e9c37f80ab04f2344440940b784f222ea057c7a71dfe1fc40058823108a399c3fa40ad84f202aa040c67d015501ee03e808100f61d5a055c0ad1dd613e403e807b015620243e5864f1d0220d2055ceeb09ea135c05587bb1dd6135c27a80ab015e1d3c3798f930c9e1efa057ceeb021e13d470a87ce815702ac35c86ed0e9202bc088849f0c56010c15040af83c22032055c07d00f602aa056c7e3015e233405b88bf001623443fd80ad114a20a403e807b00fe1e8435d86e10f0631e412640ad8fc61fec05788cd016e22fc03e808100f601fc414886517161c0c37087390f0602b412785a10b8902de05788cd0ff61a8c3c686e300f601fc19140af90521f8c3fd807d00f601fc4328d0b0e061c1437087390d7a34243d088bf114a02b42c9800e815b0d3c040807b00fe342445f8e2706ea224a055c10d0305) (q (ReplayFast.packedGroup 6 0x2572029c01511f5013e00a8936808300544974033802a0e2c4a18001000a013c021810b054e1ba401987d9167e11f455181651e063cf40d487f10a420c2453984d7042a192402080d48067005402180331545013e00a838b03a6269a019c015000200141c5894300662c92026ce711d3500a649e8a9d000200140148b350fb20132014ca9d00020014014804d80860132014c02918aa0024000800508fa2a740b28a110522010c08584e10fae0a8418486e90cee08543f8863d01aa0104534404d94222c74019c01b00c900a649e8aff00522d5c508899f01221fc40798a68805300a410f8a69133e28440f381df006611d459a4033851e010c75386e90dea17ac2588649107603540e281e9018e088c6e78309037618bc2e7902f1b9212dc2b48e508053267c5088b55009a2cd454e83f9052224f40218ea700521ba406a86fd0066201a014c6450a5e2844148899f117a079c7538493013200a437786e904fe0a042ef816302ca1b843c18ce10182093c2e2847f0e5a02441f7404d953a24f4000800502ca28441488001000a1fc441d8e4914d2035418486470a5e3d3c38087730fb211ec58e404b821a078426e8e3a808f0054593403f83b20a9a01bc0370d5900f60048431075900e6245853b059100be0008004805b018c094848d0959005e035800880271674004400d889a0022002c7f1002600b400b800d168a00145318a0b1336010c2d4828f00e23da47c380d50dd22d2c32986fd0be619d41848a9903321642006c017005a282c531828f12720014300899b00fe02ac07980d501222be46c9800900d60032016c67d000b005c0178005169a00b45a14005802a00bc01c8017168a005c531808501aa0334009800515f100be00b8015005d00e600b80151415005e77584d71916002427c84f5002e23c44da89ed13f206040f0812100861d3c3578088802f005c77584f509f2322c00484d7007229444988b09165a0a3c021800b07f60d5c59440398072005c7758c8b0012135c7d98a610016296c0eb808080733bac27c8c8b0012135c4938a450302010c090851900721bc200bc601002d00e63458088805f002c5a6400783e6001a015c0150b05007600a822a80130074004802b0fe200e2004c7f1005600245e68d0f005d0076015864f00563bac27a814109f2002400581a701ce157c3258001034a007405b83d5022e10dc4d68a2d11fe019450f40399dd613d427c809b028100ae004800b0372069c4ee892300562b0c000801b15b20194543402b8012000401c8533150e277449181a715b205940158817039e3d2c37486f100f61af423e82db028100ae54389871246277401581a701ce2ad47fb8f9d003100e64ee8a87130e00ac0d380e7060a2baa019c3091ff900962fb81cc8037009400d80470002192c32a8015165e192c32980d50066284429586551406195c4df863d11f6272c14b804a806700043258a0b0caa280c32b89bf11f6272c04f829700721d240f04025802a006c0128bdd000200cc00d80250c5e370c0588f710b0900ce012862f0682009432586550cae18bc0198097007a0bdc08b80ee804b009432580470cae00fa020c7510dea0a3c6448121056e15b425e403f8086233c7d98a28804b192c32a8001165e194c06a8657009a296200dc6530c96005400d8025035e011c00080530c96195c00a865301aa006c0208655165e18f401f80150086321446787451ca228a201fca59167e2cd47cb8996804b00fc0538657002a006c00480530c96194c06a80410002195459780470c7a091c0128a6901722cd201fc0530c96195c00a865301aa006c02080010caa2cbc31e803f009e2d5453484d5051e0fe46b5404f8c96195c00a80010ca6006c01f80530caa2cbc0238059009e0f0c52080a505a90166329864b002a1e2c06a40538c96195c00a865301aa006c020865500022cbc023863d137e280c5088a0b07160a2c4ee803f13d20fac033895c804b165c5da828f078608cc52c401b8016192c32980d500362d7c297864b0016000432a80690ca60354597865714ea39443748e671351006e32580250036014c4ae864b0caa0004597865301aa195c4b6852f0c7a0a3c3cc86dd0efa1e0c3e083e504ee265c02f898680a7192c4d3401b8c96195400d8b3f008e195c1e18fb30715006e32580010caa2cbc32980d50cae18f402989bf1416006c4f440538a5e014c14781c880a70004531805914810096325865301aa002c32b8025137e0154029838a80cf0bac4e540538a5e000447d809f0956272a012c0010c96194c06a865700a60f0c53185db0c96194c06a852f0cae24240128a2880b3176c297815f0f0e1dcc1488a2880a7192c329806f01a9011e32586570ca6011c005801501aa27dc5278b2700de2642023c0010c96195c3298655002a035459789f7149e1e2c58e40418a5614bc5aa401d848207da001c0030be6021c17c4003803a000c020831f035e011a024c1df00b1011e00a81df0456010c6ee40418152000e3278041033e000c0d9848e80830e0c776401d836206cc2fe83210cf1005600e8193002a007401dc00300431584724832109f50076020803b0aae00843f78041004218dc31a801d0002005401d81a3000604640d28106803b010400a8001003a00ec08b804707ee0dd4047403b803a010400a84c70076) (ReplayFast.packedGroup 6 0x37000a001c00180090002194c29880c501b9000601680090066000c002801d002a000462a817d056a1de437980070ca617440ef8dd3019a017402b40098006001462a80070fb2008a003c007000a000c28d83750c6a18bc026855c800f000401c4005801618040038003010a00140048014801700040018069008e010c03680b7119e008405840078006001c0c9803a800f00bc0038043003602ac05a8065009d001e001800700161184291400b800e12c40fd40078962001c00d802b0b6600c2003c1a90006010c0158007119e32143a786bf0de6018c0c282a701160074230805a800f00bc02180411e0601aa001c0010006001c7248309012a00bc0348017005a01cc04482f50e1a0b72003c00100060254017801700d20a44058847d00e6022404881650022002c0168183006617cc35b807b0071000e0218003002e00cc017802d000e08b4006809900a601e416e86bb0dc21e0c126860b1d3d003600b822d005a00bc0008f5105be1bbc1848783041203447ac85d91d3e007a003c02d005e005c02c809b0172009c04340038086000c00b8001005a3d4437486f10d7a001c06880390fe21bf40178017001a0c2472480190026003c03d847d00bd006604780c9012d003e016802f05ba004a006c02f002e000417a80ac800f00b401786530be609a439285390f8e0c2416f82270052175a001c0010006024c01c4003805a00bc04c80590006005c0298079000e05940c186bb0e720f5c0064007803614cc1518006801b003420c8415069e083c1f283eb002a00cc11a800f181e1e8a00bc07100de02140e9800100da01f401682a70dde1b8400c806280270004056400b801600bc63886a7005a0004058806708fa192400980d1098200cc0448165012201ec35b8182802700b40008f59006a0c2401980d30795002e204829118e200b40178001002a00e40ec86531eb209a415283090dde1ba43c186fd1bce0c040198227005230e2004c54300d20164004800b014200ca005c7d918aa07b40128311118200e2004c5430182006c01c80cf06d20be40468122800b001400d86770612002a002c0590fb202942508c5500d200cc00280d1002619140048055041214bc73b400598aa14c41c78005039e0a0c00b8c3d097602ba00fc09b012a026400f8070807306bc0688015005a00f40eb8043007100f60d7801d03be01640348043050601241948388807314ac168807300d2076442d803e8063010c08b84ff06663362016c02d006e00aa016c001008a00b4291803908d21164018838103a100e6016852300724124018c02d0a46042401c804510221fc409687b3177500b6018810900720114061881103620144257802d0a3a00f4025800d12d604d201ec10900a212bc28e8083021201442568631095e14740d9803910220be403a803c80a306c40d980310086042401c80450186204403b87f1025a03bc28e84a5026a003402588ab003a077c0be8ddc80970264085808e808b00c405440398072042464d86350c62064427b837310220f5c0d981b100c23adc077403986560f5a005c00b009600e422c846110a603040678561038e034410680a5008a00246d9404b8016014c01c851f0086014462a84f300fe029402587f1010101462918321008b03043f882f90cf2392404080d1014a0e4c6a181210012350201cc0390131002e0d480c1000201a401c809910a605b4291852101a2118422c80130ac2071c052800b001239b201cc7f1010201640298091010a010c017805302ca40f438087050df21af41cf8183014a1f640154029853a1cd2004c3850011009605e8024803f010c182400b888236a2002cc55001216a428d80148003029c01b800b002a0c7c019801f0002001404c809b00521f6404b80bf0fe201c423e81d90a5a0274324872f1f2e338436f86e90496086c0654029803e00dc0388037003e027c04c808f0036000400280d500c9007e0008409003e006c79780290bd609ac0dd841b083d00a600f801b0ce600dc00080050066007c00580150bb217b4068859907d6002c00a8fd90f0e1cdc20487f3056a075c063401f8002001401b800b002a007c2ec85ed0bd6034401983eb1fb21e1c39b841d0175007e01b800b002a00a40198e75003e20ec004862f01a2185c02885ce8053000400283eb006e002c00a80390ca6034471180288073000400280370cea00e4022888d064e1c7a022c0d107d6035a01cc675081216ec00084031e5e00143ec8037001602cc00a800906aa0fac20481df003a378469780a30eee00e46f1873b06fe3dd402283af17a1035e00580150053002470687d0802b00540144049802a012205fc015017d01e600a807880fb005403e40d5802a0ec2056c0150159034e00a835e80af005402b4055802a0152068c01501a9033600a8d78818f00545f640c3802a052a060c015105502e600a87f8816f005446940b5802a2c42058c015168102ae00a8a94814b0054501409f802a2bc204ec0151481026e00a8988813300544f44097802a2bda04ac015160d023e00a8924811300544a24087802a238a042c0151395020600a89be80ff00544fb4073802a26a2038c015151101be00a897480db0054552406b802a2a42033c01514e9018e00a891080bf00544cb4059802a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25105 : (runProg 6 (evenMask 217) (s25105,get4 s25105 0) p25105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h94 h96 h110 h111 h112 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u63 := (R u127 Z3211 127)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s25105 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4260 u90 90) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z975 20),(R Z5387 u90 90),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1920,Z6863,Z1920,Z1920⟩,⟨Z2878,Z7599,Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4502,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1194 20),(R Z5527 u93 93),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u57 Z2099 57),Z7042,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3319,(R Z7810 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R Z4956 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5744,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2295,(R Z7168 u116 116),Z2295,Z2295⟩,Z3593⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5253 u86 86),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1762,Z6742,Z1762,Z1762⟩,⟨Z2657,Z7356,Z2657,Z2657⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4302 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z992 20),(R Z5420 u93 93),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1972 u110 110),Z6889,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2939 57),Z7654,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4579,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5579 u93 93),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7065 u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3390⟩,⟨⟨(R u12 Z503 12),(R Z4999 u78 78),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5781,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),Z7202,(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128)⟩,Z3645⟩,⟨⟨(R u71 Z742 71),(R Z5304 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,Z6759,Z1818,Z1818⟩,⟨Z2674,Z7416,Z2674,Z2674⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4356,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z5462,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u71 Z2010 71),Z6912,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),Z7719,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,Z4688,Z334,Z334⟩,⟨Z1373,Z5669,Z1373,Z1373⟩,⟨Z2219,Z7101,Z2219,Z2219⟩,Z3469⟩,⟨⟨(R u12 Z555 12),(R Z5049 u78 78),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1695 65),Z5814,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,Z7258,Z2556,Z2556⟩,Z3691⟩,⟨⟨(R u65 Z845 65),(R (R Z5328 u90 90) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1838,Z6787,Z1838,Z1838⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7476 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4412 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),Z5485,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u112 Z2067 112),(R Z6969 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u64 Z3088 64),(R Z7764 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4934 u78 78) u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u20 Z1396 20),Z5696,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u12 Z2251 12),Z7139,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3531⟩,⟨⟨Z599,(R Z5210 u86 86),Z599,Z599⟩,⟨Z1735,Z6713,Z1735,Z1735⟩,⟨Z2618,Z7297,Z2618,Z2618⟩,Z3741⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5367 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1869 u116 116),Z6823,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2838,Z7540,Z2838,Z2838⟩,(R Z4112 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4275 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z979 20),(R Z5394 u90 90),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1924,Z6869,Z1924,Z1924⟩,⟨(R u64 Z2886 64),Z7612,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4520,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 Z1228 96),(R Z5540 u93 93),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2115 121),Z7046,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,Z7819,Z3328,Z3328⟩⟩,⟨⟨Z440,(R Z4964 u78 78),Z440,Z440⟩,⟨Z1553,Z5753,Z1553,Z1553⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7176,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3608⟩,⟨⟨(R u7 Z710 7),(R Z5266 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,(R Z6746 u116 116),Z1787,Z1787⟩,⟨(R Z2661 u116 116),Z7364,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4307 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1024,(R Z5429 u93 93),Z1024,Z1024⟩,⟨Z1977,Z6893,Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7673,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4602,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,Z5654,Z1341,Z1341⟩,⟨(R (R Z2183 u110 110) u122 122),Z7072,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3430⟩,⟨⟨(R Z541 u76 76),(R Z5015 u78 78),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5790,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2507,Z7221,Z2507,Z2507⟩,Z3656⟩,⟨⟨Z758,(R Z5310 u86 86),Z758,Z758⟩,⟨Z1822,Z6763,Z1822,Z1822⟩,⟨Z2678,Z7438,Z2678,Z2678⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4362,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,Z5468,Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6922,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),Z7742,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4704,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,Z5675,Z1378,Z1378⟩,⟨Z2235,Z7112,Z2235,Z2235⟩,Z3503⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5194 u86 86) u90 90) u93 93),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1703 65),Z5830,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z7267,Z2576,Z2576⟩,Z3710⟩,⟨⟨(R u65 Z853 65),(R (R Z5337 u90 90) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1845,(R Z6791 u116 116),Z1845,Z1845⟩,⟨Z2758,Z7494,Z2758,Z2758⟩,(R Z4080 u78 78)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4469,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u71 Z1158 71),Z5497,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 Z2071 112),Z6986,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7774 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4940 u78 78) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u20 Z1403 20),Z5702,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u12 Z2258 12),(R Z7149 u111 111),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3563⟩,⟨⟨Z621,(R Z5216 u86 86),Z621,Z621⟩,⟨Z1744,Z6725,Z1744,Z1744⟩,⟨Z2625,Z7310,Z2625,Z2625⟩,Z3756⟩,⟨⟨(R u20 Z926 20),(R Z5371 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1877,(R Z6837 u116 116),Z1877,Z1877⟩,⟨Z2852,Z7578,Z2852,Z2852⟩,(R (R Z4200 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4284 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z983 20),(R Z5406 u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1937,Z6873,Z1937,Z1937⟩,⟨(R u64 Z2896 64),Z7618,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z267,Z4544,Z267,Z267⟩,⟨(R u57 Z1242 57),(R Z5549 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),(R Z7050 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3373,(R Z7828 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z459,(R (R Z4977 u78 78) u93 93),Z459,Z459⟩,⟨(R (R Z1578 u32 32) u63 63),Z5759,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7183,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3613⟩,⟨⟨(R u7 Z719 7),(R Z5275 u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1796,Z6751,Z1796,Z1796⟩,⟨Z2665,Z7383,Z2665,Z2665⟩,Z3823⟩⟩,⟨⟨⟨Z35,Z4324,Z35,Z35⟩,⟨Z1041,Z5446,Z1041,Z1041⟩,⟨(R u7 Z1987 7),Z6897,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z7691,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4631,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,Z5659,Z1358,Z1358⟩,⟨Z2189,Z7078,Z2189,Z2189⟩,Z3443⟩,⟨⟨(R u12 Z547 12),(R Z5021 u78 78),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5803,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 Z2535 121),Z7242,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3666⟩,⟨⟨(R u112 (R u96 Z794 96) 112),(R Z5317 u90 90),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨Z1826,Z6773,Z1826,Z1826⟩,⟨(R u20 Z2682 20),(R Z7451 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4380 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5473,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2053,Z6939,Z2053,Z2053⟩,⟨(R u121 Z3048 121),Z7750,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4723,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1387,Z5681,Z1387,Z1387⟩,⟨Z2239,(R Z7126 u116 116),Z2239,Z2239⟩,Z3512⟩,⟨⟨(R u12 Z563 12),(R (R Z5199 u86 86) u90 90),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1718,Z5855,Z1718,Z1718⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7276 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3716⟩,⟨⟨Z871,(R Z5354 u90 90),Z871,Z871⟩,⟨Z1851,Z6800,Z1851,Z1851⟩,⟨(R (R Z2767 u118 118) u125 125),Z7506,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4088 u78 78)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4475,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),Z5503,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2075,Z7003,Z2075,Z2075⟩,⟨(R u127 Z3255 127),Z7783,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4944 u78 78) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u12 Z1410 12),Z5715,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2271,(R Z7155 u111 111),Z2271,Z2271⟩,Z3569⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5229 u86 86) u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1752,Z6733,Z1752,Z1752⟩,⟨Z2632,Z7322,Z2632,Z2632⟩,Z3776⟩,⟨⟨(R Z966 u84 84),(R Z5377 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,Z6844,Z1894,Z1894⟩,⟨(R u127 Z2860 127),Z7589,(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4220 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4296 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z987 20),(R Z5412 u90 90),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6885,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7637,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z271,Z4560,Z271,Z271⟩,⟨(R u121 Z1276 121),(R Z5564 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z7058,Z2136,Z2136⟩,⟨Z3384,(R Z7837 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4994 u78 78),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5766,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7195,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3635⟩,⟨⟨(R u7 Z725 7),(R Z5289 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1814,Z6755,Z1814,Z1814⟩,⟨(R u20 Z2670 20),Z7387,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4336,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,Z5451,Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z6901,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z7712,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4644,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1368,Z5664,Z1368,Z1368⟩,⟨Z2207,Z7088,Z2207,Z2207⟩,Z3454⟩,⟨⟨(R u12 Z551 12),(R Z5034 u78 78),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1672 1),Z5808,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z7252,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3675⟩,⟨⟨(R u1 Z817 1),(R Z5322 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z6782,Z1831,Z1831⟩,⟨(R u20 Z2686 20),(R Z7466 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R (R Z4056 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),Z5479,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u112 Z2058 112),(R Z6957 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z3058 121),Z7755,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4925 u78 78) u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,Z5685,Z1391,Z1391⟩,⟨Z2244,Z7133,Z2244,Z2244⟩,Z3521⟩,⟨⟨(R u12 Z567 12),(R (R Z5204 u86 86) u90 90),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1729,Z5863,Z1729,Z1729⟩,⟨(R (R Z2610 u116 116) u122 122),Z7282,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3735⟩,⟨⟨Z882,(R Z5359 u90 90),Z882,Z882⟩,⟨Z1859,Z6808,Z1859,Z1859⟩,⟨Z2825,(R Z7520 u116 116),Z2825,Z2825⟩,(R Z4104 u78 78)⟩⟩,⟨⟨⟨Z194,Z4482,Z194,Z194⟩,⟨(R u71 Z1174 71),(R Z5522 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z7037,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7801 u116 116),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4949 u78 78) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1458,Z5730,Z1458,Z1458⟩,⟨(R u112 Z2280 112),(R Z7160 u111 111),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3575⟩,⟨⟨Z654,(R Z5248 u86 86),Z654,Z654⟩,⟨Z1758,Z6738,Z1758,Z1758⟩,⟨Z2651,Z7333,Z2651,Z2651⟩,Z3783⟩,⟨⟨(R u20 Z971 20),(R Z5382 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1903,Z6856,Z1903,Z1903⟩,⟨(R u127 Z2866 127),Z7593,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4245 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4266 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z976 20),(R Z5388 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1921,Z6864,Z1921,Z1921⟩,⟨(R u64 Z2883 64),Z7605,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4504,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1195 20),(R Z5528 u93 93),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2100 57),Z7043,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3321,(R (R Z7815 u111 111) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),(R Z4960 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5745,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,(R (R Z7170 u111 111) u116 116),Z2310,Z2310⟩,Z3594⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5254 u86 86),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1764,Z6743,Z1764,Z1764⟩,⟨Z2658,Z7357,Z2658,Z2658⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4303 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z994 20),(R Z5421 u93 93),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6890,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2940 57),Z7661,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4582,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1312 u58 58),(R Z5582 u93 93),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7066 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3425⟩,⟨⟨Z519,(R Z5000 u78 78),Z519,Z519⟩,⟨(R u96 Z1637 96),Z5783,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),Z7209,(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128)⟩,Z3647⟩,⟨⟨(R u71 Z745 71),(R Z5305 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,Z6760,Z1819,Z1819⟩,⟨(R u20 Z2675 20),Z7417,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4358,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,Z5464,Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z6918,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),(R Z7720 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4695,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,Z5670,Z1375,Z1375⟩,⟨Z2223,Z7103,Z2223,Z2223⟩,Z3470⟩,⟨⟨(R u12 Z556 12),(R Z5052 u78 78),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u65 Z1698 65),Z5825,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z7259,Z2560,Z2560⟩,Z3696⟩,⟨⟨(R u65 Z847 65),(R (R Z5330 u90 90) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1839,Z6788,Z1839,Z1839⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7477 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4068 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4414 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),Z5486,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2068,Z6972,Z2068,Z2068⟩,⟨(R u64 Z3089 64),(R (R Z7766 u111 111) u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4935 u78 78) u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u12 Z1397 12),Z5698,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2252 12),Z7141,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3534⟩,⟨⟨Z602,(R Z5212 u86 86),Z602,Z602⟩,⟨Z1738,Z6716,Z1738,Z1738⟩,⟨Z2619,Z7300,Z2619,Z2619⟩,Z3750⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5368 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1870 u116 116),(R Z6826 u111 111),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2848,Z7546,Z2848,Z2848⟩,(R Z4115 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4276 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z980 20),(R Z5395 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1925,Z6870,Z1925,Z1925⟩,⟨(R u64 Z2887 64),Z7613,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z247,Z4524,Z247,Z247⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5543 u93 93),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u121 Z2117 121),Z7047,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3337,(R Z7820 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4967 u78 78) u93 93),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1564,Z5755,Z1564,Z1564⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7178,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3609⟩,⟨⟨(R u7 Z713 7),(R Z5269 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,Z6748,Z1788,Z1788⟩,⟨(R Z2662 u116 116),(R Z7375 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4308 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,Z5443,Z1025,Z1025⟩,⟨(R u7 Z1981 7),Z6894,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7674,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4603,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1346,Z5655,Z1346,Z1346⟩,⟨(R (R Z2185 u110 110) u122 122),Z7073,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3433⟩,⟨⟨(R Z543 u76 76),(R Z5016 u78 78),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5791,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u57 Z2509 57),Z7223,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨(R u12 Z759 12),(R (R Z5313 u90 90) u93 93),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1823,Z6767,Z1823,Z1823⟩,⟨(R u20 Z2679 20),(R Z7442 u116 116),(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4364,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5469,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,Z6925,Z2030,Z2030⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7746 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4712,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1379,Z5676,Z1379,Z1379⟩,⟨(R Z2236 u111 111),Z7121,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3505⟩,⟨⟨(R u12 Z560 12),(R (R Z5196 u86 86) u90 90),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u65 Z1704 65),Z5833,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7270 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3712⟩,⟨⟨(R u65 Z854 65),(R (R Z5338 u90 90) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,Z6793,Z1846,Z1846⟩,⟨Z2761,Z7495,Z2761,Z2761⟩,(R Z4083 u78 78)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4472,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u71 Z1161 71),Z5499,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2072,(R Z6990 u116 116),Z2072,Z2072⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7776,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z386,(R (R Z4941 u78 78) u90 90),Z386,Z386⟩,⟨(R u12 Z1404 12),Z5703,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2262 12),Z7152,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3564⟩,⟨⟨Z623,(R Z5219 u86 86),Z623,Z623⟩,⟨Z1746,(R Z6729 u116 116),Z1746,Z1746⟩,⟨Z2626,Z7314,Z2626,Z2626⟩,Z3757⟩,⟨⟨Z943,(R Z5373 u90 90),Z943,Z943⟩,⟨Z1879,Z6841,Z1879,Z1879⟩,⟨(R u127 Z2853 127),Z7582,(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z4208 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4291 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z984 20),(R Z5408 u90 90),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6875 u111 111),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2897,Z7619,Z2897,Z2897⟩⟩,⟨⟨Z268,Z4547,Z268,Z268⟩,⟨(R u57 Z1244 57),(R Z5553 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),(R Z7051 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,(R (R Z7830 u111 111) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4991 u78 78),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R Z1579 u63 63),Z5762,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2412,(R Z7185 u111 111),Z2412,Z2412⟩,Z3620⟩,⟨⟨(R u7 Z720 7),(R Z5279 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1797,Z6752,Z1797,Z1797⟩,⟨Z2667,Z7384,Z2667,Z2667⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4328,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,Z5448,Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R Z6898 u111 111),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),(R Z7695 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4636,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1363,Z5660,Z1363,Z1363⟩,⟨Z2194,(R Z7079 u111 111),Z2194,Z2194⟩,Z3446⟩,⟨⟨(R u12 Z548 12),(R Z5023 u78 78),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1659,Z5804,Z1659,Z1659⟩,⟨(R u121 Z2538 121),Z7249,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3670⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R Z5318 u90 90),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1827,Z6775,Z1827,Z1827⟩,⟨Z2683,Z7454,Z2683,Z2683⟩,Z3868⟩⟩,⟨⟨⟨Z88,(R Z4384 u93 93),Z88,Z88⟩,⟨Z1129,Z5475,Z1129,Z1129⟩,⟨(R Z2054 u48 48),Z6940,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7752 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4724,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,Z5682,Z1388,Z1388⟩,⟨(R Z2240 u111 111),Z7130,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3515⟩,⟨⟨(R u12 Z564 12),(R (R Z5200 u86 86) u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1723,Z5857,Z1723,Z1723⟩,⟨Z2596,Z7279,Z2596,Z2596⟩,Z3722⟩,⟨⟨(R u20 Z875 20),(R Z5355 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1853,(R Z6804 u116 116),Z1853,Z1853⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7510 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4476,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),Z5504,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u112 Z2076 112),(R Z7020 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7784 u111 111),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4946 u78 78) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z5720,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u112 Z2273 112),(R Z7156 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3570⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5232 u86 86) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1753,Z6735,Z1753,Z1753⟩,⟨Z2634,Z7326,Z2634,Z2634⟩,Z3778⟩,⟨⟨(R Z967 u84 84),(R Z5378 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,(R Z6845 u111 111),Z1897,Z1897⟩,⟨(R u127 Z2862 127),Z7590,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4224 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4298 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z988 20),(R Z5413 u90 90),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1951,Z6886,Z1951,Z1951⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7641 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4570,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u121 Z1277 121),(R Z5574 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z7061,Z2151,Z2151⟩,⟨Z3385,(R Z7838 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4996 u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u127 Z1598 127),Z5776,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2427 u63 63),Z7196,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3641⟩,⟨⟨(R u71 Z733 71),(R Z5290 u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1815,Z6756,Z1815,Z1815⟩,⟨Z2671,Z7405,Z2671,Z2671⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4340,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1070 u86 86) u93 93),Z5452,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u7 Z1996 7),Z6907,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7714,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4683,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1369,Z5666,Z1369,Z1369⟩,⟨Z2212,Z7089,Z2212,Z2212⟩,Z3455⟩,⟨⟨(R u12 Z552 12),(R Z5044 u78 78),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u65 Z1689 65),Z5809,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z7253,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩,⟨⟨(R u1 Z823 1),(R Z5323 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,Z6783,Z1834,Z1834⟩,⟨Z2719,Z7468,Z2719,Z2719⟩,(R (R Z4059 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4403 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z5482,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u112 Z2061 112),Z6960,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z3059 121),(R Z7756 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4927 u78 78) u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,Z5693,Z1392,Z1392⟩,⟨Z2245,(R Z7134 u111 111),Z2245,Z2245⟩,Z3522⟩,⟨⟨(R u12 Z569 12),(R (R Z5205 u86 86) u90 90),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1731,Z5864,Z1731,Z1731⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7285 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3737⟩,⟨⟨Z883,(R Z5360 u90 90),Z883,Z883⟩,⟨Z1862,Z6812,Z1862,Z1862⟩,⟨Z2826,Z7525,Z2826,Z2826⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4492,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5523 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z7038,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7803,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4950 u78 78) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1459,Z5738,Z1459,Z1459⟩,⟨Z2282,(R Z7161 u116 116),Z2282,Z2282⟩,Z3579⟩,⟨⟨Z657,(R Z5249 u86 86),Z657,Z657⟩,⟨Z1759,Z6739,Z1759,Z1759⟩,⟨Z2652,Z7337,Z2652,Z2652⟩,Z3784⟩,⟨⟨(R u20 Z972 20),(R Z5384 u90 90),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1905,Z6857,Z1905,Z1905⟩,⟨(R u127 Z2868 127),(R Z7594 u111 111),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4247 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4268 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z977 20),(R Z5391 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1922,(R Z6866 u111 111),Z1922,Z1922⟩,⟨Z2884,Z7606,Z2884,Z2884⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4506,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1206 u32 32),(R Z5529 u93 93),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2102 57),Z7044,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3326,(R Z7817 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R Z4961 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5748,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7173,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3595⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5255 u86 86),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1773,Z6744,Z1773,Z1773⟩,⟨Z2659,Z7358,Z2659,Z2659⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4304 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z996 20),(R Z5425 u93 93),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6891,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2941 57),(R Z7665 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4583,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5584 u93 93),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2164,Z7069,Z2164,Z2164⟩,Z3427⟩,⟨⟨Z535,(R Z5010 u78 78),Z535,Z535⟩,⟨(R u96 Z1638 96),Z5784,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),Z7217,(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,Z3649⟩,⟨⟨(R u71 Z748 71),(R Z5307 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,(R Z6761 u111 111),Z1820,Z1820⟩,⟨(R u20 Z2676 20),(R Z7421 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4359,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,Z5465,Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6919,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),(R Z7721 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4699,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,Z5672,Z1376,Z1376⟩,⟨Z2224,(R Z7105 u116 116),Z2224,Z2224⟩,Z3471⟩,⟨⟨(R u12 Z557 12),(R Z5054 u78 78),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1700 65),Z5826,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2563,Z7265,Z2563,Z2563⟩,Z3707⟩,⟨⟨(R u65 Z849 65),(R (R Z5331 u90 90) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1842,Z6789,Z1842,Z1842⟩,⟨(R (R Z2744 u54 54) u61 61),Z7490,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4074 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4415 u93 93),Z141,Z141⟩,⟨(R u7 Z1148 7),Z5494,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2069,Z6976,Z2069,Z2069⟩,⟨(R Z3095 u58 58),(R Z7768 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4937 u78 78) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1398,Z5699,Z1398,Z1398⟩,⟨Z2256,(R Z7143 u116 116),Z2256,Z2256⟩,Z3545⟩,⟨⟨Z609,(R Z5213 u86 86),Z609,Z609⟩,⟨Z1740,Z6718,Z1740,Z1740⟩,⟨Z2620,Z7301,Z2620,Z2620⟩,Z3753⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5369 u90 90),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1871,Z6829,Z1871,Z1871⟩,⟨(R Z2850 u63 63),Z7568,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4116 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4279 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z981 20),(R Z5403 u90 90),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1928,(R Z6871 u111 111),Z1928,Z1928⟩,⟨Z2888,Z7614,Z2888,Z2888⟩⟩,⟨⟨Z262,Z4535,Z262,Z262⟩,⟨Z1235,(R Z5545 u93 93),Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z7048,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3339,(R Z7821 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4973 u78 78) u93 93),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1574 u32 32),Z5756,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7180,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3610⟩,⟨⟨(R u7 Z714 7),(R Z5271 u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,Z6749,Z1790,Z1790⟩,⟨(R Z2663 u116 116),Z7377,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4316 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z5444,Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z6895,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7675 u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4610,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1347,Z5657,Z1347,Z1347⟩,⟨(R (R Z2187 u110 110) u122 122),Z7075,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3437⟩,⟨⟨(R Z544 u76 76),(R Z5018 u78 78),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5793,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u57 Z2512 57),Z7228,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩,⟨⟨(R u12 Z769 12),(R Z5315 u90 90),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1824,Z6769,Z1824,Z1824⟩,⟨Z2680,Z7446,Z2680,Z2680⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4374 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5470,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2042,Z6926,Z2042,Z2042⟩,⟨(R u121 Z3046 121),Z7748,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4715,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,Z5677,Z1384,Z1384⟩,⟨(R Z2237 u111 111),Z7122,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3509⟩,⟨⟨(R u12 Z561 12),(R (R Z5197 u86 86) u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1706,Z5835,Z1706,Z1706⟩,⟨(R (R Z2582 u54 54) u58 58),Z7272,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3713⟩,⟨⟨(R u65 Z856 65),(R Z5352 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,Z6795,Z1848,Z1848⟩,⟨Z2764,(R Z7499 u116 116),Z2764,Z2764⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4473,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5500,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u112 Z2073 112),Z6995,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7780 u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4942 u78 78) u90 90),Z387,Z387⟩,⟨(R u20 (R u12 Z1408 12) 20),Z5705,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R Z2263 u48 48),Z7153,(R Z2263 u48 48),(R Z2263 u48 48)⟩,Z3566⟩,⟨⟨Z625,(R Z5220 u86 86),Z625,Z625⟩,⟨Z1749,Z6731,Z1749,Z1749⟩,⟨Z2629,(R Z7318 u116 116),Z2629,Z2629⟩,Z3763⟩,⟨⟨Z958,(R Z5374 u90 90),Z958,Z958⟩,⟨Z1885,Z6842,Z1885,Z1885⟩,⟨(R u127 Z2856 127),(R Z7586 u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4212 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4294 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z985 20),(R Z5409 u90 90),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6876 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2914,(R Z7620 u111 111),Z2914,Z2914⟩⟩,⟨⟨Z269,Z4548,Z269,Z269⟩,⟨(R u57 Z1245 57),(R Z5557 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),Z7053,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3380,Z7833,Z3380,Z3380⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4992 u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5763,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R Z2423 u48 48),Z7188,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3632⟩,⟨⟨(R u7 Z722 7),(R Z5282 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1799,Z6753,Z1799,Z1799⟩,⟨Z2668,(R Z7385 u111 111),Z2668,Z2668⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4331,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z5449,Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R Z6899 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7699,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4639,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1364,Z5661,Z1364,Z1364⟩,⟨Z2196,(R Z7080 u116 116),Z2196,Z2196⟩,Z3447⟩,⟨⟨(R u12 Z549 12),(R Z5026 u78 78),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u1 Z1663 1),Z5805,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z7250,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3671⟩,⟨⟨Z811,(R Z5319 u90 90),Z811,Z811⟩,⟨Z1828,(R Z6776 u111 111),Z1828,Z1828⟩,⟨(R u20 Z2684 20),Z7455,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4388 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z5477,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u48 48),Z6942,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7753,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,Z5683,Z1389,Z1389⟩,⟨(R Z2241 u111 111),Z7131,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3517⟩,⟨⟨(R u12 Z565 12),(R (R Z5202 u86 86) u90 90),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1724,Z5858,Z1724,Z1724⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7280 u111 111),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3729⟩,⟨⟨(R u20 Z877 20),(R Z5357 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1855,Z6806,Z1855,Z1855⟩,⟨(R (R Z2770 u118 118) u125 125),Z7512,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4477,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),Z5506,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2079,Z7022,Z2079,Z2079⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7785 u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4947 u78 78) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1427 96),Z5722,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u112 Z2274 112),Z7158,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3572⟩,⟨⟨(R Z651 u93 93),(R (R Z5233 u86 86) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1755,Z6736,Z1755,Z1755⟩,⟨Z2635,(R Z7329 u111 111),Z2635,Z2635⟩,Z3780⟩,⟨⟨(R Z968 u84 84),(R Z5379 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,(R Z6846 u116 116),Z1899,Z1899⟩,⟨Z2863,Z7591,Z2863,Z2863⟩,(R Z4243 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4300 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z989 20),(R Z5415 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1963,Z6887,Z1963,Z1963⟩,⟨(R (R Z2929 u116 116) u128 128),Z7646,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R Z295 u78 78),Z4571,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5575 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7062,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4997 u78 78),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5777,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u112 Z2498 112),Z7198,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3642⟩,⟨⟨(R u71 Z736 71),(R Z5300 u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1816,Z6757,Z1816,Z1816⟩,⟨Z2672,Z7412,Z2672,Z2672⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4347,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1072 u86 86),Z5460,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u7 Z1997 7),Z6909,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z7716 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),Z4685,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1370,Z5667,Z1370,Z1370⟩,⟨Z2213,Z7097,Z2213,Z2213⟩,Z3456⟩,⟨⟨(R u12 Z553 12),(R Z5045 u78 78),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1692 65),Z5811,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z7254 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩,⟨⟨(R u65 Z840 65),(R Z5324 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,Z6785,Z1835,Z1835⟩,⟨Z2735,(R Z7472 u116 116),Z2735,Z2735⟩,(R (R Z4060 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4404 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z5483,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2062,Z6961,Z2062,Z2062⟩,⟨(R u121 Z3060 121),(R Z7757 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4929 u78 78) u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,Z5694,Z1393,Z1393⟩,⟨(R u12 Z2246 12),(R Z7135 u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3524⟩,⟨⟨(R u12 Z570 12),(R (R Z5206 u86 86) u90 90),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1732,Z5866,Z1732,Z1732⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7288 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3738⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5361 u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z1865 u116 116),Z6813,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2832,(R Z7529 u116 116),Z2832,Z2832⟩,(R Z4110 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4494,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R Z5524 u93 93),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z7040,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7806 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4952 u78 78) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,Z5740,Z1461,Z1461⟩,⟨(R u112 Z2285 112),(R Z7165 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3589⟩,⟨⟨Z663,(R Z5250 u86 86),Z663,Z663⟩,⟨Z1760,Z6740,Z1760,Z1760⟩,⟨Z2655,Z7347,Z2655,Z2655⟩,Z3786⟩,⟨⟨(R u20 Z973 20),(R Z5385 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1911,Z6858,Z1911,Z1911⟩,⟨(R u127 Z2869 127),(R Z7595 u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4248 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4272 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z978 20),(R Z5392 u90 90),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1923,(R Z6867 u116 116),Z1923,Z1923⟩,⟨Z2885,(R Z7610 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4508,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 Z1217 96),(R Z5530 u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2112 121),Z7045,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3327,Z7818,Z3327,Z3327⟩⟩,⟨⟨Z436,(R Z4963 u78 78),Z436,Z436⟩,⟨(R (R Z1472 u30 30) u61 61),Z5750,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7175,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3596⟩,⟨⟨(R u7 Z707 7),(R Z5256 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1777,(R Z6745 u111 111),Z1777,Z1777⟩,⟨(R Z2660 u116 116),(R Z7359 u111 111),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4306 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5428 u93 93),Z1023,Z1023⟩,⟨(R (R Z1976 u110 110) u118 118),Z6892,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),Z7667,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4592,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5653,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2177,Z7071,Z2177,Z2177⟩,Z3428⟩,⟨⟨(R Z540 u76 76),(R Z5013 u78 78),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 Z1640 96),Z5786,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z7220,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,Z3651⟩,⟨⟨(R Z754 u111 111),(R Z5308 u86 86),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1821,(R Z6762 u116 116),Z1821,Z1821⟩,⟨Z2677,Z7428,Z2677,Z2677⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4360,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,Z5467,Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z6920,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z7735,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4703,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1377,Z5674,Z1377,Z1377⟩,⟨Z2225,Z7109,Z2225,Z2225⟩,Z3501⟩,⟨⟨(R u12 Z558 12),(R (R Z5193 u86 86) u90 90),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u65 Z1701 65),Z5829,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2570,Z7266,Z2570,Z2570⟩,Z3708⟩,⟨⟨(R u65 Z851 65),(R (R Z5334 u90 90) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1844,(R Z6790 u111 111),Z1844,Z1844⟩,⟨Z2757,Z7491,Z2757,Z2757⟩,(R Z4076 u78 78)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4416 u93 93),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1149 7),Z5496,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u112 Z2070 112),(R Z6980 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3107,Z7770,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4938 u78 78) u90 90) u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u20 (R u12 Z1402 12) 20),Z5700,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R u12 Z2257 12),Z7145,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3550⟩,⟨⟨Z620,(R Z5214 u86 86),Z620,Z620⟩,⟨Z1743,Z6720,Z1743,Z1743⟩,⟨Z2623,Z7303,Z2623,Z2623⟩,Z3754⟩,⟨⟨Z917,(R Z5370 u90 90),Z917,Z917⟩,⟨Z1873,Z6833,Z1873,Z1873⟩,⟨(R Z2851 u63 63),Z7572,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4196 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4280 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z982 20),(R Z5405 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1931,(R Z6872 u116 116),Z1931,Z1931⟩,⟨(R u64 Z2895 64),(R Z7616 u116 116),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z265,Z4540,Z265,Z265⟩,⟨(R u57 Z1239 57),(R Z5548 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),Z7049,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3372,(R Z7825 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4976 u78 78) u93 93),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5758,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7182,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3611⟩,⟨⟨(R u7 Z716 7),(R Z5274 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z6750,Z1791,Z1791⟩,⟨(R Z2664 u116 116),(R Z7381 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4322,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1038,Z5445,Z1038,Z1038⟩,⟨(R u7 Z1986 7),Z6896,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z7676 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4614,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1349,Z5658,Z1349,Z1349⟩,⟨(R (R Z2188 u110 110) u122 122),Z7076,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3439⟩,⟨⟨Z545,(R Z5019 u78 78),Z545,Z545⟩,⟨(R u96 Z1649 96),Z5794,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 Z2518 57),Z7232,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3665⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R Z5316 u90 90),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1825,Z6772,Z1825,Z1825⟩,⟨(R u20 Z2681 20),Z7447,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4376 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5471,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2052 u48 48),Z6928,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3047 121),Z7749,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4716,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1385,Z5678,Z1385,Z1385⟩,⟨(R Z2238 u111 111),(R Z7125 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3510⟩,⟨⟨(R u12 Z562 12),(R (R Z5198 u86 86) u90 90),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1712,Z5854,Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),Z7274,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3715⟩,⟨⟨Z864,(R Z5353 u90 90),Z864,Z864⟩,⟨Z1849,Z6796,Z1849,Z1849⟩,⟨(R (R Z2766 u118 118) u125 125),Z7500,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4087 u78 78)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4474,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1165 71),Z5501,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 Z2074 112),(R Z6999 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7782,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4943 u78 78) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 Z1409 20),Z5714,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u112 Z2269 112),Z7154,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3568⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5223 u86 86) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1750,Z6732,Z1750,Z1750⟩,⟨Z2631,Z7320,Z2631,Z2631⟩,Z3775⟩,⟨⟨(R Z964 u84 84),(R Z5376 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,Z6843,Z1893,Z1893⟩,⟨(R u127 Z2859 127),Z7588,(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4216 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4295 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z986 20),(R Z5410 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6884,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7621 u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z270,Z4556,Z270,Z270⟩,⟨(R u57 Z1248 57),(R Z5563 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2131,Z7055,Z2131,Z2131⟩,⟨Z3382,(R Z7834 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4993 u78 78),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5765,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R (R Z2425 u48 48) u63 63),Z7192,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3633⟩,⟨⟨(R u7 Z723 7),(R Z5283 u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1813,Z6754,Z1813,Z1813⟩,⟨Z2669,(R Z7386 u116 116),Z2669,Z2669⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4332,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1047,Z5450,Z1047,Z1047⟩,⟨(R u7 Z1993 7),Z6900,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7706,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4640,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1365,Z5663,Z1365,Z1365⟩,⟨Z2204,Z7082,Z2204,Z2204⟩,Z3451⟩,⟨⟨(R u12 Z550 12),(R Z5027 u78 78),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1666 1),Z5807,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z7251,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3672⟩,⟨⟨(R u1 Z814 1),(R Z5321 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1830,Z6780,Z1830,Z1830⟩,⟨(R u20 Z2685 20),Z7461,(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z5478,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2057,Z6953,Z2057,Z2057⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7754,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4922 u78 78) u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,Z5684,Z1390,Z1390⟩,⟨Z2242,Z7132,Z2242,Z2242⟩,Z3519⟩,⟨⟨(R u12 Z566 12),(R (R Z5203 u86 86) u90 90),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1726,Z5860,Z1726,Z1726⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7281 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3733⟩,⟨⟨(R u20 Z879 20),(R Z5358 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1857,Z6807,Z1857,Z1857⟩,⟨(R Z2771 u125 125),Z7516,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4478,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R Z5521 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z7025 u116 116),Z2083,Z2083⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7798,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4948 u78 78) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5723,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2279 112),Z7159,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3574⟩,⟨⟨Z653,(R Z5247 u86 86),Z653,Z653⟩,⟨Z1757,Z6737,Z1757,Z1757⟩,⟨Z2638,(R Z7330 u116 116),Z2638,Z2638⟩,Z3782⟩,⟨⟨Z969,(R Z5380 u90 90),Z969,Z969⟩,⟨Z1900,Z6850,Z1900,Z1900⟩,⟨(R u127 Z2865 127),Z7592,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4244 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4301 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z990 20),(R Z5419 u93 93),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6888,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7650 u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4578,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5578 u93 93),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7064,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3388⟩,⟨⟨Z493,(R Z4998 u78 78),Z493,Z493⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5780,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),(R Z7200 u116 116),(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128)⟩,Z3644⟩,⟨⟨(R u71 Z739 71),(R Z5301 u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1817,Z6758,Z1817,Z1817⟩,⟨(R u20 Z2673 20),Z7413,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4354,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1073 u86 86) u93 93),Z5461,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u71 Z2007 71),Z6911,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z7718,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4687,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1372,Z5668,Z1372,Z1372⟩,⟨Z2217,Z7100,Z2217,Z2217⟩,Z3458⟩,⟨⟨(R u12 Z554 12),(R Z5048 u78 78),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u65 Z1694 65),Z5812,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),(R Z7255 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3690⟩,⟨⟨(R u65 Z843 65),(R Z5325 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1837,Z6786,Z1837,Z1837⟩,⟨(R (R Z2740 u54 54) u61 61),Z7474,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4063 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4411 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),Z5484,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u112 Z2064 112),Z6965,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3071,(R Z7761 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4931 u78 78) u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1394,Z5695,Z1394,Z1394⟩,⟨Z2250,Z7138,Z2250,Z2250⟩,Z3530⟩,⟨⟨(R u12 Z572 12),(R (R Z5208 u86 86) u93 93),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1734,Z5869,Z1734,Z1734⟩,⟨Z2613,Z7294,Z2613,Z2613⟩,Z3739⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5363 u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R Z1868 u116 116),(R Z6816 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2837,Z7533,Z2837,Z2837⟩,(R Z4111 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4498,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1183 20),(R Z5526 u93 93),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2097 57),Z7041,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3318,Z7807,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),(R Z4954 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,Z5741,Z1464,Z1464⟩,⟨(R Z2292 u76 76),(R Z7167 u111 111),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3591⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5252 u86 86),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1761,Z6741,Z1761,Z1761⟩,⟨Z2656,Z7354,Z2656,Z2656⟩,Z3787⟩,⟨⟨(R u20 Z974 20),(R Z5386 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1919,(R Z6861 u116 116),Z1919,Z1919⟩,⟨Z2874,Z7596,Z2874,Z2874⟩,(R Z4256 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25105 ok25105)
