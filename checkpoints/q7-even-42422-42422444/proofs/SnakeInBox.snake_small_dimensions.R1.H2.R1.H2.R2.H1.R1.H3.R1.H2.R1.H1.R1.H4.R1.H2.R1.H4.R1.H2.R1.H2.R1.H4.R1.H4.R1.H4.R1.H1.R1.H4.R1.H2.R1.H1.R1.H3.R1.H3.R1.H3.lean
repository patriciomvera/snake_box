import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s23318 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7896161321232462676012) (lf 155653) (lf 155653)) (node (lf 1450151) (lf 1103512761327796256) (lf 1450151) (lf 1450151)) (lf 14027448523) (lf 2007229)) (node (node (lf 270349) (lf 1053942375879884854) (lf 270349) (lf 270349)) (node (lf 3959857203) (lf 720650714149552136) (lf 3959857203) (lf 3959857203)) (lf 66526963769431) (lf 3309887)) (node (node (lf 13745439023113) (lf 8634040106774604464200) (lf 13745439023113) (lf 13745439023113)) (node (lf 174826577150006) (lf 720658409657204758) (lf 174826577150006) (lf 174826577150006)) (lf 15772442787) (lf 1008889888475185176)) (node (node (lf 1319071) (lf 9150621011627589025888) (lf 1319071) (lf 1319071)) (lf 44535120453701) (lf 15906676941) (lf 8486466127796380549144))) (node (node (node (lf 1597603) (lf 963869282075672628) (lf 1597603) (lf 1597603)) (node (lf 102816082649251) (lf 134701583630378) (lf 102816082649251) (lf 102816082649251)) (lf 123709085556937) (lf 3195139)) (node (node (lf 10403111059) (lf 918844280247222336) (lf 10403111059) (lf 10403111059)) (node (lf 12685058227) (lf 936823495189987336) (lf 12685058227) (lf 12685058227)) (lf 1794139) (lf 3539285)) (node (node (lf 10805780629) (lf 963882477960216652) (lf 10805780629) (lf 10805780629)) (node (lf 13624729795) (lf 891800694129475616) (lf 13624729795) (lf 13624729795)) (lf 61029942616135) (lf 1008923973335646294)) (node (node (lf 88521290514584) (lf 1103473177297993736) (lf 88521290514584) (lf 88521290514584)) (lf 57730333810761) (lf 62129856913457) (lf 9150638986443679940632))) (node (node (node (lf 13221666949) (lf 9150548929844295155764) (lf 13221666949) (lf 13221666949)) (node (lf 1351104630041640972) (lf 1103512763743715396) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14698569923) (lf 3490073)) (node (node (lf 117108525670547) (lf 1117009263874179136) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499317) (lf 666609716570521612) (lf 1499317) (lf 1499317)) (lf 14832803997) (lf 3424613)) (node (node (lf 981886983952629915) (lf 9150548947436481200212) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 117111747289283) (lf 936856481612562500) (lf 117111747289283) (lf 117111747289283)) (lf 1108012517094375590) (lf 7896017195049270280216)) (node (node (lf 11611185315) (lf 1103486371706159116) (lf 11611185315) (lf 11611185315)) (lf 58829979623499) (lf 2023635) (lf 918820093407363100))) (node (node (node (lf 112710479093893) (lf 1026920777310011446) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 630578721601978376) (lf 11879702695) (lf 11879702695)) (lf 9003002017000365523092) (lf 3375413)) (node (node (lf 1237015) (lf 1117018059967332416) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 7453160227091591118868) (lf 105015911276715) (lf 105015911276715)) (lf 15101305041) (lf 3473779)) (node (node (lf 103914386186389) (lf 1008923971792142422) (lf 103914386186389) (lf 103914386186389)) (lf 8412670172895966150788) (lf 61030076604459) (lf 7896107267041817853976)) (node (node (lf 1368103) (lf 1103469879702585366) (lf 1368103) (lf 1368103)) (lf 114912724082829) (lf 7986667575) (lf 1035913683719208988)))) (node (node (node (node (lf 548883) (lf 9150548925446248644652) (lf 548883) (lf 548883)) (node (lf 1351817) (lf 1103496268921569316) (lf 1351817) (lf 1351817)) (lf 13893198023) (lf 134156258083004)) (node (node (lf 663561) (lf 102262098100282) (lf 663561) (lf 663561)) (node (lf 12148170899) (lf 7305703361494888349704) (lf 12148170899) (lf 12148170899)) (lf 66526426882073) (lf 3260743)) (node (node (lf 48929945346057) (lf 9150593976835685220424) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325087) (lf 7674611229068567592982) (lf 12819325087) (lf 12819325087)) (lf 57731139018789) (lf 1116987274648551468)) (node (node (lf 12819095703) (lf 9150621013826612281444) (lf 12819095703) (lf 12819095703)) (lf 48933703852103) (lf 1957999) (lf 981868289167409176))) (node (node (node (lf 4630585349) (lf 1053941275965259828) (lf 4630585349) (lf 4630585349)) (node (lf 837765199746654370) (lf 1103496269726875696) (lf 837765199746654370) (lf 837765199746654370)) (lf 123159329751240) (lf 3547567)) (node (node (lf 14161240211) (lf 109958679560256) (lf 14161240211) (lf 14161240211)) (node (lf 12148056213) (lf 5534689831825006821388) (lf 12148056213) (lf 12148056213)) (lf 1558295504352788506) (lf 3490135)) (node (node (lf 1269787) (lf 8486529206778466173004) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 882796793409601574) (lf 15235375299) (lf 15235375299)) (lf 61029808136231) (lf 136348502524016)) (node (node (lf 2617548835) (lf 1103489669972656136) (lf 2617548835) (lf 2617548835)) (lf 99135754527527676485877828) (lf 62129454063665) (lf 810733702350274588))) (node (node (node (lf 1237127) (lf 9150593965840568942644) (lf 1237127) (lf 1237127)) (node (lf 130303739125901) (lf 134704133767248) (lf 130303739125901) (lf 130303739125901)) (lf 48933972369429) (lf 3375389)) (node (node (lf 117108525703317) (lf 117655261069376) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482905) (lf 7453160222693544607756) (lf 1482905) (lf 1482905)) (lf 1843419) (lf 3359079)) (node (node (lf 18143888236565) (lf 1008922872280514644) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840344261) (lf 936857581124190278) (lf 125907840344261) (lf 125907840344261)) (lf 66527500755045) (lf 7379517368183718068248)) (node (node (lf 125905692565667) (lf 1103469879568367636) (lf 125905692565667) (lf 125905692565667)) (lf 981897982156300482) (lf 1728691) (lf 8412670146501176623132))) (node (node (node (lf 112160656171140) (lf 918834387058524214) (lf 112160656171140) (lf 112160656171140)) (node (lf 12819226795) (lf 666607517547266056) (lf 12819226795) (lf 12819226795)) (lf 12618104419557713788998) (lf 3506485)) (node (node (lf 1252047977019793426) (lf 1117021358502264896) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 855787295844155546) (lf 7305631310497920057364) (lf 855787295844155546) (lf 855787295844155546)) (lf 1859683) (lf 3375481)) (node (node (lf 103914654638221) (lf 9150611998930776129622) (lf 103914654638221) (lf 103914654638221)) (lf 1468229558448218178) (lf 1630361895557480490) (lf 900803495874592792)) (node (node (lf 1324114369164140578) (lf 1103490770423824406) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 130306155323589) (lf 2023639) (lf 1116978477548830748)))) (node (node (node (node (lf 1204357) (lf 9150611975841031946284) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 1103486373450989606) (lf 58827831877675) (lf 58827831877675)) (lf 16040714439) (lf 1958079)) (node (node (lf 1204243) (lf 9150539925943575281722) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 7305766411889671651336) (lf 12550824099) (lf 12550824099)) (lf 66526426865737) (lf 3375437)) (node (node (lf 48930482233353) (lf 9150611991234194735176) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356162593) (lf 7453376400973216923670) (lf 35738356162593) (lf 35738356162593)) (lf 1603338648727093284) (lf 9060614208)) (node (node (lf 35736342732825) (lf 1117019159479058534) (lf 35736342732825) (lf 35736342732825)) (lf 48933166964745) (lf 131407411994799) (lf 1008889886931681304))) (node (node (node (lf 4630814725) (lf 8265042163909842763828) (lf 4630814725) (lf 4630814725)) (node (lf 1053944579064422562) (lf 1103489673596534846) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6107603027) (lf 3195149)) (node (node (lf 29139004497941) (lf 112157702848576) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437260579116744491030) (lf 6124985642184786214924) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 990912328639266970) (lf 3440987)) (node (node (lf 87421711769747) (lf 9150621000632472748108) (lf 87421711769747) (lf 87421711769747)) (node (lf 46734412161093) (lf 909823888732012592) (lf 46734412161093) (lf 46734412161093)) (lf 127008828350631) (lf 9150287705672744402968)) (node (node (lf 12013838499) (lf 134699301928968) (lf 12013838499) (lf 12013838499)) (lf 114912455598217) (lf 811059) (lf 837755296893321244))) (node (node (node (lf 1188989885655097348) (lf 1035926877858742324) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 130303739076749) (lf 134706147213400) (lf 130303739076749) (lf 130303739076749)) (lf 12544182333624451366932) (lf 3211559)) (node (node (lf 117110136348821) (lf 1053962166686400576) (lf 117110136348821) (lf 117110136348821)) (node (lf 1531963) (lf 720652913172807692) (lf 1531963) (lf 1531963)) (lf 15101255839) (lf 3391851)) (node (node (lf 1279039888305635348) (lf 9150611997831264501844) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377247941) (lf 1071971067906293840) (lf 125908377247941) (lf 125908377247941)) (lf 66527500755017) (lf 837753101091291160)) (node (node (lf 15369347237) (lf 1103478675661520916) (lf 15369347237) (lf 15369347237)) (lf 1053962173398212802) (lf 2007253) (lf 963856089681149980))) (node (node (node (lf 1302663) (lf 963870383332311094) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 7453160220494521352200) (lf 16040583343) (lf 16040583343)) (lf 14430134471) (lf 3522871)) (node (node (lf 118208171548823) (lf 7896161336625625464904) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107373) (lf 7674638249566820237332) (lf 12685107373) (lf 12685107373)) (lf 15504023779) (lf 3539321)) (node (node (lf 8117288054694580748428) (lf 1117010363386036310) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 127007486189767) (lf 1071986469458690250) (lf 7896161310237346398232)) (node (node (lf 12282355879) (lf 1103469879971020826) (lf 12282355879) (lf 12282355879)) (lf 121509793800333) (lf 16577650871) (lf 954857684640202796)))) (node (node (node (node (lf 1335431) (lf 819754095744565300) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 134701315325990) (lf 129204361732267) (lf 129204361732267)) (lf 62127843418185) (lf 991297)) (node (node (lf 10134659219) (lf 9150593969139103825978) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856932) (lf 882780300735184904) (lf 169328347856932) (lf 169328347856932)) (lf 53332287234073) (lf 3391829)) (node (node (lf 10268893333) (lf 9150639012831959007304) (lf 10268893333) (lf 10268893333)) (node (lf 13356277955) (lf 891797395594592282) (lf 13356277955) (lf 13356277955)) (lf 1099004218327990436) (lf 981901276059746388)) (node (node (lf 53330676293657) (lf 1103464381204840456) (lf 53330676293657) (lf 53330676293657)) (lf 44535120437257) (lf 16040911023) (lf 9150611964845915668504))) (node (node (node (lf 10000375941) (lf 8412670159695316156468) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 1103492972534120516) (lf 24741897609229) (lf 24741897609229)) (lf 14295916739) (lf 3211543)) (node (node (lf 83417800140907063963435012) (lf 1008922871206674496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512784544503480342) (lf 7231790286609372577804) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15101305045) (lf 3318163)) (node (node (lf 120409073885339) (lf 8412679184486756958292) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505150469) (lf 891820484265033796) (lf 55530505150469) (lf 55530505150469)) (lf 135805189808295) (lf 774702706307989528)) (node (node (lf 15235113123) (lf 1103469879031496716) (lf 15235113123) (lf 15235113123)) (lf 110514207752328) (lf 2007267) (lf 1026906483658850332))) (node (node (node (lf 1155085) (lf 1116991671688364084) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 5903588682303826657288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 121510330671253) (lf 3326247)) (node (node (lf 7822230220957885309074) (lf 123152819290176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1414164371814629402) (lf 909804096448970764) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1794207) (lf 3482023)) (node (node (lf 88521223397525) (lf 1117009263874408532) (lf 88521223397525) (lf 88521223397525)) (lf 8412670172896167502018) (lf 66528037642313) (lf 1053925882802470936)) (node (node (lf 99517413499013) (lf 1103496267847827476) (lf 99517413499013) (lf 99517413499013)) (lf 1495237412451287052) (lf 8121147479) (lf 1008892085954936860))) (node (node (node (lf 1695903) (lf 8486529194683838267446) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 7305604282303086018568) (lf 11879702701) (lf 11879702701)) (lf 48934106603593) (lf 3473723)) (node (node (lf 7896026205551489900678) (lf 954873079682203720) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12684992669) (lf 891794095985967124) (lf 12684992669) (lf 12684992669)) (lf 15772475619) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 9150612001129799385178) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8486466154191170060422) (lf 1071985919098699946) (lf 954846691403137048)) (node (node (lf 127005875364007) (lf 1103478676466827296) (lf 127005875364007) (lf 127005875364007)) (lf 8707800064226900869260) (lf 1693419988264484952) (lf 1116987273641459756))))) (node (node (node (node (node (lf 286725) (lf 954857686519414828) (lf 286725) (lf 286725)) (node (lf 11879637129) (lf 1103475378200330276) (lf 11879637129) (lf 11879637129)) (lf 14027448519) (lf 1941725)) (node (node (lf 401421) (lf 9150639002936354357302) (lf 401421) (lf 401421)) (node (lf 3959873587) (lf 7305649318299359805448) (lf 3959873587) (lf 3959873587)) (lf 53332287348761) (lf 3350935)) (node (node (lf 48929945346069) (lf 963880278936961096) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911309471) (lf 720658410730946582) (lf 105015911309471) (lf 105015911309471)) (lf 8634112179769926238370) (lf 1116976279532273688)) (node (node (lf 10671579287) (lf 1053965465624068192) (lf 10671579287) (lf 10671579287)) (lf 48933166964805) (lf 15906676909) (lf 8634040080386325397528))) (node (node (node (lf 873787397950718084) (lf 981883680853590068) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204361715875) (lf 134701583761450) (lf 129204361715875) (lf 129204361715875)) (lf 1008921229322191048) (lf 3318163)) (node (node (lf 12013723795) (lf 954873077803057216) (lf 12013723795) (lf 12013723795)) (node (lf 12148170917) (lf 936823496263729160) (lf 12148170917) (lf 12148170917)) (lf 190221619183690) (lf 3359063)) (node (node (lf 10268876937) (lf 9150548943038434689100) (lf 10268876937) (lf 10268876937)) (node (lf 14161600707) (lf 87967910264864) (lf 14161600707) (lf 14161600707)) (lf 61029942616103) (lf 1117010364392734806)) (node (node (lf 123156108132508) (lf 1103475376321282056) (lf 123156108132508) (lf 123156108132508)) (lf 48933703852041) (lf 7584211025) (lf 1116976278525575192))) (node (node (node (lf 13221798021) (lf 981883682330198068) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511147) (lf 134703462678598) (lf 103915728511147) (lf 103915728511147)) (lf 14698569875) (lf 3522841)) (node (node (lf 117110136283283) (lf 981902372551442496) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405017) (lf 666609717644263436) (lf 12282405017) (lf 12282405017)) (lf 14832738461) (lf 3457381)) (node (node (lf 981886983818403986) (lf 9150566961834990714964) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125907840311491) (lf 107759119564868) (lf 125907840311491) (lf 125907840311491)) (lf 1108016365720617126) (lf 8412526029114077249560)) (node (node (lf 12148056227) (lf 1103490769752735756) (lf 12148056227) (lf 12148056227)) (lf 129206509478091) (lf 2023603) (lf 9150503880653881835548))) (node (node (node (lf 112711552835717) (lf 1053942375476887606) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 5534689829625983565832) (lf 12819243183) (lf 12819243183)) (lf 1098999269653250196) (lf 3391797)) (node (node (lf 47832447000599) (lf 126451354222656) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911211163) (lf 675621313871790100) (lf 105015911211163) (lf 105015911211163)) (lf 15101206689) (lf 3506547)) (node (node (lf 121506572230797) (lf 9150593984532266614870) (lf 121506572230797) (lf 121506572230797)) (lf 8412670172896167501956) (lf 1630363545429098570) (lf 8265042148516679974936)) (node (node (lf 161631833481250) (lf 1103473178237517846) (lf 161631833481250) (lf 161631833481250)) (lf 112713566560397) (lf 2040055) (lf 9150620974244193681436)))) (node (node (node (node (lf 548899) (lf 981879284283686956) (lf 548899) (lf 548899)) (node (lf 1450121) (lf 134701180977188) (lf 1450121) (lf 1450121)) (lf 1695947) (lf 2023663)) (node (node (lf 401441) (lf 1116994970222854202) (lf 401441) (lf 401441)) (node (lf 12550856883) (lf 7674638242969750470664) (lf 12550856883) (lf 12550856883)) (lf 53332287332425) (lf 3293511)) (node (node (lf 18143619751945) (lf 8486529204579442917448) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292335) (lf 765694405930991638) (lf 12819292335) (lf 12819292335)) (lf 1603338648727339076) (lf 954865384644313146)) (node (node (lf 1302679) (lf 1053967664647323748) (lf 1302679) (lf 1302679)) (lf 57729796874311) (lf 62129856929895) (lf 9150566928849641881624))) (node (node (node (lf 1409392645) (lf 98963563216948) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438178) (lf 134701986283568) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 123159329734856) (lf 3178761)) (node (node (lf 7748434236364146507923) (lf 1117002666804314176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 5682263784414951669772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14698569931) (lf 3277145)) (node (node (lf 50031738724379) (lf 1026932872743518284) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 93465468403754) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 108203214782563847118798918) (lf 702645109048705048)) (node (node (lf 2886000675) (lf 1103490769484300296) (lf 2886000675) (lf 2886000675)) (lf 114912455614661) (lf 974931) (lf 9150395794262824747036))) (node (node (node (lf 1368199) (lf 8486529193584326639668) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 134704133898320) (lf 97318390243469) (lf 97318390243469)) (lf 48933972254741) (lf 3440925)) (node (node (lf 117108257235077) (lf 1117010363385823296) (lf 117108257235077) (lf 117108257235077)) (node (lf 2039989) (lf 7674521151578461880332) (lf 2039989) (lf 2039989)) (lf 15101288607) (lf 3408231)) (node (node (lf 18143888236557) (lf 9150593983432754987092) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377215173) (lf 108858631192646) (lf 125908377215173) (lf 125908377215173)) (lf 57731273498697) (lf 7896026202248525037592)) (node (node (lf 125906229436579) (lf 1103472078591655956) (lf 125906229436579) (lf 125906229436579)) (lf 1053955576194228418) (lf 1108019663920054450) (lf 954848890426392604))) (node (node (node (lf 112161729912964) (lf 9150503894947532996662) (lf 112161729912964) (lf 112161729912964)) (node (lf 16040452267) (lf 666607518621007880) (lf 16040452267) (lf 16040452267)) (lf 12618104419557713788950) (lf 3522869)) (node (node (lf 1252047979033067543) (lf 136347495825472) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 846779546229620890) (lf 720657310145576980) (lf 846779546229620890) (lf 846779546229620890)) (lf 6913040483) (lf 3408249)) (node (node (lf 121506840682637) (lf 1035945569556414550) (lf 121506840682637) (lf 121506840682637)) (lf 1468229559387750471) (lf 131407546245291) (lf 9150485864056349065240)) (node (node (lf 11745419427) (lf 134700241453078) (lf 11745419427) (lf 11745419427)) (lf 114912724033677) (lf 2023607) (lf 9150395803058917769260)))) (node (node (node (node (lf 1335429) (lf 9150620983040286703660) (lf 1335429) (lf 1335429)) (node (lf 1342130966965346338) (lf 1103489671985922086) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 1958095) (lf 16510730430)) (node (node (lf 1543675923) (lf 963872582355566650) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 7305793433487435923464) (lf 12550824083) (lf 12550824083)) (lf 48933972287513) (lf 3391821)) (node (node (lf 10330573015638421454868) (lf 1035937872975020104) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 4362592289) (lf 891795196571336726) (lf 4362592289) (lf 4362592289)) (lf 125909316706469) (lf 136348502523968)) (node (node (lf 53328528777241) (lf 1117021358502314090) (lf 53328528777241) (lf 53328528777241)) (lf 57729259986953) (lf 16040943823) (lf 9150593950447406153752))) (node (node (node (lf 9463472261) (lf 9150485879449511854132) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1103490773108179006) (lf 1417261) (lf 1417261)) (lf 6107619411) (lf 3178773)) (node (node (lf 46731190542357) (lf 1117004865827602496) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578662) (lf 6272559594774731063308) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101305051) (lf 3473755)) (node (node (lf 102815008792731) (lf 9150639015030982262860) (lf 102815008792731) (lf 102815008792731)) (node (lf 55530505183301) (lf 96764003287088) (lf 55530505183301) (lf 55530505183301)) (lf 135805726941383) (lf 7379472332187444281368)) (node (node (lf 15235063971) (lf 134699302060040) (lf 15235063971) (lf 15235063971)) (lf 114362699792580) (lf 679987) (lf 9150422815860589019164))) (node (node (node (lf 13490004101) (lf 9150620987438333214772) (lf 13490004101) (lf 13490004101)) (node (lf 6936768500368374268044) (lf 134706147213416) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1531270608053633044) (lf 3227943)) (node (node (lf 117110136283269) (lf 119854284357696) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 7010501415318493364236) (lf 34638576050203) (lf 34638576050203)) (lf 1843407) (lf 3441003)) (node (node (lf 1279039888305635340) (lf 1035944470044786772) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 117111747289221) (lf 66528037642341) (lf 954846689523925016)) (node (node (lf 12148056197) (lf 1103486372243030036) (lf 12148056197) (lf 12148056197)) (lf 1679437) (lf 2007221) (lf 9150548916650155622428))) (node (node (node (lf 1433735) (lf 981884781841825846) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 675614716802023432) (lf 1450033) (lf 1450033)) (lf 14430036119) (lf 3359035)) (node (node (lf 6715326495144419672198) (lf 8265096218100487585864) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685107357) (lf 7305793440084505690132) (lf 12685107357) (lf 12685107357)) (lf 15772459235) (lf 3187075)) (node (node (lf 8117414157133615939732) (lf 1008926170815397978) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 127008023060679) (lf 1071986469458690218) (lf 8265096191712208519192)) (node (node (lf 15503581351) (lf 1103489671180615706) (lf 15503581351) (lf 15503581351)) (lf 130305886822541) (lf 2039929) (lf 963864884029161516)))) (node (node (node (node (lf 1597575) (lf 9150404814656219037748) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 1103512761730449446) (lf 102815948431523) (lf 102815948431523)) (lf 62128917192777) (lf 925793)) (node (node (lf 10403094675) (lf 9150611983537613340730) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856916) (lf 7674737322161552801800) (lf 169328347856916) (lf 169328347856916)) (lf 66526963769369) (lf 3424597)) (node (node (lf 10805780631) (lf 1117002666804641864) (lf 10805780631) (lf 10805780631)) (node (lf 13624713411) (lf 909811793030365210) (lf 13624713411) (lf 13624713411)) (lf 9003074083391570215076) (lf 1008922873824018516)) (node (node (lf 88521357631641) (lf 1103466580228128776) (lf 88521357631641) (lf 88521357631641)) (lf 57730333745221) (lf 1076488969238724782) (lf 1035911484695953432))) (node (node (node (lf 11074117765) (lf 954862084565925940) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1103496271069052996) (lf 26941055082509) (lf 26941055082509)) (lf 14295916691) (lf 3227927)) (node (node (lf 83418980732527781374738436) (lf 1026937269984591936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819292327) (lf 7305577262904345001996) (lf 12819292327) (lf 12819292327)) (lf 15101305037) (lf 3514795)) (node (node (lf 120409073868947) (lf 8486466160781729382484) (lf 120409073868947) (lf 120409073868947)) (node (lf 112713432342723) (lf 891820485338775620) (lf 112713432342723) (lf 112713432342723)) (lf 1108016365720846534) (lf 9150359763266782461976)) (node (node (lf 8338730055520019054755) (lf 1103472078054785036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114362699792520) (lf 2007251) (lf 85769423683612))) (node (node (node (lf 42334217805837) (lf 837769593765707830) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 6493884492663606050824) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1098999269653364932) (lf 3195179)) (node (node (lf 7822230218758660702340) (lf 1117015860944044096) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1414162721943142426) (lf 76972793987084) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1761439) (lf 3359091)) (node (node (lf 88521223397517) (lf 981902374027870294) (lf 88521223397517) (lf 88521223397517)) (lf 7822338331541218279556) (lf 13282160193960349040712) (lf 83570400428056)) (node (node (lf 125906229502117) (lf 134700107235348) (lf 125906229502117) (lf 125906229502117)) (lf 1495239061920055308) (lf 8121147447) (lf 9150593952646429409308))) (node (node (node (lf 1695919) (lf 1026920778115612726) (lf 1695919) (lf 1695919)) (node (lf 11879694508) (lf 6493974564656153624584) (lf 11879694508) (lf 11879694508)) (lf 66526426882133) (lf 3506491)) (node (node (lf 7896026205551422750854) (lf 9150539933640156676168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 851282596235411612) (lf 909808494495481876) (lf 851282596235411612) (lf 851282596235411612)) (lf 15504007363) (lf 702645113813434392)) (node (node (lf 10805829787) (lf 9150639022727563657306) (lf 10805829787) (lf 10805829787)) (lf 8486466157489772093574) (lf 15906726117) (lf 9150539907251877609496)) (node (node (lf 8486322024707295297670) (lf 1103489671583268896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8707854109071898132620) (lf 16712122612) (lf 7896107278036934131756))))) (node (node (node (node (node (lf 548869) (lf 9150539918246993887276) (lf 548869) (lf 548869)) (node (lf 1368201) (lf 1103478676735262756) (lf 1368201) (lf 1368201)) (lf 1712335) (lf 1941693)) (node (node (lf 270345) (lf 1116992771199991862) (lf 270345) (lf 270345)) (node (lf 12550840499) (lf 7305658325498614562824) (lf 12550840499) (lf 12550840499)) (lf 66526426882121) (lf 3375425)) (node (node (lf 18143619768329) (lf 9150548940839411433544) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819325111) (lf 7453223278585886048278) (lf 12819325111) (lf 12819325111)) (lf 1876069) (lf 954848891969896476)) (node (node (lf 12819095707) (lf 1117015860944175200) (lf 12819095707) (lf 12819095707)) (lf 57729259987013) (lf 15906480301) (lf 963853890657894424))) (node (node (node (lf 1409359877) (lf 1008905279020466228) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 1103486374122078256) (lf 129205167055019) (lf 129205167055019)) (lf 114912791199944) (lf 3449251)) (node (node (lf 14161207443) (lf 963880277192015936) (lf 14161207443) (lf 14161207443)) (node (lf 12148170901) (lf 74773770731528) (lf 12148170901) (lf 12148170901)) (lf 190221619183642) (lf 3408215)) (node (node (lf 10805780617) (lf 9150566957436944203852) (lf 10805780617) (lf 10805780617)) (node (lf 15235342531) (lf 7010555471708161441828) (lf 15235342531) (lf 15235342531)) (lf 57731273252903) (lf 123154362925152)) (node (node (lf 123156108132504) (lf 1103478674856214536) (lf 123156108132504) (lf 123156108132504)) (lf 57729796874249) (lf 7584210993) (lf 9150359765465805717532))) (node (node (node (lf 7231862348606289805445) (lf 9150566944242804670516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 134703462809670) (lf 97318390292621) (lf 97318390292621)) (lf 8043744303020015894674) (lf 3195163)) (node (node (lf 86321931657349) (lf 1026938369496236096) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499289) (lf 8781316788803793485836) (lf 1499289) (lf 1499289)) (lf 15101288663) (lf 3506533)) (node (node (lf 981886983952621714) (lf 8412724220483030745172) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125908377182403) (lf 1071964470836527172) (lf 125908377182403) (lf 125908377182403)) (lf 9076870067985174806694) (lf 810731503327019032)) (node (node (lf 15369281699) (lf 134699570495500) (lf 15369281699) (lf 15369281699)) (lf 129206375243971) (lf 1859795) (lf 7896161312436369653788))) (node (node (node (lf 112711552966797) (lf 100063074844726) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 5903624711100845686792) (lf 16040468655) (lf 16040468655)) (lf 1761367) (lf 3424565)) (node (node (lf 47832446984211) (lf 1117019159478976576) (lf 47832446984211) (lf 47832446984211)) (node (lf 855787295844221098) (lf 675621314945531924) (lf 855787295844221098) (lf 855787295844221098)) (lf 123709890896033) (lf 3539315)) (node (node (lf 88521223348365) (lf 8486529212276024311894) (lf 88521223348365) (lf 88521223348365)) (lf 1630279) (lf 1630363545429098538) (lf 8412616101106624823320)) (node (node (lf 161635054706722) (lf 1103478675795738646) (lf 161635054706722) (lf 161635054706722)) (lf 130305886871693) (lf 16712130775) (lf 1053928082228723740)))) (node (node (node (node (lf 1161964990027153412) (lf 9150566939844758159404) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 96768164659336) (lf 134701181108260) (lf 96768164659336) (lf 96768164659336)) (lf 16040714443) (lf 16577847487)) (node (node (lf 663585) (lf 918836586081779770) (lf 663585) (lf 663585)) (node (lf 12282388643) (lf 792708307113869320) (lf 12282388643) (lf 12282388643)) (lf 66526963769429) (lf 3342663)) (node (node (lf 48930482233365) (lf 8634103157169387765832) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819292319) (lf 7674638250666331865110) (lf 12819292319) (lf 12819292319)) (lf 1603338648727339044) (lf 963872583899070522)) (node (node (lf 1564831) (lf 9150639028225121796196) (lf 1564831) (lf 1564831)) (lf 44535120453641) (lf 16040943847) (lf 8412724187497681911832))) (node (node (node (lf 2483200005) (lf 1116991671687970868) (lf 2483200005) (lf 2483200005)) (node (lf 1053944579064430763) (lf 134701986414640) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1728595) (lf 3260681)) (node (node (lf 1220629) (lf 954875276826345536) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 5903624713299868942348) (lf 1499191) (lf 1499191)) (lf 14698569883) (lf 3359067)) (node (node (lf 1270046982634954770) (lf 9150611993433217990732) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1613893) (lf 891809489148756016) (lf 1613893) (lf 1613893)) (lf 131407143526599) (lf 8412417942723020161048)) (node (node (lf 11208532131) (lf 1103492968507588616) (lf 11208532131) (lf 11208532131)) (lf 110514274869385) (lf 974899) (lf 819740901605031964))) (node (node (node (lf 1630343) (lf 1026919678603984948) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 1103512764549021776) (lf 103915728511117) (lf 103915728511117)) (lf 1531272257522516036) (lf 3490077)) (node (node (lf 99516339626117) (lf 1026940568519524416) (lf 99516339626117) (lf 99516339626117)) (node (lf 2039961) (lf 675616916899020812) (lf 2039961) (lf 2039961)) (lf 15101255887) (lf 3309929)) (node (node (lf 15944730714125) (lf 8486529211176512684116) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 1071965570348154950) (lf 117111478853765) (lf 117111478853765)) (lf 66528037642343) (lf 819738702581776408)) (node (node (lf 12148121765) (lf 1103473178103300116) (lf 12148121765) (lf 12148121765)) (lf 1053962173398221003) (lf 2040053) (lf 9150539909450900865052))) (node (node (node (lf 112161730035853) (lf 9150539923744552026166) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819226791) (lf 5903633718300100444168) (lf 12819226791) (lf 12819226791)) (lf 103367511405016791359471638) (lf 3359031)) (node (node (lf 1252047979033059346) (lf 918844282663174216) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 855786745484361882) (lf 720657311219318804) (lf 855786745484361882) (lf 855786745484361882)) (lf 7181475939) (lf 3449251)) (node (node (lf 103914386137229) (lf 9150621006130030886998) (lf 103914386137229) (lf 103914386137229)) (lf 127007083520195) (lf 131407411962027) (lf 918817894384107544)) (node (node (lf 12282290339) (lf 134700241584150) (lf 12282290339) (lf 12282290339)) (lf 121510062301325) (lf 16577781975) (lf 819749697698054188)))) (node (node (node (node (lf 1597573) (lf 9150638997438796218412) (lf 1597573) (lf 1597573)) (node (lf 96218878664867) (lf 1103490771497566246) (lf 96218878664867) (lf 96218878664867)) (lf 1712209) (lf 991345)) (node (node (lf 1812111379) (lf 9150548933142830039098) (lf 1812111379) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 7674728314962298044424) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 66526426865689) (lf 3457357)) (node (node (lf 10330573015638421438472) (lf 9150620998433449492552) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1441187619047604256) (lf 909809594007109654) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1099008066820260036) (lf 1117002667811340360)) (node (node (lf 53330676293661) (lf 1103458883646619656) (lf 53330676293661) (lf 53330676293661)) (lf 48933703852101) (lf 16040943791) (lf 8486529178191163850776))) (node (node (node (lf 10000343173) (lf 9150503893848021368884) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 134702925807678) (lf 26941055131685) (lf 26941055131685)) (lf 14430150867) (lf 3195157)) (node (node (lf 46732801155093) (lf 963886874261880896) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578646) (lf 6493920523659648335884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14832853205) (lf 3490139)) (node (node (lf 102814874558611) (lf 1117004865827897420) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042054213) (lf 891817186803892286) (lf 55531042054213) (lf 55531042054213)) (lf 135805726941351) (lf 7822194189957278826520)) (node (node (lf 11476983971) (lf 1103512759717183496) (lf 11476983971) (lf 11476983971)) (lf 936859236700815496) (lf 1666396739890462770) (lf 954848888547180572))) (node (node (node (lf 13490135177) (lf 1053941276368257076) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488486564) (lf 5460866824533992112136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1531272257522401300) (lf 3260711)) (node (node (lf 6641530511650192507012) (lf 1117012562409111616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 32439015923739) (lf 7010528436916257636364) (lf 32439015923739) (lf 32439015923739)) (lf 1843359) (lf 3457387)) (node (node (lf 1279038238836817932) (lf 9150621005030519259220) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 125907840311429) (lf 62129454227529) (lf 963853888912883736)) (node (node (lf 15369412773) (lf 1103489670777962516) (lf 15369412773) (lf 15369412773)) (lf 1495239061920104516) (lf 2023543) (lf 981870488190664732))) (node (node (node (lf 1695879) (lf 9150566945342316298294) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 675614717875765256) (lf 4362477613) (lf 4362477613)) (lf 1108003719927611542) (lf 3391803)) (node (node (lf 7895918115861830975622) (lf 8412670170690432434248) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058221) (lf 882786896731209748) (lf 12685058221) (lf 12685058221)) (lf 15369789635) (lf 3219847)) (node (node (lf 8117414157133615939724) (lf 9150593986731289870426) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 7896134315035445444742) (lf 1071986469458493610) (lf 8412670144302153367576)) (node (node (lf 15503646887) (lf 134700510019610) (lf 15503646887) (lf 15503646887)) (lf 8707854109071898132676) (lf 8121147497) (lf 1053936877918748716)))) (node (node (node (node (lf 1335443) (lf 837768491032854580) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 1103478677137915946) (lf 129204227498147) (lf 129204227498147)) (lf 123709085573325) (lf 925761)) (node (node (lf 12013707411) (lf 9150639005135377612858) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 891787498916200456) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 66526426767385) (lf 3473749)) (node (node (lf 10268893321) (lf 954875278705459276) (lf 10268893321) (lf 10268893321)) (node (lf 14161584323) (lf 882793493800976416) (lf 14161584323) (lf 14161584323)) (lf 1099008066820014244) (lf 1117009264881107028)) (node (node (lf 123705863954589) (lf 1103469878763061256) (lf 123705863954589) (lf 123705863954589)) (lf 48933166948361) (lf 7584211049) (lf 9150620972045170425880))) (node (node (node (lf 13221601413) (lf 9150539922645040398388) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458404) (lf 134703328460868) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14430134467) (lf 3277079)) (node (node (lf 117108257235091) (lf 1053958868151468096) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819292311) (lf 7453151215494289850380) (lf 12819292311) (lf 12819292311)) (lf 15101304989) (lf 3375461)) (node (node (lf 837756402579759250) (lf 8634040113371674230868) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 117111478853827) (lf 909834882774548548) (lf 117111478853827) (lf 117111478853827)) (lf 1108016365720846502) (lf 810731500105793560)) (node (node (lf 1351717) (lf 1103475376589717516) (lf 1351717) (lf 1351717)) (lf 114362699776136) (lf 2007219) (lf 1116978477548437532))) (node (node (node (lf 9887797121271134789636) (lf 9150422830154240180278) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8707709976289488437388) (lf 7305541231908302716936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1098999269653364884) (lf 3440941)) (node (node (lf 7822230220957683957892) (lf 1035953265466703936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105016045559979) (lf 5903633724897170210836) (lf 105016045559979) (lf 105016045559979)) (lf 1008926177661403294) (lf 3391859)) (node (node (lf 103914654638235) (lf 9150566962934502342742) (lf 103914654638235) (lf 103914654638235)) (lf 8412634141899923931268) (lf 13282196222757368004680) (lf 1116976278525181976)) (node (node (lf 125906229436549) (lf 134700107366420) (lf 125906229436549) (lf 125906229436549)) (lf 114912724082885) (lf 7986798679) (lf 1026906484464451612))) (node (node (node (lf 113261375897734) (lf 9150611981338590085174) (lf 113261375897734) (lf 113261375897734)) (node (lf 1466419) (lf 7305631303900850290696) (lf 1466419) (lf 1466419)) (lf 48934106603545) (lf 3522875)) (node (node (lf 1253401) (lf 8265105225299742343240) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 936830092259754004) (lf 1564735) (lf 1564735)) (lf 15504007331) (lf 954846692946640920)) (node (node (lf 10805829783) (lf 1117012562409291866) (lf 10805829783) (lf 10805829783)) (lf 8486466157489704943750) (lf 15906726093) (lf 8265105198911463276568)) (node (node (lf 11879637157) (lf 134700912541728) (lf 11879637157) (lf 11879637157)) (lf 8707854107422429315212) (lf 2007277) (lf 9150485875051465343020))))) (node (node (node (node (node (lf 286739) (lf 963864885774172204) (lf 286739) (lf 286739)) (node (lf 1450149) (lf 1103489671851704356) (lf 1450149) (lf 1450149)) (lf 16040730831) (lf 1810621)) (node (node (lf 401417) (lf 1008908577555349562) (lf 401417) (lf 401417)) (node (lf 12148170915) (lf 7305676339897124077576) (lf 12148170915) (lf 12148170915)) (lf 48934106505241) (lf 3547567)) (node (node (lf 48930482233367) (lf 9150566955237920948296) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819325103) (lf 7453232285785140805654) (lf 12819325103) (lf 12819325103)) (lf 57731139264581) (lf 963856091224653852)) (node (node (lf 1302683) (lf 1035953266137808996) (lf 1302683) (lf 1302683)) (lf 40136939708425) (lf 1067481769849749676) (lf 9150548914451132366872))) (node (node (node (lf 2483101701) (lf 1026919677798383668) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022243) (lf 1103489672657010736) (lf 129205167022243) (lf 129205167022243)) (lf 123159329751244) (lf 3514795)) (node (node (lf 12013756563) (lf 1026930672914726976) (lf 12013756563) (lf 12013756563)) (node (lf 12685058197) (lf 1071931485487693832) (lf 12685058197) (lf 12685058197)) (lf 190221619118106) (lf 3424599)) (node (node (lf 720660063086346376) (lf 9150593979034708475980) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161633475) (lf 90166933520420) (lf 14161633475) (lf 14161633475)) (lf 61029808365607) (lf 1117015861950873696)) (node (node (lf 123156108116120) (lf 1103486371437723656) (lf 123156108116120) (lf 123156108116120)) (lf 57730333745161) (lf 62129856716849) (lf 8412526031313100505116))) (node (node (node (lf 1122439) (lf 1008905280094470196) (lf 1122439) (lf 1122439)) (node (lf 103915460059277) (lf 1103512763877933126) (lf 103915460059277) (lf 103915460059277)) (lf 1744981) (lf 3244315)) (node (node (lf 99516339658901) (lf 1053959967663112256) (lf 99516339658901) (lf 99516339658901)) (node (lf 2039991) (lf 5903633720499123699724) (lf 2039991) (lf 2039991)) (lf 15101288655) (lf 3539301)) (node (node (lf 1286173) (lf 8486511196778003169364) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 936857580050448454) (lf 117111747322053) (lf 117111747322053)) (lf 62129454243941) (lf 9150395792063801491480)) (node (node (lf 99517413499043) (lf 1103464382010146836) (lf 99517413499043) (lf 99517413499043)) (lf 129207314784459) (lf 1859763) (lf 8265096193911231774748))) (node (node (node (lf 94568470126724) (lf 1116992771199598646) (lf 94568470126724) (lf 94568470126724)) (node (lf 11745452199) (lf 7305577260705321746440) (lf 11745452199) (lf 11745452199)) (lf 48934106488855) (lf 3473717)) (node (node (lf 1252030384833749010) (lf 128650377510976) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 855787295844221082) (lf 7305604288900155785236) (lf 855787295844221082) (lf 855787295844221082)) (lf 123709823778976) (lf 3252619)) (node (node (lf 103914654638229) (lf 1026938370301657174) (lf 103914654638229) (lf 103914654638229)) (lf 56630687899719) (lf 1630363545428901930) (lf 8633977029991542095896)) (node (node (lf 161635054829607) (lf 1103489670912180246) (lf 161635054829607) (lf 161635054829607)) (lf 121510062301381) (lf 2023655) (lf 9150638988642703196188)))) (node (node (node (node (lf 1106053) (lf 9150593961442522431532) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 1103512761596231716) (lf 1400875) (lf 1400875)) (lf 1695943) (lf 2023615)) (node (node (lf 663601) (lf 954865383100809274) (lf 663601) (lf 663601)) (node (lf 12282388627) (lf 792708308187611144) (lf 12282388627) (lf 12282388627)) (lf 53332287332377) (lf 3408201)) (node (node (lf 48929945329673) (lf 1026930673720262728) (lf 48929945329673) (lf 48929945329673)) (node (lf 860289795624386718) (lf 882787996242837526) (lf 860289795624386718) (lf 860289795624386718)) (lf 1603336999258325028) (lf 109960223064128)) (node (node (lf 1318945) (lf 1117018059967430756) (lf 1318945) (lf 1318945)) (lf 57730333745223) (lf 131407411994831) (lf 8486511163792654336024))) (node (node (node (lf 4630683653) (lf 7822320306140008218676) (lf 4630683653) (lf 4630683653)) (node (lf 1053944578930204834) (lf 1103512762401538096) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5839167571) (lf 3293449)) (node (node (lf 46732801122323) (lf 1026932871938015296) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307581975) (lf 6051198665889813790732) (lf 34638307581975) (lf 34638307581975)) (lf 14698504347) (lf 3391835)) (node (node (lf 1270064576834265106) (lf 1035940071998275660) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 55530505150531) (lf 891809490222497840) (lf 55530505150531) (lf 55530505150531)) (lf 131407143526567) (lf 702645112269930520)) (node (node (lf 11476967587) (lf 1103496267042521096) (lf 11476967587) (lf 11476967587)) (lf 114912455614601) (lf 811091) (lf 9150404801462079504412))) (node (node (node (lf 1122313) (lf 9150611980239078457396) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 16442523736) (lf 103915460010125) (lf 103915460010125)) (lf 1531272257522515988) (lf 3162407)) (node (node (lf 117108525670533) (lf 1035947767908483136) (lf 117108525670533) (lf 117108525670533)) (node (lf 136351657132184) (lf 693631315408535564) (lf 136351657132184) (lf 136351657132184)) (lf 1843415) (lf 3342697)) (node (node (lf 18143888187405) (lf 1026937270790029396) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571875973) (lf 114356189331536) (lf 125907571875973) (lf 125907571875973)) (lf 62129454243913) (lf 9150404799263056248856)) (node (node (lf 11611185285) (lf 1103475377126588436) (lf 11611185285) (lf 11611185285)) (lf 1053962173263995074) (lf 2007269) (lf 8265105201110486532124))) (node (node (node (lf 918828892453707908) (lf 8486466144289054965814) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040452263) (lf 7305586267904576503816) (lf 16040452263) (lf 16040452263)) (lf 12618104419557713690646) (lf 3408183)) (node (node (lf 100615582834835) (lf 9150503904843137646664) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107381) (lf 7674611227969055965204) (lf 12685107381) (lf 12685107381)) (lf 7181492323) (lf 3506553)) (node (node (lf 6936696433977169445004) (lf 9150639020528540401750) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 118211393167559) (lf 131407411765419) (lf 9150503878454858579992)) (node (node (lf 15503515811) (lf 1103512760656707606) (lf 15503515811) (lf 15503515811)) (lf 130306155323533) (lf 16577781943) (lf 9150404810258172526636)))) (node (node (node (node (lf 1204359) (lf 1116987273641852972) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 134701315194918) (lf 102816082665643) (lf 102816082665643)) (lf 53331750395977) (lf 991329)) (node (node (lf 1812127763) (lf 1008908578629353530) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 882780299661443080) (lf 1482805) (lf 1482805)) (lf 66526963769417) (lf 3375445)) (node (node (lf 84122774184073) (lf 1053952271484534856) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 82470352125974) (lf 1597507) (lf 1597507)) (lf 1099008066820260004) (lf 963886877550231636)) (node (node (lf 4362346521) (lf 1103463281693196296) (lf 4362346521) (lf 4362346521)) (lf 57729796874309) (lf 16040911055) (lf 1026904285441196056))) (node (node (node (lf 13221568645) (lf 8265096207105371308084) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 1103490773510832196) (lf 26941055131661) (lf 26941055131661)) (lf 14698586323) (lf 3162391)) (node (node (lf 46732801187861) (lf 981901273039798336) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512780695877238806) (lf 7010429357724455305228) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 14832853149) (lf 3539291)) (node (node (lf 120407060603027) (lf 8265105231896812109908) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042086981) (lf 7674737355146901635140) (lf 55531042086981) (lf 55531042086981)) (lf 131407143297191) (lf 7895981166252251250712)) (node (node (lf 12013887651) (lf 1103466580496564236) (lf 12013887651) (lf 12013887651)) (lf 936859236700815496) (lf 2023669) (lf 963856087936139292))) (node (node (node (lf 900803497552822404) (lf 9150639001836842729524) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707655931444491223180) (lf 5682227753418909384712) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 117112149942421) (lf 3309863)) (node (node (lf 7822122132367603810436) (lf 1053965465221333056) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1414164371814629418) (lf 7010555458514021908492) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1794263) (lf 3285391)) (node (node (lf 1279039888305586188) (lf 9150639019429028773972) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 125908377182341) (lf 66527500738633) (lf 1035911484024553496)) (node (node (lf 15369281669) (lf 1103490770289606676) (lf 15369281669) (lf 15369281669)) (lf 1495239061920104460) (lf 8121147495) (lf 9150566931048665137180))) (node (node (node (lf 1433759) (lf 1008906379606097974) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 5903651732698609958920) (lf 62126769446957) (lf 62126769446957)) (lf 53332287348821) (lf 3440955)) (node (node (lf 7896026202252887867526) (lf 8634031099575349706824) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058205) (lf 7674737328758622568468) (lf 12685058205) (lf 12685058205)) (lf 15369789603) (lf 3416479)) (node (node (lf 8117414155484147122316) (lf 1026940569324912730) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8486430125394151096454) (lf 1062978719843958954) (lf 8486457120597125791768)) (node (node (lf 127005875298467) (lf 1103472079396962336) (lf 127005875298467) (lf 127005875298467)) (lf 8117504253868195217548) (lf 8121032793) (lf 94565516705836)))) (node (node (node (node (lf 1597587) (lf 954862082686713908) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 1103489672254357546) (lf 129205167038635) (lf 129205167038635)) (lf 123709085573321) (lf 794689)) (node (node (lf 14161191059) (lf 1116994970223247418) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 891787499989942280) (lf 169328347742228) (lf 169328347742228)) (lf 103972048106303450790821912) (lf 3490133)) (node (node (lf 88520954912905) (lf 9150539935839179931724) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235326147) (lf 891800693055733792) (lf 15235326147) (lf 15235326147)) (lf 1892455) (lf 981902375571374166)) (node (node (lf 123705863938201) (lf 1103472077786349576) (lf 123705863938201) (lf 123705863938201)) (lf 57729259970569) (lf 62129856913489) (lf 1053925883205468184))) (node (node (node (lf 11074183301) (lf 963869283820683316) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458380) (lf 134703328591940) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 14430134419) (lf 3293463)) (node (node (lf 99516339626131) (lf 116555749425216) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 7674512144379207122956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832804045) (lf 3391845)) (node (node (lf 981871590655615122) (lf 963886876006727764) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 125907571876035) (lf 936856480538820676) (lf 125907571876035) (lf 125907571876035)) (lf 1071983720075411622) (lf 7379508360984463310872)) (node (node (lf 55528894341157) (lf 1103478675124649996) (lf 55528894341157) (lf 55528894341157)) (lf 1663051) (lf 2023651) (lf 9150485866255372320796))) (node (node (node (lf 95118293049477) (lf 963870381587300406) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 630578720528236552) (lf 11879702699) (lf 11879702699)) (lf 1098995421161226388) (lf 3457325)) (node (node (lf 7822230220957885309060) (lf 125351842578496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105016045559963) (lf 7305586274501646270484) (lf 105016045559963) (lf 105016045559963)) (lf 1843297) (lf 3424627)) (node (node (lf 86322065875085) (lf 8412724221582542372950) (lf 86322065875085) (lf 86322065875085)) (lf 8412670170696942895236) (lf 1925227) (lf 7822320290746845429784)) (node (node (lf 8412526040113556504708) (lf 1103512760522489876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 130306155323595) (lf 7986798647) (lf 9150611967044938924060))) (node (node (node (lf 106505) (lf 1035927977370370102) (lf 106505) (lf 106505)) (node (lf 3691421747) (lf 720650713075810312) (lf 3691421747) (lf 3691421747)) (lf 53332287348809) (lf 3244351)) (node (node (lf 18143619768341) (lf 8412679177889687191624) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244535) (lf 81370840498196) (lf 35738356244535) (lf 35738356244535)) (lf 15772442819) (lf 963853892201398296)) (node (node (lf 12819112095) (lf 9150612004428334268512) (lf 12819112095) (lf 12819112095)) (lf 1646665) (lf 15906726061) (lf 8412679151501408124952)) (node (node (lf 1368229) (lf 134700912672800) (lf 1368229) (lf 1368229)) (lf 8707854109071898083468) (lf 2007261) (lf 9150503889449974857772))))))
set_option maxRecDepth 524288 in
private def p23318 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31a6275850c98cf12e43044c658972116a06fc09b0279036606f801101b1318e21b867098c310dc22d436386420dda1acc359002a0d8a62fc31b06b53176335829898b712d421b845c8b5f1a6435f850b0b5e113222fc43508bd31661a5846298af10d422e4c5586a2146a629c21f171919de34d867698a313cc2b84c4f80aa0ef2626c4f70045312e358869b089d312606784608daf13dc36b4c4785e21822622c19d00f9310e06882aa9883032422e46498ce6192261fc21f0ae530f610f82e498771a543594c3985020b6a61bc1af045530d630782e6986713b42b44c3181a21172617c431095130b6302860707e930ae01e8068985306045f04c2789f215c2612c4bd02f1308e0198068984316141fe4c1f895a2d6a60ec2c501f52fb615780e68bf715ec2fd45338a022fb2296c52d0a66172a354c4330d5211b2373c4c10c110c9619283230b95078e15786e70c7a078a5e5c2af1795306e18f835a98331aec35884a2982f10c42514c15881e0df2609c26304f530462be8576981f13cc28a4bcb8126039c31f862317952f960248be48347138c0d14c0d831a0c3a605c263031a2f825f7c18900922fba604c31f06bd301e31e81e6980b0a0416b4c03897e1172600c40306e92ffe18c835a8c6f1734304463381d218dc3194bfd824a1be25fdc27116fd2fe633e85b497ef00740ef4bf58aee13cc28081de97e70c641be4b158bc61bba57dc4bf0c112b865708101021e2c52570cae102122bea5f8c41106320dda5f1c5d30b9a0b3a5c5c6210cc11be627181a484af100c1be425384ae1814129424f813e19c20b4c03b049e05a403346a98d521b8237bc2b30c5318a42da46f587d601aa376c31906bd05ae0b4816b0c111b9625d81a2863f0c7c18e85ca84a300ec12883f300d51b8e1288bf08dbf19b433046d988620cc422646d789ea008a36ac16503411b3e0268be28d830e8c5c545e58b9a179235dc6ed0dbd1a9e37686a68d271bb436046878dee1a4a33ec6870cf919ae343866a8c871a1c32146b58d761ad2354c6bb0d511a7e35d869e8c9b1aec32646cd8db21b5234ac6d90d291b0e36c86c28c431be431046c98df21b22341c6830d9d1ae635c86cc8d571b5c355400d8dea00322dac6e50b691b8637185b48db71b842da46218db616d2006c6210019145e2e785168557174c15541fb809607ea22ec5d108b90dde026837681f3012407c40fb809203ea02bc04700ad03de02480f681eb012407a45158b9e145228ec5cf0a3914662e785188a37173c28d44638ba2118a22fc5d108bd116e2e8845a88c317442304379809a0de21bdc04d06f50dd60268374970b0c845c24b5580962d525f8c24f0c112fbe1388bd497db13fc01140f3809203ca5f5c3eb08492fa62be860897cf199c32fc6d90cbd17ee279857682e31604304416f82e2181c0b745e58bca17ea079c18b01e52dee2c283f49623149458846e7855e2f72340c4e316f50df6026837c8cff1ae4340465385a62f2c18086530dce19fa5f2c17d00f90ec601b83b097c7100c03e4be1880a01f2365c52b0c8e1b2a36ec04b04c201f2323c6f70dba16d204bc09705a60abc0968bdd0c7718ec323468d8d061a325efcbc317ad2f7604b80e68cc71bdc33146758dee19d2313c6270d3d1abe37b86ae8d331bdc34c4bdb85020a6a5ecc28105b12f5e140829897ab101c03e46738df219ca5c4c0351711198e33182988c631bd431846578b6a195c35e465b8dea196a5e9c03300cd2f46019803502ed2f3e0d581e48c771b9c31d46f382ca2f1a31bc6f30c6d193e379864e8c8b1bd4322463d8c7a1b5c32a46358dea18d232bc6f90db5188e31186568da31bdc3684bcd84d208b25e5c1ab03c52f260508144978f00e403346718ba20d1c25f845a8c5318a433846ef8b9a17ea313c6270ddd2f16095815097871bac5e0c6f70cc52efe2ee836708d12ef60d880228cdb1be43364bbb8862113a5dcc0e305691b7e36f85b48c97192c34dc6ed0d351ab635686f90c9119063138640976f129416c867b8d6a1aec33d4bb58d2e2ece37c86ac976304ac16d462588d20f0435384a30c4a1ac25d7c4a5175b16d435886ed0dbd2eae34b86a38df21a8a5d4c29b0c9619963768664974f10cc2524ba5803a007c2814ba3837209ac1154ba18bc2120c5cfc0e308d52e7613482289737099c1154b998b9e1454301845a972f11e45cac42f08992e4e008801f06b52e4617382eb035e2dd6134822a88e311cc23880aa92630c845ba492f88120c841e84929925224bc2a38553126124be49a8549125d24a6496892b0a9a24a25c7cb8f15420e2c54e4b8f97162a8c1c78a9a971b0bc41754b8b87420e2454f4b89808e047c02b4b878dae18f20d8c1b10366172a5c2c04d08120dd25c1c40b07a12e0640b82f1113d2dfe209807c96fb027c2224b7b880a13760c084dc96f312ec1ff4b778ff20bc44454b7588120f22272c4e50c112dce270860896e3174c0ea851c96df100c02683ab06320dda1d8c0470762015a0e5c1dd0396008a5b6c4c305f218225b5c4c30c112da6135822c96cf06d411445678782159a5b2c6eb0d7f1bdc35f4b638b7616145b0c4bb0c112d7e1e084a896bb107c03e4b5b815204fa5acc4390876008a5abc28305fe0b5a5aac1b504ce07ea13bc27704792d4e20c841b124d) (q (ReplayFast.packedGroup 6 0x1c760158047009a0124537809300e2005c09f81470c6602ea38bcc5b0e2e131458a871b8e36125c38e4d07808e01346838a9b0d822a72695c02b029a02ea16fc071002e057416f813c94b7006c00784b914b5341e04b8047009a01245378d0709c629f407f80ad06fe01d421284bb153a049c23c86fd08c60fac0408a5c9a5317142304d07808e013454e847f090a2c543934beb84722a241038a8295e708445ab4a7b85e604fa533c6a10cd60a7a313c627089929861c7839b1525297e026804716e629ea392c72516720e9c59d4725873a0e7c5a544e1870e0e4c1c88b42812f299c392809715e60e341c98391169e0dfc1c68387072213845f5839316862a7c3048a611a0d138652f84e1167d349e1c98d07810a2c8a64bccb70a212fae57b8a3c96e70e441c9838d169d2bce04b804d15be1c9404b804d09c62bcc0428b1e95e7025c1d3872509c601340428b20953f01d45794a8d8b1a309a04bc04d008e025c5c78a9f009a011c53dcb8f154a01340238b8f07122a8a530c121002e003c153816701a9297e00d800f08b2296e25d835a812f0dfc03a80970849058654f83831531025e0268047012e0584139ca9d152e0e145524161812e0134023816115260e6c54f4161808e0582121c9b1071e26aa0b0c383071e2a6204bc72509c60fac04b820714f6011c64b409794ce1c941f583e906fe2bdc5b982a709c601cc0388017001e09cc52d816114f609ec12182f901aa01cc038804701fa0b14187809714c229fc0a5c08114bd025e026804b0092011c5378a8514fa297453c8a871522052c04b4a61808e0e3c540808114c129ee026804714f5296e03982f104f6296a139c04b008e09ca53dca8f15120e3c5464a5b808e29ec0408a5a96d716343094af78036003c2e885cf06bd2bce1f4842495d317ac6834ae78036003c1af858106b529de2e7858116d51c9653b8b150e4a1c9a56fcadf07460e945a54adf968e0e9c5a447258c2a1c92533cd27009a011c5338adf15ee0e8c57c4adf808e01346938a6700922b7c1bf80751a02138c57c812702120e745798d2d0dfe11e437e8c5b1a562fac0268ae71a522ba2696c047009a299c0248adf15f20424271812715d2006c0078b25098a0d6c69583eb15ce34a60b78d29157534061bf8d009a4f349c1c9839115fd34ae03a8071002e051409f82f317d63092694c14b0df5349e0238d27071e29aa693c04714d134862fc86210dd129de26f8d2106fe01d42148a769a4b13c428b4d238ba62daa53bc41b162a011c53b8aa09a43106c1bf804d1a42348c1d38d01168d348e58a8a77009a2d2a690c3910726106c1bf8d01169d150e5e0829e8a7f150c2df853e9a3f12fc62b4a77892e122c23f871d14ee1c8a1f1c3e302dd2b8e0828ae29a37161403283fe8837106c58a8d1a9a2701c400b813f19e2051253bc5e91a25295e52b8a59029a29da52bc14f0292295a68ec1bf0a21346e30b872888a317842178ccd08a13466275850a977f10bc5df4d178b06182268acb8b0531317662e8c689a270134024843508e9344603881a498d70be46354d0f97820a6a686c1bd04e709cc1064b6b85ee2daa685c0b517b619a434f8ca89a1332745ed4d0780960124182828b057d3416026804b1a0713c42a04d0180ea10a267fc23104560a2c67ec2f105cd06a60d481e499f700cc02b4cf98b1e13e429d4cf787c633d618d83c899e717ac30944ad895a0512678c2f316d533be19485ca99db098412281b5045505860b080de99d7026c0a24baf91c6163447345678ace20e636686b28f9317643d3c6170c2a186446c8743899e2322283c6610cd6188437885070bf11cb63a187a70e5a02d43e447a7816202dc3ba47438e861e9c05988388d5b0a0c0958bae82a71294356815299a7016c6694ce9886a17c42e542578772095c1de4ce788720d72672c3350b5b13b428545ab8b5616b46504ce38666155c2854ce182fe31ea66fc6050c0605d40b9803900d53376278851498bf145c28a804318bd336e14480c3055533662c584ef0ac5335e17c858500ca096266ac33f069e008a669c1570c96114a668c03d00dd333e276850d18bb31743634ccd8d2e332e351846a999302cc6544cc789f216342bc4cc585fa184a661c42109cd330619b8cbf8dc232f634f844c99771a7c3704cb989860fea65bc6c30ccd32d613f80b1053532ce13f829a964b12e462b4ad7847208d456b4ad395a608dc5924cb189da1432657c3c10ac532b627682110ac932ae1e084a2977317845dc4ca9885e11f42274ca78bc2038c23e80b308d62eae5d5844e994b13b41088ca3878215a2650c44f193f0a6c64ec66b0d4119e6366867899371b0c28541b98cea19ba0dbc1b70372172a64cc06b05f201a21b5c52906d5325e041808b14b132560c0807c992710441bd4c91835e08a2489c5570aa6244a487c54d0aa215244874c31897a10d46184c8f89da143a646cb550419322e30a88e6991318744c94c878c3a25f2642c69b0da5320e560810915510ae62bc857d07910ac615885ad057132062e186ee98ff00fc06d4c7d8dde0b3a63dc26900f931e6497893118ef15f42b9463b82fe01f2096c093029a04b431d80e898eb010c0114c738bde172a638c183014203ea637c40f06f50d8e204836298db06141718269061d31ae261806502f1) (ReplayFast.packedGroup 6 0x32f43624d4388623506217895c9a7f25fc30f88e09a7b0cdc5424d3b8252083c17545af866e16ba69cc055077534de2db85b90a7530ce1078c32993f327c22a4c85990a1b1269ac27f171632ca699c2fd056934c62778d2f84fe177c3104c4d8a3a145c1aa8c4c9a5b01dc0d04633993e18ca695c55719c9349e13f81bf0531347e01d806e9a3709fc14c4cef864e33ba4afc47b091a257a689c1bf00b60902688c66b0539341e13f829c9a03103403e4ce9885a113a653ccb7053916ce36286c70cd61a7c14e85b308a5321634f845498a306f414c4c4992fe11dc4b44bfb866e2e525f5c5ed0a751f3e23d87ce976b17a42e54bab8aa6155448c4ba3897e0d4c624467b801e1c5216dc67b05b52e6e5cd861b0c2a252a5cdc9490c2e256246cc8d90c3a18645c7c61f130923665c786170c2a23625c7c8eb0c36236a5b9c4ef14bd2d9e5b386170c3220925b3c8490c3e20b242bc8570c3220a25abc01f002a036a597c6cd18652cb664e844c964302b414d4b1f8c32239a21ec43d00452bde0cd807c95cf1a7c36246278b12189a56fc34919b92b5e0c180a1027d2b4e3758bc10d320a6c2d9844e953f32142274a9183a21472489c5df12252a26240849711e12a1e5be85ca8603008c149843f0b950b7e16f8300950b10c46178bb508991cae05b80b50e552a0e33286b094fb16dc3044a7980ee0692537c4ef17f1297e35d86d30ad1297630e861f108d296e412861b1055260e52d861f0c3a260a52dc8d70c36239a52bc3490a3524563f480b712b1244e35d86d290ab20a430e8854921f19d45ab490b89161234488472794ce11520cac19502a11c96245848d08ee2412390c4810ee11c7e3668cd88e3b122c24688328e37123424787468e33151c62e44238bb2108a38bcad715a512b62e384ac89c31384392470d8ba233a2385c54912251c1e131863a8e0b10bc6534071830e01c2381c4c31a351c062a38c68895f0a1425746ff8af631420dac18703691bf60c38c1e8adb15b45d146fb84ce2d9a372c3cd079610dc18d84608d83104c33fc26b00f918e60df82408c6b16c414c4633816a32a2318c32d18c9189e17e8cf2895f0bbc17244ad85ce0bb41788ba2890713cc2bd851685730ae42b9446d850a0bbc17341e9835607a222fc03f01b9108e217842308f62eaa211c47b085e11b220dc4b908b90fc63cb876d066e1de21f6c5550a9e15644c442df85be2e3a180c2df15461b0455242df96e62b7a128c5470aaa154c48a424d9222243c48541b5815212b20d1c04717f505ae2e5831f02c713f4011415d863230020a5c1b5173504b62be84ff078a15c205dc47d090612244a5402b8a520792007c049001e00ac05d839107262c5a05dc049008e29cc1c78a748173130c0bc4097897e1182049c431089901d632881e480e312bc09f405d8862189a016c4450b95003e0158a5f0056003c03883911a4d003e0158a5f012e0174081802b08ce02b4007802d09c60dfc03a842301261c8424b82cd0e45024e68f8b150e36122c2488726805b138c05d400f8206119c056837f0092011c09386ff01762c9426280930036003c57b802d153e02e4689835a81771c0458a84970e0502e6056804714ae05bc37d40938dfe02b422f86fd0916133c380405d80ba011c0498a7f136200ac1bf80b9154a0e1454b802d029502e60238097015a0124093802b06fe2a841c0841b152e1c0452d84e6812700ac0388a5e8103171422e405d8056011c04b80fd01fe29fc52f84e31a2100b654f8075001e0fac2118c9914b61822015c02d0056013402e8081165a0e9c5974081810e00aa038c4e31a010176040805d00e102061bf804d15be2a7c3924071809a0dfc0388adf0126068c17c8080812701d42728428810301cc13d405d86fe013457b8a45005f0e7c51b402d805601340168b21009a0e9c58f402d810a00ae0268047012e341c0158a9c801b06ac006402b808e01340248a6f06fe01c400d800f020600b4223848b08962a4c1ad8081005e1b94015402f808e01340248a6f020602b40388017024e00bc37f870114f2131409f402b95ce011c02689ab0c12011c026804914de024c0258a8500e2005c074863f0cfe00ac53c813d05be0b4454882af060100ae023804d009229bc04980e90c7218d4318801b001e0d6c1e9802b14ba0fac0338a9b049a023c544402b812600ac096814d00ba02e41688233052e0bea040c37f005a111c00d800f009a011c2258a9306b60f4c573804914de040c04980ad00e600640a384c301762974015808102ba05dc17982f901d208a431c8a870c6201740418bea8103011c0268a5d010229f20aec047009a26ac0ae860881770dfc00d800f06b6013402383eb0d822a6a016c047009a01245378103015a01c400b87170c6629740168a79027e058c0ad81270dfa315c37f402d808e01340248a6f020602b438b863314ba26ac007802d00d2019c2c280bb02d6094438f812b188e1c32128c5851a3e1c640958c470e1505ae026804707da0fc454d8395152502ee3838d1f0e0900be023804d009229bc08180ad14fa049c0a486fa805b011c026804914de040c04980e90c7218d43198a5d015a051c05d802f005a2a4c541816b024e1bf437f84c118ad05ae1288047009a26ac0b54633808e01340248a6f01261c7453c86331a55))) (q (ReplayFast.packedGroup 6 0x6e00d8c810b7a35b425e82f31b9635b4267828b050a09f46b684c902b621d214dc61d11d1056e7008b2d097a13b45c58e070536067c661883502b50a6e6448299053606fc05a873a9913198431085ab106a02d43ae4b8b92ba10bc6aa4b2d928220144ab886d128610cc6f54a9f9166187449a401b902a006a483c817037e2162441cdcd0125056e46a88eb115610c40ad4875991223a2422c80d108a21d448381bf04fe0cd46e74815899e35b2394c7130c3a1ca20adc3350aaa351200dcd6d097a0bcc00d85b70c12161c2f385eb0bc617546df8c871c0e056c41a88e909da205241ac2970c3a2e2a40ac7f910ce23ac47281bf04fe18de32b870082b7178c6df8c871c0e384c2f386370c3a056c47446378bc618dc42c47ff85e60c2409982e68c6f178c2f5888512e2381c31b8129122e379a31bc2f31869056e2768d6d05e612f441688eb11ca151c2c58d45153e0cb419a8129115636ec21083bf07ee056c273401b9ada0bcc00d86371c22381c41a8e130ffe35d46a88ba1060a35cc679826b0456004c08c806b18491ffe3ff88151266220c19b8b2d1a4d1ffe2768a850ffe248c6f0886a906b006c31b8e111ada0bcc25e8e13106a174c6e54857866a23ba41ac835150a215a31bcd6d05e612f42c3863695d3134c707401b962a3844703801b0ba63804702861d1c1604cc5c58ae91c1137ae2768de09717264c40b89711bd622142768b8a9bc317846f04e059c22381c00d85d31c021c4c47488cb09da382c09481331c1238144334e099ada0bcc25e8d7517420c146b98cf304d637fc2734e058d761ac42524e01905a187442c401b85e635b46bb8dbf1b6a006c70283070266382430e87291c0138261798e05060e1c4c7044e13918218744ac4e119b7e321e64388d49aab21d45c58d549c1f31142734e0d8ffa067c6614e0b9ada0bcc1738b7505d60c2400c84d318f538266b681331c01381e2188433128137960668de49c0b15b430942c3858635d2701c15909cd006e09982f30b82111400d8e011ad30c1c6b482e49c03134c03e4dff883a01f26dfc4c91ad92d7e2e48dbe907320e45af4dfd890224e26e7cdcf053137ee2b18839094d058e27d81629bc7176c6f14df989fa07bc2a04df796b237d61a084609be702b419684629be3070c0e980229bdf17bc0fa84fb06da15026f6c055077137ae42c8d27110937a65d98d8a953f0a145c882eb0556083c0568a9e9bcf0b243d14de583a60aaa6f1c27f0c4232fc28386e9053214242fc4de1837e345613f8d149bbf083c2c485648efb125423d877c9bbb1bac6e1c6bf0d3232c46e1844e922f178448b4ddb993a114a6eccda50cc1245e07189169baf178413f86e091db0cdc19a88ec9bab10bc2768cbe9ba709fc31946df8dbe0a6a6e8c69f0125373e65b8c8e922f245c2524dcd95ce323a1eacc3b07a9372e2c386089aef0bcc00e8d769717178413f8b8a8173018405c4dc984fe02d414d4dc788661aee13f85e10d753716094817297ef00fc5fb4dc3815a06f41554a9f953e37062768564848306fc1208be7053d36fe5d183411ae1333e13f81bf199d36f608c811b02e5245e48b846a9b7730bc6dcc8390ac536de0108444950b0f0419b8093150a30ce34e81290d9a30cc17546a788661a9a6dacb7505d600746da46a78d4e2e9a6dac021088a06da6d9c3371a89328613f8431194136c60b981750072036a6bfc0211afd36be2ee842f197d126624c88fa9b5b0d9c5a54dab8bce184a6d4c2fd041e12ba6d3c1d50a3136965d984a49b4703340ee82aa9b4336246cfc03d02ed36760ff85408577052c15d82e4869f0d3c28c4633816a18ca6c9c32d1b25366e20583ca9b330cc45cb4d978aa2238a6c7c5ed1b1d36561b983ba9b2706f428c4d9189e214625f5c37317d5363e1b985408d23188435d86610d221b4c14c8d8d87b208e42b44d8b886212926c4c06b02ed361e2188b5e9b0b004c010835a98e7173c2788c7291fb23f43924d83891a124424a8762951313dc0e2851a91fb123c2498908906f09fc2ed82b290630bcc17382e9052201ca417c9750862252a38ec71d10662124245883c8e3b20c438e8497105d20c64188491106d1c963c9876b09161dea23fc8fd0e4a2a2423f4d7f803a11146b248fd9b0623f46bf407380e635e26c1c9371296121447948fd88f6124447e4d8186ea14fa6bfc90908f2258a23fc94108fe23ea6bec4ef0b161592039c073045535ee6b882e69af30bcc6b880231aef04d45ba4d7585e6357409a82f31aba354409980f49ae7046c6a84d7185220a4c0114d6f89ee06ea42fc5db0bb2217a6b6cb1511b135ae0eb85189ad309ac3094d5185160c142f58d51057d359e20986128adb0b942b685ca9acb173c14884f70b9535662608d589ac717bc0fa84f10a7907de0fb8d618a8214f4208837495bf160456f4d5f8b9e16046784d5d85160c141734ba185160c14172416b8bce05aa353c6b10d4e2e826adc31b079d245e35386b0921b245c2a985591219245e4c58557122d3566064846298c312d46304d5786a2116a6aac80d1a4e21d26a9c4fd0b9535460a582e49a9f12fc030835307fd2dd61758b7505cd2ea61d0839b071e2cda0aac27f01622ea40aa4b6596ca17e26a6c61f0fb5352e27b81c50a2d35262f685ca9a8f0a2c1764d458b5a) (q (ReplayFast.packedGroup 6 0x29c09f4d05886202cc227864b178932561328c9490c71864431428d851e0a342f78d0509e237bc66a8d6b0ec5372e2b986fb0a8909ce27082729b7707fc15f4db589e236062f781f51ac135e627a83450a2930c661888c08a6b14d42e54d778862114a6a0c437087605120e4c4f70392145a68ac17b028932e602080da99170a3c0a24c818192067c0b781b508b930c64558479119508f6108823c86770cec23d8491114930861798740971719ac37885f896bf0d1421c8460960306341734aeb9aa2360216bc21105ad2b8e0c180f492bb25745c5896e95070c6c0114a7f879e13d418d851a94e729cc5758ae314d129ce49e8a7302162c0249ec0ff020229fa480c327079104c6098817302fa02aa47ece071a82250a47bc5ef0ec6172a479c0a50b95211628b85c709ea13dc1558835817e008a400c2870512008a3b1c28d0ec51bd601e86f48ffb1ff4407848b10091d8e14780228e4b1c943af849b11e51c9624a848d0ec5126647e87250932252a161ccdb05560a1c011407380e60b0a2f8c5f1087e0a3c2e547fb89822d6401180c108b91e2e0328cb8813b027404f85ca8f0715fc304477180f206923a5c4c31841105e20b874a8ecf0be4279857f043e15cc3b381390c220ba23b3cd5f09e615fc10f85730aee10341e4831b03a2146a3a5c33109162cfa3a4c57f05f21d0625e86088e6b17cc46c42c385862302039c73508f61cd424a8754801f01cc007473f881e0eea39bc4890ef11cd645a84890ea51cce4ac87a308fa25c2161c8cb08fa1d72039c2f3051635b45d0830519e61ffc13582c2801f006c00780728cf701540934019892212743b8400f9ada12f4179800f0032174426783df0c121cd433d87330ff6127439b4733890a1224399467b8cf61cfc480849d0f051cfe39f8557093a1d04667874a8e7f1864452467b890a122433d4735897a03240cf8c8108c519ee3b487670e9219ec39f4019801e35b426784bd0032067c661841c80330064384c70908f6125439b47099002122439a40198e12006438ac61911691c2623d84950f061e143a0874b0cf7154c6674019891218543bc400f850a006433d800f186119ee6b684cf00321072307c60f092211ec480460f91ee121449e441d8c2a0fbe30c88a9119211e445f433b9146121445a4019850a1ffc1798d6d1bca12f421084e709a600640ac82ab0412070c1de83bb067601346bc43df98c6322a039c01b1ada12f40398b150e12183c2678805097a20246aa84791c1901ce38a801b162a21d46b684cf1ada01cc3c584211c2612f417983df04fa16f42648e010c1221140df83ef1c0e35d40cf817502f204a405684a515060a721efcd6d00e61e2c210867b083a384c25e82f31b7e1ffc00c8dff108a04a41838e0705ca1a041358221094a184c5af85c10b6e16fc2f3860918de0fa41ef83ef065605e40628d788f1735b425e84cf09ce13240cf878b1c0e380468a88350eb92d7e35886651a2a1d1c693874e80330b9c5ba801905d501ce6b684bd00e61724338845b0cf62d7a307c0730b922d7c22d40738c1e01ca6a8c5ed0a791c566b684cf1ada12f42e982f30c12354438a801b1aee139c1f78179018e2c546ba4d77859635b40cf8d510e2a006c6bace131a2a1dac23c87869aa335b425e8421162a139c0cf8d511ae71d7430e87a29aab2014404847d0e7535466b6801b099e1c541658d159c2611f464bc97110631874465478b9286257423e878a8e1f325c14c401b803620c468a8d6d097a172422e80c90be61c3c14582ce81e703cc23a4d4590c61d6407188c699c713b46714d159062006c2e88d6d097a0bcc6df86090b0e30c4645800e90a315242a98850986335b43ff8073060e30c2645c4bd068e10843388463087212f4273816517060fda58fc615163d32262e0845a8033006463d4c8187d2139a5d1c19f09cd20c66b684bd0036174417986090b0e320403985c908ba116c5d1834107d2380c41840739ada12f417987ff05ca0b0c110826b0c26170422d8ba3068201ca161c2c3186132066b684bd0036174417986090b0e1c3c182860f0b9211740648c81059d183e18483071ada12f41798c3100322dd430781590836118c2e083471911183e273860f08423226377867a986312f46ff8ae891a30c641bc48298a962642387c01b11a20a1417980d1055635dc6b685d1097a18242c38de5041220a4026800f068e10841da400f801e18643874b8b8782248a468c01b0e2b0bcc14280d1055635dc6b68c310ba212f430485870836118c21c834707d2134c1ba8209059637c416f87149053070c6fb8df08feb1bac2fc4507886210bc4ad42c3803208aa00dc01b1ada0b0c142828b0fea186445e84c90a0d1fd6161828b050a006c6b687f50c321854432882b09922a1421888d28feb2cb400d4507905223443fa8863037e09fc21885db053219a42838dd0950b13b46f142c39b7e0b0c00d8b8b0c3235b43e487ff05e620ac45f88d311ce1fdc38881bf08622a142768d15116221942678e089717185400d42c3803636fc30c82c31915245e30c86150fed0b0e30a86190f922cb417988d308620b0c6ee85f885870b0c43288d30ba60bcc6b6854911c6179c26782c91b6a23243ad8129122d230e218842f11850b0e6b684cf05852cb630a88578c3222fa0adc33710ad) (ReplayFast.packedGroup 6 0x1c6e2e68787099e1e4a0cdc5cd0ba61c6c0cd8841099e21220cdc49503351c5638a85d10b9a2e6a38ac5cd0ba2133c38a8940899b27bc0c084cc8f6f09c40c08bd48ed713ac32bc6570a151336266807c8337174c2e687470c2a1d12012c19b004a082c0928a2d011627fa3b2c8c10e3b185445f4685873a28fa2a5c087145913461f58358898b0ee41dd83eb1855066e0cd8025136602144ff448b89d634ba224c5cf0b9a174c42780b70fbd0f862e688d88337173446c819f09be133c3db861d0ba2174c41f893e809b174c2e685d10e3a173c3fe81bf12a2242c4bf40258336009402641a3806e1bb2078c5cf0ba21bb2026c5cd0bee013448d84cf0c362422026c5f70926112422580f10b9e17341c7848b074e0134267897e809b124c07e804d015a17fc2dc86010b9a174c2a5855510b226444c280b70fd2067c2738c251c72133426884c500b204a44be842500fa12941f083eb0e9607cc3598a13146e26a440b8d510cbe11cc0d1863913ce2f2c51844938b9e17342e8868481e3173c0788493092212543b485530ec9124e2e785d1092612742ab87748927173c2e888f50aa623e2078c5cf0b9a174424980f10d0b25444ac855511f503c605a80f08927173c2e687990f4615543b540f18b9a174c3a38493106500960cd85cf0b9a174c01280f106de28043428e589403173c2e685d10d5527be02685ff09ce13445ae436f8b9e254c24a836f0f2a26062a68796928f251c24d87768d0b1a14427854710b11e3e24684950f1d1e463e680b50f550dbe4a985530a920dba37bc48d092a1e42355c95112b2151c4aa46858b9e173472c80b50f46127e2a3879886df12543cd40f1809a16e42db85bb06e614ec2a0847504de062c5bf4025833616e42db80f1004a0dcc0f98540804b173401285f7062b239430e8990815f187c4c04025858a17342fb836f0a8e22141b785470b9a174c42c80550bbe03c4162836f09d616f430085cd0ba209fc37b80251342148c4da826b04e21a1417289a70cc2188422488c105fe2242012c0fd06fe0094028862d0d56127c22480af06291bde2db826f04da184a18ac055015a0dbc2a384eb062a09fc2ef837f00aa03c4162836f0a8e13ac07e86010b9a17f431086470cc219bc37b8e1b170e18b402889a104c2099c0ff89a5134609544cf8235102d1bde02a81e10a460abc37b811b13de1a1404289b48d0b17342e9868493df17342e9868514011bde2e685d313de1a161328e47037a346a18ac27f0bbe1bdc323866f056a0384093818f04fe177c2e681e10c4223ac33086851a36343418a436f8b9e17341b78e5d8c3a23821b7c5cf0b9a263a078c19b00aa0dbc2fb80f092a7173c2e8895312db15342a9894c92a7173c2e88905929e15244a9436f86de10141dd40f180aa066c02680ad0b9e17342e885d3120a254442780b70fbe2bdc09380f100f9241602a819b009a02b44828e5d06e6049c2e6896c9cbb11cc482c055120a01362db85bb0092013423a496d95ee1f8c2e685d10ba625b42a38959016e21624b6c5cd0ba2174c4aa80b710a524162db85bb08ea0eec0788be08fc71f8c2a387e88e471ef405b882c833702b42e785b90b6e17342e885d30bee21044a089690e4602d405b87870fa6241402a8e5d033625c42a3896d1cc22bdc1b883bb17aa14ea730c5b90b6e07cc72fc5990a7924162e685cf12d224142aa8970907f258441f819f016e1f4272ece39024e0b14638477f892a1dfa72dc0b50f4539662e685d30f3a02d442947b78ba2174c45a8821016e1eda72bc5ef057d37ee1e08dfa9cab15fc27c85729ca713e4728c58d0ae51b9e2e882f90dcd393e19384ab07a133162c48cc49c9b163429d4e4b8b06076c6924e498c2a1e426abc1d10b06145a64ac4bf1aad104e2098c949c8f083402a82ce9603061c5804e458bce163429e4e1989823862019c03300d5390e59284b91c83010422d4cab886632aa038c57f043e0ba417285c7014e01c42bb4e3f8b02147271ec4c108c138ee1358bd49c7318042ff81729c6f25b43ce847d12a938d6209859a93e309ac11849b988060dea4dbc4bf08c505360a689f1029e26da0a6c14d029226e2719c09d01a938c60db82289c5f128409f4e2d836e2e72715c3ab02b938a603c842486bb00441ae4e2785060b6270fc18b01f138262898e1e86bb007c1ae4ae38762139a341c0a115c5156e01a80da86431024190837c8353148c0d486590d06156a03ac57b1c110036006807482330464712c09901ed388e0c480f89a1f02d46874e21816e32ca70fc04303bd387617782aa9b2b01546ca43298b8a12c41948d9a9c3703a415b4d5588160f22384c7091aa938665ac845a9c2f10fc23a4e158a6e0ee2708c0431505383e1f084269af701246bd80a100453836133807c9c1715fc27981d10a2d382627985728d1f1a643474e0589f230fa701c42f08d12a0608080ff150137de14086209bdf09f431046df84fe1b7c15b4dc1841e370261ec2f1187930fe2bf8c3e9bd70d2c66e474b80ca1d2a661c4bb198531062608c409b470bdc6d14c558b062a421fcc58118a9068e0c681a28393160c0e4427b84ca09ea1fbc3f90c060fda6f3c4b909cd37960c88d049bbb00d402b4dd18bce16643094dcf816e2f6a6e6c2f50c110d6e020835a9ad7184c1358d6905d2)))) (q (q (ReplayFast.packedGroup 6 0x116a079c475013203ca49bc227037506ae13681fa801b06ac00646498256064417f8bc50c92389a41cc3c11072158a48ec57d19e1000e2bd800291e70a0c32348ed837e1afc5e086358c6a1432414c47717f51ed647688f9066624723d4c0b1016a1ed23c7c3770a062e9400980d48f1713ac2ee85b48e1f0a04387477d869238fa3b9c54918b904f60c3813c8e4f0c941ba47218026007406b46dd84da3032367c01d00423614626835e8d1b033405f81628d1701046044689855231fa32dc0b70e4d19661088d7c887b027c21e41db85ea076c1614655813604fa329c09b02f604fa034c03900d10fb62bb825b081a33da00bc01707da19442ab8551130d19461f6898f0a0a0fb4414464f8dae1462322c57f043e0bc412d463f8f9217e231ec0cd000d18ee17a8801055518b628c851d0b8e1814155462b866e142a311c353012d0d3e278834e8a6b0be40b9447186e6119e0fa853e87ab29ec1724377803e005406a436b86d602cc05a87a886d71f2c058883a84cb02ec1328495093624da1b4c04b04de3402169c78f128d099605d826512c50abe2108b7884cb02ec247894084c309843c9877b08ee1e1a131c28b19150986130877d0ee50986246872084bf173c68b42518e4a0e6454e424d87820f546554213816e342422a41e997ce0a620f1c5d31b9904be1a389b681db0bdc62140eb88f62fea074c57f043e15da073c3c71821028e0ec80d3055502462c2878a811b160c0e88d24809309c431d4017849a1c2c128891a80130f0c2be8c26800f0a1470e400586320dd2000cac301d629540008004800713cc28d40018092013c0468abf000600045f04005811a2afc001804f00021b3c55d8aa908ce320c554808d157e000c02780010d9e2aec1c98be100962ac42928009000e0da2000ca5515822ad400b800304ca098412f8ac515622acc2918bcf0cb21a340008abb07260dac002846501fa03d4641400194aa021455680010236005c001847301e900065548c8315822ad41308ab104c62adc1578265158a148c12f8ab3179e193c3158655170e023455f80e901ce1194000805106fe0e7c0ae8ab8805715fc12e40178c5a01ec0f480171562028c55d802b155202440468ac1157e2ad4097826504be03b45628ab30c7e14a40f141e981462aec01584671551005e00b8003011a2b0455f8ab504c22f82097c02b1552005c001812e8147023455f840f014600ac554801700062b0455a812f98162adc36e82af1561028e20780a300562aa4048801f0a6a0994130826304be2b145588ab71566023455f812f1586148c0f48623075e18fc52a8c8317d904be1ba837708ca147c076863d03d100ae316802b158a0994051cac1156900ae3168ac1156a097c1308ab3156204bc328802b0a3e2f3a015c12f0ca218b45608ab504c22ac412f8ab3035600ac31680a1014601ec00f847106f904be0508aab0c5a2b0455a8263156e097c55982d304c22ac40d5807b0122007c32d8645042604bc2af856109420f4455e453989f23912298c5310a72172a316c535011a101455f4535802e000c03e452f8a5e14d20f3ccfd02960bb2002c6590c9e1a343158369000a0142075c0eb155a082c0458ab481d30abc07441e38c4607a2046c089011a2aba001c1e3156a000c1058a5483c7000c52a80eb01162ab2001cac30ca62ac40428aad02fa05ec0bf8aa915562adc15786890d16078c31f8b870006188c31688f30a3e079a0dbc1b704612b060458087155f2ab40758a548ca7081432948f380a202241cf8393157e2ae45b78aba8d1705f40bd8aa917ba2aaa329c1810ca62ab2344cac1190604440be8aac8ca7021452a42b989560ae472741e5831203ea075c20501d6011c7378abf03ca2acc1358c2883cb03ac7378abf008e079403b8bfc83cb2ac42038bd517ca05fc0bd8aa9156e2aac157865281d703ac09283b11cde2afa075cac315622b1455c81e515820e6c10480ea83cb2b0c2d08e6c81d72abc70d81a881d3301c075400b814623ca004c009001603a431e81e4800f1a243458b870c4603a400381e498eb0c7c63a446788ce2b02737c08f1cdb082c55a4d838816393a015c02b1575037e22e8c4101bd1c963928a97071a2cfa392c381070e2a8224cc4990e4a360c24e84970ee539ae24a849b12891ff63fe879295bb0424087811115b939961788e648e471c8c4604e69886636e2733c4c307e9291e5298a450a52286250dc04101b9285650a85230a4a291a50aca1b0a422852078c03d01e139965c6818505c9312e2188c4b094511a61b3843308d1398e1cb8b46995f13bc6574c1d983a049a72dc42f08f6113a72cc4310166113a726c4b918b136e61e08db909452db62c28b6c9c93170c2e3853a87b7016c1ed4e47840a150270dcaaf0a122ae26a9c4b3096135462f384f91c9931362c08c4c852b008400f82949a53160428a46bb88660f0435d86d30ac5343625f83511a520fe25e5c5e71aa52dfe10f82f1145301a412d49ef85ea073412a490b866e16b2484c61d105921462e685d10ba6216472d8958909b1854415484b8c2a1d6a424c3c30ae120fe2a4879a90672144425854d10991c6e30a88c88e2b02240438a288cc71864462419b8cc619ba012c0250e2a066c05a871b091a20cc30a87849067133c724471b8b9a1c6c3fec61b0f45) (q (ReplayFast.packedGroup 6 0x334c273803d07d606d46c24e598e420aaa388c4bd15d1099638882648d831c4436044418e2211025c3c711170d0c063888300956b1c4455a4c0d8e223032209c71108252f263888bc895871c44561467f8e2219fa3dbc7110f6d076e38881da8c9f1c44327463b8e2218ea367c7110d9d10f6388843c82c71c440b1468d8e221a3263ac71118e938463888e1080931c4402448f78e2223da36bc7110dad133638884cc9c331c4470c4e3b8e2238ea5eac71117a92bde3888af6908b1c444224a838e222a0a3fdc7110ff5200638888009bff1c446ff42c38e220b0a3b1c7110ec537c63888df09ae31c446b8416b8e2205aa66ac71119a933863888ce098f71c4463d47078e221c1a622c711188930a63888c2898171c4460541cb8e22072a03ec71100f92d763888b5c80471c440114b598e222d620f1c58503c530fe2998c3e95d31c445744e5194aa24740074e4f8d2e0a0c31046e189da1a7c14185e10dc132fe1418cbe9143228407588a48c6f13ac2ee86369c470a0c55485e10c511fd615e8e228b5f16bc3fa4e45846227c413486129b9713e46e54e4385fa3872713c57d1ca119de0958e590cee389a5fdc58500ca096a597c1f50a710b5627683c108620cdc63f8bfb197e1a7416a8b2e9c632c5448d4db7803a36da2bccd510a7224c42bc4e1d8bce2daa488c5dd09d62fe247dc61511f100ee0378cd10076000a38cc1bf0e31056e47d815b1221386e2e585338e2214ca702c58d1c09383e1838e0d8b2a184a68acd1502f12b061a08946849f2b040b280d5049e036241ac711019a20d2704c09901e9002e00580f48e531ca41554df581a203b42e4845c9bd315fc2b94dcd9b9a0aaa585c2111615377623e8b949b9b172420d4dc589420f22394c5c908c11c4658a87110e51367e0688cd29b0b05cc64c816e9aeb0be4032858504b91c4e1a48abe8e2318643888b150e2535ae1a58abe8e2718543894d65815a118a285c4eb0a8e142a6a6c22705d534f60208d9e9a2f10dc5ad4d098ae215dc1358e30966f09a459b4d0181c6078415b4cf7869234a2678c0a91b11334e2608462975702cc72d43018b9e3594180490d921a26345d589929937016c0004c8b8b023492641c3851cc532065a18b4b07022d3a48dc91b11521854455491b8c32187448d49018b9612ae255840b1201262e470861d131d25de4c5896712ee32ac4954c7f878234f2625c75b117e239c46988b10f7602cc1e08c4a916f185446f426596b21182130c26504c1223621988b68887185444644418b96110c2204535833e12f429a44418882008a62ec88511d60bfc44f4c4d8c3218544584b878b8a2e1a0c0c18109cd2a3e22b8b7c943713bc2c58db888bf117c50d851a951703a42068c3e8b3f167c54785a71545167e2cf85a11515310e2bf8501043a15ca1eac3d505d91cde23d8736827704ec055c443015510a603c842897bf2f7c2fc4afb8ba22bea608c36b0e5e02dc3a248139026205c2a388108827104c3094c0f8c062e8a606c5c9087210ec6f880ec980f0cdc642862a8dcb0ddc372468f886604ac41c43a988f22e5c34783a897b3103467a4a5b85f21ef430e87e892eb0c2c6e8494b98ca118c62788998876035230fcc950b8a0fe22f2c21d0a0206ea0cac2f9099e2f9c60385e51a9a133c5f384d70bca301c52d82f10c3e2264303819512ea02b44a5497592ea2f160958bdb0cc219a4339864d17b20c4c5e2419592ea04ac22380b71b9e19843348bb30c9a065230fc61f180f2f9c2678c070bca236a603cbe70bca186c4754a5d8256373c6f4866094b7133c17a8a5d14b52ff60c98bfc94bb0bd42678a5c97fb123c6824bf3830e0502417c4cf11b106560ca8975105e12924a5cc5712952fb630e894897172e2c5ed4be7899e1cd25f0c34900052f763dd882b01621d6a531c10714c52f3e6118252979307040e78022977b2e4c50d4791886a31923a3cd0917751cc63988791016602c441e47318ef61cc405b8746970f02ac0b14b0385fe389a576caed15022c0a5b7c985091e25625a3c205057d0a7664e829c966f170c2de85c9036d258630b861512c12b9e09e84b0958b029c0a1462588661892561c0bd0196008a2bcc4f90af101c617880708df3060437c400f8a0a003a00dc505003529ee2c28a7a808f011c67040a385ea028a500c4bf1be906ce0d98e0892a7254c50044018802383a025c04b1c192b060b280688ca705643294abf8af6303a55ec4351c85060e0c18bc8957712e42314ab9860e35aa422c2f710892ade25e8c80927b040c49e4019803235d2191c319064611820aecb8502ba0fea33fc5710aee104433f4ab5807e2ef254dc0d501b201046304a9382463772392c4bb09cd0946128872507220e241c18a9484a30944549839d072a2a6a549cb3707462a4a128c25116712ace25d858108420d241fa48f189d6152423d88f095632b9c5ca482989d620a42a38ae70c552abe17f8aa8955b161467848f191e22e52555c3bd17e60eea554c28317712a762188bbb094a02b46e24a9189e20fe253dc34915211b6624886d894ab161462349878ba2319a4b1c30b19e523c664d869c8ec30cdc21780b319a509461288b468ebf06ac5aa82e48af3163461385790afe1bea00cc75f090a00623afc75f09121254478475f8ebe11ec3b04947897e) (ReplayFast.packedGroup 6 0x13c439a87c90c32055441543018c7a155c2ac8e8709e21cd425c894906ae0d141808ac303de179c2678d608603106c59285c116b207bc6b042db89e217b421a8abd0f220d1418042b781922e6466941558fda174413f81550fca1f0439785e709a6133c73187d103c2038c15b866f0d5e132465587d482ab17440aa87390162179c26984cf1cc6201c0f080e30dbd055640c827f0ba2016c16d80b102aa04a425885e709a6133c73181e10dbe038c449812b12b50b6e3cf87510422133c3c282db09921e2240cc27f0ba21db465a85e709a6133c3308e63124219b468047ed91021fb440c886910b61eb41408211099e21c416d84c910e51b962788ea8896312e421b84b1098e1b9231ec92b011a18f447d863d0ab2215a31ec63d17292e4e059800095d7173c2c08b608c7b2bac49581d50e6a24ac57585590b9e364469286030c0a16045c98619122e179c67f8d091a060a1431e8c1a9a1334f46d082a51835340e264814499ff22c466887bb00b60b24645c7bb0eb602cc000804101ad303e0ea8c8a973318140cf8c0f0dea3092575caeb172b17cc48d4aeb925602942ac8b9915d615647494aeb8922156449584f1014a17cc30c88d910ca09fc67f81bd1a3619a434f8aeb172a133c75a4cff897a3644692832d0c0a160464f80ad1b4204a426788c9085e2e5426486971b4a234a5ccce93092213c430c88650f7609fc05b8c9f15d70cb41988d29116124ee06c8000927301ec575492b9c620ca62ab85591d0d0a3e2428491127107de198892a814b0ca405281f7051b384439a41f79896029419481f7038a075c5ac84f112762e620fbc329014a2f9c0fb8c4a814b2f9c2f583290b9e0a34279857b165e120c55f8d571a96075467f828f0b960b140528d031b7533fe2bd84f30b9e3422146c2c1051a2f9c1628d030e6a1354162828d17ce17ac3098d51099209ac0f88d971a8e2f9c162828d19fd365e341826384c60afa681c30519fd097e17c825e99ff185430c88bf11923ab44158d0b1111312e2f986190c2a365c48d45978c3222221a1c3431a510a3616083291ac617ac0fa84f117ce173c39a84d5058a002c2cb828d0c22395a2cbc32909e217ac39a85cf17ce0b140fa8d630b3233fc2cb8d03011a17cc393837506320064147801516ae145469484c90c0618140a28d8918953ade30a8e909d6b22942ac88c89d6701d42fd8eb18b260f22625c6150c32312a227cc110a0e113a757c4d31d190c662788d0306323582756c7570a9a1d6a755c5eb057e07c46a8493b868a24ea754c3511a5138461a58e109d17075474549499cfe252422d4ea796b2116a708cc651cfe252621c86f788763a9224dc6f71292126c3bc4d099d4a384463a831d05163422752c1d7038a008a750cd251a96075c011478d96b21e3273fc5190a3a171473f4e8b8a3218b447bc4f509ee39020fbc4f10bde36441ab834503ee23da49dc4f106ae23da0edce4103b51e36561841a88e300441ab84710f19079e04c809b03cd11c66bc85cf0a2a17142df84708f9f3a841dd47c7869635623dbc7cf0f8d1e3628e851706ae1b5a3c0c7b7024d1dfe745877f12711dde3c0893b09121dda3c0c49508f61e023bac78d091a1dd2751c33d0ff53a86190867e9c6712cc3044ae7881612d23c7c78f1c6512d621b84b515ce026c2584e9f96b2172a74ec5d1086e172a47bc5d116b223da6fec34d077a00d423149459bfa251274dc30b00f93a5e04e82aa9d1f1a0c2364e4181a63a3a1a0c4bf156a117422d834115852ad625f843916b22b0c1a9846291ff13f42e284fb1586117247ac8ff08f623d226dce4108b911c655a846088cf1a0c25643299d1215242a98e9506523a242ab8e3108e2119c2cc84db00f90ca674485490aa60ca474ac61911c525d626989751d190ca61948e890aa61864160882a8287026c0a143299d12154c74c8e890aae17cc48d8e890aa61cd474a82c5052e051c0fa85ef1d2e0ca430c8bdd11a610cc4ba8b2f19fe37644444e978aa60b140fa85ef0c321d6c45f8d0b1d2e222274cc61911913a5674485531d2a3a4274bc975165e33fa74ac7351d12155c2f9891b12ea3a12749c61910553a4630c87ba9bb337645ed4e8f8186008a67fc28b060a0afc26a868301ea0bb400e8cfe9d1b135403e4e8b891211ec3ba4329896617446318c5b1536026c04e84f906513a2630a8e878c32237a742c7111d0713545ae4e8185160bcc6ae8305026f1a0c15f40ab826e02aa6a4c5990b2e01f2233c3710b2e119a14ec42f016e0a74227443d887a352273fc60308b539f604d80d6906f19b441b4cf9981a1172613c4311bb62f6a0f1c4bb03c516462c7859100f910262c78cf90812309a372c6e51b3539ee141821105b52b5e145818b030e079e0f382be86bb2b5c15f426586ba099273cc21114bd39de13f877285b70f04219812b05b612a2736c2f31cd938d60688c0d083537660958dd89aa338d43094afb8afa2bea394cb5908b907662c68d50838f0bd42308729087610e40ec81c7004539d613c807c9ce708541294d51825a0dd46a8417d82fa03e2738c079034139be3608612828b13540a24d159a2a05da5c5c0ad171539b606484c1033e05e427386f519a5388e2758e2297f70be45fd40ed839a03b2731c5411ac20a543934ab789822adc62080c9033e))) (q (ReplayFast.packedGroup 6 0x7bc0dd401b80360bd40e582850be623642f384d316021d166b4807c84632fec6ba8279046112d625a8ae707951c162f9845196c223621adc6150c321f2442b88b10b5e237a1a7c31f067f01041b042b1988a05ca116c5e70e89072e00d808d05821cd426786150e9905ae22b816a80370b242f3801b03aa34942c084f11b4e174c15881cb050a001c2e5831f08ae0d6a0e5c2b10bce006c0ea8d250c0a13c46d380f30be608b45f3831903de08040e5801916562c9c5998235122d072e66d81ca8563179c00d81d509e2369c2e9887106960cfc1a78285000e0ac42e5809d1b7e11121a7c01b0bce13c46d3833f10e2075469286050ba60d3c74b8450867b0cf463245d9885e36ca29fc4850ea9006e16482c10c2a2f9c29f87370bb21c1400d8e868e0b18545f3853f0c32215c432875b11921c143dd45d98e6e17640798e8710ae186443288e711922224276842f0506348229fc7350c2a2f9c2ec85e701e61d3430c88df11ce1d6c46484890bf21bac35f86d10a7d1d362ec80f30992186446f886511ce1d6c44488c911a613b41418489086634823a2c1631d3d1ca60e181d305521ca239cc491093a1de22fbc5c9140217da345c0d119f1189614285d318121a2c0e980068bef0a1c7208623100108be2738260845b052c117822d09fa05522fac30700f917b644688b48a7f0a1417785d3196213b40de800719b6034c0b185cb16b207bc0dd8ddf0a7911460118df108a10cf61a6833d1c822d6420d445183de06ec5b4853c887b180c2e5809d19e1086e0f7821a85630dcc2f68df90879093667485ca83bb231472d88ba81e7185407941558bce397a079c735099e17dc30c87c902aa077415880f3033e12f466184e7082a22c447388c90992234c1268625065a0d946f642b18592077639a82b103ba029471a811485631cd442b84cf0562029439b84510a7e1d343cb878510d21d1229fc87308a21864211c423105511460ee85d30e6e12f43e482b10c32216c29f845111be239c46484ed1ca210bc071888911e61a94235453f8c321d6a228c61910b61f2446f88b1119203ac21780e319990ac639a82b1099e186445f8619014a20ac432875b0847374c46442b183ba055430c85f710ae1d6c26780a510ca0d3c6d181d51192038c158434f8b8e0a1c1448cd51b4d0ac646480a510ca0bdc15580ad017e193c196845083bb0554079834f0a7e0d3c2fa861901e6055405285f303aa236443287bb0eb6239c45f80b303ba238c27784cf119232a421780e30d3a1a5c31084230d9a19b414185210a4a22242b28da90561077630c875b0f7622fc059877d1162174c2788e4b03ba36442f3891700de016c645809d000114fe1a58e8a869f18641a781550e6a12e4397853f034306040d084e68e5f237c2a488e28c8303dc712843b0835113e4b3854912d510d641f8796869f029439a86190eb61eec45f88650e0a1d0a0eec1dd069d0b6e05281158be60b3a079c6151d26185407987350f920b6c0aa8739097237f4708894b10321f741a3833d04fe113c2fb84e71b36063c403872f196619843348bb30c8210d426989771556152402781150f35113e0aa8d39099e3052079c73502aa0b6c0528739097237f4708894b068e0cf422780f31b36201c3e487ec8e5f02b4058841b0f2e1e7c3b68789085a13b43f2444f85b6055439a8e110e7212e46fe894b068e1f246ca84c90fd9086e10d81ba85b7185422782db014a1cd43e587ad0e5e374c26787d0889f215c16d873510e617dc2678e210cd21a7c264844e85b7055439c8c4f10e6215c748827f065a0b6a439c0a50c322192438c1d7069d21be23d842f1bc51cde39b893f092a1e12434cdd3085e2a143cf47e1841239fa3eccc2319191ce60aa87d90e6a38443ec87390e691f763f085490fb91f6630a8619117e20ac3ec84cf0bee186442d87bb1c4202dc334869f1cb62eec264895a90b7029443247d9814a17cc30b85f7173621dc42387d91c4202dc334869f1776396c4b984d712c12066052887b0a9221fa403c4371aa6316c04d8a9a8e73055429f84c90842185405284cf06521fb229fc4b9099e13545ae85991ba209b439c853f0b8a38ac63247ed814a186445888df1056239c43288d3119213b413f84330fcb0f0460c47d5929e11ec4b345d98bb2176c43847c184ae10e463247919a2e2e323c7c5f30eeb18640394751868e0ffa39cc53f0a7a38ac64441a98a1206a2372cc23041910d62e885e9086a315c26d878e8dbf10bc238c4ef078211c231ec95f12890ca62eb832885a70b4c2a4863c82770a4c09d463d9cd61dd22acc34d067a2002079c5ed06e610d40798c568aa30a0c66044b1850e3962238c2831cf10ca62ec85db10dd0c0602d8b9285b717dc05b8c9e82ab2e542a885591d2a05545ca41cb86ae0d1401141ad898203445af8df508ba10ec0e5415582aa023419441558bee055439a863d014a17cc19482db060206b471a82ce835b13c425c82b7188235e469284710b821fec0d68d60860318f419486e50e6a12e42ac8619122e239c45887bb09a613244a4805b079a234c66883c115b1055631e87350ab2155c05285f31d0e0c040aa82cf056e31046bc843b1d410c0627881d51d1634941ab83450c0a0b0c4008e4103de06ec5b4893904590556180863d014a155c2ac8e870dca) (q (ReplayFast.packedGroup 6 0x25c21ddc07d16ba0dc41dd480192b225f4441898e8fe72dbc3d147f1866e2562386c7e912b225f444f87a317fa26122ecc959110a263c44f897d1322264c270c5df05a9094e3d087870f321dbc2ec877a836f094c12e857f036d07de0fb894e874320442aa8816871b2d341c68aa6873b0d64386439789ce101421242df95da042c0828ae484e70b7c5ff839d072e0e9c1cd83a11529058613984e114c205821ccc42b06b20e621d1c3a302020004578823715dd0e8e5658b09046e2c321cec39707460e741ca8aa287472a641d18b408a33007c1af43a58a3218b427b84f510690e667188397874a1fc41cb839915491fc6550839f169d1fb65408a748fbb194c32a8e2909cd1f462e484391c820aaa3e5c42b05bd1f0625f83fc882f2d4c49a8959082e261238ec7f51d1d1c6e29985728e1b094471843a596862cfc1d28a968db301041af46d58a6e324a307c60f12de255c23c891881af007c00a80d6849b174c05682a5049911062e9828508811ab62c586ca82c313840b0459f8b3e2a9a1c6c38d16a10cae2e3832a8d0f0cd46428ce488331f344a8889110da250c27685e11c0e1ab21d4c54f08320cc41d446478a8e13ac60345ed8dae1d8c38643b58842313a08fc347076a19c436a812f16c6047a211c0c90fa10ed61a387c08037006c3ac435184de184a190c4ef1bed006e00d8b1e85c3173c3a0428f917e22a445886d911a5006e5f386190035047e2108cc30de6047c264842307ed07762e189f105c2184a08ac095001903ee2c08adf06922acc21082af06422f4c1da40df851e23d200dc1dd01f6176c079801b0c2a20ac45f87bb0e362f0c710401b8e6a12e400d811501f6176c07985f30bda037c1a886150f8a245c48d84c910561eec45888d3090a016c1e085f90dd62f043438cb31be60f621a8c58106a232545448ab481bf006c07d8735022a17b425c85cf0be6160c0e8861f0c2a1f1448d8c4709921eec45888d309aa12144448a7f02560f0406f8b1a8bdb12e41a58c5918ca02f473f84391d49108e49783b48677230c2f64115822a0776164801a822b045407d8423104e1ee445d833b016e19a434f81dc8847045430a882b09da22fc43788c88677209c3dc8e211175045639a86150972176c07981150836118c216832d0676237c2768656867709fc4154115815a0cec46f84ed0b5a0cb408a433b8d8e19ac659882a822b02b425c845b085a34d441540fb80360b24079801b0e6a045438e87cb0bb603ec19d85f90dd61f742c08d5f0846132434c8bc10bb6230c32384e909de1fb4049832d0c2a146c628882a8fdb208c46782990fc306f469247dd8e6a006c08a87cb01e61c7407d85db067617e4375869909920cec2f988c30c2a113448d8331116103ee38e85db01f61c6c05686eb17821a646598e5b10411c7638e87cb8fc219ee1798ab6822b006c164801b0e6a045433d8447033e176c07980fb067617e437586bf0d321f2c6358e311a561fc23e5c4470fba3394450467b815a031c2ed80f30e3619ec375471b8bf211ec38d467b978232cc426411580360b24079801b0e6a1fb42ed80fb0cf61f2c08a84851c6104562ed87ed01f619ec2fc86eb0d7e2f0408a8cd3065a16b43f8c76d104d19ee0cf8c6b0fa20cec5b2867a8fa3067c25e82f902f2017c6358c4119ce334a33dc7d1117503ee25e819f0cf631c40b9816f1986062c64c801101f51fb6064871c8fc312f40cf8c41019205e40b98cd318e20d5c1a8812716b2072401947dd917623144538d99115d1f464568ce311451b5625c812f18c619c41a384210872060427386d517060fda3e5c8210fe6333c46247698e721da200dc7a90c32006a345c4c10d15006e00d84890f89108e13f84228f8b17cc30a882f11911ea630c884a8b5f22fc2d788b08ea70d14400472b8e561ea43a947b1819e030436b477d8e062a0c04847598c3218544324757974a2ed21b5cc1106d61de239ec5f30a7f1d0446c44238506207200dcbe70035045645d87f11a4e207a00dc53f00360ca4211811501e617e430c86e90d460ca445e8d45118e10bc235453f88460454431885501e6176c13f85f90dd618643ac44238c32108a237c5830a2e171c237451d83aa1df2211c61510ca17cc211801b059d108e30a88c901e6217c2fc86e90dd61a6430a8115084622fc2178e5b015a238c3ad84ef175623cc444851d000e14fc0ea88de8a3b0bdc17787b08847185445f842f08461d5c698873c88df368c4224115963e185430c88650f8a03cc08a83290bf21ba435186150c3217cc28e891b11c61d6c23788c88a3b17cc28e88d88f8b185430c886501e604543e2446f81c60d9c23747c5865217e437486a30dd61afc30a86190e6a1f1419685ad11bd1f16632842d0c2a18643ad8b9f11911f062108c651b0630b228ec34b0fc21f02205c3f911ee34320edc5831af2072428e835703b50c0e1818ad68573102c15c47b7897a2e8a3d6c31d151d0d0e27a834285c30b8459b479f887228021f6c3ed0ae51b3e03b8ab8864f004c36742b9864e0ae206fcd4101bd1e262bf8b7e8eef1ddc71b4759917a343c3ac4115803604523b6c6190c2a237c4768916891b185474944818f6e123424087c48a7f13b429f47558c2e235a29fc42f1bde370a24ec49d0a7d006e164801a8e9b0cac2e085408397) (ReplayFast.packedGroup 6 0x205c3f4897d1cf6227a3a9c5d3106a02040d0858718ce0bbc03182cb0ea618743de88e911ca22cc46588d5111613b42c5868e8277001c09d8df0815f34fc2a380af11c9127e24f879c8343316c25c808105920b2c463801708362aec1a6881d0b8a12ac0d0872909aa220c3e788630aed231e03182cb059235cc160806d05920b2c03188c7126a23ac3cb88170fd2064402d8ad102fa2b32463c4b900da231c4678729000d233e03182cb119e0aac56288c4919f12e439448c780c60b2c1778bf3118b18743fc87bd11662354445812b00b62b3a3a9c2cb00c63972040c1d50c5a1d4c0ea82ab0c0a181c0408516916f1ffc10b8b5d15d1123e4a8848f12fd22d6741822e91473544187c4d5061d2206487866e90ff1324453487b8ff21ef443388e91166232c46a805b01c60f0456443f18b0e0fc2129c35900322bd454b82530216040458e817d161d21e65b48bcd0c25138625e84cf0992097c3da84e090ef187403944e18bb221dc30e8867111623a447288b31196235427088c08bb324d42ec897090ef25444968979131a26246a18a1a89bb1dc426e4835859623623e8c4c911b11eee00382850ba6228a39ecb8f11d51c161148b9d1c1919de25e88d889ff1fa444f87a309fe23aa323cc5d0e6619da31dc61d0aeb238403988e51166191c46045598c3a1fa444f87a309ff2214324897c8733069c1cc44098ae615d427f83c887331e4c1308a7283df205c30e87f880c707bc160801b0732163462184f90bce15fc17a81cd0ba61024096853904020974031863b013a008a204c1ef0582006c2bf83990bce3814025c539081215e42c68e5509b2012a1ccc5d303de0b0400d857f05ea1c140f782c10ba6006c2bf82f50e7a07bc160801b039a0e642ac86758f1200e432245598e6a133c2ac874303de0b042e9801b0afe0bd471983990f760734034825b041e1f6433a455983de0b0400d857f05ea17cc2e983f198ce23621cccbe7106a15640f781cd05ea0aac14482c90f760b042f987d104160fc41308399077a0ee4201842687e3171c00d84c907e2215e2bf8a290aee15cc00a8eb0906b15640f781cd05ea0aac14482c90f760b0400d857f0fa2082c615825b17ce0fc607b85c30f960fc43ecc61906511f2e7388ce108250fc616f83f08ab307bc2ac887f0e6915660f781cd05820bd4155801b0afe156471885c711021f441058dcd0f951f460f782c1003615fc17a81cd04ba1f6443b47bb83de0b0400d81cd090507be16081ef03aa1dd6241801a8ceb18fc37586750c2a18643ac859711a61eec1418bb0805b0c7c016476b8c1635542b8475b82c238c23a1c6150c3222fc23d88c88e5f0cdc3b545978c2a165a2d7c5e70b1a13e429e858d0bce1b74309448990f6153443c43298e5e154c2a688dc83df0b240f78735099e09a630a86190eb6122446441ef8e6a132416085af003609a4194828505de174c2f384f9115e07bc3e885ca86530b041648619099e0ca430a87c50eb21d6c469872f0866038c31f8ccb0dd109a616084cf09923a2400d87430bce163427c8dab09aa0c3c36e82690a8a31e466347438c321d0c30a88888e870ca430a886511a6238c39788c9050610cc2758d208df7179c2c686fa8b5f0b0400d85f3106a0b2439a8e890e86237c00d86150f9218642d7872f099215e23a1c01b0be615f46918743099e1dd23a1c6150036157c42b86190f761d6c3a185490e5e2ebc2f386fa8e8718fc375869917561d0a41ac2c911b220d43c7c4cf0f1d20d646c85d305de22f47448835000e22bc46748359d1222dc2e982ef11b222f446780cd819a02fc29982a9050a174c2f3858d116a20d245bc5d305de236445e82c9118e001c45788df0c32231445b48c791b2132474485d311b20b2406b8285118e235c46fc6190c2a1d6c24a88be91af174c17788bd119f186446248c78bce13e42678a86918b18543e4872f0b5d22f62be8b60917713fc2f3858d116b0c9429d415183220542457c1ff0a7106660cc81910fb522b61a38d9e91532eec22a83371249229e5ba88a10ca9228e66d80d30fa2386a0c2c2eb030a19520c9c75d03261ef2450c07704560612446c0410072208227ec20b179d086e27e821a9107180c302845d0b920aaa37dc4f918ee1bec29e418585ca06141754835906a07be27c81ee8e6f1cdc399488186c62fc42b8487f8972071a43bc57f13dd21ce03d81fa80570bd401548718dea139461243e987d2161a0f7c1ef126d21be60081608cef227c3f488850f46256433b897c8fdb1e644a8897911361f7c6f288e08f2f1e5c3d142df85be1fb45354417882e0cc459f486988f21f320d0c3b10341218e1118b5c90b7034c40e484b81a63a9a3a9c3570ea520fe0ea84829053226c1088810904f01ac68a47b580e61d3630e873283ef1ed40fb4231839a08c2195c5c906550e562e98be8871713ec3a6433387162ea41998b4107122cea1c5cc8119062cfc1c58b3886670e541c18b4886630ccc1988950904724144ac433186620cd4496433386660cd448f4821884215f45bc41938326064446d481f8a8e1e8a40ecb5906791e5e44280e312e11e162b0890c8ef318743ae43f18c2a0fc43c2879b0ef223c43cb47938f0e1e4c3bd87990f3a1dbc41487a28ec3205c3b087a2900f0db47244761926a25643f4898f0ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x18c0208e310326005c637861d067d064e3ae88cb090e064a19fc797132225c41b38b128343304c309419391c21d7443388e51196222c46a85df09d6038c1b382830d5101060d0802b08161474164806309ae133c24c80410f7a1d7444581931182341446a41a191b200ac28e82c9081600642c082c100c6174c5b082a7099231bc19f8af903422394465836711550cfe0d0833d8f7a1d7405988c085d71cfc5554273869639fa0adc33102b509963f8893483f70a0c31b41db931a263c4c48d7d105226320e4c87d131a226c5798810836f0d64718847f0856105a0ccc5770ae216546484143828618743e741979d660c6c2fd4191883623620acceb10aed04664b487990fda11f44a841138e42229a07fc43f0ead010630e870c80570b2c46c84cf106a03fc015804101a20a9415480ad05ee0b2416580630ba61d04089846f0afe06441f88159099204620acc4bd116e0bac1728159060e22d208cc1190c3a24d43d1897112fa25644c983c1195230cc63f41138992044a08cc951125a25a43cc898d131225e41e08ca909de1a7434b86cd176615a469d8d868227018c165802b0082034408c82c1015a0b241f8874d0c3a1e8c3cb898f12b222a43508643032e044a08cc4c90056010415483a5065a034424182c1023202b416482cb00c6356c3da81b70c3a1d7447288b311aa23a40cc8068836f24d44c88797102e25f44ac899308aa0f04277869d160a1a543668d8c83331a741e0871e81ff0b2c46c84c900c60b2c07f82c10ba600ac17b87410afe0b2402080ad01a20aa423783f10e9a18742ec40ff8596236426480fe81ef21b44a1894112aa254444880f71c0e0a0c48840ff80c60b2c015804101a20b0405682c901fe18ec49a8885132225c444f898f12b21ccc2ef84eb085e154207fc063059600ac02080d105820aa424180ff0c3a24d4442899112e2205c44f897d12b2264c2ef86de81ff1fe443388e51166222c19d88d511d2177c23840f790da255c4028af3112101a64658ca91181010601582f705820b2416580630082073423782ab051203dc0cc868b04c21e4c39e8069015e136458b8aff034a03fc591406980c60b0416582c9033200ac17b8041039a0aac144868b04c209f42378d3f00d203dc39e80af162e2bfc07f84dd1645066601582f70082073400382c105920b2c03185d30e8215fc71a84e0808320d4264804080d31d3c3b7879d0f0e1dec2ef84eb085e3302020c2cb11b200ac02082f7000e174c3a081d50b0e0a143ff806900db0c1c0fd4069850a1ffc257822503f5010601582f7097a01040e181d503a60824413801f04ca0d8412b8e3110de09ca020c02b05ee12f41558289028a34546c481731b4200cc00a83a51b3e095c1bc8681073900ae16588d909920b2c46c8199058200ac15280ad00da0bd40e682c90596018c2e9804100d212c406b8191067e2df428185cb036e1d7c0e4820b04ad072610680351cfa30d20dbc55907e101a625c802b00da073416481b70392216c03484e709aa134c5ae8e751ce5072616481b709720e5a0dbcd2d1ce23a32020c2c100da066401582a505ea073416485830392355c0ed8b710b7e01040db8e7d1ad20b9c18481fb89a601f20ccc2c1005601b417a81cd05920b2c03185d311b219d405684ff090615fc633863a805701b417a81cd05820b241658063000e0aac2e382870512355c07b8199099200ac0ee8c5b073100ae03682f5039a0aac160819909920b2414480f70b8e355c165806318b60e641058c2300550666165806d039a001c16082f505560a1c2e18199036e23620eec1dd09f906de72284fd0356083413c88a2835707ec0d5835083330b2c03681cd000e018c16082c905ea0aac14480f70b8e170c2e485d30afe215c5aa8219036e23642e18c670c8e06643bc41b78dca06da0ccc20b0f9621dc5394191802e38c41ac801906622d0a023c1851ce2194c1738707008e083209fc2ef050a001c5c881c3114208240e982c90e3a0b2c0318c5b027e064413287fc832304a416482cb0582018c09f801f079e21ec13281a703320cf422c819100b61ebc3e987db0d4e1f5a22cc92710d6248c3538924867b1fbc404880d0d4e203a132cb5909720cf41324191800229640808ac682871fe43de88671166232c44588d51cf623a2040cbf915e501b61658063059202040a180ad00da35cc0c883f18aea23aa036c0810592050c15482cb00c601b42418d730603018c16582c102320a9415382c90fa2035c39083cf10f6229c0d0c61d0c8d050e03182cb00da020416481a11ae6050c0c8c61d0fd206443b041a180c60b2c1648d7303aa18b4196800709060b2c0318081058201b416481430c3a264c442899112e22564399889f09de177c2178cbe82871fe43de88b306022302040c2cb0ba60204153814307e20b2c04080d301860a9415382a90ba6127c36b864f08b2115c1a585cb11b213240d0449f80c60b2c0a180810582046403682c91d160d1425a87cf1ab61de430e887a82870b2c46c84c90582020415384b90552120c06982a500da0b24165806302860614113881d0f7606863ee8c34828702b40a184ff118a127c0d086498a8e187447241a18fbe238443e89790c92226a040c83509920b2c1608081106a06842e9858718ce0bbc03187530f9f264c49a888512e2) (q (ReplayFast.packedGroup 6 0x34c061822d0042070c10d8185044e08845e584571b2223642698c6707a22c042c38dff00ce0fda003c02b0bce010414282ef0ba6001c38e81c3039a22bc0ff8b9100e601a409a8df118ea0c94677838a80e7010400381d3038600ac22084fb027501a6020800700c6082438e806900e6069c1308a730ff901ce03180690082001c0ea85d30056179c14282ef039a22bc5c881c311422d6c2e584e9041206f42698d69131601cc5ae8097065a0ef204bc50f074a1ccc400899280e70104003820903aa00ac2f382850ba61894393875a80d301041778007039a0a1401588af1722070c4508b5b1806010400381d5039a347c09f40418596236426782cb0081012e2c68e551b560864187404180822362023c629155d01060208047098600ac17b84d30992012c03485c70512051415881f302a9012e031804700820bdc2e982c1117a0b243458e130056303c6b98d4300d20aac0de8209131601cc02586bd0d2e323c6ee896e80e70cb419a8e3108420ef2034c063059200ac0238c0f00820b0417b85d3117a1a2c70980ad1316350c6b985e70d1a012c34b824d0e9a01a2025c3cf0cda012c30e8867119623a42f0828309da1882025cc5d110a2aa44b8404791b2010417b802b0582134c25e80470b8e0a241528d030562166407f404780c6012c0238041058212f412f82c901da13244c580730c3a227c44289710e66264c4ac8265050617846ea407390ce22cc465888b11aa23a403988c10bc20b52025c02b0582010417b85d30e8212f42d7858703aa36440258289054a340c6d0404b808200ac16082f70ba61d042d78587035a07546c884f10bce368c21e84c90059010602088d8808f00ac2f3857f0095010602082a104fa0b04164802b00c6174c2648047181e22f46b980ab1c26191c08c8d430c3a1ef443388cb11d217840578cc8808f00ac160804109920b2415182a5050e171c0318097008e15e40ee80b30c8e046406384d501fe16641dd40ff8bce36ac07cc6dd0a79031e0ad8e310aaa094a059c04101570a8415182a51b99025e01582c10992018c046883f0285010646c84c900c60b040158041115e0b240ea81cd008e35cc1cc80b280831324031809700560b040f186fb059235cc02080ab0167384c32381191a86187443388cb11160cf447486e100d102be2768cba81570b0401585e717e6025c0f186fb10f212ec1648e1f0156118c4a3884b0b8a072a055c02b0ba60d4c05580c302d502ae22e8b8703962d6204bc4c900c600ac16082c90082011c2e980970bce0bd415580ab0e42391427e80d7069e02b4269864716fa02bc1dc83bd0a5a14c43098c0b041902be08c83cb02b638c400c8b3d0aaa0e5c4ae8687083102ae2e9802b0582018c02382f509a6336c0518163045a072c10a8e8c812f179c2bf84f912022a32023c5af0992050a020c02b0bce0b2403185d3011a20fc6928c0f09e236443028d730b96334418f82ab060212d43d6402b85960b04417802b0ba6011c5b68041008e02ac03180af0056003c4c540478082011c2e982ef0739011e46c82c9008e02bc020828505de025c2648112812f02ac0238063015e010400381bd012e238447288eb074a1c0204bc2ef050a001c5c881290c3a1fa43d1897112b202cc0a8864b1991011e46c80af00820a141778047038621fc05580af008e074c02081c3103a005c71882ef050a2e446388b590ba600ac5b082c900c61e7c04b8209040e140c1bc83f307d2172c19f80c705ca18341c6859f0c3a168c3fc83a30eb9031e61b8d2d04d60b7c1c6879d0b161e82023c0410992001c01582c9050a0bbc0c288a716aa088402380c7061237fc39240c7850a0bbc2368b010ca902be2e9802b00820bbc45e88d881570104177802b15d62362020c82f0156010417b802b00c6174c07c80c7039a08c4164858500ca35d40098b6104161cf41308845015e03de552807f15b5031e160806301f2010405580f7018e064c05687d11c2635cc07f8d43079e04c430e886706a223920c9c04114ee00aa07fc8e1039219e40ed40f791b2018c07c82c9005601046b982f701562bac07f82ab037a132407b8d4307e20f3c098861d10ce23940fd88ca8263264462e88851c4625c207fc0ab0056010417b8aeb0ba62d8416484c300c603e413e85c3050e0a242648e1f10f2345407b8d4307e201841f283f300460cac1b283cf02621ccc07f41318c3a219c47288e90bbe13ac2a386ac81ff205c3cb8b0b132503e6015804109860bdc1ca40ab8056010426182f70ba6034460681ad0f3e17dc31182c31be202ac5f480fe8157018c0158041058206b40688c0d0c460bdc3cf82c3098617dc6f88131115a38c432882c906f203e415380ab032503de07b88c087e3238444d898912a221f40e4898d1a86177c1418a6e879f222c30e889e874b1b1434f861d0eba0cf403441a184f606820c9c61d03250e76015858508a10e5e47487e7113a25ec4ab8de50f410106417804103aa0b241608063072e00ac0208399897e1ca2153c99112e2317419f83670fea2cd2020c8d9099e010415382c90582018c1cbc8d90992191c08c861d0eba219c472888b1182230c19e835180d2177c2758e4e854f20bc01585d306a204bc15388d9117a047a1a8c7d1008238c403182c90582064c1a8861d0e790d4616082c90c82) (ReplayFast.packedGroup 6 0xbe42618c6b050e05d2072c0e503aa0312072c0ab003615f40728735068e04bc157816d130d039607287350f1e0312072c735003615f405580e501ee174406489b70cf621c207bc0c50e6a0394210815081cb1cd4055819f0e4902e62e882210172139438180911a9e0f1c3fd81c10a02044a05cc22105f231ac05c80c10ff62f2410e8bfa818b001c2f982cf015604ec03282f90e6a006c261819f018a31ac0ba809b0a660394210804b01ed039617c857d0e0602443be83c701c906be6228e750432335a07bc70b01ed04ee2f9800702760b3a0cdc1df035e2fd209dc16b0e6a02ac0ee828f1c62155c00386150f9217e43758699033623b409d428f8e6a02ac0cf8cc285130f1401140f781ee08241058d7481ef019407b413b901604ec40140b9819e02e2143c09b1971031606280b8850b02646d84283865a2aea127c007091907862be80b3109103960e081128157001c00d85f30a0a02ac2a985490c32123446c88e3009607840df891681571d64246827f01ca006c2be855f0be602ac75b86150c32236425d824f0ba22bec6238917037e1dcc4718baf1ca60b746d540ab8eb2123413f85db003603942f98eb70c2a186446c84c911a6093c3d38afb08660bec05588e309d61e2c32b866b065a32cc05689b6849f17cc46c86190c2a22fc12781b684e7108425d834718ca2aec2738d830de60fda0cdc843027620ea072c505000e039209dc33502750396626861901ca154c06981bd0336078607988650652346c29c8e1d0cc2078417e8836833703942a9882a81cb3adc42685f311b2034c0de861500361d643e4827f1a361dcc0cd866711c61b0c32f804b1c3a133c28887f705fa232419c832f1a260acc15a80e50019034e07f80d31d11098e26a80b319e6134c74d4253866e114a069c0070be6098c129827311b2034c2f58303060a33cc2e8828b09920a0c20d85cb0caa12b2141c305051610ec1ea827b84d63aba139c0d30bd617cc7078eaf11b1098e30c80d30be6165c30a882b11b23adc3d384c911a610cc6ec82c517b9094e07f80d3014a17cc46c835b049f133c3a1424d894224c2025ce050095034e39a80d30036179c2d781939c1e3aba069cc4d01fe1f640c9861901a5064e00385d709d618643ac8eb70c2a20ac13f824d165a1e9c26488d3086616d432b866b065a064a126ce21196e18aa118c0a5091108b602a8424818f179c06342298b8a0ae2110c4391581086e25e82b083cf0a4c0f342158bd63a02103c039049d07ee10082be83df06fc73b40e981d22a2c1e441e3996e34720e5c29519dd06ee30a836a81ff035c046877501ae03fc0dd85ef09e2173c0fa8d91063217c40e541d58be618643e28485123503fe3ba80d70bde13c407f8d9103ea358c2a083ad04f6083207fc1d50eea035c2f78131027e07d46c8831909ae03fa0edc2f31741074e17c858305c1070e2e7857b1841035e39a80d704e6133c3a18483099e1dd426a80070262173c31f86e903a6076c26481c283a718fc37484cf09aa132407781c38c2a2c7c30c87c90b2e0cec41581458642238a06bc1450eea120c0e981c3097a134c12f85cf09aa133c0ee8357068a1fec3b184f701ad070e25e825f0bd6173c26a84cf03ba076c43c8cd308b6033c2e481c316b107767368ab683a704c426784c903a504de145813705cd07561628774828b1cd40ea8be704d21dd40a284c909aa001c0778615163e18643e485970f8a22c441588e311a60a0421984ef0fc907562f981d511b1076e2f5828b060a33cc75584670015075626481d5026209cc31f86e90d4617cc30a86190f92246c3e288e308d2234a077c5eb05160c146798eab1aa203bc13583d4828b1dd42f581d5000e173c2f9800309e60d5c1a287630b963a745ac8197043a05120eacbe7000e04c43a186151d6e186445f81b71055074e20e80fe839b17143d88e3c8307060c13141cb86ae0d142f641c9898200440678d14813b027422f41c383da35ba0ddc34b1b2106de05b85ab15a617e202ec05d0bf106b605b8ddb1c41069e196841507b5064e25c8d6519650616178821f07d900f63c4803d0c8905ae264873482c7061c03e41518be6186430a891b092222fa0a2c8d90af613cc2e78c6709920bec759822716b21dac2e5414386ba33f209fc6150ed21ce424a88f8827712440494131890603ca08cc0750dfe08a403d8cf4822708741f640c789f2389c06340ff8c7e1bac34c86190c2a0a3a066c0cd0b95031e27c80c70b9503b62f58077061a354206bc5eb001601f41858eaa81a7185447140cd83762d62063c4ab198d030e48b81ee817f22cc47483c111a902ce2ca859300f902be10783bf0bf502ae025801a812f018c442407396ba139a034cc4912a1018e30e8866808312e45af402d8fb61f3423b87d280572afc079400785960b244178dbf0ba6010401585e7050a001c034868d0b9602fc06882ef00c600b4222832519de01cc046874b012e06dc72383b8812f1ffc2f384d30e8901ce6b685d300820a1401585e719de00843ff82ef0e8235a404b81d5117601ca04bc041050a0bbc01585e71ad2174c3a087ff1b220334039cb750b0e057c6ff83f680d31f4446c8041050a0bbc003818500d21c8401585d30bce035c5be85cb09f2229c10b84d3160201f2034c5d3005601041778285000e))) (q (ReplayFast.packedGroup 6 0xe5605285f311b218fc267838d84c604fa1a1c617068502762e7809c87170be42bf84bd0e8229f42dc8de905bb134c16e40c79ca617f406342a5854a09dc58a897c84ef186446940d581aa0de407f84f517062aca0f4c1e904ed0a9658a86150c3a235208bc1c50af613cc55f819919ee045a051c0a316b108e60e282a4846f08dc11c823b143908de501823714090dee6d880d885531a241548bf685a70b1c10982d30c920d6a194c731014a0ca21bcc2c301fd058e202816286a31dfc4b4434f9766305a149c2bf059d07e614581db0dfa0bb20aac4f103f20552144c00706b903a6629821f05260ba41848118818b171421d84370872008407480c500450186261857d1cce0ffc030828882b327644e885a713bd0086010857f0a0208740ac8572869b15fc373415d85320572195c3510c250ace1d68e16855b2e1460083f683c7078c69342ab86f20dec010887284d31c1c20941d58c2a0d7209fc0070e861cd413481d5091a047c2f9801b027e0b4455b84c9055602b430a8619163e22c4469834f1d6d0aae55d832d003603cc2f9811f1c9a04fc1688ab701a606f43878e88827f25d4155836481c302b400b82c7000e04fc05880b506ea0e2c1bb84c118ae038446c832b15760d346c2868315c60aca070c38b062a0e5416380ad000e04fc05880b507160ab4070837506ee130462b897101c6221446c8375083617241b486f90e210ab61c682ad059d0e562a382a6871b262c1bb83150a8e22141c688d91326005c1ba84c118ae0c544a982c70656106c55d819d125217042e28439086e0d346ad87fb001625f40f683c115c229c458383ad16210e3613188d8846308c42a9838d103108c61ca823101c625921cac5490a9a08c41c6c0e3089d0e2e00382da86ef1f8c3ef4375904625b4355432b802e04bc19588230d5601942a6894c858f0b1c3cd87950aa60c521b5c85501e632c21b4c30b04c63aaa0ecc27f0e31002600481d8851f2b7c14740c585f203121b2c597079d0d7624688588013163c004435b9cd6123a1abc431197635da1aac1d102e203fa00cc1d1003203fa0aec15d108d0d46182828b0ada307c6ae434f878204ac5ed86611766129a11ec1bf04222f5c333865f0c72020c11e434b8ace32aa1a2ccad198a0b5a1a1c8970c3a221a19fcbdf0b2d0cf63f787eb100a06b43d24339936629141c38a3e865f1cec3f580b510090cae05286aa86531cc4055872c864b02ac74442cf800e0b3a191c3f901fd0c8613f813a82870a2c0a1431f830a206a112c22505f502be09580ae863318242de82e485971cc449d415f99f60b2a01ec1d1007903565f080fe80570cb4015409b8072026c0af80d4861f1f4c1b387be861b17142898460827f20cc09f4303860a04da180c2810e310bde5f688b883732abc0dc8af285eb12841e842df85f21e0a08cc0b3187d045e5ec811881b701541304035813200d408b80da859b0fdc5bd8bd2858f0b1c4c08798858f152440f421389361fca06dc00701b506ee2508cf4832b2774304408998d232dc5eb4019800e02340e88a7b1aae16fc04482c70dde05c430f80d91c7e06542418019042606ec57f42c7858e0224166819503a2187c71f848314f6023416f82f501e60c5448d8c310a9e0b8423c895885eb06540e884830c3e29ec0468e3f1aae13a416f80070e860bd2114c47b092208a217ac1950c1e0bc418a891b18620b842ee836708f2256441e88910b160a0436584c911f90b7e0ca88d105e20cb4003821316960b1400d83151236296c1b382de84270cb411980f3062a296c48d854f170225641098858858f355c2df86ef11b102262e7858303a238fc1aa8d570b7e187c53d8171000e182457583e705ea036402b82f7058e12640dd808885ef001c63e42f595d60b3446c42ef88f22efa170c61d12e10b7e4a088950426210216ecc7b1cdd022657e808914d109b6391861d048f245442c417185f205c2057cdcf0cc22ecc3398c2f015e30e20e3c431016e34d2068c4c101a2071a0c2c7af016e21b209fc13f109d039e0e487ea807b160c2798767043e000c0c280e7007908a6452861d1205014e136805282cf12e42e883470ce21084392811f025e2fa441085c903022234616816705f61b8c1238b5904520da42f241fb8b7e171c0fd402d890200b216acd7105d90b2e0bc81750136156a164c7051ca50b0e2c08a5685832e144dc88d107e90ae6064867b033e309215ac4210ea106c66db81b0856729cc56e82b3127a043453642b395ba298c53242b1802214620d7c1af06f1035e30f80d6837706ec39842af924611e447741718b9e05c2155c4d5099203ba153ce891cb90a9625c878d16b20d1422d42a3897201ca150cab306920d0c55f84c917050a563668658851f13c41a18d80850f088430f86f7192905c6261817083bf2a0c1fd41c9900a02dc3d241c18b1a372a0d7c377064505b6653870081eb002c5d280f4819f033c1a68e3c82bb18744124151837e18da09fc8590a8e214a09dc4791b5d044e5c2815d07f903de14583051879039603387c0818b017c0e4405380f609c41ba8544808b017c0e78053069a033c02240b99d463862048c671113204ba032c735003615f405580e505f202e405580e5018a1cd400d80f700ca108409f4065800e1c0c04883c300ca06740d7406580ca) (q (ReplayFast.packedGroup 6 0x18c26a80a5032e12f4264802b16da037c0cf8eaf01de0de44b1830b04de017c0c186151b0a2a743e4848d1716223a06fc007017e0e5413180630dd6065c06acb2d0d322eec3d480b5091902fe04b805d0036133c06a8593012e017405f84bd00360b7c025825f0be603ac7188c6f148a0b3c06f8359147e0ccc1c3822d1365037e03280df149d03ae00d80d50b2a3a1206ac4d5071502fe25e801b0096097c2f98017059e15fc264819f1d5e330c03d85950432102202ec61500ba132413b405d899e051400d84c90056001c0db86150f92123459680bf01d6173c2bd805d037a06c408b83ef059207ba02ec7c90992035400183ef065a0172075cb2d028a03ac74440bf800e12340a2801b0b5e02fc0a2801b0b5e001c24687c9099204c40de811707de07ba0dbc145165a06dc30a80eb800e123474c80650c32245c3ac88b11a4e327407541b7812e051400d81c31d11051604b83950dd61abc0a284cf05e635740948615032e12945d38431127d065e2648224828b001c2468615028905561ca86eb17820aec07f4145899e17cc1b2816902aa13243e483950dd2098c30c8b1f067605120b4c007072a1bac052816a812f025c0528007099e3adc596848d071a06da04bc3250036001c26485f3012e246c30a8619091a1d6475b8b2d11a602dc2488ca0812f1c4c12780d3037a025c1ca86eb17820a7c75b80b71659025e2678b2d0992065a031c4cf027d00ae01580630bc6001c7004063800e178c0ea802b80c60e941cc84c90bce17a42ea85bf0b6e025c01588bd03a2072448e816903d207bc0de813100060cb42fc86eb0d32024c112c61504ed07be625833e83d316fc67b41698452330c1a482c302d220820e8c5b7073200ac04b83a5099217ac2f481d116da02ac0f4847b0c32233443083230f7107a60558662805700ac04b8063073217ac2db81e90e920c920f4c02b03a3025c2f585e7017f3a2430a8619122e1d640f788e28057025c03183a5073213242f585e90baa16dc2bd80ff037a072461081d10c2a165c05f8507089a00ac5ef41d1812e17a43a141c9812e0e641d284c90bd617a40cbceb70c2a18643a18759016e328446940bf8d4219ac68d8758812f018c04b84830bc60e6426480bf00c6025c2bd85e911fa0e9400385eb0b6e06f40e88225157e045c19681971842083c14d8247030a0724391827f03d10a6e5338452844b0e6404b80bf0bc607440de84c900c615ec2f488fd0bce0c541d280070bd616fc2db8abf18be0cb40cc8c21177a00ec11280b700020cf432d805b055d08963e987e90f860c3c1d487be817f025c2df8cf7017d04ee1968abe817f182c2f485e3192e025c03186ff077e0e642f185e7062a0e9426480bf05de246a05fc6a50d5e305c64340978542178c2f38315074a17ac2f480971c62005c1b3813b02b60d645cb8b3b0d3a324c15586c3168a2ca468c8527017d04ee15085e30bce0c5404b8e31002e018c1d283990bd212ec2be82c10275025e2f185eb012e0e941cc84c9054a0a842f185e911fa179c18a80630bd617542df85b7000e0a6c45e84211ba635cc26a87b7072e089214dc27f153e262c275872f066e151c1ab829b0e92091a150c5e30bd2325a09dc4791b5902fe43e832112d1018e2f5801b02760e6426485e30bd223f42f383a5000e17541508909054e006c18a839d0992151c031827f1a5e195c330832d066e0cd471883bd017e24ca1dec01b1b920ed46b940638036018a150c5e30bd6006c2f3831502760e741cc84c90bd223f41d285d50b6e0a8414483bd0b0a2d8452d80b71a6a22121dec5e30bd2179c2f583990992006c47e813b05120c541ce829a8543178c003835d073217ac00d85e30992179c18a813b073a17a447e85d5132622144be893504fe1f9214dc98f110a25c46f0881682770e6426480070bc617ac2f385e90baa16fc18a88fd0536264c1ae888512fa13bc13f8d2f0cc204ec49a83c11aae205c68d8d930d2104ee2f183990bd225c4003835d074a179c18a85eb110a09fc2df82a11c6204ec1968d28817f13bc13f80be8537178c00389090bc617ac03183990992178c2f488fd0bce0c542ea827f077a0a6c27780bf8db6187436680bf19b10ef62f185e91062178c2f38315077a162c14d43bd8732179c2f482a104fe13242f188fd062a175448d854f06ce187436584ef11d10e962f183a3965a384a112c0b300fa31dc10c8224873b13ac277898c8733178c46c422384461c6a0aec61702b90e5e03c81e086f305d4675817886871dc45f24323816e3282181cb150ec90a3e0b586ea83f307d416286831cad05ae3b6848c82ab0c0c2f7828f064608cc2e784f10516172c182815503f205ac6bf834304550c0e2788303051e173c2f7828b0b9610e46da43438bde0c145b54323811a245a147c28f049e0e543758bc1064603fc0de8bd708850c8e12783950dd62f0407f81bd17ae0c8c18186990c2a223c4498d991c610c8e12784f1072e0c8a181c24f09e20e543758bc107320c0c1bc81bd17ae0a7c0568e4d06850c0e1cc8deb0c0a13c46b5808d06f20a2c1818c7317221f1c5808d1687330b1412784f106f218641cb81bd072a1bac5e0830305e61cac14f43038bde07d41814397872a1bac5e082bb837a2f5c2cb4137857604da17bc49705ed0e362f9838d11b1) (ReplayFast.packedGroup 6 0x7c021802f00f607fc2a08049033615dc10c80dd0b9e173400b8e8311b1012600f8043005e07fc2e685b70b72150406f83150052101c2e785bd0c0217442cd807704e235a407580490a4a26ac5218a33005a025416382d313ae04242678e0913d1012600f81ff0b6e16e4021802f0a82173c2e680eb01be0c5401485bd0c02101c2cd8d6904e201dc2e889a11422285c0168095058e0b4c05d8109099e38244f1402d858a01ca014ca15148d007e2e8805d01320b1400f82fd0bfe16f430085cd0ba217f4014830310da0bfc4488b0102160c62014c02901d60ee42018099058a07fc00f82fd020602b42ff85bd0c0217342fe802d00920c54039831905ce04cc085c5b71c76184a039c5cf0b9a31742a3811710f901262dc85b70a7a17fc300859915ee058c0b9402d805a0b1417e81bd0bfe173c2dc85b70c0217342e885fd0ba61c8c1bb831f08921eac17f853d1a361ecc2c4866706321b3445785991d1a37044c1402d8b9a17442e9814704d9007e0ff8103013203ac0148049077200b40398953058a042c2398257003e0792085c115146101ce00285b90b6e14f45f78087144900b608d85ff0b9e16e42db86010b9a17444d4899d134e26c415e8189089600941ba84650a7a31c41388dbd133601cc0a4802c8093040c04c80eb009202b45098a110216254c2258a16821716e42db810a809300140248112822b112c51a4049820602b404c85b90b6e0124085c7810a790126081809901d600a44a980ad0b7217342fe83b9024e100c0248ce10ae603cc18a852314a2112c52041038132001408581210205044e5128087134d042e002810b134a0446045899c82170014043808513f1040e4cb808713a102562e785cd012a0382078c525062902ee4eb85251399026604c80051362021c515409981d600a42e785cd0ba20ee420180ef01e202644cb802501c2040c0868465017626644ce897502f9026600285cf0b6e16f430085cd0ba217f42e981ff0d120aa406c80991332041c4ce816504b2338414940f181de00142e8810901e21a2404c808713c903c60778111021e04242e685d1138e272423984e304c103be2e685d305b635ca075c00501bb152c4d940958b7216dc6ce40299c62025401489b2812b025471880d5873e04c204ace311352042c51e407b8b9e174418d83dd06c100be2e785d107561bb2006c5b70355001603d80e9001a082c718809501aa00bc2088005026226a206ac0d501de025206ac095005e003403d8e3101d21b541018242812b0034075402f8402082c06f802f001a01ec07485ff0b9a17f418a809505820352017c5b90b6e14f40178d36812b003403d85cf0b9a174404a402f8bfa16e4074807b170a15c400685ff0b9e17342e8820303fa26d44d9899f01e600bc089809586b2056c4d4402f81e60034074807b170a26b42e785cd01e233b44d489a30a1215844c6400d80f603a42ff85b90b6e17f409a811905820034100853c801b01ec718800d073e04d407485fd170a17fc08c811301e20fd4600801f005e1d2c2018e750b7a0914732813d0496009c2e880150ba6037418b82c10a3e180429b8a19032a27d408a8a22801b04d403d80e90bfa2e142ff8119022603c41fa8c01003e00bc3a584031cea16f41228e65027a092c01385d1002a174c06e83170582147c0a28a1f13aa27cc29b8095001a284a017c13500f603a42fe8b850bfe046408980f107ea01640174145826a01ec2ff80e90bfa046408980f1170a28e42e785b90b9a15c4520814519da28fc3c28a1e828b04d403d85ff01d217f408c82c10b7216dc29e41198b9e174403d8359023104d603d8e31026a29141c88a4e826b01ec71883a70726290a098c39b136100be03d80e9005e38ac08cce31005300a4085c3a70d0900a651e839f149d009e0148027140d00be105807b1c62041437a8339021600bc4d5410b870a0e4c4d44105938a270c1c9899481df01ec2e785b90b6e173407741019c6217fc2e785d10bfa292c4d98381147e0d641588327006e077a077c541002d01a631e806880f7173c2e685d10ba601ec08c820b026203bc08080d9065227244cb811113b5040603d8119041604c40748101133a042c34181048217082c0808119133a01ec09880e91c7204d4082c999020e26c2080c07b023204c40748105020204d44f0810913f904062ff8601139205cc080868313c1041603d8119026203a42ff8601020a042c0a281730d06271a0a2c07b023204c4088810501d227ac09ac5ff0c0217442e98683050903be07485ff0c0217442fe85d313fe26cc077810b13da06543418134826317442e68130826b02641bd413180ba35ca08cc07b0b9a080416781190b6e16f40d28a79068605fc15f41198b6e134c134407b81d2015408c83e100f201ec20f83bb05d504661f0811904f23a3208cc5b70341045e2e785cd11360bfc47040ef820a03ae10589b281d3133c1f040df8ba2017206ac9a1135614a44da40bf860a13542f5832a812f0a446a6405f843e0bcc2bf805f04b6073c04b405f85e6017c04bc0e9026a04cc08c405d8be6017446c406389220bda02ec02b000e025c02e82f9032e02fc1ca82630dd6018c4ba80df01aa16f426a84bd09923abc0778963061609bc1b481831b79037e04b805d000e0be405f8975072a1bac357869904c6)))) (q (q (ReplayFast.packedGroup 6 0x16dc2e68049001a007c5498e31005a00042ff85b90b6e18042fe8a3f032a0e0c0128a4508ca00c44dc401f800200342dc85b7009a00c400f404d800238c401685cf0b9a34dc00b8a450712292a016c02d000200342e785b90b6e17342e8804d149e015401a89db040a14f4070404d800200342e785b90b6e1734026402d800200342e785b90b6e1734016804d949e012600b8031840a14f2016c9eb000a28ac0008a51001a173c2db85cd0b76293c2d0802d148611d469b8521062a01541188434805b003452785d1075a0ebc104805d0061009e2908314803f018c7188001000a17f42ff85cf0b9a174400b836314a628b45258a3f07ea169c0fb4001801a08240008049004a119400f80df000a173c30085cd0ba217f42e980271ae61cc4130810d08fa20f44a88a0d13fe06fc0ce802d065d0126527801f8002012400f800d0b9e16e42db85cd009a150402a80e0809b081400640498002007c06f800d075e0eb4018804d000a17342e8844b0092256450285a9141101360128465000a007c06f800d0b9a17442e98a27147616a406d82470f6e2142024c5cf0b9a1744225850912a100c600285cf0b9a28ac0248a0a8003007c06f800d000a173c2e68001040a28ac5058a4f00620ebc1d68049949228f42d48509131d00c650b8a4f0b7216dc2e68a430a8203c2000c027009e17f4002860100620974013801f01be00342ff85cf0b7217342e8819500021c241028d8f102500c62e680df004e35cc2e785d100920134018804f139614244a8835b08fa133c1a8404f801a174401a807a8063003400f85ff0c0217442fe85d3032a00c401a89ff020e27b2024c00d003e17fc2db86010b9a17442fe85d3076201240ca80310ab600d4159822e809b003400f85d10ba62754018803513f6041c4f34049801a081400f80df0bfe173c2dc85b70b9a17442e983b1075a1504169831509ce00c405d402780d2007e00685ff0c0217f471880570246007c4ed8195071e0e6c4eb806313a9007e01385fd000a180400f825501be0124026827b00a101362498a4e809300140278e31009a27f40458a2a804f0824006401f801a015c091804f1c62037c2e785cd0ba2007c0138811100a0cd4024804d0742293a024c5ff1396276c4ea804900d6139a013c04f001a015c09185ff0c02007c5e98173058a037c0028073139627444e48027046a0c444e78c6d13a501ce027800d00ae048c2ff8601003e2f4c0b982c51c62037c2e685d100e6009c03b804d1c2501de0028a2b00fe08d46368a2080e738c45058a0d004a11e4249401f801a015c091811d009e38c406f85ff0c0217342e8817900ee01cc000801f13ee26ec505814f10d2009200fc601001a015c091804f0bfe05e406f801f023a01dc71885cd0ba2174c0df82c5107a1eac416814d18da013403f4001800a272c4e8823b000101de718800d0b9e16dc2e685d10ba616ec408880501ce0cd44ed89d508f200dc37684751011015e0278e3101be003400285ff0b9e18042e685d10bfa174c1048cfb02be097439880770596272c4e8823b07420652027ce3101be003402780050bfe173c2dc86010b9a17442fe85d3024a08245c4805719f6004c01b825d01060cbc398807317a209ac115856f02f619fc1fe859117aa0cc400b8101146d020e2fe80050c0209742ff85cf0b9a06544e589d113aa0004284823b102101fe0028a3514560c444fe407b801a16dc2de8611168e2f8a03bc00d0ba2174c09180d880d7173c2e884d080d301540064063801a173c2e881a280a317342e8847f08ca0092026c4790049010e3ac8884805f01744ac402d8d82095200fc5cf0b9a17442248950801b00140068715003d009e2e785cd0ba600bc470401f800a2694006808f135d00561db8e30801b00142e785cd0ba2007c075807b001a0ee400a89a5136201dc10680271c2a0dcc4da85a10faa263a013c01f000a03ac03d800d077200544d889a500ee083420185cf0b9a174406f898f0b4226d413786111d0600b4169401581d601ec00683b9003e009c0028087145628145138509008618bc35c820d00a203a40028a050a12100c2e786010b9a17442fe837d00d20054210807f137e013412a806a80a30ee41bf85cf0b7217342e885fd0a3e38541b6837303e615740348b5d01e610842b884cb1aa901364a985cd0b9e17441338b55014a0b1416980ef099a11f44b4400d80f60eac028800d000a01340318085185227e2031c087009b01ec1d58051009a00362dc85b704de14ec006404d80c600144d2807b0756101402684c5084e3114088404d800a01344d24063800a018c4d2407b81d6007c00285cf0b7217342fe8e31002e083404180d5012a0f741f5807b0ae214dc082807f048502564d483a71479020e2e78e310ba20d640b08403084901ee2fe80050c0209742e785cd01e6052c03983a080ef267c28489a880e7001411b89bf137608d44de400d83d607c4006402d84de03ac00f80050b9e16e42de86010b9a17442fe859b058a01745aa831504aa0b942bb8813005a100411b89c080a3007c002820c80870dfc00285d3010a014402189f901fa043c10389d080c70fac026c0831329012671885d100c60132021c005010e01fc4df40318242081a013c027135200c44cf402f837e20b200fc0050b9e16e42db85fd0ba6) (q (ReplayFast.packedGroup 6 0x3dc00f408f863a023a08ac5e70381044e1ae81118c3a028a087c5df038d04360df8bd70cce1984366867305020d12013c28104fe009a023c5e1008d042e2ce80f48213342c1b241078b6635dc28786a10b623442028c58500a1041646c84c9054a10c4003835d01ea029461381ad06ca0c1402141038156187405c40198032262a080c01905c103fe00c8d7281fb00640c240f58032091a079c019062903c600c8c3081df006448340eb80322452074c01904c9039e00c8c5c81bf006452d40dd80321c8a06dc0191c0d036600c8b8081af00645bb40d5803225c2069c0191129034600c8840819f006444540cd8032236a064c01911d5031600c886a8183006449140b9803222ca055c0191269029600c87e8814700644164085803220f2030c01910cd017600c881680ab00643fc404980322612014c019113d009e00c885c804b00643de402180322022007c019001e357c4c5401f860a33cc26a84c9051617ac67e808502862d6c0248d50803721d400cc029004a0064014801b0516008402e80d3038a075c18285eb16b236ec01884f309ea1b5c6bd81e70c0e0c3200dc05d004e35ac00d40198042017400c8027003635ac19240198052007c0108019000e0bec5758734803f007c74480070145006600c802880430084014403f886e0a92010c05d050e017401f8027000e00a401081c503ae2d6402a806100ca028e0aa848c80cb0a2c018406180ba00fc2f5802680ab01740108355000e06cc0e6404585e6030201fc01f1d120a3402e4029803e3a22010c0ff1522035a00fc0550be600a402e801f0b9202ac05283950dd61afc5e0804501a606f4288850d065a16c4030802101462d6401f829915762d9a030c0ab014a0e5437586bf0052011406981bd0a1a16c45e0800705320daa022c0ab072a1bac35f80a500ba007c0148055018a01146588511065a034405c836a808b06f406480ab072a1bac36886bf00ba007c21b82a50b9217142e0806500aa13b46718ca31c62083c0228b5903da0182064c01f00ba015401480c5163d02e62a18619015a2aec3aa40ab80ba007c014805500360314055402198c2008200fc0cd00aa00a406480d305f20174282801f00361cd4067857f0172008410e84c7099639d412a40cd80ba00a406480d30982015417c80a5072a1bac35f806300ba2c7c39a86310b5902e628280b9003d03260de80c900aa01741a681bd00ba02ac05283950dd61afc288832d18ca02ac05283950dd61afc28685b11782001c0ae40c9800e03cc00d83950dd61afc5e080cc80cb185430c88b1005301542c2805d097e00a403282c50be60d9403283950dd62f041278bdb01923adc05887a8819301542c285f3017f0be400040558c32093c48b8055037e1854444828117ae1dcc33588e30de20e54009801a80ab1cd406a82f30be6032402a84cf017e0b3a06ac50502d202aa064c007019202ac1ca86eb014a14140b540cd8c6a0daa064c0c905e61cd430c84bd06060adc01a40c9888e0172060c055017f2e841828215029602ee2b58cf2813711e47184099859e17ac1458305099e04da04ac433174e17745d640918b0e0152047c4570db1022e0df829e802b094400a408789aa0b72042c2f10d9d020e04185e30dde020e4648615119501fe26482a48003000429f407b800202fa03bc0010e9101ce00081ca80d7000416f4069800203d2031c0010f05018600080cc80af000445e405580021d02005c001001501460008b60809f000452a404d80022ab2024c0010a5d00e60008e2c806f000461040318002172a016c02d0ce21704377402d91b200dc0168030806f16142be8272806304bc25f82b5007200c40038090806300c446c8e3502cd00d60008608806335b401882f3068e35641ef812f084238d441080c100c2026c04b403191b200041a3812f023e22f441082f1178d00b6002811e805300046234027804e17cc16740278e6a007c0138239004e075c00f40278eea007a012c28700b9007e30c805d1d1202ac2f9801f01920b3a00fc0071c623a240008735164a217c055855700361d240ee849d051e17e200ec00116d9004e59785ae801b0cd471840058682140400e80130afa13540f080b3044601f2000c5bb0bfa17442e686010b6e17fc0068001005a007c02a8005075e34dc013801f001a001400083af1a6e01540144005803e003402a8031005a00042ff85b90b9a17442e9802501b20ecc0028beb06e239841178c4504c1001600f800d0002001402a8031005a173c2e68035145e29045268a530b520dbc104898f0a12283a01ac5d1003e00340028055005a173c2e6803704260b4c01a4037899e00c400f85d1001a00941d980550ba62d5c60a4025801a007c02a8001000a17342e8802d004a119439b815904c217fc0c080310b9e0ecc207807d1cc203845298035945a169c5254025801a007c018837f005a000400285ff0c0217f401289df13aa05641048205139627340d481948063003400f8001075a34dc01685ff0b6e18042e685d10bfa16ec02a8031004f119423a8025006a277c4eb819506de009a018c00d003e015400083ad1a6e00a601685cd0ba21ddc1028028803f00b4000800d0b9e16dc2e685d10b76007c018803707620d641af86ed023a04b469b8475040a04fc01483148063000400685cf0b72) (ReplayFast.packedGroup 6 0x179c2698d4900fa0c1c30940238206007c1b2882f006203fc01a80c300b604042f0843304fe32cc33386610cd21a545d986210c9a1a7c6558ba709d2006c0948157031e008c1d18d7704a601ca011cde7034e2aec632809f019610e45ac80230c0a025a01ac14706ca02b405b83a3083613542e085c91a2e3abc183808705d900c613f80b1196a198446c81010c661a8c06884330bc2038c1d180191c22048c235401f80b20d94026801b006200d400f8815000e044c17888d90206040403f898708660f042c1801909da00f430e806104fe178460c403d8086178469a403580622054003811305e2013400d80ad006a2364081807f130e0f042c1801909da0404219806b0c3a00f4021406b80fe10cc17889870b06006427680ad000e044c0268061007b09fc2f08a5f041e106c26a85c90f2100d6026801f803e2362018c11711b2013400d80310b06006408183c109da001c26780a701b61ac46dc86930d360e8c485810b04a500c6026801f000e044c178801b006a01ac1e083a3086200c405386b10d3600f2046c08d01e500f66bb832d18aa00f2018c00701ea00c407e40a7899e036c251406b815600c406240598466001c2bf836502260bc402c88d909be01c401a40598afe0bc44c388d8807b094c00c4033808618740304031897600f2014c01901de0d746838042800301fc1e980ad033e12f4000801b00620f0433d82b9188235640b98059085a0cb409483d9187612a2000c0ad033e12f401b8001005e19ec62081b502e5000601480011b1604a41e9819f015a05bc01984bd1b0a049c008818b105e3072000c2f90afe0002014c037005212f4358866500d6001c1ae8bd7037a03bc048c483003100c605680ab005e067c25e801b078200c417980af02f21acc02c869507ae10543db40318156006c1e0802f086202b401480c70cc2001c01584cf06ba03541408bd7012204a468180a9014e361c01886b30d6e1ad427486cd0cfa375c2b182d90c4e010a048c1bd06ba0a040cf84bd0a6a05cc02e80ef0c0a084400c803b0121031e05583c1069d02be01b82f3003604940b9403b8bba2dca01cc58905a200e400d858b01e636ac6b184f10bce03e201cc3d300fe162416880070dfe15ec126811501e60f4c2c482d10b16006c37f857b00ea00ec01a82fb015e17ac67984ab007102be0578ab7059d02be015808680f70b4403f8013194a006a01bc0370af6017a039c13b003100f6003811301ee001c015827f007a006401d8073003602e418183c10862027403d80f2813b13bc4898cd880f719dc06e80b9004a180c69284f1011a347c04e8118807b040c07b83a30862001c33b83370c3a00f406e801b1aee13b434f8dd7099e020a039c61d000e19dc30380ab014a00bc1ae80f511b203dc5e2843106ca01cc02181ad065a01ec19b801880f7180c01d801b19ba03cc277810e80e7007c03d4071807a00ec00c86770c3a0294017804900ba03a407b8a5d06ca0414038403d800e00ec00c86770c0602e4064803d019a12e407b802b01ba0c0c218833704a61a74361850b020e03cc0df8e53165e015410f8072807b186c064403b91b212e405780c70c06001c27986770056027401280dd0172033c01e803b0233326c02a40c7815e031c01e8364818f0304301800709e619dc25c802b013a00ec30e80ab014a03ac64d805c8183001c08940af800e044c07b84b90cee0304057861d004902be07b84b9015e0e8a060c0a5015e00ba05dc5891a9202cc0798caf0035024669280f2806f00dc46c4045833a04cc66f4037800e00dc0078019009a0bcc03f809101760114021835d01de346c13f866b105e0354219878b01e6179c70e84d3031a383c03e4045809a0bcc01b800f012200640228111006e0bcc026800f012202ec06080190206046430e807f00c20c0c0ec833701e6078c2c684d3018e331c08f88071b8904660158e0f097a0304179820f0ad604bc17184d3026e05d410d8059015a090205dc1db060a02ea022c0c1009a133c0ee80ff008a044430e81bf010601842f080e31a3609fc0ec866101e619b46998e1c8047008c113871b0aee10346e241018202020a007c04d0afa003a060c04d018501b630e805480bf0bcc000404d809a01b41798d5d023204a42f58305026a006402f84ed027901b646c80c1061201b209bc4d3188903060268139042e04d4060812f11b213542698c450546108c167411780fe2362060c139041e04d400c805f09da001c08985890aca1b4c08b8129023204dc41780c11072187421980d4818303146e380c0822f04d400c805f09da04e410785890aca1b4c332800702260bcc173827d027e045c01a8249164205da09fc4ed026e20bc081861d1cd2035209bc06101721aec09b4139826a006402f84ed05e60ba417281290232170c09c8cd7027b184c2c48dfb020504e617982e50b860ba40998d671ce9017e02f801a826f2054041413585e6160c00041318b0a02fa092c129024904be0158612825b196407940d180fe10cc13f8cb30bc21984336848b0c422ee407984ed01a100561668014824b361c08c40d19c86006a042c1e30a22021455880d080e7134c54680731b89048e2438e3082430d9c718411f8aaa38c208ec4a10799046e2508140823304e41524117896e0a9207bc4b3054901162678044803f))) (q (ReplayFast.packedGroup 6 0xc01684bf102a03cc00b81af020203fc0018001005a04840918b4a8017001440a800b059e17ac076828b060a01a4755400b800a179c40a82cf051607d41828e5703f2062c67984ad001500160008003097e013c0008003000a006400685e701e613ac0018001005a005c2f585d50b82001c25f88150036117422d80ad065a16b408086bd0d8e0484364866b0a56162c014400d800600040068005800a2362006c003001a00040078013136e0d4c46c80870021004e001800d087200fc2e48001001e00b4065808f0026007c68b82e70bea10e401684bf102a019c1568d83080a005200fc07909aa10a45e382f507ed004e3028d8301c9004621c84d51a2e134c2fa82d4801b00040078003097e117411084db017a236403f84d51ae238bc04384d30bea0bb2001c0110512000c1198011005e236400f80008007000c00880a5005e0a24075802700362364000801300fe133c21880d5001a0b1401e402780220174017800301d600ac00c808b0cd21a7c46c882f002601fc06a8d771776026c19680268057000c00880eb00560a7c334869f00060044075802f11b2000403f84cf01f62eec04d80d4805715ec27981bd0a2d00460018011006e0a5c01888d9000200ac02b819305f500c611980030c3a0094181803700222364000807f00ae297406b40118c3a0042013c3b50001004600180070002006c18180250146037400988d900fe133c080800d002235dc5dd832d076a03c2008c8d900fe10c400380a30d3e375c1628060801b16c427684ef003203cc2c08adf01361f8414e40038002003c1b2802b001a000c2be85850b02006c0608019021a01b2001c007001a0444006800300222f5c33386cd11b2187400e805504c6006c4ba812c80230e8c0de82810026003405f88d90c3a01fc267819f19860154218810101e206fc00c8d2501e61774019832d0069003e007805e801b001c1ae8013058a000e00182d100be003c008400386ca03040008013006200bc00180190262010c000805d11b220bc693807f033e330c08086690862026c0068cbc8007039c02180c90002009c0b8805d11b201fc267819f1986040404d85e10e8e02b400181bd17ae198433486730d3e0b5c049813b0035000e218858100721a5c049832d0a36000c2748081003500e62c086731bee0b5c6028b0309d2006c10781290a360f8c2fd403187460304009800106ca236430e801d099e067c661806100aa03c401880010b02018426780830bc201fc218801d00aa067c661802700660cb401a81bd17ae19846fb84e90a2900d628d800309d213c400d86db052a03ca019c44d0d2e1a84351866b17ae06f469280f30242380a018c297003206fc08f800d0109007e028807f01be297406c401391b2011446c846501fe00ac26a8087059e004c18280310516351c13186831d55004e08483a2800300cc0098049099e004c06a80390026035401a805d009201fc003835d0156004400f8001019203fc01d801b0082083c0238043155e19bc5e08d271a3600640de800300ea17ec2c981ba808f004c13180488083004c064804900220104131804280832204557403b816a00bc06480ad01aa10cc14083c1042208f40dc803b0032010c0798e11008236d200fc01301aa012403f8011000e0d740558bdb0cc22ecc00f8cab0035007e023801301aa00d4024801105a2007a023c01301aa00d402e804900fe10cc008800706ba0a0405580190116199c33586cd0f1601ec07940358026012403f8011000e0d74055803900ee006c023803517b5011e0098049007201dc00d81d3003213b4064807f08660044003835d050202ac056800101fe02d4023802f008625d407980e10bba0a0c32b40398026001c024807f086602ac008835d05020b44052812b09aa2e9c5db86b305fa039c36680bb19e5004e01c801311b21874025882f0105012e00d804b0032040c03f84ed086636e403f801b078216942ce84d3023a135473a8b308097040c0e9801b011a004403f84ef0b161874012868f008900e600988d9007201b2022c4cf020100e600d8011006e01fc08183c104220a0440a8101086600ec07985e7021a006401c834a806f001c088402385020542009c8d90026008c597804a8047001c08980f3002601fc0088281102a008c06f812b1c16006430e84eb00fe025404140238afe08cc031898700e1004e003811111b200441688013003f15ec279807f09062afc0cc84d30375004e008828105a2006400980f30e3201b2008c117003e0d944178011018235b401181030202029401b82f30036026400082c5008632cc01ac661176632aa011c365002235b4060801f0c3a009405c805f008a00dc00d83c1105e1874041843305e60264162806104fe027401880f280230164008801f00ba09d4064401186ca008c182803300b2012426a801f105e0354219805d0156016c064828b0bd6051c01a8d47025238bc37e815300220284032831300de36ec0fd871715a900d61b28023060a00cc02c804919e6162400f882f01aa001c1ae80ab00ba083c1a58035009a006a02cc365004623641828cf309aa016435986cd0176040a02cc10306ca008c18288d919e61354417861d010632ac059801a806b016c11f865d0cca00d414f404d837a06fc048403389be2362011c007022600cc01188d88063) (q (ReplayFast.packedGroup 3 0x4001828700062054000802d001203cc002812102010016000800b003a2054080800d0032001c000800b022600140048003005a005c40a84bf0b0a0b0407984eb0bba003c30e80a50502000c46c807f08662f1432b80ad0505003e01288d900fe04ac58c8187023500360028364801700141b280c1000600040168009002e03cc0038019001603bc044400b800a030400480f30032002c0368281000606fc011816d085a02b40c8400b902a034c06a83010041002600488d90002000c01684bf0442134c26a85e7102a352447f807d00a636aa004c2cf12ea2362002c003000200b440a800b001200140038001001e) (ReplayFast.packedGroup 0 0x162a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23318 : (runProg 6 (evenMask 217) (s23318,get4 s23318 0) p23318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h64 h69 h84 h92 h96 h108 h111 h116 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u47 := (R u111 Z2401 111)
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
  have good : Claims4 f s23318 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5268,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z6346,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,(R u71 Z2007 71),(R u126 Z3206 126)⟩,⟨⟨(R u8 (R u7 Z336 7) 8),(R Z5503 u120 120),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u57 Z1242 57),(R Z6791 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2248,Z3611⟩,⟨⟨Z548,Z5676,Z548,Z548⟩,⟨(R (R (R Z1579 u15 15) u23 23) u63 63),(R Z7198 u108 108),(R (R (R Z1579 u15 15) u23 23) u63 63),(R (R (R Z1579 u15 15) u23 23) u63 63)⟩,(R u121 Z2551 121),Z4022⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z5845,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,Z1819,(R u126 Z2815 126),Z4871⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5343 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1060,(R Z6478 u108 108),Z1060,Z1060⟩,Z2067,Z3319⟩,⟨⟨(R u65 Z424 65),(R Z5587 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1315 92),(R Z6874 u108 108),(R u92 Z1315 92),(R u92 Z1315 92)⟩,Z2295,Z3715⟩,⟨⟨(R u92 Z584 92),(R Z5722 u120 120),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u65 Z1698 65),(R Z7472 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2619,Z4594⟩,⟨⟨(R (R Z805 u72 72) u96 96),Z5978,(R (R Z805 u72 72) u96 96),(R (R Z805 u72 72) u96 96)⟩,Z1835,Z2885,Z4899⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5388,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6626,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u121 Z2126 121),Z3437⟩,⟨⟨Z473,(R Z5615 u96 96),Z473,Z473⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z6897 u108 108),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R u126 Z2393 126),Z3778⟩,⟨⟨(R Z649 u69 69),Z5759,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1743,(R Z7810 u116 116),Z1743,Z1743⟩,(R Z2663 u116 116),Z4790⟩,⟨⟨(R u84 Z891 84),Z6066,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1879,(R u121 Z2956 121),(R Z5009 u120 120)⟩⟩,⟨⟨⟨Z291,(R Z5437 u96 96),Z291,Z291⟩,⟨(R u71 Z1161 71),(R Z6729 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2187,Z3563⟩,⟨⟨Z493,(R Z5641 u96 96),Z493,Z493⟩,⟨Z1484,Z7047,Z1484,Z1484⟩,(R u111 Z2482 111),Z3839⟩,⟨⟨Z684,(R Z5799 u120 120),Z684,Z684⟩,Z1763,Z2735,Z4840⟩,⟨⟨Z917,Z6174,Z917,Z917⟩,Z1954,(R u57 Z3034 57),(R Z5048 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5283,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z6382,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,(R u71 Z2016 71),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R (R Z5518 u96 96) u120 120),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u121 Z1271 121),Z6832,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2252,Z3647⟩,⟨⟨Z555,Z5691,Z555,Z555⟩,⟨(R u127 Z1595 127),Z7233,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2576,Z4246⟩,⟨⟨(R u71 Z748 71),Z5855,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1823,Z2825,(R Z4880 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5348 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u69 69),Z6514,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R (R Z2081 u72 72) u120 120),Z3339⟩,⟨⟨(R u65 Z431 65),(R (R Z5595 u96 96) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1328 92),Z6884,(R u92 Z1328 92),(R u92 Z1328 92)⟩,(R (R Z2320 u46 46) u61 61),Z3722⟩,⟨⟨Z599,Z5738,Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z7610 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2632,(R Z4722 u120 120)⟩,⟨⟨(R u1 Z814 1),Z5998,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1839,Z2897,(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5401,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,(R Z6674 u108 108),Z1112,Z1112⟩,Z2140,Z3451⟩,⟨⟨Z479,(R (R Z5622 u96 96) u120 120),Z479,Z479⟩,⟨(R u92 (R u84 Z1434 84) 92),Z6911,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R u127 (R u111 Z2430 111) 127),Z3784⟩,⟨⟨Z653,(R Z5771 u120 120),Z653,Z653⟩,⟨Z1750,(R Z7825 u116 116),Z1750,Z1750⟩,Z2668,Z4801⟩,⟨⟨Z897,Z6110,Z897,Z897⟩,(R Z1919 u69 69),(R u121 Z2963 121),Z5015⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5461 u120 120),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u71 Z1169 71),(R Z6744 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2210 u47 47),Z3569⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5648 u96 96),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R Z1497 u125 125),Z7075,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2507,Z3858⟩,⟨⟨Z692,Z5805,Z692,Z692⟩,(R (R Z1788 u3 3) u39 39),(R (R Z2744 u54 54) u61 61),(R Z4846 u120 120)⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z6206,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,Z1962,(R u127 (R u121 Z3056 121) 127),(R Z5054 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5301,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z6414,Z1032,Z1032⟩,(R u71 Z2022 71),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z387,Z5549,Z387,Z387⟩,⟨(R u121 Z1279 121),Z6849,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2256,Z3671⟩,⟨⟨Z564,Z5696,Z564,Z564⟩,⟨Z1614,Z7272,Z1614,Z1614⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4458 u96 96) u120 120)⟩,⟨⟨Z770,(R Z5866 u120 120),Z770,Z770⟩,Z1827,Z2864,(R Z4886 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5356,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u69 69),Z6570,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u57 Z2089 57),Z3373⟩,⟨⟨Z452,(R (R Z5605 u96 96) u120 120),Z452,Z452⟩,⟨(R Z1362 u28 28),Z6888,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R Z2346 u125 125),Z3737⟩,⟨⟨Z626,Z5745,Z626,Z626⟩,⟨Z1723,(R Z7721 u116 116),Z1723,Z1723⟩,Z2655,Z4749⟩,⟨⟨(R u65 Z845 65),(R Z6014 u108 108),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1857,(R u57 Z2946 57),(R Z4966 u96 96)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z5409 u120 120),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨Z1121,(R Z6698 u108 108),Z1121,Z1121⟩,(R Z2160 u58 58),Z3500⟩,⟨⟨Z485,(R Z5628 u96 96),Z485,Z485⟩,⟨Z1447,(R Z6944 u116 116),Z1447,Z1447⟩,(R u111 Z2434 111),Z3803⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5777,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1755,(R Z7848 u116 116),Z1755,Z1755⟩,Z2674,(R Z4823 u120 120)⟩,⟨⟨(R u84 Z903 84),Z6126,(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1923 u69 69),(R u126 (R u121 Z2997 121) 126),(R Z5026 u120 120)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5478 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z6758,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u111 Z2226 111),Z3579⟩,⟨⟨Z526,Z5663,Z526,Z526⟩,⟨(R u126 Z1535 126),Z7123,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2535 121),Z3864⟩,⟨⟨Z700,(R Z5814 u120 120),Z700,Z700⟩,Z1797,(R Z2766 u125 125),Z4859⟩,⟨⟨(R u84 Z948 84),Z6234,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1968,(R u121 Z3060 121),(R Z5237 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5324 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1053,(R Z6442 u116 116),Z1053,Z1053⟩,Z2042,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u65 Z415 65),Z5570,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6861 u116 116),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2260,Z3708⟩,⟨⟨(R u92 Z575 92),Z5703,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u65 Z1689 65),(R Z7381 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2610 u116 116),Z4558⟩,⟨⟨Z777,Z5962,Z777,Z777⟩,Z1831,(R u127 Z2869 127),Z4892⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5376,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,Z6606,Z1082,Z1082⟩,(R u121 Z2117 121),Z3424⟩,⟨⟨Z461,(R Z5610 u96 96),Z461,Z461⟩,⟨(R Z1366 u28 28),Z6893,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u126 Z2386 126),Z3756⟩,⟨⟨Z635,Z5755,Z635,Z635⟩,⟨Z1731,(R Z7799 u108 108),Z1731,Z1731⟩,Z2659,(R Z4781 u120 120)⟩,⟨⟨(R u65 Z856 65),Z6042,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1868 u108 108) u116 116),(R u121 Z2951 121),(R Z4985 u96 96)⟩⟩,⟨⟨⟨Z247,(R Z5415 u120 120),Z247,Z247⟩,⟨Z1126,Z6716,Z1126,Z1126⟩,Z2180,Z3506⟩,⟨⟨Z489,(R (R Z5635 u96 96) u120 120),Z489,Z489⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7023 u108 108),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u127 (R u111 Z2443 111) 127),Z3830⟩,⟨⟨Z679,(R Z5786 u120 120),Z679,Z679⟩,Z1759,Z2683,(R Z4834 u96 96)⟩,⟨⟨Z907,Z6150,Z907,Z907⟩,(R (R Z1949 u46 46) u54 54),(R u57 Z3021 57),(R Z5039 u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5494,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),Z6772,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2244,Z3594⟩,⟨⟨Z544,(R Z5669 u120 120),Z544,Z544⟩,⟨(R u126 Z1546 126),(R Z7154 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2544 121),Z3881⟩,⟨⟨Z704,Z5826,Z704,Z704⟩,Z1815,(R Z2771 u125 125),(R Z4865 u120 120)⟩,⟨⟨Z961,Z6306,Z961,Z961⟩,Z1973,(R (R Z3095 u28 28) u58 58),(R Z5245 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5274 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1002 84),Z6354,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u71 Z2010 71),(R u126 Z3207 126)⟩,⟨⟨(R u8 (R u7 Z337 7) 8),Z5504,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u57 Z1248 57),Z6799,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2249,Z3613⟩,⟨⟨Z550,(R Z5677 u120 120),Z550,Z550⟩,⟨Z1591,(R Z7200 u116 116),Z1591,Z1591⟩,Z2556,Z4042⟩,⟨⟨(R u71 Z742 71),(R Z5847 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1820,(R u126 Z2816 126),Z4872⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5344 u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1062,(R Z6486 u116 116),Z1062,Z1062⟩,(R Z2078 u72 72),Z3326⟩,⟨⟨(R u65 Z427 65),(R Z5588 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1316 92),(R Z6876 u116 116),(R u92 Z1316 92),(R u92 Z1316 92)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3716⟩,⟨⟨(R u92 Z586 92),Z5723,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u65 Z1700 65),(R (R Z7484 u108 108) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2620,Z4614⟩,⟨⟨(R (R Z808 u72 72) u96 96),Z5982,(R (R Z808 u72 72) u96 96),(R (R Z808 u72 72) u96 96)⟩,Z1836,(R u64 Z2886 64),(R Z4901 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5394 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1104,(R Z6638 u108 108),Z1104,Z1104⟩,(R u121 Z2128 121),Z3439⟩,⟨⟨Z476,(R Z5617 u96 96),Z476,Z476⟩,⟨(R u92 Z1423 92),(R Z6899 u116 116),(R u92 Z1423 92),(R u92 Z1423 92)⟩,(R u126 Z2394 126),Z3780⟩,⟨⟨(R Z650 u69 69),Z5766,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1744,(R (R Z7813 u108 108) u116 116),Z1744,Z1744⟩,(R Z2664 u116 116),Z4793⟩,⟨⟨(R u84 Z892 84),Z6074,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1900,(R u121 Z2957 121),Z5010⟩⟩,⟨⟨⟨Z292,(R Z5439 u96 96),Z292,Z292⟩,⟨(R u71 Z1163 71),Z6731,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2188 u108 108),Z3564⟩,⟨⟨Z503,(R (R Z5644 u96 96) u120 120),Z503,Z503⟩,⟨Z1487,(R Z7049 u108 108),Z1487,Z1487⟩,(R u111 Z2489 111),Z3840⟩,⟨⟨Z687,Z5800,Z687,Z687⟩,Z1764,(R (R Z2740 u54 54) u61 61),Z4842⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z6182,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,Z1957,(R u127 (R u121 Z3045 121) 127),Z5049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5289 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z6386 u108 108),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,(R u111 (R u71 Z2018 71) 111),(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R Z5519 u96 96),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u121 Z1274 121),Z6834,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2253,Z3649⟩,⟨⟨Z557,Z5693,Z557,Z557⟩,⟨(R u127 Z1597 127),(R Z7234 u108 108),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R Z2581 u54 54) u58 58),Z4382⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5857 u120 120),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,Z1824,Z2826,Z4881⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5349 u96 96) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u69 69),(R Z6518 u108 108),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R (R Z2082 u72 72) u120 120),Z3351⟩,⟨⟨Z436,(R Z5596 u96 96),Z436,Z436⟩,⟨Z1339,Z6885,Z1339,Z1339⟩,(R u111 Z2332 111),Z3729⟩,⟨⟨Z609,(R Z5740 u120 120),Z609,Z609⟩,⟨Z1706,(R (R Z7683 u108 108) u116 116),Z1706,Z1706⟩,Z2634,(R Z4738 u96 96)⟩,⟨⟨(R u1 Z823 1),Z6002,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1845,(R u57 Z2940 57),Z4950⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5403,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R Z6682 u116 116),Z1114,Z1114⟩,Z2151,Z3454⟩,⟨⟨Z481,(R Z5623 u96 96),Z481,Z481⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6912,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R u111 Z2431 111),Z3786⟩,⟨⟨Z654,Z5772,Z654,Z654⟩,⟨Z1752,(R (R Z7828 u108 108) u116 116),Z1752,Z1752⟩,Z2669,Z4804⟩,⟨⟨Z899,Z6114,Z899,Z899⟩,(R Z1920 u69 69),(R (R u121 Z2964 121) u125 125),(R Z5018 u120 120)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5462,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u71 Z1171 71),(R Z6746 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2212 u47 47),Z3570⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z5650 u96 96) u120 120),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R Z1498 u125 125),(R Z7078 u108 108),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u57 Z2509 57),Z3859⟩,⟨⟨Z693,(R Z5808 u120 120),Z693,Z693⟩,(R (R Z1790 u3 3) u39 39),Z2749,Z4847⟩,⟨⟨(R u84 Z944 84),(R Z6218 u108 108),(R u84 Z944 84),(R u84 Z944 84)⟩,Z1963,(R u127 (R u121 Z3057 121) 127),Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5305,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1049 u5 5) u23 23),Z6418,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,(R u111 (R u71 Z2023 71) 111),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z5556 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z6856,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2257,Z3672⟩,⟨⟨(R Z569 u28 28),(R Z5699 u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u64 Z1616 64),(R Z7276 u116 116),(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2596,(R Z4462 u96 96)⟩,⟨⟨Z771,(R Z5869 u120 120),Z771,Z771⟩,Z1828,(R u127 Z2865 127),Z4887⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5361,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,Z6574,Z1076,Z1076⟩,(R u57 Z2095 57),Z3412⟩,⟨⟨Z453,(R Z5606 u96 96),Z453,Z453⟩,⟨(R Z1363 u28 28),Z6889,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 Z2377 126),Z3738⟩,⟨⟨Z628,Z5748,Z628,Z628⟩,⟨Z1724,(R (R Z7728 u108 108) u116 116),Z1724,Z1724⟩,Z2656,Z4772⟩,⟨⟨(R u65 Z847 65),(R Z6022 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1865 u108 108) u116 116),(R u57 Z2947 57),Z4977⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5410,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1123,(R Z6710 u116 116),Z1123,Z1123⟩,(R (R Z2161 u46 46) u58 58),Z3501⟩,⟨⟨Z486,(R (R Z5629 u96 96) u120 120),Z486,Z486⟩,⟨Z1461,Z6950,Z1461,Z1461⟩,(R u127 (R u111 Z2435 111) 127),Z3805⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5780 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1756,Z2677,(R Z4828 u96 96)⟩,⟨⟨(R u84 Z904 84),Z6134,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1924,(R u126 (R u121 Z2998 121) 126),Z5027⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5485 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R Z6760 u108 108),Z1182,Z1182⟩,(R u111 Z2233 111),Z3589⟩,⟨⟨Z540,Z5665,Z540,Z540⟩,⟨(R u126 Z1536 126),Z7145,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2538 121),Z3866⟩,⟨⟨Z701,(R Z5820 u120 120),Z701,Z701⟩,Z1799,(R Z2767 u125 125),Z4861⟩,⟨⟨(R u84 Z950 84),Z6262,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1969,Z3071,(R Z5238 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5325,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1054,Z6446,Z1054,Z1054⟩,Z2047,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u65 Z418 65),Z5575,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6864,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2261,Z3710⟩,⟨⟨(R u92 Z578 92),(R Z5705 u120 120),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u65 Z1692 65),(R Z7384 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2611,Z4562⟩,⟨⟨Z785,Z5966,Z785,Z785⟩,Z1832,(R Z2874 u120 120),(R Z4895 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5379 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,Z6610,Z1088,Z1088⟩,(R u121 Z2119 121),Z3425⟩,⟨⟨Z462,(R Z5611 u96 96),Z462,Z462⟩,⟨(R u92 Z1372 92),Z6894,(R u92 Z1372 92),(R u92 Z1372 92)⟩,(R u126 Z2388 126),Z3763⟩,⟨⟨Z644,Z5756,Z644,Z644⟩,⟨Z1739,(R Z7801 u116 116),Z1739,Z1739⟩,(R Z2660 u116 116),Z4782⟩,⟨⟨Z859,Z6046,Z859,Z859⟩,(R (R Z1869 u108 108) u116 116),(R u121 Z2952 121),(R (R Z4988 u96 96) u120 120)⟩⟩,⟨⟨⟨Z267,(R Z5428 u120 120),Z267,Z267⟩,⟨Z1127,Z6720,Z1127,Z1127⟩,(R Z2183 u108 108),Z3519⟩,⟨⟨Z490,(R Z5636 u96 96),Z490,Z490⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7032 u108 108) u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u127 (R u111 Z2446 111) 127),Z3833⟩,⟨⟨Z680,(R Z5793 u120 120),Z680,Z680⟩,Z1760,(R Z2689 u20 20),(R (R Z4835 u96 96) u120 120)⟩,⟨⟨Z908,(R Z6154 u108 108),Z908,Z908⟩,(R (R Z1950 u46 46) u54 54),(R u57 Z3022 57),Z5040⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5496 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),Z6782,(R (R (R Z1232 u72 72) u96 96) u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩,Z2245,Z3595⟩,⟨⟨Z545,Z5670,Z545,Z545⟩,⟨(R Z1547 u96 96),(R Z7159 u108 108),(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R u121 Z2547 121),Z3974⟩,⟨⟨(R u71 Z733 71),Z5833,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1816,(R u126 Z2803 126),Z4866⟩,⟨⟨Z969,Z6318,Z969,Z969⟩,Z1974,(R (R (R Z3118 u108 108) u116 116) u128 128),Z5249⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5275,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z6358,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,(R u111 (R u71 Z2012 71) 111),(R u126 Z3208 126)⟩,⟨⟨(R u8 (R u7 Z339 7) 8),(R Z5506 u120 120),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u121 Z1268 121),Z6811,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2250,Z3614⟩,⟨⟨Z551,Z5678,Z551,Z551⟩,⟨(R u127 Z1592 127),Z7209,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2560,Z4082⟩,⟨⟨(R u71 Z745 71),(R Z5850 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1821,(R u126 Z2818 126),(R Z4873 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5345 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,Z6498,Z1064,Z1064⟩,(R (R Z2079 u72 72) u120 120),Z3333⟩,⟨⟨(R u65 Z428 65),(R Z5589 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1317 92),(R (R Z6879 u108 108) u116 116),(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3718⟩,⟨⟨(R u92 Z589 92),Z5730,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u65 Z1701 65),Z7513,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2623,(R Z4662 u120 120)⟩,⟨⟨(R (R Z809 u72 72) u96 96),Z5986,(R (R Z809 u72 72) u96 96),(R (R Z809 u72 72) u96 96)⟩,Z1837,(R u64 Z2887 64),Z4935⟩⟩,⟨⟨⟨Z87,Z5395,Z87,Z87⟩,⟨Z1105,(R Z6646 u116 116),Z1105,Z1105⟩,Z2131,Z3443⟩,⟨⟨Z477,(R Z5619 u96 96),Z477,Z477⟩,⟨(R u92 (R u84 Z1428 84) 92),Z6900,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,(R u111 Z2428 111),Z3782⟩,⟨⟨(R Z651 u69 69),Z5768,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1746,(R Z7817 u116 116),Z1746,Z1746⟩,Z2665,(R Z4796 u120 120)⟩,⟨⟨(R u84 Z894 84),(R Z6094 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1903,(R u121 Z2961 121),Z5012⟩⟩,⟨⟨⟨Z293,(R (R Z5440 u96 96) u120 120),Z293,Z293⟩,⟨(R u71 Z1165 71),Z6733,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2189,Z3566⟩,⟨⟨Z509,(R Z5645 u96 96),Z509,Z509⟩,⟨(R Z1495 u125 125),(R Z7051 u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2495,Z3841⟩,⟨⟨Z689,Z5802,Z689,Z689⟩,Z1765,(R (R Z2741 u54 54) u61 61),Z4843⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z6190,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,Z1960,(R u121 Z3047 121),(R Z5051 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5290,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z6394 u116 116),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u71 Z2019 71),(R u127 Z3255 127)⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R Z5539 u120 120),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u121 Z1276 121),(R Z6835 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2254,Z3651⟩,⟨⟨Z559,Z5694,Z559,Z559⟩,⟨(R u127 Z1598 127),Z7243,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R (R Z2582 u54 54) u58 58),Z4386⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5858,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,Z1825,(R u127 Z2862 127),Z4883⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5350 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1073 u69 69),(R Z6526 u116 116),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2083,Z3355⟩,⟨⟨Z440,(R Z5598 u96 96),Z440,Z440⟩,⟨Z1341,Z6886,Z1341,Z1341⟩,(R u111 Z2334 111),Z3733⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5741,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1712,(R Z7714 u108 108),Z1712,Z1712⟩,Z2651,Z4745⟩,⟨⟨(R u65 Z840 65),Z6006,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1848,(R u57 Z2941 57),(R Z4963 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5405 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,Z6686,Z1116,Z1116⟩,(R (R Z2157 u46 46) u58 58),Z3456⟩,⟨⟨Z483,(R Z5626 u96 96),Z483,Z483⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z6915 u116 116),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,(R u111 Z2432 111),Z3799⟩,⟨⟨Z657,Z5774,Z657,Z657⟩,⟨Z1753,(R Z7832 u116 116),Z1753,Z1753⟩,Z2671,(R Z4810 u120 120)⟩,⟨⟨(R u84 Z901 84),Z6118,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1921 u69 69),(R u126 (R u121 Z2992 121) 126),Z5019⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5471,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u71 Z1172 71),Z6749,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2213,Z3572⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5660 u120 120),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R Z1499 u125 125),(R Z7080 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u57 Z2512 57),Z3861⟩,⟨⟨Z695,Z5809,Z695,Z695⟩,Z1794,Z2758,(R Z4856 u120 120)⟩,⟨⟨(R u84 Z945 84),(R Z6226 u116 116),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1965,(R u121 Z3058 121),(R Z5219 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5308,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1050,Z6422,Z1050,Z1050⟩,Z2030,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u1 Z392 1),Z5557,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1282,Z6858,Z1282,Z1282⟩,Z2258,Z3675⟩,⟨⟨(R Z572 u28 28),Z5700,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z7279 u108 108),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,(R Z2607 u116 116),Z4506⟩,⟨⟨Z774,Z5954,Z774,Z774⟩,Z1829,(R u127 Z2866 127),Z4889⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5371,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R Z6586 u108 108),Z1077,Z1077⟩,(R u121 Z2112 121),Z3413⟩,⟨⟨Z456,(R Z5608 u96 96),Z456,Z456⟩,⟨(R Z1364 u28 28),Z6890,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 Z2380 126),Z3739⟩,⟨⟨Z631,(R Z5750 u120 120),Z631,Z631⟩,⟨Z1726,(R Z7780 u116 116),Z1726,Z1726⟩,Z2657,Z4774⟩,⟨⟨(R u65 Z849 65),Z6026,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1866 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4981 u96 96)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5412 u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1124,Z6713,Z1124,Z1124⟩,(R (R Z2162 u46 46) u58 58),Z3503⟩,⟨⟨Z487,(R Z5630 u96 96),Z487,Z487⟩,⟨Z1464,Z6973,Z1464,Z1464⟩,(R u127 (R u111 Z2437 111) 127),Z3806⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5781,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1757,Z2678,(R Z4829 u96 96)⟩,⟨⟨(R u84 Z905 84),Z6138,(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z1945 u46 46) u54 54),Z3018,(R Z5033 u120 120)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5486,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u8 Z1196 8),(R Z6762 u116 116),(R u8 Z1196 8),(R u8 Z1196 8)⟩,(R Z2239 u108 108),Z3591⟩,⟨⟨Z541,Z5666,Z541,Z541⟩,⟨(R u126 Z1544 126),(R Z7148 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2541 121),Z3868⟩,⟨⟨Z702,Z5821,Z702,Z702⟩,Z1813,(R Z2769 u125 125),Z4862⟩,⟨⟨(R u84 Z952 84),(R Z6286 u116 116),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1971,(R u64 Z3076 64),(R Z5243 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5327 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,Z6450,Z1056,Z1056⟩,Z2058,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u65 Z421 65),Z5582,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6865 u108 108),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2262,Z3712⟩,⟨⟨(R u92 Z580 92),(R Z5714 u120 120),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u65 Z1694 65),(R Z7464 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2612 u116 116),Z4582⟩,⟨⟨Z788,Z5970,Z788,Z788⟩,Z1833,(R u64 Z2883 64),Z4896⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5380,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6614 u108 108),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u121 Z2123 121),Z3427⟩,⟨⟨Z470,(R Z5613 u96 96),Z470,Z470⟩,⟨(R u92 Z1373 92),Z6895,(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R u126 Z2390 126),Z3775⟩,⟨⟨(R Z646 u69 69),Z5757,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1740,(R Z7804 u108 108),Z1740,Z1740⟩,(R Z2661 u116 116),(R Z4786 u96 96)⟩,⟨⟨Z864,Z6054,Z864,Z864⟩,(R (R Z1870 u108 108) u116 116),(R u121 Z2953 121),(R Z4989 u96 96)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5429,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1128,Z6724,Z1128,Z1128⟩,(R Z2185 u108 108),Z3530⟩,⟨⟨Z491,(R Z5638 u96 96),Z491,Z491⟩,⟨Z1475,Z7038,Z1475,Z1475⟩,(R u111 Z2449 111),Z3835⟩,⟨⟨Z681,Z5794,Z681,Z681⟩,Z1761,(R Z2690 u20 20),(R Z4836 u96 96)⟩,⟨⟨Z910,(R Z6162 u116 116),Z910,Z910⟩,Z1951,(R u57 Z3032 57),(R Z5044 u120 120)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u69 69) 71) u72 72),Z5497,(R (R u71 (R Z333 u69 69) 71) u72 72),(R (R u71 (R Z333 u69 69) 71) u72 72)⟩,⟨Z1235,Z6786,Z1235,Z1235⟩,Z2246,Z3596⟩,⟨⟨Z546,Z5673,Z546,Z546⟩,⟨Z1553,(R Z7163 u108 108),Z1553,Z1553⟩,(R u121 Z2548 121),Z4010⟩,⟨⟨(R u71 Z736 71),(R Z5835 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1817,(R u126 Z2806 126),Z4869⟩,⟨⟨(R u84 Z997 84),(R Z6334 u108 108),(R u84 Z997 84),(R u84 Z997 84)⟩,Z1975,(R u126 Z3204 126),Z5256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5282 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z6370,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,(R u71 Z2013 71),(R u126 Z3209 126)⟩,⟨⟨(R u8 (R u7 Z340 7) 8),(R Z5514 u96 96),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R u121 Z1270 121),Z6822,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2251,Z3620⟩,⟨⟨Z553,Z5685,Z553,Z553⟩,⟨(R u127 Z1594 127),Z7221,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2563,Z4086⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5854 u120 120),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,Z1822,(R Z2821 u120 120),Z4874⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5346 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,Z6502,Z1067,Z1067⟩,(R (R Z2080 u72 72) u120 120),Z3337⟩,⟨⟨(R u65 Z430 65),(R Z5592 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1326 92),(R Z6883 u116 116),(R u92 Z1326 92),(R u92 Z1326 92)⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3719⟩,⟨⟨(R Z594 u108 108),Z5736,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1703 65),(R (R Z7562 u108 108) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2626,Z4666⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5994,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,Z1838,Z2888,Z4946⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5400 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1110,Z6650,Z1110,Z1110⟩,Z2136,Z3445⟩,⟨⟨Z478,(R Z5621 u96 96),Z478,Z478⟩,⟨(R u92 (R u84 Z1429 84) 92),Z6902,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,(R u111 Z2429 111),Z3783⟩,⟨⟨Z652,Z5769,Z652,Z652⟩,⟨Z1749,(R Z7823 u108 108),Z1749,Z1749⟩,Z2667,Z4797⟩,⟨⟨Z895,Z6102,Z895,Z895⟩,Z1905,(R u121 Z2962 121),Z5014⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5441 u96 96),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u71 Z1167 71),Z6741,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2198,Z3568⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z5647 u96 96) u120 120),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R Z1496 u125 125),Z7061,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R Z2506 u108 108) u128 128),Z3854⟩,⟨⟨Z690,(R Z5804 u120 120),Z690,Z690⟩,Z1773,(R (R Z2743 u54 54) u61 61),Z4845⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z6202,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,Z1961,(R u127 (R u121 Z3055 121) 127),Z5052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5296,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z6398,Z1023,Z1023⟩,(R u111 (R u71 Z2021 71) 111),(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R Z5548 u120 120),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u121 Z1277 121),(R Z6837 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2255,Z3653⟩,⟨⟨Z561,(R Z5695 u120 120),Z561,Z561⟩,⟨(R Z1600 u96 96),(R Z7268 u108 108),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R Z2585 u54 54) u58 58),(R Z4422 u96 96)⟩,⟨⟨Z758,(R Z5860 u120 120),Z758,Z758⟩,Z1826,Z2863,Z4884⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5353,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u69 69),Z6530,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u57 Z2086 57),Z3357⟩,⟨⟨Z450,(R Z5602 u96 96),Z450,Z450⟩,⟨Z1358,Z6887,Z1358,Z1358⟩,(R u111 Z2336 111),Z3735⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5744 u120 120),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1718,(R Z7716 u116 116),Z1718,Z1718⟩,Z2652,(R Z4748 u120 120)⟩,⟨⟨(R u65 Z843 65),Z6010,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1851,(R u57 Z2945 57),Z4964⟩⟩,⟨⟨⟨Z141,Z5406,Z141,Z141⟩,⟨Z1119,(R (R Z6694 u108 108) u116 116),Z1119,Z1119⟩,(R (R Z2159 u46 46) u58 58),Z3498⟩,⟨⟨Z484,(R Z5627 u96 96),Z484,Z484⟩,⟨(R (R u92 Z1443 92) u96 96),(R Z6930 u116 116),(R (R u92 Z1443 92) u96 96),(R (R u92 Z1443 92) u96 96)⟩,(R u127 (R u111 Z2433 111) 127),Z3800⟩,⟨⟨Z663,(R Z5776 u120 120),Z663,Z663⟩,⟨Z1754,(R (R Z7844 u108 108) u116 116),Z1754,Z1754⟩,Z2672,Z4811⟩,⟨⟨(R u84 Z902 84),Z6122,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1922 u69 69),(R u126 (R u121 Z2996 121) 126),Z5022⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5476,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1174 71),Z6757,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2214 u47 47),Z3574⟩,⟨⟨Z522,Z5661,Z522,Z522⟩,⟨(R u126 Z1533 126),Z7113,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u57 Z2518 57),Z3863⟩,⟨⟨Z699,Z5812,Z699,Z699⟩,Z1796,Z2761,Z4857⟩,⟨⟨(R u84 Z947 84),Z6230,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1966,(R u121 Z3059 121),Z5220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5310 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1051,(R Z6434 u108 108),Z1051,Z1051⟩,Z2041,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u1 Z398 1),(R Z5569 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z6859 u108 108),Z1288,Z1288⟩,Z2259,Z3707⟩,⟨⟨Z574,(R Z5702 u120 120),Z574,Z574⟩,⟨Z1659,(R (R Z7288 u108 108) u116 116),Z1659,Z1659⟩,(R Z2608 u116 116),Z4554⟩,⟨⟨(R u8 Z775 8),Z5958,(R u8 Z775 8),(R u8 Z775 8)⟩,Z1830,(R u127 Z2868 127),(R Z4891 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5375,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,Z6602,Z1079,Z1079⟩,(R u121 Z2115 121),Z3422⟩,⟨⟨Z459,(R Z5609 u96 96),Z459,Z459⟩,⟨(R Z1365 u28 28),Z6892,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u126 Z2384 126),Z3741⟩,⟨⟨Z632,Z5754,Z632,Z632⟩,⟨Z1729,Z7798,Z1729,Z1729⟩,Z2658,Z4775⟩,⟨⟨(R u65 Z854 65),Z6038,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1867 u116 116),(R u121 Z2949 121),(R Z4982 u96 96)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5413,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1125,Z6715,Z1125,Z1125⟩,Z2171,Z3505⟩,⟨⟨Z488,(R Z5634 u96 96),Z488,Z488⟩,⟨(R (R Z1469 u30 30) u61 61),Z6983,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u127 (R u111 Z2439 111) 127),Z3823⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5784,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1758,Z2680,(R Z4833 u96 96)⟩,⟨⟨(R u84 Z906 84),Z6142,(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R Z1948 u46 46) u54 54),(R u57 Z3020 57),Z5034⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5491 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,Z6764,Z1197,Z1197⟩,Z2243,Z3593⟩,⟨⟨Z543,Z5668,Z543,Z543⟩,⟨(R u126 Z1545 126),Z7153,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2542 121),Z3875⟩,⟨⟨Z703,(R Z5825 u120 120),Z703,Z703⟩,Z1814,(R Z2770 u125 125),Z4863⟩,⟨⟨Z958,Z6294,Z958,Z958⟩,Z1972,(R u64 Z3088 64),(R (R Z5244 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5342 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,Z6462,Z1058,Z1058⟩,Z2061,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u65 Z422 65),(R Z5584 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6867 u116 116),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2266,Z3713⟩,⟨⟨Z583,Z5715,Z583,Z583⟩,⟨(R u65 Z1695 65),(R Z7470 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2613,Z4590⟩,⟨⟨Z797,Z5974,Z797,Z797⟩,Z1834,Z2884,(R Z4898 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5387 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6622 u116 116),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u121 Z2125 121),Z3428⟩,⟨⟨Z472,(R (R Z5614 u96 96) u120 120),Z472,Z472⟩,⟨Z1393,Z6896,Z1393,Z1393⟩,(R u126 Z2391 126),Z3776⟩,⟨⟨(R Z647 u69 69),(R Z5758 u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1741,(R Z7808 u108 108),Z1741,Z1741⟩,(R Z2662 u116 116),Z4787⟩,⟨⟨Z882,Z6058,Z882,Z882⟩,Z1871,(R u121 Z2955 121),Z5000⟩⟩,⟨⟨⟨Z290,(R Z5434 u96 96),Z290,Z290⟩,⟨(R u71 Z1158 71),(R Z6727 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2186 u108 108),Z3531⟩,⟨⟨Z492,(R (R Z5640 u96 96) u120 120),Z492,Z492⟩,⟨Z1476,Z7046,Z1476,Z1476⟩,Z2454,Z3837⟩,⟨⟨Z683,Z5796,Z683,Z683⟩,Z1762,Z2719,Z4839⟩,⟨⟨Z915,Z6166,Z915,Z915⟩,Z1953,(R u57 Z3033 57),Z5045⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R Z5500 u120 120),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u57 Z1239 57),(R Z6789 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2247,Z3609⟩,⟨⟨Z547,Z5674,Z547,Z547⟩,⟨Z1554,(R (R Z7168 u108 108) u116 116),Z1554,Z1554⟩,(R u121 Z2550 121),Z4014⟩,⟨⟨(R u71 Z739 71),Z5841,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1818,(R u126 Z2807 126),Z4870⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z6342 u116 116),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,Z1976,(R u126 Z3205 126),Z5266⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23318 ok23318)
