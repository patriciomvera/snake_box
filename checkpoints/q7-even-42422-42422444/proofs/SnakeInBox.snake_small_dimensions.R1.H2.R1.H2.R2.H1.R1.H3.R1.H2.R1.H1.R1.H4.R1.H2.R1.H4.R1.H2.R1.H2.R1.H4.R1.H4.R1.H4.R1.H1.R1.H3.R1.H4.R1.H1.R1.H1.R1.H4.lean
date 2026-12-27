import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s20145 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954857685445673004) (lf 90117) (lf 90117)) (node (lf 1515577) (lf 1103509463061299236) (lf 1515577) (lf 1515577)) (lf 15504007363) (lf 3506533)) (node (node (lf 7748434236364146507923) (lf 963870382258569270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13356277955) (lf 675621309442588684) (lf 13356277955) (lf 13356277955)) (lf 129758144512202) (lf 6443040779)) (node (node (lf 2080595991) (lf 9150566950839874437184) (lf 2080595991) (lf 2080595991)) (node (lf 1679437) (lf 6789095455934860443670) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 1080949679992864796)) (node (node (lf 24741897609229) (lf 9150548947436481200212) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571270) (lf 7231952430489609371686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309863) (lf 15301640264))) (node (node (node (lf 106663500726404) (lf 8412580087702768582708) (lf 106663500726404) (lf 106663500726404)) (node (lf 34638576050203) (lf 84664140267528) (lf 34638576050203) (lf 34638576050203)) (lf 128108474179749) (lf 3424627)) (node (node (lf 47832446984211) (lf 8412580091001303466042) (lf 47832446984211) (lf 47832446984211)) (node (lf 55531042021381) (lf 738672804676943884) (lf 55531042021381) (lf 55531042021381)) (lf 61030076833839) (lf 1026940568519524363)) (node (node (lf 12013838499) (lf 1035940071326974024) (lf 12013838499) (lf 12013838499)) (node (lf 1974477) (lf 828746997589868570) (lf 1974477) (lf 1974477)) (lf 2015422) (lf 131952938975276)) (node (node (lf 4228243495) (lf 1117010363385905238) (lf 4228243495) (lf 4228243495)) (node (lf 14564384981) (lf 891813885987192880) (lf 14564384981) (lf 14564384981)) (lf 3473717) (lf 128657088397396))) (node (node (node (lf 319495) (lf 9150539922645040398388) (lf 319495) (lf 319495)) (node (lf 12953559221) (lf 972862187813158920) (lf 12953559221) (lf 12953559221)) (lf 127008828350631) (lf 981870486713761803)) (node (node (lf 14496743572) (lf 981890277923422272) (lf 14496743572) (lf 14496743572)) (node (lf 98531217785703672605851654) (lf 909817289648668684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1666396739890462770) (lf 10469769244)) (node (node (lf 1026919682631049378) (lf 1080983764853276744) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1744981) (lf 111055640854560) (lf 1744981) (lf 1744981)) (lf 3211529) (lf 12214403126)) (node (node (lf 12550824083) (lf 1053968763756265568) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 972885279034245188) (lf 122610245001371) (lf 122610245001371)) (lf 3342663) (lf 15301640288))) (node (node (node (lf 647199) (lf 7822284278442500816950) (lf 647199) (lf 647199)) (node (lf 1581121) (lf 972868784883023880) (lf 1581121) (lf 1581121)) (lf 132506789404901) (lf 1080958476085461003)) (node (node (lf 18143888236557) (lf 8043735284817523802176) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166948361) (lf 972885277557686284) (lf 48933166948361) (lf 48933166948361)) (lf 8121147495) (lf 8855301932278463594524)) (node (node (lf 1400875) (lf 954875277631717452) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 7231952429390097743908) (lf 1761367) (lf 1761367)) (lf 3227927) (lf 12885491776)) (node (node (lf 34638307581975) (lf 134703462531080) (lf 34638307581975) (lf 34638307581975)) (lf 12913148743045081579550) (lf 3424599) (lf 819749696624312364)))) (node (node (node (node (lf 155659) (lf 1053936877919010860) (lf 155659) (lf 155659)) (node (lf 66524816023605) (lf 134705744511024) (lf 66524816023605) (lf 66524816023605)) (lf 8634112179769926238370) (lf 3359083)) (node (node (lf 10182981046450943836164) (lf 9150566945342316298294) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13624729795) (lf 747678904554258444) (lf 13624729795) (lf 13624729795)) (lf 129207784521898) (lf 112156629106699)) (node (node (lf 6375596055) (lf 1080969471202164800) (lf 6375596055) (lf 6375596055)) (node (lf 1495237412451287052) (lf 6272631657866327261206) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1121531563521933528) (lf 8855491083462813499420)) (node (node (lf 1351104630041640972) (lf 1053958868151566420) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1777753) (lf 8191183122324250886182) (lf 1777753) (lf 1777753)) (lf 3260715) (lf 16643981384))) (node (node (node (lf 2483101701) (lf 918833285130944564) (lf 2483101701) (lf 2483101701)) (node (lf 105016045559979) (lf 3221323784) (lf 105016045559979) (lf 105016045559979)) (lf 9003056068993060733092) (lf 3252619)) (node (node (lf 10256777044239291965446) (lf 981886979388538938) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 125908377247941) (lf 972859988789870604) (lf 125908377247941) (lf 125908377247941)) (lf 13503516619794991923246) (lf 1053967664244621323)) (node (node (lf 15235080355) (lf 981901273039798344) (lf 15235080355) (lf 15235080355)) (node (lf 6107603027) (lf 6789149501329412243482) (lf 6107603027) (lf 6107603027)) (lf 991345) (lf 12080185396)) (node (node (lf 1369155863667154990) (lf 1026940568519573594) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1794139) (lf 7305793459875714990136) (lf 1794139) (lf 1794139)) (lf 3359035) (lf 14362083414))) (node (node (node (lf 1188989884648439812) (lf 9150566944242804670516) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12685058205) (lf 127550328406024) (lf 12685058205) (lf 12685058205)) (lf 1044962122311188646) (lf 12214255627)) (node (node (lf 50031738724379) (lf 1053947873035092032) (lf 50031738724379) (lf 50031738724379)) (node (lf 14362927298) (lf 828755793682972684) (lf 14362927298) (lf 14362927298)) (lf 2023651) (lf 7822194192156302082076)) (node (node (lf 1026919682631049348) (lf 128649974775880) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1531270608053633044) (lf 891813885987192864) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178765) (lf 12214599734)) (node (node (lf 1387137825643986964) (lf 1117024657037197408) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 999919527894007962) (lf 3391821) (lf 16643981408))) (node (node (node (lf 1543675923) (lf 8855301946572114755638) (lf 1543675923) (lf 1543675923)) (node (lf 35737953509409) (lf 891813885987192840) (lf 35737953509409) (lf 35737953509409)) (lf 131957033582820) (lf 963869282075574283)) (node (node (lf 1279038238836817932) (lf 8855392024062220468288) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12101532535098123517960) (lf 7231817312605183361044) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 7986798647) (lf 1080949679992668188)) (node (node (lf 102815948431523) (lf 981896875395989580) (lf 102815948431523) (lf 102815948431523)) (node (lf 103367511432038939215151126) (lf 7453367401470543560740) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195163) (lf 119859653066816)) (node (node (lf 101717107859607) (lf 134700106678284) (lf 101717107859607) (lf 101717107859607)) (lf 53332690018337) (lf 3440987) (lf 7896071249239915102252)))) (node (node (node (node (lf 548899) (lf 819754094670823476) (lf 548899) (lf 548899)) (node (lf 12953526455) (lf 1103509465208782916) (lf 12953526455) (lf 12953526455)) (lf 1603338648727339076) (lf 3539307)) (node (node (lf 10537312389) (lf 1080963973644025910) (lf 10537312389) (lf 10537312389)) (node (lf 15235375299) (lf 855765297221763084) (lf 15235375299) (lf 15235375299)) (lf 15906726061) (lf 1117004865827602443)) (node (node (lf 1297071879269629980) (lf 8855464081656258527296) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 121509793849541) (lf 765694403246637078) (lf 121509793849541) (lf 121509793849541)) (lf 2007261) (lf 112161729380396)) (node (node (lf 129753983303844) (lf 9150621005030519259220) (lf 129753983303844) (lf 129753983303844)) (node (lf 53332287348809) (lf 7969876236634862157862) (lf 53332287348809) (lf 53332287348809)) (lf 3522861) (lf 125358016593996))) (node (node (node (lf 4630618117) (lf 98962489540660) (lf 4630618117) (lf 4630618117)) (node (lf 855787295844221098) (lf 118753161478152) (lf 855787295844221098) (lf 855787295844221098)) (lf 57731273482279) (lf 3473785)) (node (node (lf 14429905047) (lf 1080966172667084858) (lf 14429905047) (lf 14429905047)) (node (lf 1026937276964839618) (lf 891797393312530444) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16175177961) (lf 1117021358502264843)) (node (node (lf 1351717) (lf 1053958868151468104) (lf 1351717) (lf 1351717)) (node (lf 14295916739) (lf 7305739400187512029210) (lf 14295916739) (lf 14295916739)) (lf 925761) (lf 12080382004)) (node (node (lf 3959873587) (lf 9150612001129799385178) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224209946) (lf 7969885253729721565240) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522875) (lf 131955757547606))) (node (node (node (lf 352267) (lf 1080962874132398132) (lf 352267) (lf 352267)) (node (lf 35738356244535) (lf 882795691481792520) (lf 35738356244535) (lf 35738356244535)) (lf 62129454243941) (lf 786443)) (node (node (lf 120409073885339) (lf 7896125303430559924288) (lf 120409073885339) (lf 120409073885339)) (node (lf 126458200121538) (lf 101158828245004) (lf 126458200121538) (lf 126458200121538)) (lf 1859763) (lf 7527091322972686172188)) (node (node (lf 10847144907794593103878) (lf 1053967664244621384) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510599237829) (lf 1044943972181000224) (lf 121510599237829) (lf 121510599237829)) (lf 3162383) (lf 136351656640566)) (node (node (lf 9002857885867424759956) (lf 9150666053121420951658) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14832804045) (lf 3375445) (lf 128658296356966))) (node (node (node (lf 10403094675) (lf 1026920777310076982) (lf 10403094675) (lf 10403094675)) (node (lf 106115691421881) (lf 972885277557686280) (lf 106115691421881) (lf 106115691421881)) (lf 1925227) (lf 1116991671687872523)) (node (node (lf 990895282651873428) (lf 8412679173491640680512) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 129206375243971) (lf 828743699054985236) (lf 129206375243971) (lf 129206375243971)) (lf 16712130775) (lf 8043735265026314502172)) (node (node (lf 102266125508770) (lf 1053954470105055308) (lf 102266125508770) (lf 102266125508770)) (node (lf 122610110881943) (lf 8560181053094384680996) (lf 122610110881943) (lf 122610110881943)) (lf 3490077) (lf 128655746220096)) (node (node (lf 100617327796375) (lf 1103489670777962516) (lf 100617327796375) (lf 100617327796375)) (lf 6913040483) (lf 3162463) (lf 8486367059599694495788)))) (node (node (node (node (lf 1597573) (lf 7527136372163099492404) (lf 1597573) (lf 1597573)) (node (lf 16711622837) (lf 1103509466550960216) (lf 16711622837) (lf 16711622837)) (lf 128108474425541) (lf 3342703)) (node (node (lf 14295408773) (lf 9150639002936354357302) (lf 14295408773) (lf 14295408773)) (node (lf 46734412161093) (lf 972858889278226444) (lf 46734412161093) (lf 46734412161093)) (lf 15906676941) (lf 981902372551442443)) (node (node (lf 2617548835) (lf 9150639008433912496192) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 7969822184643240591382) (lf 7449731147) (lf 7449731147)) (lf 1810621) (lf 11543511084)) (node (node (lf 3288719399) (lf 9150566962934502342742) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 7231952432688632627242) (lf 66526963769429) (lf 66526963769429)) (lf 3309873) (lf 117661971955796))) (node (node (node (lf 13221798021) (lf 1116991671688036404) (lf 13221798021) (lf 13221798021)) (node (lf 12953559227) (lf 82465519747080) (lf 12953559227) (lf 12953559227)) (lf 108203214755541699262988326) (lf 3219847)) (node (node (lf 14563860629) (lf 1116994970223116346) (lf 14563860629) (lf 14563860629)) (node (lf 1026937276964839556) (lf 107756703186956) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 974899) (lf 105563585773596)) (node (node (lf 125906229436579) (lf 1080981565829988424) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430134419) (lf 882796790993436704) (lf 14430134419) (lf 14430134419)) (lf 3285391) (lf 131953475846196)) (node (node (lf 12550856883) (lf 1035953265466703968) (lf 12550856883) (lf 12550856883)) (node (lf 122610379350171) (lf 7969885260326791331908) (lf 122610379350171) (lf 122610379350171)) (lf 3547567) (lf 126458467762266))) (node (node (node (lf 9887797112474035109892) (lf 7084387493895012302902) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12953575611) (lf 90167335747592) (lf 12953575611) (lf 12953575611)) (lf 66528037642341) (lf 16643981323)) (node (node (lf 981886983818403986) (lf 8486421113790339317824) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 57730333745223) (lf 882806686598234124) (lf 57730333745223) (lf 57730333745223)) (lf 2007269) (lf 8486340029205837201436)) (node (node (lf 15436406946) (lf 1080990361923141704) (lf 15436406946) (lf 15436406946)) (node (lf 9003002018649834406036) (lf 6789167521225479897124) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293455) (lf 119859250413626)) (node (node (lf 1499191) (lf 134701180551176) (lf 1499191) (lf 1499191)) (lf 1826911) (lf 3490133) (lf 136355146301546))) (node (node (node (lf 12013723795) (lf 918834385984782390) (lf 12013723795) (lf 12013723795)) (node (lf 12953567416) (lf 1044943972181000200) (lf 12953567416) (lf 12953567416)) (lf 1630363545428901930) (lf 981886979388424203)) (node (node (lf 2214846491) (lf 8412697187890150195264) (lf 2214846491) (lf 2214846491)) (node (lf 128656552321218) (lf 6789149498030877360148) (lf 128656552321218) (lf 128656552321218)) (lf 2023607) (lf 981870487116922908)) (node (node (lf 128655344099490) (lf 9150611993433217990732) (lf 128655344099490) (lf 128655344099490)) (node (lf 118211661586583) (lf 828753594659766310) (lf 118211661586583) (lf 118211661586583)) (lf 3277089) (lf 14227767368)) (node (node (lf 135801968320663) (lf 1103509462121775126) (lf 135801968320663) (lf 135801968320663)) (lf 15772459235) (lf 3375461) (lf 94564443029548))))) (node (node (node (node (node (lf 155653) (lf 963864884700430380) (lf 155653) (lf 155653)) (node (lf 35737953558581) (lf 1103483074916057126) (lf 35737953558581) (lf 35737953558581)) (lf 15504007331) (lf 3539301)) (node (node (lf 1220629) (lf 8486466144289054965814) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 693635708220506124) (lf 13624713411) (lf 13624713411)) (lf 129758144512170) (lf 128649974579211)) (node (node (lf 4228112411) (lf 1026926274868412480) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 7969687076654419230742) (lf 42336231399437) (lf 42336231399437)) (lf 8121032793) (lf 1116978477548699676)) (node (node (lf 26941055082509) (lf 981901273442500692) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061571222) (lf 7305739406784581795878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326247) (lf 15435874376))) (node (node (node (lf 1089541) (lf 8633941016587685855284) (lf 1089541) (lf 1089541)) (node (lf 1414164371814629418) (lf 2147581960) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 130307497435301) (lf 3473779)) (node (node (lf 10256632915856606773254) (lf 8855301948771138011194) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747289283) (lf 765694402843820044) (lf 117111747289283) (lf 117111747289283)) (lf 13503521126143666995246) (lf 125351037239307)) (node (node (lf 15235063971) (lf 1080976068271767624) (lf 15235063971) (lf 15235063971)) (node (lf 1966284) (lf 882790193923620890) (lf 1966284) (lf 1966284)) (lf 16510599358) (lf 136350985551916)) (node (node (lf 7449468967) (lf 9150611998930776129622) (lf 7449468967) (lf 7449468967)) (node (lf 16711885015) (lf 972878680487821360) (lf 16711885015) (lf 16711885015)) (lf 3506485) (lf 131955623329876))) (node (node (node (lf 581639) (lf 963869282746941492) (lf 581639) (lf 581639)) (node (lf 12953559213) (lf 101158828113928) (lf 12953559213) (lf 12953559213)) (lf 135805189808295) (lf 1116978477548142603)) (node (node (lf 14497022102) (lf 105559559307328) (lf 14497022102) (lf 14497022102)) (node (lf 98531217821735768226848774) (lf 828753594659684364) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023669) (lf 126454307012636)) (node (node (lf 1026915284114751620) (lf 1117012562409111624) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933972254741) (lf 7382368288) (lf 48933972254741) (lf 48933972254741)) (lf 3227913) (lf 112162400469046)) (node (node (lf 6863008549520194945170) (lf 1080990361923141728) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999920078253867210) (lf 8560262136579375169606) (lf 999920078253867210) (lf 999920078253867210)) (lf 3408201) (lf 15435874400))) (node (node (node (lf 647215) (lf 8043645207327418089526) (lf 647215) (lf 647215)) (node (lf 35738356228145) (lf 93461709930504) (lf 35738356228145) (lf 35738356228145)) (lf 136904835916005) (lf 1116987273641295883)) (node (node (lf 15944730714125) (lf 954868680561950784) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259970569) (lf 107759522054156) (lf 57729259970569) (lf 57729259970569)) (lf 8121147479) (lf 9150449837458353291292)) (node (node (lf 58827831877675) (lf 8486457149184428113996) (lf 58827831877675) (lf 58827831877675)) (node (lf 48934106488855) (lf 7305739405685070168100) (lf 48934106488855) (lf 48934106488855)) (lf 3277079) (lf 112163071557696)) (node (node (lf 105015777091763) (lf 134704670638088) (lf 105015777091763) (lf 105015777091763)) (lf 14967070935) (lf 3473751) (lf 864785691287486508)))) (node (node (node (node (lf 286731) (lf 1080958476085887020) (lf 286731) (lf 286731)) (node (lf 1405189058732695606) (lf 1103489673193881656) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 1876069) (lf 3441003)) (node (node (lf 10537312403) (lf 1026920777310273590) (lf 10537312403) (lf 10537312403)) (node (lf 14161600707) (lf 765693303332175884) (lf 14161600707) (lf 14161600707)) (lf 16175177963) (lf 1026932871938015243)) (node (node (lf 35736342749213) (lf 1116998268757999680) (lf 35736342749213) (lf 35736342749213)) (node (lf 182524098150412) (lf 738672805482364950) (lf 182524098150412) (lf 182524098150412)) (lf 1121531563521933496) (lf 100067101294636)) (node (node (lf 103915460059301) (lf 1080980466318442580) (lf 103915460059301) (lf 103915460059301)) (node (lf 53332287348821) (lf 828753598283710502) (lf 53332287348821) (lf 53332287348821)) (lf 3375405) (lf 116561923440716))) (node (node (node (lf 4630585349) (lf 954862082686779444) (lf 4630585349) (lf 4630585349)) (node (lf 105015911276715) (lf 101158827950088) (lf 105015911276715) (lf 105015911276715)) (lf 9003074083391570215076) (lf 3375481)) (node (node (lf 84023517546408279781031942) (lf 102261024423994) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111747289221) (lf 738675003700232204) (lf 117111747289221) (lf 117111747289221)) (lf 1974385) (lf 1080989262411497483)) (node (node (lf 12013887651) (lf 116554675683400) (lf 12013887651) (lf 12013887651)) (node (lf 6107619411) (lf 7969741122048971030554) (lf 6107619411) (lf 6107619411)) (lf 991329) (lf 116560312827956)) (node (node (lf 1466419) (lf 1053962166686449754) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 7453367412465659838520) (lf 52232909840411) (lf 52232909840411)) (lf 3440955) (lf 125358687682646))) (node (node (node (lf 145140366778374) (lf 1026919677798645812) (lf 145140366778374) (lf 145140366778374)) (node (lf 12684992669) (lf 765702099425329160) (lf 12684992669) (lf 12684992669)) (lf 1108013067185733798) (lf 12885426187)) (node (node (lf 85232590831888008332066826) (lf 1080969471201968192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15436669122) (lf 882798990016725004) (lf 15436669122) (lf 15436669122)) (lf 2023635) (lf 810733701276532764)) (node (node (lf 1368103) (lf 131948912312392) (lf 1368103) (lf 1368103)) (node (lf 1531272257522401300) (lf 972878680487821344) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195149) (lf 125356540198966)) (node (node (lf 1387139475112755220) (lf 9150621013826612281444) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14832853205) (lf 3440973) (lf 126459138850916))) (node (node (node (lf 1812111379) (lf 9150449851752004452406) (lf 1812111379) (lf 1812111379)) (node (lf 4362543153) (lf 972878680487821320) (lf 4362543153) (lf 4362543153)) (lf 136355080093924) (lf 981883680853491723)) (node (node (lf 121506572230805) (lf 9150539929242110165056) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 7305604288900155785236) (lf 1663051) (lf 1663051)) (lf 7986667575) (lf 1116978477548503068)) (node (node (lf 129204227498147) (lf 9150566957436944203852) (lf 129204227498147) (lf 129204227498147)) (node (lf 103367511432038939215052822) (lf 7969876235535350530084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3244315) (lf 12885688384)) (node (node (lf 135802102669479) (lf 134703328296972) (lf 135802102669479) (lf 135802102669479)) (lf 6510338081) (lf 3473755) (lf 8043645201829859950636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150404814656219037748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16711622839) (lf 134703328641092) (lf 16711622839) (lf 16711622839)) (lf 1603338648727339044) (lf 3244399)) (node (node (lf 12147990677) (lf 1116992771199860790) (lf 12147990677) (lf 12147990677)) (node (lf 8338874188302428700867) (lf 882786895388639244) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177957) (lf 963886874261880843)) (node (node (lf 1297089471455674396) (lf 9150611986836148224064) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 15906480325) (lf 882787994900496406) (lf 15906480325) (lf 15906480325)) (lf 2007229) (lf 116559775957036)) (node (node (lf 129754989961386) (lf 9150639019429028773972) (lf 129754989961386) (lf 129754989961386)) (node (lf 66526963769431) (lf 7969885243834116915238) (lf 66526963769431) (lf 66526963769431)) (lf 3178801) (lf 126457528238156))) (node (node (node (lf 4630683653) (lf 1026919677798449204) (lf 4630683653) (lf 4630683653)) (node (lf 855787295844221082) (lf 693635708220506120) (lf 855787295844221082) (lf 855787295844221082)) (lf 61029942616103) (lf 3506553)) (node (node (lf 118209782145171) (lf 1116994970222919738) (lf 118209782145171) (lf 118209782145171)) (node (lf 954875284410613892) (lf 972862187813158924) (lf 954875284410613892) (lf 954875284410613892)) (lf 16175169768) (lf 98966515908636)) (node (node (lf 29140078338053) (lf 1080980466318344264) (lf 29140078338053) (lf 29140078338053)) (node (lf 14295916691) (lf 7969849208440028119066) (lf 14295916691) (lf 14295916691)) (lf 794689) (lf 125356405981236)) (node (node (lf 3691405347) (lf 9150621008329054142554) (lf 3691405347) (lf 3691405347)) (node (lf 1558295504352788506) (lf 891813888671662136) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162431) (lf 136353804124246))) (node (node (node (lf 614411) (lf 1116991671688233012) (lf 614411) (lf 614411)) (node (lf 96111964126363120197550110) (lf 891802890870751240) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 66527500755045) (lf 15301640203)) (node (node (lf 102265051635858) (lf 8043699256020504772672) (lf 102265051635858) (lf 102265051635858)) (node (lf 48933166964805) (lf 111055640854540) (lf 48933166964805) (lf 48933166964805)) (lf 1728691) (lf 819740900531290140)) (node (node (lf 10847144912193109417990) (lf 1080989262411497544) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119311307415701) (lf 6272640672762163413028) (lf 119311307415701) (lf 119311307415701)) (lf 3211535) (lf 105565599039546)) (node (node (lf 9002839869819446395028) (lf 134700106678280) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14832803997) (lf 3391829) (lf 131956831289446))) (node (node (node (lf 12013707411) (lf 1035927976699035702) (lf 12013707411) (lf 12013707411)) (node (lf 106115624304824) (lf 1044942872669356040) (lf 106115624304824) (lf 106115624304824)) (lf 61030076604459) (lf 102259413696523)) (node (node (lf 120958896808090) (lf 8855401031261475225664) (lf 120958896808090) (lf 120958896808090)) (node (lf 129207314784459) (lf 882786895388737556) (lf 129207314784459) (lf 129207314784459)) (lf 16712130743) (lf 954848889352650780)) (node (node (lf 128654404575394) (lf 1080976068271931468) (lf 128654404575394) (lf 128654404575394)) (node (lf 119311441649815) (lf 7969903257133114802212) (lf 119311441649815) (lf 119311441649815)) (lf 3522845) (lf 131954281152576)) (node (node (lf 105015642742935) (lf 1103509461987557396) (lf 105015642742935) (lf 105015642742935)) (lf 7181475939) (lf 3277151) (lf 8855301941074556616748)))) (node (node (node (node (lf 1335443) (lf 7822284277342989189172) (lf 1335443) (lf 1335443)) (node (lf 16711688377) (lf 1103509466953613406) (lf 16711688377) (lf 16711688377)) (lf 128108474425509) (lf 3482023)) (node (node (lf 14295670933) (lf 864793387868880954) (lf 14295670933) (lf 14295670933)) (node (lf 55530505183301) (lf 999880487445102604) (lf 55530505183301) (lf 55530505183301)) (lf 15906676909) (lf 117654187327499)) (node (node (lf 2886000675) (lf 9150666030031676768320) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 7969876227838769135638) (lf 6375989319) (lf 6375989319)) (lf 134156258083004) (lf 125355869110316)) (node (node (lf 4228259887) (lf 1026938369496318038) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 7305739408983605051434) (lf 66526426865737) (lf 66526426865737)) (lf 3375413) (lf 14227865684))) (node (node (node (lf 107763146588293) (lf 918833286473154612) (lf 107763146588293) (lf 107763146588293)) (node (lf 12685107381) (lf 891795194289242120) (lf 12685107381) (lf 12685107381)) (lf 128108608643271) (lf 3416479)) (node (node (lf 14564139159) (lf 918839882200711232) (lf 14564139159) (lf 14564139159)) (node (lf 1630279) (lf 108856349032460) (lf 1630279) (lf 1630279)) (lf 811091) (lf 10469572636)) (node (node (lf 125905692565637) (lf 1117010363385823304) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569923) (lf 93461709930528) (lf 14698569923) (lf 14698569923)) (lf 3318163) (lf 136351522422836)) (node (node (lf 12282388643) (lf 1053967664244621408) (lf 12282388643) (lf 12282388643)) (node (lf 121510733373595) (lf 8560181070686570725444) (lf 121510733373595) (lf 121510733373595)) (lf 3162439) (lf 128657491050586))) (node (node (node (lf 9887797121270128132100) (lf 837769592691966006) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953575607) (lf 828753594659684360) (lf 12953575607) (lf 12953575607)) (lf 62129454227529) (lf 918828887084204043)) (node (node (lf 119859250946194) (lf 8855355995265201438784) (lf 119859250946194) (lf 119859250946194)) (node (lf 48933166964745) (lf 891813885987192844) (lf 48933166964745) (lf 48933166964745)) (lf 2007253) (lf 864776895194464284)) (node (node (lf 126456052375714) (lf 1117019159478976584) (lf 126456052375714) (lf 126456052375714)) (node (lf 9002984002601856041108) (lf 7969759141945038684196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195157) (lf 12483035194)) (node (node (lf 34638441930791) (lf 16442064904) (lf 34638441930791) (lf 34638441930791)) (lf 53332690034775) (lf 3539285) (lf 136355548954736))) (node (node (node (lf 14161207443) (lf 8043735279319965663286) (lf 14161207443) (lf 14161207443)) (node (lf 12953551032) (lf 108859033698312) (lf 12953551032) (lf 12953551032)) (lf 1630361895557480490) (lf 1026922976333217803)) (node (node (lf 2214846487) (lf 8486484164185122619456) (lf 2214846487) (lf 2214846487)) (node (lf 128657491853515) (lf 7231952420594004721684) (lf 128657491853515) (lf 128657491853515)) (lf 16577781975) (lf 1026906483659112476)) (node (node (lf 1417261) (lf 9150666036628746534988) (lf 1417261) (lf 1417261)) (node (lf 122609976533143) (lf 882796790993518630) (lf 122609976533143) (lf 122609976533143)) (lf 3162407) (lf 14362001480)) (node (node (lf 9076653869361651925158) (lf 134703328296992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15369789635) (lf 3391845) (lf 1080958476085690412))))) (node (node (node (node (node (lf 286725) (lf 9150548925446248644652) (lf 286725) (lf 286725)) (node (lf 66524279136309) (lf 134703328297008) (lf 66524279136309) (lf 66524279136309)) (lf 15772442819) (lf 3408231)) (node (node (lf 46732801187861) (lf 9150548930943806783542) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161584323) (lf 81366008102924) (lf 14161584323) (lf 14161584323)) (lf 129758144315562) (lf 131948912115723)) (node (node (lf 6375596059) (lf 1035933474257371200) (lf 6375596059) (lf 6375596059)) (node (lf 182524098199620) (lf 882787994900365334) (lf 182524098199620) (lf 182524098199620)) (lf 13872496543862660726840) (lf 8486529180390187106332)) (node (node (lf 1351106279510458404) (lf 9150566961834990714964) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 9076770979996205891734) (lf 7453313359374526644262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162411) (lf 15704342600))) (node (node (node (lf 872488965) (lf 8855301945472603127860) (lf 872488965) (lf 872488965)) (node (lf 1414164371814629402) (lf 90162369495048) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 9003074085041039229124) (lf 3506547)) (node (node (lf 10256777031044682629126) (lf 9150449853951027707962) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125907840311491) (lf 82466593488908) (lf 125907840311491) (lf 125907840311491)) (lf 110620845065368920025317422) (lf 128649974775819)) (node (node (lf 11476983971) (lf 1117004865827602504) (lf 11476983971) (lf 11476983971)) (node (lf 1728595) (lf 891797393312579610) (lf 1728595) (lf 1728595)) (lf 1818814) (lf 100067638165556)) (node (node (lf 1369129474381430828) (lf 9150621006130030886998) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711885013) (lf 7305766438277950718008) (lf 16711885013) (lf 16711885013)) (lf 3522869) (lf 136353669906516))) (node (node (node (lf 145136138895364) (lf 9150548929844295155764) (lf 145136138895364) (lf 145136138895364)) (node (lf 12953559197) (lf 107756703186952) (lf 12953559197) (lf 12953559197)) (lf 1108013067185963206) (lf 11543085067)) (node (node (lf 14497022100) (lf 1026926274868215872) (lf 14497022100) (lf 14497022100)) (node (lf 98531217821735768159698950) (lf 882796790993436684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007267) (lf 131951865233436)) (node (node (lf 1026919682161262724) (lf 125351037239368) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1531272257522516036) (lf 855785088431357984) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260681) (lf 117659958689846)) (node (node (lf 1387139475112869924) (lf 1080992560946430048) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 999920078253867162) (lf 972886378545872966) (lf 999920078253867162) (lf 999920078253867162)) (lf 3457353) (lf 15704342624))) (node (node (node (lf 9961593105864873558022) (lf 864791190456238134) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 35738356162593) (lf 828755793682972680) (lf 35738356162593) (lf 35738356162593)) (lf 136905372803303) (lf 98960878764043)) (node (node (lf 18143888187405) (lf 8412670166292385923136) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745161) (lf 6051225691885624573972) (lf 57730333745161) (lf 57730333745161)) (lf 8121147447) (lf 963856087936204828)) (node (node (lf 90067113590792198824411146) (lf 9150539935839179931724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232641372183) (lf 828752498772082724) (lf 52232641372183) (lf 52232641372183)) (lf 3293463) (lf 116561118134336)) (node (node (lf 101717107957927) (lf 134705744510984) (lf 101717107957927) (lf 101717107957927)) (lf 14967062742) (lf 3490135) (lf 7527136367765052981292)))) (node (node (node (node (lf 548875) (lf 1116987273641721900) (lf 548875) (lf 548875)) (node (lf 12416639157) (lf 1103490773510832196) (lf 12416639157) (lf 12416639157)) (lf 57731139264581) (lf 3457387)) (node (node (lf 12147925139) (lf 1035927976699232310) (lf 12147925139) (lf 12147925139)) (node (lf 15235342531) (lf 81367081844748) (lf 15235342531) (lf 15235342531)) (lf 15906726117) (lf 1053954470104891403)) (node (node (lf 53328528793629) (lf 8486529200181396406336) (lf 53328528793629) (lf 53328528793629)) (node (lf 13758980293) (lf 7231862349700968775702) (lf 13758980293) (lf 13758980293)) (lf 1121531563521802424) (lf 102266124582956)) (node (node (lf 103365704237220) (lf 1117009263874277460) (lf 103365704237220) (lf 103365704237220)) (node (lf 48934106603593) (lf 7305766428382346068006) (lf 48934106603593) (lf 48934106603593)) (lf 3457325) (lf 117661435084876))) (node (node (node (lf 1409392645) (lf 963869282075738164) (lf 1409392645) (lf 1409392645)) (node (lf 105015911276699) (lf 107756703023112) (lf 105015911276699) (lf 105015911276699)) (lf 9003074085041038983332) (lf 3408249)) (node (node (lf 12282159251) (lf 1026922976333332538) (lf 12282159251) (lf 12282159251)) (node (lf 125907840311429) (lf 828746997589819404) (lf 125907840311429) (lf 125907840311429)) (lf 62129856913457) (lf 1117018059967332363)) (node (node (lf 15235113123) (lf 1026937269984591944) (lf 15235113123) (lf 15235113123)) (node (lf 14430150867) (lf 7010591495007622332442) (lf 14430150867) (lf 14430150867)) (lf 991297) (lf 117659824472116)) (node (node (lf 3691421747) (lf 1080983764853325914) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275530) (lf 882806689416904760) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473723) (lf 126458199326806))) (node (node (node (lf 106507) (lf 1035926877187604532) (lf 106507) (lf 106507)) (node (lf 7084401006900703232156) (lf 90163174998024) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1108012517094375590) (lf 13690830859)) (node (node (lf 85232590957989897410068490) (lf 1116998268757803072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 126458200121538) (lf 891806189405683724) (lf 126458200121538) (lf 126458200121538)) (lf 2023603) (lf 8486313007608072929308)) (node (node (lf 56628540203047) (lf 136347495694408) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311307530389) (lf 891820483057057824) (lf 119311307530389) (lf 119311307530389)) (lf 3244301) (lf 126456051843126)) (node (node (lf 101716973625493) (lf 9150639028225121796196) (lf 101716973625493) (lf 101716973625493)) (lf 14832853197) (lf 3457357) (lf 131956697071716))) (node (node (node (lf 1812127763) (lf 954863182198407222) (lf 1812127763) (lf 1812127763)) (node (lf 4362543137) (lf 101162452189192) (lf 4362543137) (lf 4362543137)) (lf 136355549880550) (lf 1026919677798285323)) (node (node (lf 103364630364308) (lf 8043744292016778559552) (lf 103364630364308) (lf 103364630364308)) (node (lf 58829979623499) (lf 7969687075554907602964) (lf 58829979623499) (lf 58829979623499)) (lf 2040055) (lf 918820092333621276)) (node (node (lf 129205167038635) (lf 1026932871938179148) (lf 129205167038635) (lf 129205167038635)) (node (lf 122610110882003) (lf 8560172045895129923620) (lf 122610110882003) (lf 122610110882003)) (lf 3277083) (lf 125357211287616)) (node (node (lf 105015642841255) (lf 134704670638092) (lf 105015642841255) (lf 105015642841255)) (lf 6510288929) (lf 3490139) (lf 864785692898099244)))) (node (node (node (node (lf 1204357) (lf 7084387492795500675124) (lf 1204357) (lf 1204357)) (node (lf 12953526453) (lf 1103500669249847366) (lf 12953526453) (lf 12953526453)) (lf 1603336999258325028) (lf 3285391)) (node (node (lf 14295474325) (lf 9150611981338590085174) (lf 14295474325) (lf 14295474325)) (node (lf 1613893) (lf 891794094777597964) (lf 1613893) (lf 1613893)) (lf 16175177933) (lf 981901273039798283)) (node (node (lf 1297089473536073758) (lf 8855473088855513284672) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1062970472097464516) (lf 7231952421693516349462) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1941725) (lf 117659287601196)) (node (node (lf 129754989961380) (lf 9150666041026793046100) (lf 129754989961380) (lf 129754989961380)) (node (lf 66526426882121) (lf 8560262118987189125158) (lf 66526426882121) (lf 66526426882121)) (lf 3211569) (lf 131955086458956))) (node (node (node (lf 11074183301) (lf 1035926877187407924) (lf 11074183301) (lf 11074183301)) (node (lf 855787295844155546) (lf 81366008102920) (lf 855787295844155546) (lf 855787295844155546)) (lf 61029808136231) (lf 3539321)) (node (node (lf 117659959222418) (lf 8043744288718243676218) (lf 117659959222418) (lf 117659959222418)) (node (lf 1026932878448541828) (lf 90162369658892) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 974947) (lf 100066027552796)) (node (node (lf 55528894341157) (lf 1117009263874179144) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698602707) (lf 882795691481792544) (lf 14698602707) (lf 14698602707)) (lf 3187075) (lf 126455917625396)) (node (node (lf 12282405043) (lf 9150639022727563657306) (lf 12282405043) (lf 12282405043)) (node (lf 122610379350227) (lf 8560262128882793775160) (lf 122610379350227) (lf 122610379350227)) (lf 3309887) (lf 14630518874))) (node (node (node (lf 42334217805837) (lf 9150611980239078457396) (lf 42334217805837) (lf 42334217805837)) (node (lf 11732417495893935570990) (lf 909817289648668680) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 57731273498697) (lf 15435874315)) (node (node (lf 119857237680274) (lf 918839883542921280) (lf 119857237680274) (lf 119857237680274)) (node (lf 57729259987013) (lf 118753161773068) (lf 57729259987013) (lf 57729259987013)) (lf 1108019663920054450) (lf 8486322014807327686684)) (node (node (lf 127005875298467) (lf 1117018059967332424) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510330671253) (lf 6789149506826970382372) (lf 121510330671253) (lf 121510330671253)) (lf 3244303) (lf 12482838586)) (node (node (lf 9002857884217955877012) (lf 134700240912392) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832738461) (lf 3424597) (lf 136354877866086))) (node (node (node (lf 14161191059) (lf 1080963973643829302) (lf 14161191059) (lf 14161191059)) (node (lf 106115624304824) (lf 107759522054152) (lf 106115624304824) (lf 106115624304824)) (lf 1630363545429098570) (lf 954865381221548043)) (node (node (lf 990895282651873428) (lf 9150548936441364922432) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 129207314768067) (lf 891794094777696276) (lf 129207314768067) (lf 129207314768067)) (lf 2023655) (lf 8043744272225569259548)) (node (node (lf 128655344107691) (lf 1117004865827766348) (lf 128655344107691) (lf 128655344107691)) (node (lf 122609976631495) (lf 972867686848200740) (lf 122609976631495) (lf 122609976631495)) (lf 3178785) (lf 136352327729216)) (node (node (lf 135802505322663) (lf 1103489670912180246) (lf 135802505322663) (lf 135802505322663)) (lf 7181492323) (lf 3318163) (lf 9150449846254446313516)))) (node (node (node (node (lf 1597587) (lf 8043645206227906461748) (lf 1597587) (lf 1597587)) (node (lf 1116998273120780468) (lf 134705744560232) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 125909316706469) (lf 3359091)) (node (node (lf 99516339626117) (lf 7822284280641524072506) (lf 99516339626117) (lf 99516339626117)) (node (lf 55531042054213) (lf 1044916484389896204) (lf 55531042054213) (lf 55531042054213)) (lf 15906480301) (lf 1117010363385823243)) (node (node (lf 11208532131) (lf 963882476215304264) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 8560172038198548529174) (lf 7449731143) (lf 7449731143)) (lf 16577716415) (lf 126455380754476)) (node (node (lf 7449485359) (lf 1053959967663194198) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769417) (lf 7453367404769078444074) (lf 66526963769417) (lf 66526963769417)) (lf 3391797) (lf 125358553464916))) (node (node (node (lf 73735) (lf 9150503893848021368884) (lf 73735) (lf 73735)) (node (lf 12685107373) (lf 84664543035400) (lf 12685107373) (lf 12685107373)) (lf 135805324288199) (lf 3383707)) (node (node (lf 14564139157) (lf 954868679756546112) (lf 14564139157) (lf 14564139157)) (node (lf 56630687899719) (lf 118753161641996) (lf 56630687899719) (lf 56630687899719)) (lf 811059) (lf 116558702215196)) (node (node (lf 125906229436549) (lf 119853210615880) (lf 125906229436549) (lf 125906229436549)) (node (lf 14698569875) (lf 891806189405683744) (lf 14698569875) (lf 14698569875)) (lf 3383707) (lf 102266795671606)) (node (node (lf 12282388627) (lf 1080989262411497568) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 891820485741428804) (lf 122610245066955) (lf 122610245066955)) (lf 3227975) (lf 131956025983066))) (node (node (node (lf 253963) (lf 9150422830154240180278) (lf 253963) (lf 253963)) (node (lf 12819325111) (lf 882796790993436680) (lf 12819325111) (lf 12819325111)) (lf 66527500738633) (lf 94564442800139)) (node (node (lf 1286173) (lf 9150503900445091135552) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 972881979022753804) (lf 57729259986953) (lf 57729259986953)) (lf 2007221) (lf 864776896805077020)) (node (node (lf 15436529831) (lf 1080992560946430024) (lf 15436529831) (lf 15436529831)) (node (lf 9003002017000365523092) (lf 828752495148138532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277077) (lf 131953878499386)) (node (node (lf 34638441930775) (lf 134702522892296) (lf 34638441930775) (lf 34638441930775)) (lf 105784551419033653416149022) (lf 3359063) (lf 810742497369554988))) (node (node (node (lf 12013756563) (lf 954863183003811894) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 1044953867785797640) (lf 1597507) (lf 1597507)) (lf 130307900137643) (lf 1116994970222805003)) (node (node (lf 4228128799) (lf 8634058116775067467840) (lf 4228128799) (lf 4228128799)) (node (lf 1053962173263995074) (lf 7305739396888977145876) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16577781943) (lf 1035913683048071196)) (node (node (lf 26941055131685) (lf 963886874932985940) (lf 26941055131685) (lf 26941055131685)) (node (lf 135804653068439) (lf 891803990382477350) (lf 135804653068439) (lf 135804653068439)) (lf 3227943) (lf 14630469704)) (node (node (lf 9076626847213796245654) (lf 134704670638112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15369789603) (lf 3424613) (lf 1116987273641525292))))) (node (node (node (node (node (lf 548869) (lf 981879283209945132) (lf 548869) (lf 548869)) (node (lf 66524816023607) (lf 134704670638128) (lf 66524816023607) (lf 66524816023607)) (lf 15772442787) (lf 3457383)) (node (node (lf 10182836931262867980292) (lf 981884780768084022) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 15235326147) (lf 738671705165299724) (lf 15235326147) (lf 15235326147)) (lf 1062978719843958954) (lf 981896874993221643)) (node (node (lf 4228112407) (lf 1053947873035288640) (lf 4228112407) (lf 4228112407)) (node (lf 182524098199564) (lf 891795194289324054) (lf 182524098199564) (lf 182524098199564)) (lf 136904835801273) (lf 8634112140179386712092)) (node (node (lf 1351106279510458380) (lf 1026937269984690260) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 9076798001593970114710) (lf 7969822193439333613606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195179) (lf 16107044936))) (node (node (node (lf 1409359877) (lf 9150449850652492824628) (lf 1409359877) (lf 1409359877)) (node (lf 1414162721943142426) (lf 93461307031560) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9003074085041039229092) (lf 3539315)) (node (node (lf 10256777044238822162438) (lf 954865381221662778) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125908377182403) (lf 828744798566531084) (lf 125908377182403) (lf 125908377182403)) (lf 13503521126143398363182) (lf 136347495694347)) (node (node (lf 12013854883) (lf 963886874261880904) (lf 12013854883) (lf 12013854883)) (node (lf 5839167571) (lf 972862187813208090) (lf 5839167571) (lf 5839167571)) (lf 16510599358) (lf 105565196386356)) (node (node (lf 1369155862660497452) (lf 9150639020528540401750) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 136354006221012) (lf 7969849224932702535736) (lf 136354006221012) (lf 136354006221012)) (lf 3277113) (lf 119861129461846))) (node (node (node (lf 1188989884648439812) (lf 981883681256456244) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12685058221) (lf 108856349032456) (lf 12685058221) (lf 12685058221)) (lf 1108013067185963174) (lf 12080021515)) (node (node (lf 1269787) (lf 1035933474257174592) (lf 1269787) (lf 1269787)) (node (lf 127008023044291) (lf 972868784883023884) (lf 127008023044291) (lf 127008023044291)) (lf 2007219) (lf 136349911810076)) (node (node (lf 8412526040113556504708) (lf 126450683084872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1531272257522515988) (lf 882806686598234144) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3293449) (lf 119858981978166)) (node (node (lf 1387139475112869908) (lf 1117021358502264928) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 990912328639266970) (lf 1044953868188581976) (lf 990912328639266970) (lf 990912328639266970)) (lf 3490121) (lf 16107044960))) (node (node (node (lf 1204243) (lf 8412580088802280210486) (lf 1204243) (lf 1204243)) (node (lf 4362592289) (lf 101158828245000) (lf 4362592289) (lf 4362592289)) (lf 136905372803301) (lf 954862082686615563)) (node (node (lf 1279039888305635348) (lf 8634031095177303195712) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12101532535098123534404) (lf 6789095454835348815892) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 7986798679) (lf 85768350007324)) (node (node (lf 90068884532267569981440010) (lf 963882476886474828) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 103367511432038939215151174) (lf 7305793448880598712356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326231) (lf 117660629778496)) (node (node (lf 105015777091751) (lf 16442572808) (lf 105015777091751) (lf 105015777091751)) (lf 6510338137) (lf 3359067) (lf 7822284272944942678060)))) (node (node (node (node (lf 286739) (lf 9150638997438796218412) (lf 286739) (lf 286739)) (node (lf 136901614297269) (lf 1103500669115629636) (lf 136901614297269) (lf 136901614297269)) (lf 57731139018789) (lf 3506539)) (node (node (lf 14295408787) (lf 1053942375477149750) (lf 14295408787) (lf 14295408787)) (node (lf 14161633475) (lf 828743699054886924) (lf 14161633475) (lf 14161633475)) (lf 15906726093) (lf 1080976068271767563)) (node (node (lf 53330676293661) (lf 8634103152771341254720) (lf 53330676293661) (lf 53330676293661)) (node (lf 14832738507) (lf 6789149499130388987926) (lf 14832738507) (lf 14832738507)) (lf 2007277) (lf 105564659515436)) (node (node (lf 1062952877763674276) (lf 9150611997831264501844) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 66526426882133) (lf 7305793449980110340134) (lf 66526426882133) (lf 66526426882133)) (lf 3506477) (lf 13690994764))) (node (node (node (lf 2483134469) (lf 981883680853655604) (lf 2483134469) (lf 2483134469)) (node (lf 105015911211163) (lf 111055640559624) (lf 105015911211163) (lf 105015911211163)) (lf 1892455) (lf 3449251)) (node (node (lf 14429642899) (lf 1035930175722291258) (lf 14429642899) (lf 14429642899)) (node (lf 125908377182341) (lf 882790193923571724) (lf 125908377182341) (lf 125908377182341)) (lf 7584210993) (lf 1080992560946429963)) (node (node (lf 8338730055520019054755) (lf 1035944469373550664) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698586323) (lf 7231952423892539605018) (lf 14698586323) (lf 14698586323)) (lf 925793) (lf 119858847760436)) (node (node (lf 3959857203) (lf 1117012562409160794) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275482) (lf 7453376419664914595896) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506491) (lf 128657222615126))) (node (node (node (lf 221195) (lf 1053941275965521972) (lf 221195) (lf 221195)) (node (lf 1564735) (lf 828752495148040200) (lf 1564735) (lf 1564735)) (lf 1908841) (lf 14227767307)) (node (node (lf 102814874558611) (lf 7822338327135587500096) (lf 102814874558611) (lf 102814874558611)) (node (lf 15436792007) (lf 909820588183601164) (lf 15436792007) (lf 15436792007)) (lf 1859795) (lf 819740898920677404)) (node (node (lf 10846928735012479320070) (lf 1035953265466703944) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117112149942421) (lf 1044942872669356064) (lf 117112149942421) (lf 117112149942421)) (lf 3293453) (lf 131953610063926)) (node (node (lf 9002857885867424759972) (lf 9150666050922397696102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832853149) (lf 3490125) (lf 136354743648356))) (node (node (node (lf 10134659219) (lf 100062001168438) (lf 10134659219) (lf 10134659219)) (node (lf 4362477601) (lf 891820483057057800) (lf 4362477601) (lf 4362477601)) (lf 136355549880548) (lf 1116991671687872519)) (node (node (lf 120956816408724) (lf 963875879816708160) (lf 120956816408724) (lf 120956816408724)) (node (lf 120410282221763) (lf 738671705165398036) (lf 120410282221763) (lf 120410282221763)) (lf 16712130791) (lf 7896161312436369653788)) (node (node (lf 129205167022243) (lf 1035940071327137868) (lf 129205167022243) (lf 129205167022243)) (node (lf 122610110881991) (lf 7969885242734605287460) (lf 122610110881991) (lf 122610110881991)) (lf 3440925) (lf 126456722931776)) (node (node (lf 105015642841239) (lf 134705744510988) (lf 105015642841239) (lf 105015642841239)) (lf 1859683) (lf 3539291) (lf 8412580083304722071596)))) (node (node (node (node (lf 1335429) (lf 864790089333997620) (lf 1335429) (lf 1335429)) (node (lf 136902151184565) (lf 1103509465343000646) (lf 136902151184565) (lf 136902151184565)) (lf 1603338648727093284) (lf 3309935)) (node (node (lf 12147925125) (lf 9150620988537844842550) (lf 12147925125) (lf 12147925125)) (node (lf 55531042021443) (lf 909808493555515404) (lf 55531042021443) (lf 55531042021443)) (lf 16175177901) (lf 1117009263874179083)) (node (node (lf 1335331) (lf 8855491103254022799424) (lf 1335331) (lf 1335331)) (node (lf 6375989323) (lf 7305739397988488773654) (lf 6375989323) (lf 6375989323)) (lf 1941693) (lf 119858310889516)) (node (node (lf 3288719403) (lf 981902372954128470) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332425) (lf 828755793683021866) (lf 53332287332425) (lf 53332287332425)) (lf 3244337) (lf 136353133035596))) (node (node (node (lf 13221666949) (lf 1080962874132201524) (lf 13221666949) (lf 13221666949)) (node (lf 846779546229620890) (lf 828743699054886920) (lf 846779546229620890) (lf 846779546229620890)) (lf 108203214782563847118798886) (lf 3187075)) (node (node (lf 12416376981) (lf 1080966172667281466) (lf 12416376981) (lf 12416376981)) (node (lf 1026937276495052932) (lf 101158828113932) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 974931) (lf 102265050841116)) (node (node (lf 125905692565667) (lf 117654187327560) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430134467) (lf 828753594659684384) (lf 14430134467) (lf 14430134467)) (lf 3260675) (lf 128654940913716)) (node (node (lf 12550840499) (lf 9150666044325327929434) (lf 12550840499) (lf 12550840499)) (node (lf 122610379350219) (lf 972878681964478520) (lf 122610379350219) (lf 122610379350219)) (lf 3350935) (lf 125358956118106))) (node (node (node (lf 9887652997285959254020) (lf 9150639001836842729524) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106115691405495) (lf 972867685371379720) (lf 106115691405495) (lf 106115691405495)) (lf 66527500755017) (lf 16107044875)) (node (node (lf 119859250954395) (lf 8412634137495366893632) (lf 119859250954395) (lf 119859250954395)) (node (lf 40136939708425) (lf 855785088431357964) (lf 40136939708425) (lf 40136939708425)) (lf 2040053) (lf 7084387479601361141788)) (node (node (lf 12215181474) (lf 1053968763756265544) (lf 12215181474) (lf 12215181474)) (node (lf 9003002018649834406084) (lf 7231871364596804927524) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260687) (lf 116560715481146)) (node (node (lf 9002857885867424645268) (lf 16441933832) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 995415378645057692) (lf 3473749) (lf 131957099724906))) (node (node (node (lf 10403111059) (lf 1116992771199664182) (lf 10403111059) (lf 10403111059)) (node (lf 12953567420) (lf 972886377069330440) (lf 12953567420) (lf 12953567420)) (lf 1630363545429098538) (lf 963872580610506763)) (node (node (lf 120958896808084) (lf 981890278326222912) (lf 120958896808084) (lf 120958896808084)) (node (lf 119860459299010) (lf 972858889278324756) (lf 119860459299010) (lf 119860459299010)) (lf 2023639) (lf 8634040082585348653084)) (node (node (lf 1053944578930204834) (lf 8486529206778466173004) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 122609976631447) (lf 6789167522324991524902) (lf 122609976631447) (lf 122609976631447)) (lf 3244321) (lf 13690830920)) (node (node (lf 135802505322647) (lf 1103500666028621846) (lf 135802505322647) (lf 135802505322647)) (lf 15504023779) (lf 3514795) (lf 954857684640268332)))) (node (node (node (node (lf 1597603) (lf 864790090944610356) (lf 1597603) (lf 1597603)) (node (lf 1531963) (lf 81365202731016) (lf 1531963) (lf 1531963)) (lf 130307766132901) (lf 3391859)) (node (node (lf 7822230220957683957892) (lf 864793389479493690) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 55531042086981) (lf 81371242594316) (lf 55531042086981) (lf 55531042086981)) (lf 62129856929895) (lf 119853210615819)) (node (node (lf 11476967587) (lf 112156629106760) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 738675003700281370) (lf 7449862223) (lf 7449862223)) (lf 2015454) (lf 128654404042796)) (node (node (lf 4228243499) (lf 1080981565830070358) (lf 4228243499) (lf 4228243499)) (node (lf 136903762043093) (lf 882806686598234160) (lf 136903762043093) (lf 136903762043093)) (lf 3424565) (lf 126458065109076))) (node (node (node (lf 188423) (lf 954862083492184116) (lf 188423) (lf 188423)) (node (lf 12685107357) (lf 828746997589819400) (lf 12685107357) (lf 12685107357)) (lf 128108608413863) (lf 10469212171)) (node (node (lf 12349259924) (lf 963875879145504832) (lf 12349259924) (lf 12349259924)) (node (lf 98530627489893313900199942) (lf 828752495148040204) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 679987) (lf 119857237147676)) (node (node (lf 810742502000967812) (lf 1026940568519524424) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8043744303020015894674) (lf 107756703318048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178761) (lf 105565330604086)) (node (node (lf 12550824099) (lf 1117018059967332448) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 8560262135479863541828) (lf 122610245066907) (lf 122610245066907)) (lf 3293511) (lf 136354072559706))) (node (node (node (lf 385055) (lf 7527136373262611120182) (lf 385055) (lf 385055)) (node (lf 105565935583414) (lf 891803990382395400) (lf 105565935583414) (lf 105565935583414)) (lf 66528037642313) (lf 1053936877918584843)) (node (node (lf 18143888236565) (lf 7896161332227578953792) (lf 18143888236565) (lf 18143888236565)) (node (lf 57730333745221) (lf 909834881834975244) (lf 57730333745221) (lf 57730333745221)) (lf 2023543) (lf 8412580074508629049372)) (node (node (lf 126456052375714) (lf 1117021358502264904) (lf 126456052375714) (lf 126456052375714)) (node (lf 9003002018649834291348) (lf 882795691481890852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162391) (lf 136351925076026)) (node (node (lf 31339772698647) (lf 134703328296968) (lf 31339772698647) (lf 31339772698647)) (lf 12913153249393488019486) (lf 3408215) (lf 819749695013699628))) (node (node (node (lf 14161240211) (lf 9150539923744552026166) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 118754638495752) (lf 4765294659) (lf 4765294659)) (lf 129207851638955) (lf 119852807815179)) (node (node (lf 6375612447) (lf 8855419045659984740416) (lf 6375612447) (lf 6375612447)) (node (lf 128657491845314) (lf 7969822183543728963604) (lf 128657491845314) (lf 128657491845314)) (lf 16577650871) (lf 1053928081825988636)) (node (node (lf 26941055131661) (lf 8855401042256591503444) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804116066455) (lf 7010591501604692099110) (lf 135804116066455) (lf 135804116066455)) (lf 3260711) (lf 786504)) (node (node (lf 9076653868811560468630) (lf 1103500666968145956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15772475619) (lf 3457381) (lf 918828888426643500))))))
set_option maxRecDepth 524288 in
private def p20145 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32660da81ce992f011c6378058890f123c2434c9587f21092649c48b090932461d480cc991f125428d406f80de02d2646c42f0595322e14382b6991317341824c8783ee07bc26a4c8585020dbc1644c83835e088a640c3d106b131fe0128c5e98ef12c428d4c4f803e0ad25fac2e5009518f626b851a8c77066421984ad17ea054231bc3650155044e2dc81128ad716c4260455d814a15ac06540138aba004a317c3d10a35189e29b859a832313dc28f418d8322145c0c64625891e12543eb45e58bca188a30cc21f04c2097a2a6c0570c321532310c1a70a620692143c287050a135230fcc470a8e317a30dc32905320d1230cc54318bd153e026854e829301040a4453b808214ea024c0430091185e07d8c4e8c2b013463b4047807a011a0a7c041029d016e026805a8197013c06540cd809e0332160c0430581015e0268056857f010c15f42c580860b12161c04305850546020815082a701040a940ab807e02aa052c03f0149029e01f80a6815300fc0544059809a01620b3c05102cd17f631786208bc318bc2f045f78c5e17f22e4c63b0b9116e631b861e8b6316e42d845a58b7216922c8c5b90b2115ce2dc85728bcb17dc2f245d98bee17622e7c5f70b9d171e2fb85c68ae317dc2b8460d8c361832303c61b0c0d173630d85cc8b8b186c2e245ff8c3617fa29bc63d0a6d182631e86088b6f16dc30c45f58bea185a2f9c6150be5169e30a85a68af318542bc44c18c4e1302311c6250981187631184c08a6f187426040138a6e004a022c03d0089315e036803f18ad309e1e98c26825313c4094442789b2109a0e9c4dd03a5075626e81d48a13135c284435989b60d62212c4d9084910b626c842c88531364214442b89b210aa1afc4db06bd0d6e26d835a86af136c1ab435d89b60d720e8c4dd03a1075e26e81d6839f13740e7450b89ae142a286c4d70a19306e2778c1a97d313745f44c7d85120b22634c3fb05250116634804498b31014010458d8c361632077c4990a3503b6077851901d931160cd82650349045629781148b6b17d42da454f833231140bf854e8c5301340c1802f00ad158603880208aaf04740a140658aae01922aec6150ab9155601e8065007a1554314856118b131ee2dd853e98bf00f4022404b807a012a29dc53b00c916f60328c5f0149154603285510aaa18dc314853f0b7a011c00382be98f307840074c77804a016a30fc55100c905260a481508b0318ec30f84c08a9f015c2a7858098eb00f4014804498cb150c2cb4c4f8332003e01e8c650bea16040a7800f000a313a632c03d0a8e1594632453b8a76054a2b5cc610ad531ce08f81928b8316dc2e04c31986218e2638c11f027d154e2a9806498d331a4088456d823a15b2637c5430a9915de19583db075d05960288164814700f407d8111014631842bb454f8bea153a2acc55900c9174e31d85d298db06bc0e34c6b835e089231cc1af0389156e2ad86390a81312606481af1891161631b85848afb18a42be4c698aee150e314854298ab010462a4c5d807e019462f80aa9893071461182248b5318f42d4454b8c72152a2c9c593034d161e2608c490bf115ee31c85868a7731742be453581f2038403280590aa218dc2a440498af6160429a853b0a7e16fc0244c5b8aaa0192024cc5b0091319e31485bc8a7300fc29c4c65808a000c05145958a9618e42ca4c63807e028a29cc53900c93186314856098bf158462ec6290aa914e629c85568b3314ec2cc4c5b800e0b022afc6370abd30fe0228065187e14fa2b6c1e702ad158e30a856c8a7314e42b180a298b3055c0ec80a29897312c2bd4c578202028a62ac0270089314e31b857a8ad318e42b44c51823e05e22ddc6370b75044e2ba8112989f028c0228c4d8abe312e31b853e989318f430e4c478a7616020a4c58100ca14ec2ac41418282005c0a44c458236053a621c07701b531060d2859380ca164c61fc6370aa130f608e8156987704740ac4c398032007c09f4c23984616a2094c4db073e1432093c1270252135261bc24507aa03ca61ac0b103f930ce06480e6986318b42cec63b0b3930b626e8c2c985f139c15e8366985b06d40e84c2b97ce0082614c23f0126135c0db821903a1309e04a80f0984b136c19683a107a602541ac4c238c7a166a610c329068d188631084c08adf15bc2eac62f0ba9179e27685208a7b14f42f383ac8bdb17b42fb85ae983f174460ec63d0bcd306e26b84650a11306626085e90c5e188260bc367182b17442eec63d0bb9304e10d827a9823303426a4c0f8ade167e317859e981b006c00e840897b313145ec4c0b848a146a604c38d180f0c9c1a24c05802a00741594c03846e300608f817297ff047c0c5817097fb09641194bfb86f60dd40404bf985120bda5fbc28905fd2fd60d3857b0c6e164a5f9c23d046d16ce31b85b297e3090c28d4bef859613ec1644bed8c2a158a5f5c2cb087610f426a4be9847606dc0e74be78242048c26a45f18c6e17c25f2c7f5047a22925f1c4d709da14325efc28317bd2f8614082ca97bf0c3417b4bdd827a04e40104bdb87aa092c28d4bd9848a2f5e1ea851a97ab04940b845fb8c7617ea5e9c2ed07652f4603f80d492ff25fc4c5838f133d25fe1c9839912fd0cce198833300412f3e092815e979b0f6c19583ac97970e445e4c2bd05cd) (ReplayFast.packedGroup 6 0x1342c783078b9e0c1a2c5c58b093219322c5c58b0d16125435586118a5e1a8a2c5c04d00a2162c6ff865b092a123c3578661198e04d466986108cb737fc02680510d1e196c24581350d1a33a60c48ce9198d37fe24b849d0d1d162e2c58645093a1932344c5290cc507ee0dc81fa8b17013402881350312162c3048cc70a5e1a2424786a49bfb09642904dfb84b636526fcc23b0461156e00d8015028915462a88001001a156a0adc11d02b532be1fc848d084d0d0e1a184828c3f187c0a9406f80de0312622c17d1889012665780489bef13dc19a83e3070134de1f18d02813f00d404f4b27853e31ea559cab31a6e2c9a6f9c45b1be537d63c08df388be1f3a6f8c29f053a1dda2a6c0250a9937be08f81429bdb0cbc1e24deb880600820edc12502e506860d081db0a750bc6247840505e212026f4cde911c60e3c4854de987160e4c4754de782da063a6ccc4351b3137660728dd89bcb0ca41a24de3823236826f0c3c101a92ffe1148bfe9bbf03ec2de4ddd827e10aa6edc1d91a292ace07280df156537660c180569baf0b8c506404581f601126eac10b0349374e07280589ba313fc0ff4dcf884a3736267835c9b97078430b4dc98306016a6e3c5db0b4a072a5ddc6350a0929be0cc85b90b7a14fc0018c5e85bf14fc62f42d985b20b7c5374bb99b8e2ee41728bba9b8f0b841718bc2977f0b5c16e82db177d371608d814894f3355420b4a7394f20b4c5394d2d8afa054263cc4ed0a112f5e28285370c552c9627a844c9577133c2648384956313745eb4535809e14d2225c1a118f1112622584c9089128f624e8bf0946b28d459280e3157528d607280df156128ce1798480944704046964a21944228d450f80e1146528865108a2301c628f2510c0e501be2882617c135082d30561938c15185d32be0088005195d370e276850a9b830fc42084dbf864e30ba6dec24304f536ee1e68cec9b73126c28d4db784362f8a6dac4f31963084c286427f84fe32c26d9c627038936c667c8d0a9b5f092c6874dad8476146a5ebc24917ad36ae12c823904ed36a61e7851a9b4f351c6364c15982a0d126d2c2470285178e2e285e28bcb139c2f28c2e84a703f41294da389fe0a2a6d0c1990291012602481509b3f133c269812e9b3b08f41194d9b879e03da6ccc1a302a1365e14182f69b2b13e42904d93833a316a6c8c12702ad363e11f8bd69b1b0eac0664d8b852213526c4c3c117f1157601b82b480db040403680df0ab9361e15780350855361630685ea9b0718242cd463589ca137c29585290a5a2244484825b0a4110362cd85a50a6e18d420685049b0308e428d4d7f89ea147a6bec32d09fe13526bdc29d1a970fcc20844b7896e12e46a54d17841a345a6bcc33507860ae41c34d7788aa0fc420883051a3b173c3004475893e0fd423a4bb3849634725d6cbad14da0b5c5d94d7594b62e0416b8b829ae72ddc5c28473171535c61f98d6f882633e667c86029adb0e942864d6b89ea14826b4c24f0a41359e276851e9acb13b46b1c3d90a3d3586277850a9abf0a7c6aec6231ab717641a24d598bb2188a578c4930a352b9e5788ae701c22a3a6abc4131aab17fc2d04d53835a071a253c319094e17d42ac4d5195de03845434d4f87e6104a6a6c3f302c60bb423d4d4b868e35260e38d478b4a176a6a2c3af1a870f642914d4188ce142269fc60d0b592cb62ff841095af2b5c5964ced89ba33b269ec24504e934ee278850c9a73146413d4d3781c62af269ac4f1074614325a2c33507c60f2256bcad701c22d12626c12502b11e2e6268c6289771e743c5829b0ef112d625a84bb06cd34ce5f083849a6316a41114d2f825604b426a4d2d80da16f2695c22f01a534a624584809a4f047c0b84cdd866a337263dc3f30829156e63d82be8687122424782f681130b841a180470ab60222692c07d01b516f601f85bc9a4700e40104d218802347e27e84d49a3b12740c945958b2a069a68dc077016934661b782ce9a2f06d412481d09a2b08bc12f4d13845e05c2688c4f3041e1432687c3d501ed343610c81d09a170fc42094d09864e0e2c1a34d0781260742682c4f308ce142a681c3350789340603880d299ff0cbc1ab4cfd8916146a67dc21b0a190ae614482ca85630ac400c82b8999f119c6674cf98b4a071267bc3cb065e0d6267ac5d30bf6104425d834499e70cbc1ae4cf1865a0d6a142c4cf084e109401c8285056533be196835899db090428d4ceb836a074a674c6090b15339e154842a99cb308c6364ce387f21202670c3cd05e60f0a66fc3cf19bb03441e24cdb87fa0fec0104cd9865e0f0a66bc23d0a35335604280e899a716440c44cd182da120a667c3f9084d33360b68230999706bc1134cc980a601341834cc780a601446614cc58a3a08ca661c3f308f5330624b8bf0997f0ca41d945bf808216fc6338c4718b6002c0a84cbd802a04fa65dc3cd078d32e614082c8839b073401a814484a7066c1328252996f137426c8144996b0ffc2404cb3833609942ac85b504a532c601582d7195f0b0463dcc7b008d32b619a83c2995701dc0694ca9877e2f42653c4f70a41329605a83710189328e140837b059131662038c588813102426a4ca187a6146a145c28d0516135264fc56b0445327614382b2993717f42f483ac9897046463a8c4b029d)) (q (ReplayFast.packedGroup 6 0x3bbe19483ae9ba302c46e8425784ae08fc13a4eed86522f4a775cd7d02e63ba600b801f05653b9e12e8d949dab230414c88d29a3f13641fb8d1e8e4b0ff41fd8ed48c9b0f8c32642078e4a081c3934ee591260e5c43b4ee3840a1d22770c4d107fa3a6276ecedd11c53b7e4d78329131921061a4898c8d171a2c41c8853072e2102345cedf0d160e744154edf90620e6c41f4edd873a22f2764c87d073621ba759c75104061dd2104c209040a1cfa5d3c2090ec92d2e10487c88d473acc764439396961a8c1c98edc974707041184b4b974e2e8c5a54ba792fa26341ca892a97470e3c1cd8936969725341c689a096332c645c38a6b17462d2c6e58ba69dbb26041c889349db709642f34ed9875a031c1ec8e2a9da70f4c04a8ed29daf0cb47104ed5847e070401080cf1d313b4e11f80f6838306fc0e080209da308cc767c4cd1bf938ae7158ec09d9b096413a4ecb85fe0c52764c8930406242a763c8910a622192762c4e309ca2202761c1b904ba13e474d81fe9d8309642914af189b22bc275fc28305f13af626c81bf07fa1352754c3d31d5135862318d609d77025407b4eb9892618f275bc0c717a539762128e5d08593ad6196839f06ad3ace102820910c93ac626c84991b1d3a9e5f3813e83b713cc0dc823f0462076c7534ea9874a3aa2757c1b904ba08ca756c29108490bf614182fc86cf0d9c755c5e10bd13aa604a835e99af125c66b45e5835a1792700cd671c013a9e10981fa9d4b04d438c4e018a4a09647008ea29caf395c4854ea39d161dd2750c9af0a66240274fc4fd1d3b100c26a4e9b83b608c274cc173046d38067008e929d2f0f4c04a835c9d2b04d438b4e938a5a3a46295876a9d1f0a0c2ae4e4989263922746c5330e053a2e29987c89d13124c1fb846108493a1e27d84d49d0b0f2c1978039006a0d726eec4931bb935f66be81729d0706b46d94d5b9ab6352a740c29d1af6356e6ad86009cff04d43874913937e14cc4894e7d8a5614b44814e4f8b9a18345938e4f061139ee0ab844c9afb0ff46be4e79865239de1cb829d068939d604181c89ce700e415b4cf5853e33d2738c01b02e539be104876c9cdb14b429587ec998705846614d499a920d2a719ce330c0139ae23284ef0436142a734c38918f1399e0d684e90a6d39963938e638a661cc2730c1ad0389397e1cd83990dcd39762688c029cb70e8c27885089cb3084c6824d4189e2350272bc8931c96203272ac4650a15394e2328e518426142a727c181198539360d682030389392e0d68203026a0712724cddd05f1391e29987c09c8b08046e14e439a3a352a720c327068d362e1478d8a929f142c232894e9bbb007c00c8ddc9c7f01541844e3d8b4a07226eec2910506377271dc11f1c730acc2154e379c6238d6295852d0db938ce2ec834a9c272104295883e97fb384c2958bfc9c631c0c29986e29c5f237429989749c5b0fdc23084269c5713342c74cdd810a3372714c29f180d389e14482f89c4b090c13b4e238ade3422710c4f709a9387e277844c9c3b115c3e54e1b840a1d3a2b0c35706b20a0c2b04e19848618f270bc77f0a661d8270ace150a5e14a44c64e15931614ac4ca49c98d5e332a48dc91b0a6214b429989c89237246c29585291211246e48d852f121536361fa8d8c9c27246429989c6904f209c295852d103d209e4298533104d384600c81449c1f0a542278d4a9c1b09742934e0b8986147a293c4f90a4d38262ec86009c0f0e641cd894a9c0b01dc06a4e038c5a16742e981c7097e0d1a700c2590a4937fe3b982030e9d0e4e1c9839d124d37e601081c11bcf0ce426a4c1f865232fc60f83449ba708ac2914dc987e227026e3c4c30a35030e03780c29b27308c31c4d8d8bfa182c23d4d7d823e10aa6bbc29d1811345e68b85310a66214268bc81f104b14bc41249c59a2e14cc29889c49a2f241c2978916993f06bc27383f1193d341e0d685fc99d3080c6a94ce3840a354a66ec5a51aa5334e09d842a999f00e40ca4ccb931a14b44714bfd8a5a241a5dfcdc706952ee608780e68d5f14cc29588ea8d570e5c1c588be8d53119425946a5824a05e2351c39707320e2c49d468f89b2146a346c39907162112345c397073220e2344c51b0986148a2a7c0410a9d1a160268d928d070a6c6bb46818922379a017c02f1b9119865df8bb88cbf04146c6465d89b635f232dc2491a0d195e0168dd28ca7086c6b6464d879e3372308c493199d163e11c8bfc8b1706dc6fc4479891a338a183c0931a2d062610d8d34830f0c1c2458187091a1aac323858b009a014c02884910cc204d40c484790b1d183e21a8048860f191c0c38657060e183c30883068c1f183c2c543078b16014c0268051060d1916027805119950c1e357830709261aa409a81890b1e173c184829b0d051846249804d00a2194c3228ce90ca604d4322460f80a6013424d84970d56331c30784798b9e0c2414d8684860f1abc24b865e830f191c0c3852f060d11d609a8188860f162c029804d00a21a94248848d0cba1a8c09a81890b1e173c184829b0d01061e2c5818700a601441838cc708ea11ec32a83ef0c2213d42908d7f09361a24231850b0a12111c22281e706de32e461e8428860f162c30785cf1991061e029804d00a2061c23c83070c1d061e02680510c9a12bc0c3464d80a6) (q (ReplayFast.packedGroup 6 0x38243f98533013a13b40ed88db074631e4286844f04021dc4299897b0652236445d829f05da071c6a583e70a7b14f42fc497b91a6218c40e8e95164e06b467c48db85f614cc3b8853307e6236c158897b028239fc3b1829f05da2da246dc53311a6218c476881d053e06b41c584eb11b5382629987648fe714cc297823f07aa38b43f988e9138a13b40ed88691852345c09a81ad1e1a23cc1d1850d040231e40e2844f1c113c36297823f07aa38b429981db10d2345c0d68c8911fe0ca44e283f3071613ac6ae829d11953c2e4838809109e04d40ed888f1c9a168c2ec89710c9a26744c4829f181225226accd5906913c2663d829b1255392e41d88d51c9621e277ccef9107d0f7603285f307b93a6e0dc8e9b03f53c1e4b4829b1279189e44889ad10a2267c09a81ad065613ac3138e4c92130fcc43288f711de242440f88c3065613ac09a81ad08b63c1629b85f91a9d3c0e4c1883f12fa21f477c8f0186563bfe27581ad0c4d3bee47b88df11a93be640088e31c9621f2778c8471022210c41f8831065613ac1c6829d1ab939a62278e689dab06b427585fc9d87171c3004eb9873e33ba60ccc1917993aae1ea8e2c9ca713bc7294e7589e6083c72a40f5847e08dc07a81ab1ce938ee04a83a506b138b624a863c9c570fcc23b4c8981a23222707ce4d1c1335546a74cc3826a35c2644c3d5047e03ca1b4ceab06d1307e00f833e97a70d247048d4a93a33b0c77749b7874a3aa47078c78932b0bb418248fb826a3982473c8d7118a3bdc48748df85da0a7c6f28c1f0bae031c3068cc3046d23661cb8e809047243c73f88228e4b0a2c16843b1983a0ec20e7ce09082d071e14f8d5a81d706dc32d409d839e071c0db865b047e073c0e381b7013a3ac476984d912362bc471580eb019e3b9c0ea81390e4a00847758d1b074e0302468ce2f10c314b446a41cf9da6073c3cd81cf1d621794468846718f20e2443080c70f1e1ed43bf8299183e0bb43e248d19d620c8a430cc791b8602f4076481b8a6226b22f2c23f0b1703441e780f288530f3c068823f01e10a1646185311295073e0e781c71db60a140e781c703b614cc2978eb11da608fc40d88e9119e239c4308e2d0926119c0d688e118f210a41d188de88530bb419584eb179a2f4c2f5829519110a160e781c71db6073c0e3858b08ce31e4249842903b613b42998eb11da61dc41d182851d7a0e242f284d1084e217e2128039027d179629984d909aa0fbc1fb88fb065225ec4ca88d11176217c46c83db0bc926562998ef70ec125ee40b8ef7103123ee43188fb103a23b476a81ad122f139c46dc3271ab9162e21481cf038e3ac476d85330a5e245c46d8ef911fd10a60e781c703b614cc2978eb11da608fc06883cf1c5a397469b891711b621a44798d17035a0e2c19384eb11960a6477a8d5d05d60fd41e3891509a6118c21441cf847e06dc04e85330a5e14ac7588ed312f6073c475899504b23bc424987250b16007c71d41cf839e13b475c88e892f708fc7698eb1036e3bcc77d80c70a5e14ac6148eff04b23bc42c5811f02c207540758af1136e25ec4e84eff9de614cc2958eb117fa3a847178ef711993bee299852f1c56397448b88db11fe23a477ccef711953bce11f81b701a2300c04981d49de309640b9858a9d73119c11f81b71c56033c75c4e2b892638aa776cca7139f0f94292497b92f60bb44e789951b0a3bb24e7c47b07ea35ac4e741cf839e085c6e14eeb866e388232dc2150cb53b8619b84d4839f08fc0db8217039e0744601841f01d633b2768cc1d075d027604e813d03a93ae626c8eb9092603ac14281d509aa0fec5ee4ec38bd217546f24ec187160e5c0c4893887630bb46b283b088533b8474c8c03002e007c159842883b709740ed41c7847e071c0688e2d1236397612c8ed09c5b0f3c11f8af09c573bac11b41b385323022043c2f9078d004e0d98013010d2f4e72e8425018e0fbc60c8bd2936702c47614991835a08fc72681c512320804766483d892638b20e3ceb11da6071c3458e13104e26cc295883d132220e24d9c83b1062211c427829906520bb471549919092215c1948ef292d70f64444c4f71d81071e7738eb11322071c2958ef1128622244da8ea112d60e5c14c81ad04b235ac4d984e907ea35741938ca713313bc6299852b1da63be477d8ef107260e5c27b8dfd11993bc60d683290a6614ac3ec82ed1de2233412c8d6b12b613a41fa8ed89dfb07141008d3c9df70ca444c88771dca3bca77cc52b0f2d071e4c88eb11dce071c3e443098612060423d41c78f6a14b4769823f06523be477d81ad09ca08140e3839b118618ce12c8276838f0ca4294852d1dfa0bb40e382950532230c4a58ed91d120fd44a341c7847e379460f85db0bb2031c2d286331dc2071c0e28505010604c422780f50a2a109a77ecbfd1292096414c8d6b1bca27042ec84570c66141277dc3291d92223c437886505da0a64715c345183e17440638c1d1c560f641d64ef992e2247c46a8879073609640d684e5040a35ac4b7845707ea2f5a4c8ceb11dce3b4c77c852b0d5e21fc4c2899312ca09640d68d6b132213a41fa8ed90656329c4c04ed985da17f42f48ed89df33b4c3cd4ef786520bb477ac3971de30a647784ed99db22f4a779c29905da3bc61a283050b9a175a12bc21104ad) (ReplayFast.packedGroup 6 0x13940d68529137a35ac4dc83f50bfa3b642f4896d075e0f5424a83d90d110a5e009809d1cfa03aa0eac1b70cb6027473e40f58a5603ae00980f5013a08fc4df898f139a075442a80eb1cba096406380d113620ca414b85e91a7a35ac10889cb112a0fd42748d06852f15dc777896b134507560db865b01d7027407a89128027004c0758259194d03ae14b80eb06d203ac0ea82a1052e004c32680f5047e2ff4296882707e623dc09a83291366219435184e51d050da629687ec83ab0a8414b80130c9a03ac0db84dd01ea08fc5fe891b0a5a0fcc2f288f711a23bec194829f0a062f4c20880830bf2075460e8eb718050a8600984f71bfa03ac07a8cca852f004c27b852101d603d44e3898d101a096412e890b11260a5c42981351cae383c2d0844f0bfe2c9c48d8975092a12ca14bc25901d603d44e383f3131a004c32689af101a08fc26e891b0bca2344176829f052e031c65f85e90bd617dc7274297836e3b7c4e38237180605840ea847b0106182c2ea884081d714ac0098ca701ea14cc12c8774814330747774013847e130472e80d10d5e004c05080eb1d8a1f7414b899d1006210c440899707e604d40d68205065236ca14bc7dd09821abc00980eb1d8a028412c838f064e0a5c1b4888f054235ac6e443698982096400980a101d61f7414b8327071e1abc76283f3054235ac44684531ab60a7443742a1835a081429b8d5d081a18ac0e2840f0a090a5e193838f109e35ac42684531ab60a7441840eb847e130472e80d100261abc12c80f5138e20344d08edf11260fcc27580eb10a604d40d685370b363bf2050c23f0982397406880130d5e03d44c4898d100225f44c1887d07e63b1419587dd107e04d40d682051b65004e26086af047e397406880c704b203d406e852b01421f7400982971332269c402888506520fcc09a81ad1ad6269469e84e9040236ca14bc23f1cba03440638297101e26d444c81350aee17a42cf8990852f0c9c1c583f30f7e0f6c2bb89d10bd20a7476a8876814314ac4c08993130a21fc1f9832b0aee17a469e8ed5042a384a009c845109219c4337885710261a3419383db0aee0fcc27589d106d217a414b82a1014217542fe80131a111f7607584c08d5f096411f84f904223a6a260c0f50fba13045fe8ccb104e0fcc77386a30d5e14b476287ed11de219409a83271d051abe4d0832711263bfc72b44c18fba03d43578bfd0a5614cc41383f311ea1fd419381351dce21ac0d684eb0982169475981c48fc313ac6ae46af81ea1aba3eec0f5047e13740db8ef30fba246c2f28ccb0fc214b43e447e1920e23bc6f48efa8fbb3bcc0db84dd01ea08fc48d86af0a5614cc2f2890111ea246446e8de911bd179624a8d8e87cf13bc72a43b19a8e0d22184ced10b35076e27581ad0c4503d676d80f503b602743e041db813a03d411f852f0a66244475581db0c9a309418441db813a03d40ed853310ce30a441081ad047e14bc4888eab11ae243c27688f1118a0e441d888f905da0f6c5e6881d0bd20fbc1fa85e1121a12d423282bb08890ec63f9809d0a6603d411f852f12223aac47285e511ce23e2184c8f911ce2392142c32b06d103d607a864d18520a141f3809d03b60bec61283091012241c3f5898886131c6461283b106121f8409a82b10ffe201c30185a50fba3be2403cb271e111ffe46d88868fc330941d88847107e0ac440587dd853e0bb40a08b6887631ffc7258961107604d42d086270bfe31ea184c3f30fda235440f88e310ca23dc09a829f035a2c9c30e8601071217646f240f5850a0c2461483e703b603d4404890712e2213c4478949026a0a6c72685a10bfe30bc2278305874a31e207ac28503b630a41f383f3104621a407a87dd100e200c3f087f9035a0bb4275832b053617f42e5830481eb0f9c1428c2903b60fcc411886906120f4c4698887102221bc1768135053631ec2fc86030c120ec42d2847b018e058407a48d387ce30a4469830891b7211c78381351c9a355463d48d387e6202c39881ad074a1872434c7ff1c96259c43c89691e0220ea411c7f30611202e09a8730861330a414283e703b60c24404890713123c2c3f5c971109e223c4d5829f026a39342d085a30bfe17646178e691bc90c2611f85e5185202741f3828503b60bec1f98f0309da0504158878f0e32189c1f987eb071214242278d4b0bf2180430485cf10160bb41848b689017265c1c6893c8fd7189c1f987b511be0bb40d58b69026a3bc2313c29f0c4d0da61b483ae8c4f0a7448f428587ce08fc1ea8e2d138a076c7638c291a2e1fac298880b026a39342d085ff18f6189c612898b053a0a12313c23f07aa38b461483e70fd614c440581db138a0fcc64486268fd708fc1ea8e2d07ce076c7638c291a2e06b44e283f30fda04d430e83a3047e0f547168c2907ce1fb40ed89c51912242230ec4ed18f2143422782011add0f9e11f83e707a6027430e853303b630a461288690fd60e947548e3b18f20a546138325089e031c6b383d9075e17a42fb8d4b1046105a40ec4eb065630623f5c3d311a6218c47687eb11fa207446084eb026a0fcc0d6829b082a17e429b83251c7521a61f387f387a60cbc71d461d87ce0f4c299852f047e38b44e281db07e621a46148c251a2e23cc0d684eb191223fc195861d0bfe26da1f3cc290bca)))) (q (q (ReplayFast.packedGroup 6 0x339a2c1c1530a76314c00082de895b0c3475f44a587822fda219c4ad086606640a48051009e002c5458a830c760544117817b0b0605d42db8471094905260cc8041029215646f18593022e046c2fa8a8702f62a2c2528bff1a2605c4238822b1d31031e0638a1f19f227a416d82d705ba2a645498a9d06e232941f28015003a01e403d851d09aa106415a830d197533e605d8a1f05b62a62673c287004133966728c6a961708a4125817095cf092c07b4aa5812a340253eca7d15cd2a86550818102fa2a92550caa102fe2c2a66fc4d909ba04740a24cd38a561f02668c3b901ad333603e80d297b71c9c73f876c86230c441db8d96963f0cb47434aef8472397255bc4cf09961112559cab3156d2b9624e8bda956b01541854aad87ea0cac7334a4d9aa22b9251acab5163e038c5774a29839a03b2513ca35155928965138a4d144a05f45144a4d82fe06045264ccb892e08f40c94a638b5231aa513ca271496060c53143c9866a0f22662c01f003a070a65ec499084918f624b863c996709145784c9787a20aa46e688fc991313d474e4c7b803a0cec0698cba98df126c1578cd283230f8c0c84c4f8a5614a4448461598de1852408c52b102130d663281a8984f0e743cd4c1989b2135c2374c179d4a1f0225ec4bd0389302e01c8145003e0ada2c3c5870821300e49580850dcd21ae299886a87330e6c1cc877e844f06bc0b1822697a712445cb4ba7891612ca5d2c4671737124c2594b99841e34125cbc3ff09052e3626d824b19412dd60d68d7083db11346c881ed09a92dce1b78c7c96d30a3c1de82fe96b3049c5ac4b5b802e313a5acc1ed02ad2d2e0f38d9096670f4415483569017202c01048e78926239a51dc4f5088d010e01e803f008628ea595c5150a2e03ca532ca6518e92c8e19684ff01620e12590c4db0796146a58ec5150a32064a58ac0b719dd14f619483f3053e1044176853c960700dc1ab4af7980e0c9c60b4aeb87fe242253ecaeb14fa038c5904621830615f42cb862095db0f4c1ae4aeb81ca29f2564c4dd09a9183e18e860e95730a6c2084aaf955e038c06f8ab8955f2abc0728b22955b2ab454a4ab795322bb40708af6955b2bd40708aea94fb2adc06f8aac94f31f3c326873a94ef009402b4a6f848a03ca534cd2f02e1299663281a4948301ec05a49d1802a2742112c1b10449051e01c8021054e051a511c41d028d274600e82b4939b007c00e81c3050d272e4e58b8303c22e924e5c1df03ba2e324e3c12502ad26fe14482d0937716fc1608011801a00440a44997891a265a4dbc0851aa526d61e58d36828f00e40a349b3841a090412d827493630f3c31e49ab89ee147c1f182f690d3137443449a7891e18f24d1c735040a1d324d0c3e3078517b62f683ae819701ac07c80ca933b0b841818c96825b05d40b8812d0901266603b8de08113009c0444637821218da4cbc3f90905264e1e58dec93230e945f145c38ba6170a4c2c98518d926266a989859a8e34224c1c24f1a8526061ff86ae92ff168c2b88bb8886f133426580d119be08fc662414d829a10da2bbc0c90aed25f61e98c0a870f0cd41f1838692f7134426481fc92d706bc29b496994b610d45344967892e12ca48dc23d199924660a28143048e06d4489c20d03a124360168dd89213122c24147f584921fd247ec49919cd1a0611e868091eb0f2c67f44a780a6129a478c0fd196515fe2bf854518be00140a848ed809e288a475c4010591239e23084b291bf021463648dd806e0aca46dc2391d99234e2418bd5089923465208b331656112c58148238cc229c44118a7c913302cc16583849017201c4054881815a07f2067c1c10042022c067833911012256216842707f60aca40ec0ed1a3602fa2b4c5690a811fce40e87f28d1f092c24983d50d1d212e1fe884a91170cdc1494881815e020243fc4ff1dc1211e41f8de5108d21a60da8d20830b058c0c248678e520e743984865806a04fa42fcd8308ed216e153833106b9212e249884a90af2e5c5ac818315912156124809301ed214e0b18222909f047c0bb412189a2048442f484d803632f2425c017003e38e2424c0690149211614782f690872e6453282d717352076764839d10391ffe0ac87fe90830bd423c482385aa29da40ec86d10de0e6443b48138f121e941cb87c8901f13f440384d48e572e9c395480d80f61352405c4ff1bcd20260d78d5c900f06ec40343c3866a0f0a403c1bd004120160208a6e8413082439848038c5a174c1a28de5064e265a400c4ff067206f426a47ff89fe30d23fac09303ad1fce772887e8fdb1fb446688eb072e242a3f6cedd07360e6446145518386135203ac0430aa101ce039807509a91fae2798e5087870f3c1e147dd835e06b442d420996961daa103c20704111abe2488cd08d471ed429787bc84133acc39d42078412081a346c52912fd1a2612581928cdf29e40e2464d826a1c8a319cb5b16e611cc5ba42cd85020b3222cc45d08b21e1a305c62d0a09103e14f840e8a0713ac260c3f3026a06b4782440f853a2492206cb150a0e2c721b4c23f0c650a8627d84d5052f10046f541d59d3e008207ac01f0285004e769801281d7097427c8e9a813b14cc3ba4013813a08fc00980eb01ea26ec4c381d510960a5c72e80c701a226a415086af11150a861948259047e) (ReplayFast.packedGroup 6 0x460cc831b00fe0042024c02b13d202c40248a9506f20dfc6c84049805602c450f80490a7e31d465d4049805602c45468361143e16ec0248cf9017630f454c8a8718ea01d42178ce70585012601580b1151a0d840248a9b19fe0034217815c801b0c6c2dd8a1f007a0b14006807f0b7101260038ca48057287c00389e9016a018c0158a95151a012454481f303d207e40f88a91151e066c1318d170a7e151c2d98599034a0294543811d1a462a4c13f842f187502960bd8263033607640be8a8b024a05c410f8254809300ac54a8d07151a066450f802b152a001c05a806303b209fc02481530b06029c5498cf918a6017454e8a8f0a7e164c542402b800e02d450f89e900562a3416482cf1aa2066c20084fd014a2a22055ca890332287c3078a9e8153049c0ac40a785ba0122052c197152101ee03d80d280ff03fc542407b843e094a03acc3b150e151c2cc853f0b0a01d4548807f150207a403d407f8a7e161403a8a9118762a1c2a385990abe27a4083807b03b207ac0f280a906c20d8c5ff407b979e2a2c6228a8480eb30ec54381e702be2f3c08b81651515018616d82e11b0500fe1fc842a801712440ca400780162a5467380071502010401f8061153d00fe03a8a8900fe07640528a9100162a546838075151201ec5418007150200fc6d9801b0c762a2c6898d1502f609846208a8c814b001c54080751512078403fca9f000e2a046d980670a7201860058a9500ea2a2421a8061153601ec541801d00a2014c32a8a8b152e0f0417f847f164901d60308a9b00f62a0c0038a811b66019c00d8a8501f6287c03a836107ca0f0454b80530aa901d60308a9b00f62a0c0058a95000e2a046d980670b7a01d402982d7152e2a4c1e08bde80c3006c0528a8914ca02945448061000e2a04084800b152a0d9403d8a8300fe01f46d98067003627a431b85670b8231740288053001a2a2c54b82c5045e10bc352815f08fe07d426a40619522002c54a8067000e2a0403086370ace170463080a5151204241b2803f1b6631740cf8d5a80c302940308a88814b001c540810900162a541b28db30023341c2df8011058901ee54f800b152a0c7403d8a89000e2a04080804f007e36cc2ac8c471b320b7c50f407b80c2002c54a8a9f063a001c540804f0202019c6d985388017001c540800b008303ec542400b814a2a245468db30082029c217863b1516001c540807b03c22a440ec8a9f08662a7405581490016013c13085b68157029c21e843b00f6076400e8015003627a425582c9067237e412f8a6902f212445f88323061e32d2005c1490352002c6968596814b01ec030c1d902ad010650f80ab00c2029c2178007150236cc033801d00960b241b080a517da15fc544843f153e2a745b98040815700740338061000e2a0429f855f05820292053c01d059501ee50f801d05920ce41b082cb000e2a04033807b06de2a6c08480ab17da10bc0038a811b6627a42bf8a89088201f454f8a83063e23b203dc01d059610bc1648db3153201ec5f685450afe2a2421f8bf5153901ee0038a8100ce0d84053404185ca2a62003ca85153e15ec03b8a8301f2001c0818a97153e110c5448041009e36cc033801d003601942ac85630bea18ec2548a8b08e23242003c007152a0074646400782062a5c54f80071522110c544804100ee2a0c027807b1b66007421a831d150a03e42ac80c70bea033423884a882072a7c0038a9108862a2402080771506013c6d9806700360c640818a95086a2a1407c80650ab2031c31d85630bea2a6c545865f1a8612a2081c01d05922a7c18c84431512010403b8a83009e01e46d9836117f62a6c08283ab00ca17cc1f040c7809e14ec4dd81d9018d033617f82f9079a0f12003ca9f019a02bc2218a8900ee2a0c0278103023600741688a95086a001c0d08a8e800f110c5448435008201dc541804f1b66040c62d854318ce33e40038a1e823701e403b831f063a0c6454d8a95152e2fec4df40cd89ea2a7c03b8a830206093c2218a890082013c03d80791b66019c00e801b13d213541ff81731516046c110855302ce11cc54b857b00ca158c06683a905fd15ee03c8077003a0c7c18e8a9b152a2fec1644553809e36cc03385890af6158c2a980cd063a0c641d48a9517ee2a5a0b9c1791b3a05ca221c0ad02ad1106220844309a9350e10f8d429b672a7c0ce8a8c82af006c0ab42c186c20b22003c047000e0b026d0cd2f02f132460bc82ff043e32426c1ca9317c22a526b7c31f153d2dce18e831f06322a5454d8b73152d356e0068a8b058a10bc6264b69938e01445454a6583b2055a16fc5b9000a0b7a1a1c3bd06862da2406c2471859186614582ca832f07cc05a8079101905960cb817d14ca18640b24d4388e205e248cc21f01ba034a30fc0fd033616e22c9ca8d0402031462f8c7500460014543859308423684544811d1232055a0cfc051033e316a031ca1f00c602c46a1802b83b227a465c82cf05922a4c21784fd051600ac0f8861f151135460cc8a8c9a87339c54a4d23850e348a68bc9e918ea317c5438023023a00ac01082871525341e21a8a9e99ff067454f4ce7863a2a7a65dcc3d150d2ffe3928a948c7701446e245b79a2a2a0a2c9c03913d203fc07e80fb01f22a6c5488a8115060dc403b83e51a3614741df81ef17ce)) (q (ReplayFast.packedGroup 6 0x15fa2f9c0d9048e090c2f98533041117ce21f85b7032203642de84fb047a090c2f985f58a6622e22f9cc6d0b36168c60e85a90ae216fc0648ea08b7f31ac5dc824f135e3b7c6a2443f8b6e03642de85190106021429983ed8056263206cc5bd048614642df85f30bea03641c48c1b1a7608041f6843f0106021475c85fb0a62262a2fdc519048616f42df85f30bea036429983ec887f0324307897f18d90fb61c48d3b0402306c21f8c6d0b4615c461983ed0ed510fe04180851d72043618788e281b317d42f985bd0b7e0644125823d048614642fd80d90106021475c88e31cb6119418740d98ed6032472d83a308ca34ec100858518da166c2d185a90ae231ac619824f021a0364187c52f11d103661d18d3b1cb60cb40948b15061e10fc06c88d08bf716fc2de85f50be617ec299860f9cb6032423281d5074634ec1008c6d0b3616a42bf8531112117ee2de85f30a32020c0428eb90a661e6a2fac23d0486145c2fa85330a621aa445b45f5913e14bc35488a28be7090c12385171cc6207c35488248bdb14cc49e45c18a6626a22dfc191048616fc47b8e5b08ca14bc47f45bf8322396c23285331035110628c8513065a11042da45bd8486092c2db85bd0b7e1c0c72d84650a621c022dfc243049616dc29985bd8dc61b7472d84650a5e1b822dbc52b0a5a090c3b545b5865a00ac1d084bb07760a041ab45b381061b5c40a8085005622722cac1d508d5020605980808b270b2c55d4589850212ea073c0c911be303c073422581920ca42f682248a7721644db8814861f0cb429d843b061d16166d38c208b0717441278a628aff0944112457b840234d22bac8d50532230a2b3c6db072e1b722b2c4d10441158e6668c1101a5157e1008d3a86cb0cd41f18d3709ee32ac1c1412989e20d94094440381c2100a2accd470391155e6bc83711956340a263c4cd098e134c6d045558a5614a44cf407980f202d22a9c0d3078d036603e80d88777023c04c802085bf0ffc16f41f183e20eea29dc4db163d0bbe1778c7a871f13141c7406189f6018229cc3ff147512f60918a2289770e8459140cb81be032a221c497088512a61e58cd8890f123464a4477891632d2225c4970329110e1218194888306ec74f443d88ba387221cc3c107c910ce01a8c2a885f05fc53b44038b2a015a1c7c4c909a21c921b1c3f108a60e3c1b1440187c60f2c6fb8e2719b10f867618bca878b125c5c643bb802612746c74165857a05920cfc497033e06521b1c363180d0eae125863c820f0914083437f86c635da1bcc39b0c350d9658a838486c72cb42eb4273848609ca1a5c1230836073218dc0850695039e04280e6844f104c6aa8226861f13ec1c242df996a12242488bd4858b08fc4d842c387fe100c0bc42c187a20d5a0afc15f15422a8a13fc84d013d098e1fb8e8684ab3314145425382de04ba113c1af0391088605481fc843f14bc3fc41f98fc614cc3fc41f587e201d20f9c4ed0ca507c62478d8e807f123401f41eb87c607a619a8ce0812f30b464c80970aad079609a85fb0b3a12f420941d5842634d20d0c38b1c51067e0a08145092e31ca0cdce5b0439065e14f8173835e19ba0b3c4531b61059627384b50871046e08d81270f21057e5508b0903062c420abc17f10ad054614582c8829320cc414829f1055049e25d811b05321e02092c0371915046e6f884ba822f060c0bf8b52822b02145df4107842209d2044cc5f04d230d2035c06b0111041623b8d3f0445040e2488e18820306d443481d481c70a6c22a8e430615033612184971641031e03880d48157083c61640a7867a0cec5ee40a5891e28ca051c4f509da11aa03fc2f31925003e203800e80f7119c24586110072325203ac29f0821018e0da820d012e074a030c401058e111202ec4d91b71012e122823901a501260d78135044e058c23a80e3039101061968b3280570e846774011810a369c1a5400f85e6121a006cb41168611cc59d4009847e136c6504007960203845534003848a09da000cdb30002003454f8b7301810006015800900022a24003800d1502287c01e8c3f000600a429c8a8703b230f2003c00700a2014c0278a8b152e2a0c092822f1a56344c06d83bb15cd00060068a81151a003c13080010a8a151c2bc8599150a06a407d81148003287c62f802b00020042007c009001a2a040078041002100ae006804115010046546800d1502287c01e85b918b630fc402853f0afa00141b0804b02a20af421782cf1529003e0068a81143e0144027805d15162a0c6ed800e8013287c0068a811522041c004844b151100260048a1f002200a465d4011801a2a045488107143e00f461f8009001a2a04548801115120784324401196d200265488a8d0022013c541800903b200345408107143e001c542826518c6028c2b280dd0b6a01ea008c1d9001a2a040838a1f007a16e462d857518c200345408107143e00f40038a85151a315c13288f115062464088400d8056003454a837306f20dfc54c80110a7e287c00389e9009631d462f8061150e008c1638c2a802317c4015800d152a0dec54d837315320d8454280ff07d235bc1ef400d801a2a3402480aa801b004429f8a8d00922a240cc802b06c2287c16d8a991a0e0dc40068a9a8023287c5468049151200ac1b0801115360dc454c82db0095) (q (ReplayFast.packedGroup 6 0x3c40d885830efa02142978c210ff2196c2ed421f8652086c6e1844f031209141ea8d3d134e096c2c180f1043e14bc49b85031291196e09a8e3c8b0714bc4184241820617c41a287771366024c37084ed0a42093c078877d1aca0892049c241012503c6297886e81270f5432d80931a4a03c210bc3450be2040c3bb82170dc2135c57284ed19f60e243be80c90a5e20c46018c210b0614823bec52f0dcd085e2f88345042e36f23bbc52f115517ae63e88d2830b06146a74345839a232c299894a839b14bc40a41038eee17ac191834502061df449488a7125a24c46fd886d039a0cac0c48926875b0dbc22441cd85da07341d6477d8bd60c8c1a2810310361df429e8784903713b449f88ad12a20ca4176881b039a37ec438481b8436253a0e6c3f51035040e27684d7091619bc4128103048605ac1eb819504f6073407b82170ab50d161a2882a830b0614301482b917614cc48f4825825a20145344345868a1f7a3fbcb4b08910eb649786a91afe125c1ec87f7075a36146a6481b836213a46b28c9a8fbf22f4299892a868b17ac1918769068a1f7c2f6c5ed11811f7e29e88c90a6625222c3c3f1036213a46ae8e690b0d0d1614f84ed0bfa2e9c290844f049e19bc0b0825f103620942fc86010fbe16a42ec8c83105e088c68884bf07120d12412c29f1b821e0a40dc8a9115e37043efc6010bb237941c48db48ed3231429989448cdf324c32489088bd717ac492852b123d17f66b584f509160ffc23b8bf9100a0bdc59288d303da006466f8513032917ae19182b10cde207c381882b09ea37ec41482fb0ed220cc6bf83d9065217f44af82ed108a0eb422785eb12ce183441245fd86520a7c6bf83d91bf6206c227896702ea1e1417683f3075a2e742f481630fbe06c427285fc903713d440d883490530ffc23b8bf910520bda415c82b0ed12166295893c905720ac381484587e60ca414f8d4b103617e426f84f90a6e06c443b48358a562522415c82b106724d4295892a905737ec14f83291056256c43b83f1036213a42f98586905737ec415845388a61e0a415c329105614ac4a3482b853e0fc427085870a5606c44374829803e39ea412cd4d0ff9207e40f88cd0a56230a40fc5330a5a253229ec2ed053e0ca429e844f18f20e246f285d1183a35941d6453d9aca14f240dcd630a79205629888c29017006c60f4805899615a428f47e38436370a113c135010a089a3c5c4d709da135470f8b590bcd1da649e852b12851c0e4aa852b12891b8e491852f123d1b86297893c8dbb24cc297892a8db7254c36bc52f128919be459852b11550d8e44d8817118e327c45f4149907220ac41a814910660d8c416440f926a103c4aa465f88721202324c40505ed18ee1f1838280bf312c63a805f0f1513be15182c0808b0ffc27784d71ace32d42b48c7d03d900a601480448c6f10d45db462f892a110230dccfd00250dfe14e83f106fd18461e58cf28c1f092c24e81948bf728e416b8b068b232d8c5aa843516c911461f88451082101262fc86030b5216442d280488beb14ac4a545f38f121f3c22a87d48be316f43c445c789c213943a645c38a561ed22dfc241042b085413d45bd8a5614a43e345b789320aa41e88dce8b67136c039834f086504761fe811d084d15fe295877e81cb305c39840df949a28d407280df155515ee43d820311c115d6289827a830b16440c244598aea11646fa87cc8aeb1f6c6f987888ae703b400980da82fb05f455f4569877a21122b3c87f1015157e1dd835a8a9300746f0433d89aa0cee19e833b0041129e07d84a68a77084c2798d6c87bf0af451340cb819615a41ef416b8922101c0b5848289e324844b1829d12ed122661885048883136c317423184b208e4118443f880a0bd424443ed8e3214ac39143eb87d603b207bc0ed01ee0f3c06d43eb9b36310a1efc02718bd0ebe14f8e3300e90e5e26684d1088d0d260428327053e356218bc38d1812170c173426788aa0fc455c40e788aa18042e38bc881b3090c1258e308143092c2db80a101b2039c746412988da32ba073c5b703220364050843f048e08f412180e71172082428c812904ce020c1f64267935e0324636859b0b4616a42b88c6b04ce30ca094c9af01920d0404288df0afe166c2d18893183a16a42b884ff0b7d039e29980a081b302842998191049608f412380d9014210fc0bd87b50a261464094875b0d821e6c0648361065202142bd80e711be042c2cd85a3183a15c42ec8cbf075e33541a48317060600c402d83df0be21522050c43f01b216dc0c8824b048e08f412185190a26145c050889f11ee1b7448580c90252238c1cb857b11bd0e5e04283290b36168c60e85d9197e0d241758295062a15d2050c19104861da42db80a104861dd2050c0a10486144c28c823d048e03640948764814310fc2db824b048e08f4121817b01421ae428c8085184217442ed8c1d0ae60e5c2208be4872f032461983eb1ddd028621f824b047a090c1c4839709e234ec10085671136032407388df07d202842cd44f18682090c3f6444183aa0e8c2af86d70b6614ec6a38c2082530e8c0ea84f1065a3ad409489cd059510fe12382431cc90366123824301b2209c12185b701b21dd42db80d9047a17d42de81910b6e036421f85f30a6626bc064857f0882224a2bfcce91846) (ReplayFast.packedGroup 6 0x25411e80c7077508de1768e3e82d30aa430840c7837e05a4063823689f70cbc04344c787a62bc2250cdf7057217aa0a6c3f5094205321fbc3f70ad5111627d8444887b10f42f942a587f60a920f7c22b098d01e60f780788c43066431046ab807a30fa080c4dd020100c6018899c824f0c040934343851e0d0a32fc2f90ab1196e26a8287069e2372173c29505cd06c619381b117ad189e2948622886f14a421b46238a5621421cbc4d3099a36441cb461b848a09ea271c4e109c5182e29586d289c7138c272888288bf02146a4445788be115c2bf422589b60892015c3bb005517d60b18055159d117e294845f0c1617d222fc60b0a56117c3e3460b91ce011422e8cd28c1302f413a42a5854a32f22fbc02119b621fa2c1c3390b0517c61548cbc8bd70f8c656409b836a026c48945df8a561f0a138c2710a35161e29582088b0b14ac360458389fe226222bc52b08ad04862688121084d15b6227896680830e84020456b87f6164a22bc4570f85158673787328287007c00c814288a7091475d443d887a114c21e8780825b04b42424559865e0f2c1e4c55300e20f1a1e1c3c319560f222abc52b01c9148e74a872e833f090c0cf450389b60cbc26a435f8a2e12ca1acc4b50ac10a8e1e8835f06b20d5c15183ba86bf0f44198833307760aac1af44c1889223ac2234445899e0dd422244b596060d6223dc5150965114629589c2886f14ac380425184a231b220ac1bd11010fce19380850ab20d1a1d8cd9319050ebe19483b118d90bd617a8480808b01141b281f31c2d0eae276825f0a410a8624582a08467122c65385210a4a1334264865f04650d962bf878886c70fcc2d585ad0bee1634306841508ea0c0c23d4349974e17f42354345891613d41ff85eb08ed0c260d6816685e7136c4be42bb878a136c1e982ba85bf13dc1f18522857708fc30d42a1904a19ba128c0c9061109062fc86091c55089619682a083db0f8c0f6422391662334128887683f3273415a41cd998a0542022c0451b56385a0e3c4370a4105260b6866e82071abc0b684d10992324c5f984390a3d024e0e688ca80eb101477540458206385c0c48779008a040c70b8519182501163c080750206385c0498e6b008a1254676877f1bf61dec3c183f1064e1aec3a087291cce02142e88d08808b01d40818e171cd61dec19380451c2e1e043aa877f071637ec0a48957124221cc1f9829f03621f820a4c1490f01011604980750206385c3c084ed09ae122c6fd8ba7064233f4290804519da113c1388be307121e0c1f881490dca24744168085075d052619381030eaa046c2c387408127040c04981490fbd024e081809302930914609409380ea040c04983cf07561d543b4877f0292071c24a8ab103f20f8c6b341f9892a07e429988bf11921aa4193816306c6093c2f341c78efe0f3c1d5819103f214cc45d88bf11921aac19381a1038e175c22785ff1b862c9c09a8219102d0526049875500ea040c1e787690efe0eac245819103d6052435485331176205c45f88c70d560a7c0d7832709ce0fc46ae410382060c8403a4149892a0bcc096807e820720cc04981910576090440f875507261c0c11281d904b626cc6b58149035e088c29581028577090440f82b100ea024c0c88393074e1c0c15d83450a56249420787fd05be1baa1a2c91f0c4e1b9c3fc82df80aa2b8215dc1910916090c4b3827704f6110c2b680a308d60a1665a83ff18fa1132120c81f00ea024c1e78245044e090427b83e3134235fc7138d791bee02ec13d4241812601d440f82270eaa0e4c3818225020f096c0834225848224ec4af822510ee0c9c1f985d9036213ac31142418a56189c49b894910de3b1419383f303623572113c245079e122c67e84c3098a147c24083c114dd0896492893b03422532111c9251276256c37584e707e20d220f6c4f70aae0d920f5c4dd049233f203ac6dd012601d41e685f10eaa0d1410b81ed044a254c4a586e90ff63b040f5895d07e6086c6e1844f0446089c41b4223879a085c3fd895d02c613b44d9852110ea093c0d8818904460a1449c41eb85e607ac2478cb5127236ec1208959064e20dc14a83f109ce2022120c48f05e60f3418a41ed812617c403a8345079a085c2768755048208944a987fb12ba086c6e18521089e096c0c48875127206c419384eb03da130441b4285864e13ac2b542258a5e1dfa0f6c3f3064e13ac29b87f50bf204c46a740758dba0d142f88093050a0f8c36d821b17c6370c1c4844f0dc60f6414f8cf50bbe07b449c83271c52071c2eb895d0bfe01d46e083ef096a256415d8e1f05be1e2a0f6ccf50bbe0a7c1ec84ed09ae14bc11289370bae0c9c2ff81c700ea11444a483ef096a251c15d85e71c3e07b416fc56905bd0a166b385f0844b38a42978936843f33d43054217893a3862081cdfb10dd024e08183210125077623b846a81e30ffc46940938dba0d142f884ed020603c44a088b112a60ca410b87fb19f6062410d821f071224e46e1894b10ea0f6c275844f012620dc260895d04821ba40648225010a0a140ee8584848309141ea89a6812722c44a08521049e089404986e8842f13b426b8ae50dd2252c0c489390a420f6c127825b044a21d2078c3450be2040c10b87770482087c07886e0843f096c2f340f189da33ec1c486d7043e))))) (q (q (q (ReplayFast.packedGroup 6 0x13943028e6089cb223427a8d6b04b220a43ee8d71111d105e0b38dab0fb9101e29584070a0221f43f9845e843f087c22e8044843f1b2c20b8e350d9608dc098860b035a087c6b8852b0dfd087e11b81310d96087c30581ad02ce136c11b852b086e1bf424584f508ee05043778828843f087c20bc2050c15087e30584e50a561bcc72f821e880f39842d085ff080e105a365c52b0d95094e0df82528973133c25c478181420932302c5a10bfe181420b473d89162bac4e38872846f14b411b8e908dab099c3f842379bf608dc0d446d389b613dc1968da08da30a6c497440788161812129c40704a513ee1e584fa8b0700742c146cf89b63b5a1a1c4cf068513be19884ee86c704d41b146bb8a56172a345c2d7141d06a622b81a88c63058c69841a9835216f2184c39b08bd06a62218dfb0b7a18c418481a90c921e0409a8cc30a56059c3e287c3068a06442fe4309847209641198d6b03521e0409a852b06122dd43a44309911e0c244e04649835a06bc39e46318266334a311cd55185d181614d80448ba7293c16b8b628b971f843fa45c9998a362a099c1331d25170e295886083db07b41f18e008b3f0eec3084587865a0e842af4585864e25aa2b2c5010b0d14de2b48480898f135425cc805090112362678564826737ec0994453855e0a9c369439987a6114a07bc245012a03da18dc2451b5104ce42288830266081444c4133908a3a4c29b81331d260c6c12284c70b790c6e2de8399035a1234099831b0026139441e852b0b861e6c3e2878f0e321d6c3e183290c91123609983cf1d2632cc2de431b9d260c6c09943999106189c0998e93048a131c44185010d16115c44181331d26091424984d91b521394282862d0ba614ac41f883b10620a64423431b848a00fc24684d91b522202099c237063604cc35d431b863604cc1cc85010fe5117e042845e863716141cc859f107a115c18d845f010a1b4414c86ce88bf12dc701850486370c6c31685050972138422f86d48637174c18d86b48b0b220c40883998352139422b83990a0a18b42ce89b70b09167e09985011c2a14a4099888308ae188c70388848b030f8c444413382663a4c29bc4430b790e7629582ed9dc61cc2173c867040a0e72099c133046f06a410288448353220c44c414d8472096411941338b7a20f42e38e93095609844418457113214ac38c877f0d821d243e1878f00aa0b9c29b87c507ea08dc302862d029a14141ca87a9080239243da82ed15a62b045178133035108de0d6859d0b9216046a9832501060d6c67b8295046e1ed229bc03f052a220455a8cf70b96020c2cf8ce285cf06b441e87c308ae0e24282862d0c6218ac2ce85c51aa6020c1d087a9057a226c3e283f50a6e0cac3da82e70c21226e01f8295179122662958730873b1d241ce8740912f090c02e489389360652448c24f190522166278205177618b421b859d040a14044db8e1490a314ac2948c4f040a214230ac61518fd04a62808128841b083464c48838a0220da440cbdf08f121fe7368ea282030cec080487b8a661c62199c3cd191d04be26a812f06651e2e022846f0f15206e40d8c9290f30e84678438397a238141c148778d8e1e5c02a872290eb14a44b9487389ea0a12438c3271de909061208d4e88132f9c204421584920852436c46b174d21a629987c690b713d424886ef19691bc61f28d7e8ddf206c5f844eb89d61bbc19586f0814f133c053842a908b14ac3a446f58a5625ba35dc52b0f3513ae19483270de913a6274888509ce225a274c4e909d626920b4c1690d7520de2df88348dcb1b1c3ec87230ebe1e5c3c486e502c6015456648359d263a8a419c52f11e50cd619a8e20905f0be41e4440f901e103a416c533131520ae41585310a6626f2415c9030a5e2442412c4cf080a0ad41ae464982c60bb46c64485864e357a241c4830c921212411cabd15aa28c45638aa91b962b7217acc5905ea008240dc3b70a3d07b61e581ec902f13dc0c882a08883123c220450398b2140a40ac2b9102a0b2a0d0c5d9034120265218809168d17ee2fd8b048527134c1494815880a34a2407c80f131e0a6414e8978901f0a6c14e896490130b5c5a447fd892610aa3fdc28b07091fd64c3829912d91f8614d829d12c11d56210846a8dd316f43aa46e38a5621e2330c6e30fb103d601c80f485b3208c33082d90dd100065138a2105ae2abc00087e101c22ba23f0caf305ae2bd215bc01d056d038e02a80e28c5f18bc15a47df89260ff4215478b8592208a3c2c03905691e0e1e883148e1b297c1698a5c836306c438f83f50e3906c639187150e1a1c2c38984e3036100de01b82b68f0314ac38c47698ed229820d4c1a918ca317a3becba1173e0b5c533477b96f60b5c5be47798ef21f6207ac0f5056d1de629487d68eef02e40fe476997220b5c5c9447395962b7c2398ae28eab1f6c29787c88e670e9c061472994aa29642398a4a8e0701e405f41d7806e00e40eb46e98cc229ca372c7b3057a1f52149c4d105251b8e3cb82ed0f7d1b7614e8e331af5073e14e81cf1aed1b6e29787c4862f0a6418b46d7857a0c5a369ccdb100e197235dc2a907a2126442d8eca852f348414b880e8133325c47e808f0132336a31dc3f512d517ce05e80b70ad70cd427b863a85830e8419682c083df13340f78520818f) (ReplayFast.packedGroup 6 0x1ee0e68ba70025002626b80f30926119c0e685e500260024243807b056630a461c40f381e605020e6cba7109d04f609e82d505c6291a079cc291a4d034669380d108ce30a40a040d19a4e03cc068822f139d03ce693823f18020c8407980ed079e00d46f78479106e059e61c82f682cb0734164414b9672077c5a3414390162f9a09ecb4d05ba291209ccd8b05f1043600a82b6814f182c3b6409795b628ac16b8ad881272bf451b82d715f5018e2e98b60801f06f4608400d801a073c0ea8836801b073c006800f1cea20da007c2cd001a13f40e7820102ce20da006c1cf060e073c41b8201039e018c0da84dd09e62e6429d89b317c6370c1c4844f012e020c05c80ab091a07f41108c99029631340ac83251016145c05382950cb6003c6b383d9077a024c135826d001a2712049c093021a0d1c2eb85d10c0e177409c88ef02ca241209cc52f046d025e6e18b990a7613cc0da84dd03a6074409c813d0842106c20f851902b20cf45648415067e0a3c18a832280c7073c41b81cf1bf606d426e8063040213cc29d82cd0a1a091c02280970172049424681fd189a0564484801f06420be40a1826d04d614cc3fa8b3e82871b7c3f788d711ca243c02a829908e5025e10084f3059a073c6fd8247059e01140da850d012e08ec031853b03a602ac0a18cab1ce6158400085330df5091e4068247020232622b0c6df00022312166cdfb05991236264848c84ab15843e742098a5e1e1a077c4d901dd0276104852b013908de299823704aa232c60a88f28ad71cac3d245678ede1d9436b876689cb1ae429986c0884f126c1fe81370855085e1e68216873b183c099438f89ae2b92166c063105502060de8080839f0b340e7437f89b213e429089970a3e11e412e8a69077a0f92166c52b05990a9615283fd0be10b3616681cf839e37ec10442cd839e37ec04e42a5854a0eec2db4215813204ca106c32f09b63a1475341cf80c6080410681cf1bf60834299806304021db46828772841b37ec0f2c52f0be5073e3e08d050f8d06c61c782cd0849059e231850a82ab109421380390acd03be1ea80ee80c7018c41b8dfb00c6082403181b10139023604287a480c7018c100808d101a091c106810102aa2034123820d020216fc302410189e6394c0804155811a14cc2df856a820302ac05c850c815706d40b3408d89e6080429d808d1ca6142c0ea844f01561e6c3e187a906fe1dfa055c40b008a14ec0468e5303aa0804279850d071237ec70485330ede0e643b3408d83aa14ec031808d1bf6181420582011c12370c022844f0a5e1ce43d88d77073a17443eb85a909222e5c10a85e702c222443ae408d881611a4722406383ca08046fd8063011a394c302408d881601140ea87eb089e14ec046879b039e1ea2046c40b0fd611a45f1809704760754227853b036a13cc26b813119d602e40fe848d17aa2424272406383aa1fac29d8dfb00c6113c20580450a661a32031c1e50402102c5f18097047606d40ea87eb0a760c1c6fd84f3026233ac0318083011a02e40fe80ab02aa0404187c3e51acd02ae10084f303fa2f545f183890816011422784d708d21c94246890901560c3c36e845b8a661dc2187c79f0d7a1d943cc87570f42043c15e8163167902ae29986ca812f06d427980970eee02aa0f2cdfb03ca14ec18781d51ca613cc22d46cb8fce1fc41cc87e888b7102c02282010a16113c28683890d1a14cc3cd87a907321f0a187c2011b860754227845b0a66102c022830f039e20ca346c7650d17073c3b3445b8efe1e6c3d487c708b6073a305c765053a1d82302c7c70be714c43b5456b8a5e1dca0f2cdfb08160794278c53301c913963cd87c50f520e743bf44958e6e04d438f4399853a0e621f0c29b07c2099a247cc81056a0d6a20bc135082d11de1c68916873b0c9c1c68e8087330af42738d6315ed095648a8533138508de41688e8844f102c278829f0da108560dc825d123507962058bda8363220c0d84081867202020d8cdfb0ac9059e61d81fc81ef0a7414d88ce816f3a4c014c167042a08dc1ce802881172f9c21981c31b1500a60b3839902ce03dc1ea8245005212746e38dfd01160f5424e82451b8e37f45ec8daf14de01c405280da81172ecc628860e805303dc190816701ee091413d81e504b230dc0148d0f011617cc06d402982ce03dc2058141048a0f5405b851b186e03743468d1b1a1e09ec05e8261005102de2808167048a09ec0f2825901ee0f54205850f091e12546878a6f016e022c05e80db0ad61a340d884f506260114237878b04aa0b620f2c00302cd06c65dd862d0362079431341b182ce004c28081b0833f0d24219402993ee278c4ff802913f9065e3458a1481ef059c20581a90ab60da407b850102ce06a41b48131044e189c294852b033e38540cb88b6880f3b3c1184349803e3842113c1670a02102c0d4840706d2089c24b8c510d11089e113834888bb11ac2594407828206a211bc45d081601120b3c167064216f20b3c40b0a0220dc0b3421f803a03520b3c21f0b86115c10f8167033f14ac43a4167880e087c11b813109ca06b410281670dea067c2958d7112e1067e23b8141033e006417b81910e79139610f86e2882f01246a74407843e14ac41d421f88ae3a4c1ce821f046e22642de8141026214ac20380cd082e)) (q (ReplayFast.packedGroup 6 0x85e18488690ee60c44078c32306061ce436287a3010a1ec43e38d091db61d742e88c1d05e21ef410b872106321f5c31280f0863313b43e383030e72021468485d1062b16a40b18d6919050bc63e3857703bb3b6c3ae40f18f621e8c3e383030e721b140428d090ba2177427687b10f0e147c2f38dfb05e20f6412c82c904da1f4c0ee80f0862321a43b98dfb0612086c40e43098f8e0c1e0c480d086071f1c2df80d085ff00342bd42ed86420be2123c219048d0b3622a83e0857f003470d42b78b8638ba016c00d1bfd009e013802c8523138c274428f87f22092128c3370ff503260428329019209444c18ce4851318c42cd421184222ed213ac1890f61099e1f2851e8413086c13a41a98efe0d940d48057041106a670b821b06c9015e02b8044833306644b384670f910666473896703321f0c27086c105121dfa0ccc967089e1cc417685010486126c19081990352064c0988161051e093c730859b0b52320c133428f849e21bc13e8259019a08543ad888702623122144c44f05da090c3988af107a60e74001879b026209641cd84890eb509f6184879a84cf09643ad426589b20fe42634263801a0bb203accc500e908be29d879a8067279450b82d7142100b601680331459083e5a88b4f05ae29220fbc8fd026506961858d1d04cd060e4e38c3d031d05fe0d684768223044461c82ca8247377417f411185962f840884113849a2bc2088c28d0855042e1fd842a81ff1bac45988391892250a07ec7d50f660af43c440fb89b2098a07cc10f0fcd00ee05e803a81c313746d640c58a92083a03bc0ef026501be3178e7280db25a4536406b8e6214bc39c405b8aae29e202cc0a11125015e2338dc2808f060c30a40319716296c561802500da00c46ba804700622e0c18e805717122de40ce8a5b007a2b0c0268b370a7e016c2dc80f9165100c60188b8700ae2e240368b8116f2067452d803d1586009459b836f18fa2e1418c83030a6a2ca402d8c7e80af2de40ce8a5b158600940268113166d00c60368b8116f2067452d803d158600940268b3705c2011c29f803117120c7c07f85b880632b0c59b806d1702296c01282e1008e01bc2a285790a82152c2a1803d16f2280c02d8b2901c203e4018842f00b2015c088806b0d0a2e145bb830102f6099457c831d0ad2349c6008b7f006a2e0c115847f08fa37bc1448beb0849016e2a0854b0a7e01b45c08b79033a296c01e8ac3004a013459b80c50c3e16e45bf80fb161e01dc02d8303170a0f044cc8c4301ba10bc1178b7680b7016c02c817f01ba34ac5bb40c595862cdc0368b8100de15042a58a03063a0c645c18b850512362425283c10602195c1f282b917de2be41ba8539087601cc219406f8a8e16642a0854b0a862de40ce8a5b007a2d54486802f0c52060c57c830301ba03840d28b851652042c03886851bc20c7c5c4406d96f2067452d803d158600940268b37140601b45c1831d01fa2e1c16d80470a7e15042a385bb0c3e16e42a5859916fe03fc07c80fb17122ca4587806f16aa18a40c18dd480df031403b806f06c20df41bb82bf04fa10ca037c07700de01e40fb8d23050e048c5f385b3077e202a07ec06d17060c745bc819d15860a3c07e804d14b6009435540fd966e2b0c5bc8a0301fe03f407c80fb17122dfc5948b0f07ca10e468d83b9077e07dc64380b904ba32ac1f5885515ce145c53484bd025a055c6b9871e851f2cdc14780ff01f62e241b88b0e851f01b45c1831d16f2067452d8ac3004a0134355406d96f2067452d8ac3004a013459b806d190a2e24089c31f01fe1aaa036ccb906c20a045f78be116f2067452d8ac3004a013459b811319462c3c1478319170a0c345ef84ad041e0ea41ff8b290646111c03684610aba2be2147c0fb0d55044e52d8b37170e0d845bc819d007a2b0c0268b8907d20c7c07f811307ba037407083a907062ca2142c9f30a350a0e6858d550c7109ce51e84c5014909b61c68dbe84d7367c19d423789a208cc115890884471ecc102872c841f0f0417b420786420bda077c24501dd073600681cd0f1107ae26c85f68333066413941e182c6217c63641dd89222f4c4e3828483a313c45ed41cd840a1d020ccce250439056e17c84ad1d59001e24984b3000e265c0ad811f08421484276883709f2066410e814d1c4a349a0ccc52109da20dc4cb8d6b09f22f3c2928ca7033209e4103419987ca21042cf83a7072601bc58c415b800e0fe422789971ad6149465389bf0926136421581331b2e0c441e082950a4213b441b8d6b09f22f3c29283d909be329c0cc815b043906663ea87890ea21ecc0e682bd1792272c2f1836a82b72f3c0018e251b0205c400d8ee9016a06641a9815b039b1e243d983910f9106663ea87890d8e0f7c3d9415b90ee208a003c49309b2389c17c801d05060a44212842b0a4a119c17d88371c920f041db83e319ae2bc45f88d95106e35ac0ad80b51d26081c10e875101b22b5c1118d751012078400341679d120ae208cc1190c4206640a740f38f8e0346299877280f7083c6754009823e002403d81cd091603cc0688b0b03a2106c578883709020f3c0b341d1823e05c407981cd00f600246f78019006a10a417b81dc81a301ec65380d081e707341ea80f3023e13642f28170839f0b2c16c41cd8026213a079c1eb0281) (q (ReplayFast.packedGroup 6 0x386027804d0b5e15c466a864e816b13b40c48dfd0ce619d405a8676818f135c01b82450173061c6d440758322329c0a4825e803f0f3451e401d803e05ac05c84db00ba007c063801d004300dc03a401d803e02842488441164205ac17b802108f20072063c01f014211041d084db09ee0cb400f868117ce031c1e589b506b217aa063c01f02da1244241401f821e007c24b80e0803f0e84080801f0172031c151840105f603ec01b80a10219043e1d08101003e0a8c20082fb018e03ec01b80b901420cb41ab8515021b05140ca40fb803e02e4057802109ee028424d8cdb054e01c40c986cf06f6374a063c101003e02e41d082a309ee0cb426d8385018e0a040e08df9056a03ec2c940c7865a0e8427b8101003e136c1ab855f163a031c12840b9874202841968019096a161c28a8cce803b0e8400e80b90b0d031e1158520803f0e8427b832d002e006c00f8ebd037e123c063822507961282080c6d30742040405081928203127427b803700ba0cb426d8515093612d40fc835681772e8c10f823481630284225409b98e6065202ec05d021a02ec050809b016212ec16384ff065a136c5f3855b1a46161a058c4bb09b6368c165405d80ba0e8405880bb09fe028419684db19e20d5c28a818f04a234bc1dd405d80ba04340508b5b020216d202ec3a101620cb41608c81055602ec27f832d06a60e1414082cb065a136c02e8296821b02ec32e80b107420fda05dc1d509a202ec086849b084a31bc25d800508da0b1c403410d817606f40da84ff01420cb426d83a110f20d5c0cf81018a2a065205dc0bb037606f42c480208177028401c8ccf08960382059c1c50e6102063ba86c7021e1f2202ec01d00360eec086805d017a020202ec339037a006c02e4081867206f40868d1f0b05017607d87fe80b31cc431c875a80770f8c1e18386800b0c8427c8125000a00ec75f805907c60e1c70683c280b30c84002803b052a124c27c803709b2003402c805d02662e6c23384191bf6020202ec037007230e442684530565016626c80a100b2017409b8b1d084210740aa81b902f10206290880104ba114c040857301060402040c03707ae044a01dc1911b2e11e2002c8e700760012038c3fb111500ee0ac8c3b0fbd001600281b904ba3742002c321024a001405d8dd106420494002899709f2136405d81390926096c01d8081100202cc19c8071070e035c5d284b315da106c09987c91392207c5fe82b71dee3a82040c0db1342034a01dc0b10642049400284f90176096c47381fd0076160c05e80808077124c27c8ba50966147c09d841b19b600ec1fb413b806e049425d8321000a02ec24984d9001a10ac7108131064a0db406080830276072c413413b8b46176409d87ed027f14b4745413b868e272205dc997092613e426c84d309a206f421585210322078c64382fb052610cc05f400591ce124c25584f909b200340ec8c4d0176329c773848704ca078c40b8467006205ec1b28bad0efa06740d385970a8615f40a78153000a317c03640bb9afa13e402c8427027605e40dc825d03f607ac0ff80bb0b050496473849309f200dc26c8be10596059c00f801907f60a2c215813f0142064c24081ee82031efc3d2875f075e1cea07cc62311f503d61968d3319e1038618983228173076c4e840b5871a3902055c7690e1a0b8416d8b8e814f029c5e28bc105ae29fa053c0a7177a0b6c53a40a785a60b8453d407b87a213bc154849911ea3b2a037c06f072a15fa037c52b0f5100de2df81e5005a20dc10c80368087064406d4037906e370c2338be307120f9c02b84ed0b7e13742588d671a320e941d183e5039200dc00681b5048e010c041812501720404404877d03fa08846268325012e0c840ab806f068e175c13785ff0fca1b543f7406f8f3603e43644043806e20dc6e184b117c6359c2f383a307ca072427683e71a32097403d80ab1956015c1d28467048e01ec07a800d10121df42df800104de1ae201bc83717c60e8c6e185e708ce00dc05c80b500f2006c00a81d31b4a343201bc83709da370c23385e717c60e941d18d6707ca12c40e485bf006e0f9c0ae8d19089e015c255832104be03841db81b70086046c053806f04d22dec0ef8b128087010c3be8bad101200c40ce811b175210345d58435094d01be0a585fa806f01bc158810d05de02d401b80be836f077439f406f89ba08ec0db8be903ae0a1c03741dd8a661d22053c0a70acd076e00d82a30219072612489b0827b0a740b940f3888600b2078c14d002503461c68398816f0c9c60383f50bb2076a04ac13d041d00b607983030e72025415f87db03e603cc0c4802d01e1025607983030e721f1c10b80830a561f6c6fd874f1aa6168c2ec83090f46342413a402d81e60bc40ee87c701a20c0c39c81af005a1e5406e821701061f1c04a87a30a561f6c0c4821b0f620e2c68485d70bb6370c2e285cd0b4a113c0e4878705322f2c17487d308c61f3409a854d061500b61818739016e1d740d783d5042e020c3e380950f4614ac3ed8257005a09144d3820903121f5c12787b11a1217441c785a910a61c8212bc7c706061ce410b8083016e02543d1852b0fb61d744c283070f6102de0f88eb109ae1f343ed852d016e095c3b94217842e16f43ed83098f8e14cc0f98772842f085c178c5bd0fb5) (ReplayFast.packedGroup 6 0x57410e809d0f9203f458b89cb10d501c601b8007002e392427a84f709f213b4167821d013a3a4c33080fd175d006e27d884d01a5005e24984b3002e0abc00384d908c2119c20c87550036132c2698dfd02ea04bc6fd815c803701c400b841908c2119c3aa81f717c2124c179801b1b5607b406b83a10d8e289c5108ab305b606a200dc071002e106424984d90036135403c85190a4209c438140798a360d4429080790181006e03880170926136427c801b15de360468d83510181006e00b801b0552001c17e841908c2119c3aa81f709260bcc0ba810e8037005c20c846108ce1d540fb8be10552124c17982a7000e13641e58d8105f20f2c2a9801b02ee1b92038c00709260bcc00b82a908ce1064230875503ee13641aa8d81054e0d541a7882f02ea0bf4087401789260bcc003803709b2005c1e5832f0c2236041e48ddd0642197a01fc035017100661988c68802f001c2498d7d080e3a246fd8007092635f41798037174a005c14880190ffa1094098844f06420bec087806f007d00660638017802e3a240038493006e136427b832d0246044403880b9003210aa05cc0371d4d00661fe8586802f005c00c85870172031e2648266817337ec01b8017002a070c5d2849305e63a240038d7d0ffa10946c386cf0262113c0b4829105f60f9428f84cb06b60e24087803f81f6002644c8489034d001e1fc8997007e05340df803f029a124c00482f308f2265c15782a9000e05c400d812b1a56365c4c9851d0a0500fe004803708f2377401f82a913560dfc4408479000e0f2c063825e807f002401b84791bba265c1fc87fd18e23a141034009932e0fe401b803f0ffa002413f81b7017100fe01f803708f237744cb83f909b2052427b8ca7000a26ac12f82ad02de37e20a4c03708f237740a480b8807f11e44cb814d031e06ec01f418f932e00dc004818f04fe02e60d1899707f202e40a681bd037f349c3fe41bd834611e405c814d132e06ee1868ee902e1068e5d283a6817300dc1bf8ba5043a265c4738bcf013a00c423c89bf03461f541c980b883472e941c9899711ce0dfc5e78479137e11c428084ab006e159410e8aff00622ec45db84350346128c309854318aa29aa0dbc03708f2377419089aa836b349c4cb41ab9872213419f41a78a561d6a05dc23915de09642c0801301aa39c405d418f829a06441908d270cdd01360268dde80cb0134032418796622cbc16b8a3e82db1cc41d8875a82cf156430840e9983611946bf83ad02d9012601b872f034e0fc40248167006e148c0748187074618740d688870a66218a0c3c0e9006e059c29181a700ae11540da8d0b0c0616940c3820111f61d1a0c3c057030e0b3c01b81670a46102c0a081a7009213b43d38991057a2d8c06882fe81d336d40b3840b006e063c0a0800d0a46015c0c381a708aa342c30185a5038a06ac0d986390a0e2d8c15e8d3501d222d20dac1670e2d063e01b81670a46370c1008057034e11540c386a3174e063c30185a5081605040e281ab03662dc415e8e5b0f4d06ce27684d70c31069e3dc81878d4611946e184ed0a12135c6bf8d6b07ca11141b787f6830304d46ab8e4c8093086c3518dab09da061c02b8181006e059c29184d704f6091419082a10092063e6a787ba830f39ac3514049806e37f43dd87170d7e1cbc0248758830311543dc41678d460c840b3416d89da119426041678d46102c0b380b1861e125c0c483a31a76075405080b1032618f404d85e71a2a28a41eb4167803a0c3a0abc2bd1751055629787b480af1b843c388590bda250c10d805682a714ac316859d0165053e299875a8297215c0ab818116b9052618688dc811b0234363404b809609da0a2c7b30d8e1e9404289851a12217466e85da827713b401b873a81671cc43ee80b2811b023439d41378a521142014c02919a504962ef87d4822700344d1410182023bb2087c6c70e461e5c33087d90bea1d7a086c223001a1d12080c10105be003410085e70e6504061008037132209e404e40fb8a56098a074c25d0bcd038612a829d0ad502ee06b80d5002a02ea063c4d919fa265c23c8229000d02e631b8bb0809b01342958650816b3774176405387b62f3419584e7057a0e441b340519d5e0ee4706404f86420522026c04d0c9614cc328404d80a202d432c85bf1b6e013c0268189074a014c33586990cfe1a541938edb0cf219142d585af0baa15c473b81b319aa1a8434380ef0c81014e6db83a50436062402985ef0b6202e43228edb018d02e602985e90bc2175433486650cce0cac1ed8e7704da02e433640c780a617a42f085d50cea19dc339832907b639dc136867b0173358432a4053809e014c65f8bcd0d2502d602886a70d3e062434d832b009e014c2df83b30e6217bc2d886451db61d6a028c04f009a00dc32880b50ce2031c33e86450b5a16bc2c685cd0ae202e43218cd501d2061c34b80830c22014426d83cb17e2198a028c29500a6013402884750d5a38fc1548690817300dc33880c70cfa19142d6860d0b9a16340268051079e02e43568475198e198c358827319921a4205cc245006e136405c40c7806e08e412c85810d3a031c0e38642818f19c4027804d030e2c8434b80851c46335205ac0b5006e191a05ac0c70c7e13b4027804d1db6194c07086450cea021466a856f0169)))) (q (q (ReplayFast.packedGroup 6 0x62401687af07ce03443e8405780821e84205804500961b6c6db8389053a006c02b87090312086c37b83e701a21c1a02bc0370e6e045409880f30929012e01d87d88083116c3e2403f8736309a00dc01b0077000c749402989921aba00dc13b09da1f24297801b0059001e0038053174d006e00d80290032113c27684f509ee0c8403c402989da008200dc01b09da1f3a00dc4ed09ea1f5400d84f709be00dc1f88029035a00ec08687a5064e357414e81cc807706b427684f50faa0fc400d84f909ee137c26187c90f661e94193803b028a1d7c0578d5d0b360a7c0e2879715ca193201dc4ed0f4a13dc3d987c9035a006c261803700761e5c0f8808d131100ee27684f50faa0fc426f8484805313b427c8750803713dc2768392802f134c6668cc5010d002642b814b02fa2b42001c029018237ec00183210052000c0778009008200dc22b80ba801300a400180ef0012026401b845700de03d2004c0090052000c02584d9002e05a401f834d00f5005e098807108ae00a402584d9003637ec05c8077083600ea004c029000e16f2001c0290266000c025801b00e2035c0988501006e30e4004827f0b7a239c05a803b08420b2c00b82e7018e00040d440178a56115c0998131006e1cc43ad879b0166168c2ec801704fa1be41bc86ec802f00dc398805701921b9a004c071005204cc01b81310096136400b8dfb011e2144004408f806e21341c4806f065a2f9c01f814706b5000e001861a80ef00dc4268076811702440764003803600dc0148133109a01c406d800301d9020e034804c800700a409980711a4e00dc4cb808f05e608040418003049e04cc09880b70a56115c398875b0f360e6c04540b7826604c4295875b12921fe40b1816c811f006c0388029026600dc42680db165501de0a181ab0aa101c66fe804b809600a4038800709ea06d4094404b805201c400384f5099a00dc12c858f02522134025407189ea13dc26f8029003600dc22b806f011e01c42958731016e1d6c07e848901f604c403b40fd806e098a07dc79b00de115c282845f0c5613ac37e863b0dfd02de014808f00e214ac3cd801b092613dc037845709be133446d8231040235f428282951005023e27c803710a200dc00d84f709ea13e4037845709be141431585010a5614a43138779189e04dc2aa8aad1359016607280588037006c014cdfb0051006e280801b011e06441d3408f8322023c26c80b7063601bc227801b006e03d629587310f36098c22f86c0817300dc03780b8811f006c280839308ae023c060c01f0b79023e04784d9016e0c6c00d8037003202ee627852b0a52189c21b820504fa1e1a004c457006e18d400440b7892616f2047c00d0421022e25b848880370f2c19784d9006e085405b80bb0036108430888f5017a023c1e4827904b62a944c9851d011502ee1e584d9047209646c084230c22182447a401b8796225c1528215016e00dc05d8c39003502ee10a83cb112e00dc7428c71132d02e6428803702a62eea05bc32f09b20c6c2118e96815f139c2c240958936014c259408185be0cd41168b4480a7119c010c835003f090c13b8021006e09640c8801e804302d424d84d900a60074040868f06d21a2405784790042081a040c053003a02e2029ce2504b2014c05a80370101014e473809509b2330424d82f303e61f54712824f016a00dc0cc8b1d088604c4628847905d636f410080ff0f66014c3df4095806e02e404a80b681731364660832107ad02de34788e7093612cc227846700f1007e26c801f1982033458e80af174e239c233844f012a01e2057c17918a2212a04ac0b5010314ac0cc40438426105200cc0b500763a4c00c8005012a001c05a803b1d26010c14a88e7000a00dc5d28080812b0e2463c839281031f543d987510f4a1f6405b873a807706a43f188e7092600ec0d88043015e02d40028007006e1364040831b01de3ba4602857310ca024444a4081874e0e4c14a80370102115c3d980fd0faa1d443d2873b172610c40bf408197862e545e380fd086a044c3cf873508be1b0a01dc043006e124c09088e7000a001c26c84f701760a1c0ba8be10642056c64e8c0511ba00ec060803902660624087404391ce02d40038493006e136421684250262213461c84cf099200fc05c80430352073c1658095010202ec069800103120e2401b80c78d8e1acc35a86b708ae171c102848881033a4c0cd850b0101010e05c8493085a00dc212884d09b2133c264803f000e004c02180ec81830c6c2b940b98352124c21680371872239c168800503460b6205ace591bf620d2057c493023a239c0ac407983521e943d9879701fa0c5a00cc4f7006e066c2858ea2800b124c03c8005054e042a002c07100320cb403c80af006e005c0028c2507761f7c75e83550f022bc2057c39f1a81001600c88e7059600dc00b8005065a01c410e80b501ea0e040578ca4816b0e8400c407980320cb4038803709b22f9c4268c39028e161a00cc493096601c401b8019041a099a00cc461059e00dc00380791c9202d400c80710fbe167c13340b5802e01e405a84610eaa04cc75140b580e2119c1d2850880f30aa42498783006e001c05a4071800e124c01b8071055202d43c1407189ea005c27b82cf000e13e474984ed099600dc724807107960f1c2548d1b0a3a) (q (ReplayFast.packedGroup 6 0x259c1908019004a004c2724025974a13b42858509006e004c00b803f000600940a0805b060a06a408d82b100562942012c2cf05960ae41468024807f13b401b83a90282016c01f80bd01bd00fe06a8bd100fa00fa02dc03703a1006600981a90642005c092804b003200ec43f8e3701c60ada015c02b05ba0b5c5b6402b96ce0b8c5b8400580560eac002402b800a13b46db802b0746099a01fcc0d007100ae00285e7000a00ac6db825e8057001427685e70056142c10d825e805700fc0028ba5006e050400b815d0a0e113c2f384ed00560c840328191059e06a402d80690562097c1308d390c36046c0308077078d01861928a4104d601840118a250012057c62f85450b4e04440ef877b022e2b12034c3a500090196276803701760be2030c7130e3e1c6446c871a807f125c02d8005163a00fc1d5405b805600140ba8179023e110c1d5402b800a13b4245851f0a4200ac48480a509020edc2b4825f007e0192015c00509da14845d384cf07de00ac032825f1b6e141c6de402b800a2e9c5d284ed1036324c175807f089e0644290848b04be021c6db8389132200aa02bc7110e2a1c6438e82cd0e3500ae0d480170236015c208802b0c021e7c3e187ad03421e4a02bc79d0f221f0443887aa8057104434180e70f19008609a8639062a166a002c3210009001e1f18002800b03f400b802b000e008400c81a9089e00140258109012a01e477b8191000500ae01b802b0146016a015c03b002e049401585a10bfe10f4685402b807600ac025801710d900ae015805701fe192431c81010ada093c1f6885302c60d8a02bc017024a0fc401b84130bf216a407f86490c720274080801f049e214c1f6402b806e03ea00bc0370642239c06c81a9021601cc01d805b0056113c00b80dd0322012c0018d4f0c02173c06080fc802f35ac06c825b04b213d401b80b7021613d46b580d904b20d140ba807311ce012c015803700b6050412d83211afe12c41f2809b002e06a41e583b7056201141d380d70e51005e1f28087002e030c05983a70ab2059c05f89d1194900ae039810b006e239c02d81411ad6036412d8259064213d46bf8ba708f60d7c044804b02ea09ec059802b098202dc55b8056805713d4030844500d201bc224802b06de044c319410b81b2125c354801e807b06a4158803d161a2d7c5ab8a510c2e2cd206cc073106903360a7810e814720d400fc4970966028c01980cd003e011406c8003035200ec227846b0216012c4c085fc8217352c30085cf0bb226540868e790215028e4b38321019a090c24b801f006a0f5c2df846b1ad637ec12c80a30322060c05b844d0586064a066c0cd003e125c00e83e51afe117201dc03b0f9d036601d80d8822700ec4094079807601e2088c03b0415043e01d88a4821b00ec4b2410b807625d2084c03b0f9103fe01d875e81fb00ec3cb40fb80761cea07ac03b0ee9025601d87a480a301540d4829b0349003e27c825d0a4e35ac0dc823d1b3a02540248ca900a2003c06a40f383d2000a074c3d7006901ce2768c1b08ca0f9c0748d6b1afe079c02b808906da01cc55b40ef93722e944e140ed853206a206ec4f703220c846d5808e81b3037406c84970119038611f823281b7294406bcb6705b62daa063ca5305a6295a060c29b1329020629d8764804b009404040bb804a172205cc025066502de01281648167009409c400f804a003a054c025015102be012819e8137009418d4099804a1022048c02510b5023e01282a0811b00946d44089804a0e5a043c02504e1020e0128c8680f700942194077804a158a039c02502a101c60128cfc80df00946444069804a3642032c02514d1015e0128b4a809b00940394049804a335a023c02518ed00fe0128bf08073009426a4035804a146a019c02515c900be01285e48007000c351802f174a1704024802e80071a8c0178ba50006012447c402f800600bc47b852b120100be299852d135d006e00d8dfc8007000c3df8155005e2e943de402f80921eda012c0250352136c26b803f102500960d480250066277c01789dd0aea00d2017c02513c6382c26d84d7005e27841d3837113aa279c18e89db033a0d8405e89d70106274a019c4d909b6009426e8c0b09b2144c26b850f09ba00cc4ec402589b2136c0128039005e281c50782b105020c044f68e73008e27fa017c02f1c1500e60378056805f135c26d836f074d00960d484d909ae136c037803d0352136426d82b100ca382c01784ab09ae281450689fb074e284c1b0837113d6067418e89f5004a02240268a0b00d200e2037c321005d01960cb82e105b6283201ec6bb101d00e605e89f0806b136426b84db09ba0382019c19500b500be03b803309b2135c26d803508de280401c8a11024e31d450485410a9600bc4f740399412136426d82b10602011c4f7403589b2135c23789e4806700e40d48c19006630640d484d909ba01dc4f2807100de0d2416582c906c20dbc1b98a1b13f20424504803d0a22131426185130a1e2874223819d063e00d4032828517da212203bc4d909ae116201cc03909b2144c28784dd0282026c65b407185ca0b84508406f941e0b8c50c4033806601bc6eb89e080df0b5416e89de80af136426b84db008b00ec2074035806a337a020c40b003601043d080450096015c10087c50a5e) (ReplayFast.packedGroup 5 0x6bc1448638802b3654004400f820e0002005c0170edd00265d28019006e05040d48001089e005c002815d005e08fc0788013057608dc5ed8765056206cc004801d0edd00265ed81a9040234d4345876c8003000401b80091cc500060118321001e00040058ba50eda1c3c35c80510ec5002e00780f48013005401180090642000400c8ba50352009435a870b0e96002c3a14025889e391c1f8818110f5008e0048321001e000400c844f002e00dc0928ba50f261c743a687cb0ede1cd40d4829b040603e200ec0630a0e029c06d80c7015610d41708b6e802b20d4007c0091b560012004c0370002365412e80091bf60934023801880170a6c02a81a4801314640058001016a13e40068019002e00dc0d4800f002a0504235850701d605d428f83e50172002402b4015802e02d400c84f9196211aa007c017016a165400c400b800213e401b848b1dce37ec28f812d049a01c41db8321011d000600b8497001600d405082cf092e003c00e851f0642000426785368003003c0138ee7003a147c00a8d01092e002c01a800100320c84050852107ca06a4006816b00a605ec25583c91d1e11fc026803905ea078c0118187175a202404b877d033a100a00ac497001e007429080270a3e0c8400a84810ad200e404181e3017d005624b800b006a00040c5800f004e006419080a1003a147c1f28ee700a6005c267847f0aa60f1c00a8cab051e02a44e8806703b2010c1c98045074e00f45c88a7100be2c6a000c00f004e125c005803500320c84050801d0a3e0f941d481a91dce0034029844f002e00dc484818d192610fc267813118761e14062802506ba0004015846a804b133c1a5807b015a25ea005c321001e009c773801d0a3e334428c800d0032014c24b844f002e00dc012802907522c841da82cf03520ac40058131187611ac2ad80af000200ae01586d90d9a1c14113817280570ac40d4800d0426061c03688090196024a014c01900a6005c23580270a760f5a012c027092e06440124027801e0014081814d064201d200ec4f900520012007c00f09da028a007c3210a42003c0028049003a0f5c024823d0032014c24b8017006e147c6658195076a08ac1a48098803b125c0078005047a2c8400e8266804b017405080e8801f028c00c800f004a14ec0298321056200dc1098017059e06a400681d90efa025c0158c3b18a2156c04f80311086034c0498a7d004e153a015c0970efa063403186a5023200c2012c05d014218f4190819107ad00866fd8004803312cc249848b004a012c24b803b006e006400284f9001a37ec066887f0042209a012c0190fd6001200ccdab174e))) (q (ReplayFast.packedGroup 4 0xe04886f0800300040058005057600245d28003047e162c01780b0800700242768005000208fc017801702ba2e940018261006e0504009848b01c208dc12982c5097200e433784051a2a0024276800104ce022c067400b8012002c11785330005002e0048ba50006000400b84ab001600cc1a082b1001a06a429985cb001e03bc10981d5059e055c4cd400f89da1f0c0ea80d10f51002e0068019001206a45d28003089e00dc77385330e621d6c072813d0f81002609f8003800603d4000801f01e20082001c00100060da401040038012125c000824b011a000c1e28033003206a4227876500160054027800e802b005446a853d120d005619488d90ee1003e0008009078a00cc00c81a9001603dc3b2844f002e00140078c0903aa1d9a007c5d70bfe1dbc0fa876280172e943b64009803213b45d28017006e0504004800d1dce003c5ed800b002a093c00e848b0a3e04b440a80231142208431c859b0b52320c0b083430152084c2c8402380123b9c007800b174a006401b8bdb001a113c01182830ea5008e00c8ba500123b9c007800b002a0074245812d05d600dc0d486830642206200ec24f006e2f6c006844f003a342c30185a500b21c9c227803717b6342c30185a50c02176400681a9038a12fc73b8080803b228441087ef121e) (q (ReplayFast.packedGroup 3 0x2400d875b0016186c3cd84ed1b6e0e2436080850006032400888df0b4617641a383270f52001c076878e8007001430d86c1001a002c004801b0eb606bc3cd8dc3000236dc1c485bf03121ea41f9800f08d2000c072400f800a002c080824f0012006c3ad879b0c361b040428db7071206243d48327068e17442d48c8302c2265c006cdbd0e3200146e1861b0012006c3ad800d0f8235843e2800900361d6c005861b0f3600040168163035e1f0c360849f07ea021408281e1049e0402006c00b089e002400080410e32058c09a8417030a09042578700801700042df806a801307cc0024007800e03ca002c0010dd1) (ReplayFast.packedGroup 0 0x4016852f0a621dac002821b000200b42978005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20145 : (runProg 6 (evenMask 217) (s20145,get4 s20145 0) p20145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h72 h76 h84 h100 h104 h112 h119 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u104 (R u72 (R u71 Z364 71) 72) 104)
  have u68 := (R u104 (R u72 (R u71 Z367 71) 72) 104)
  have u80 := (R u104 (R u72 (R u71 Z369 71) 72) 104)
  have u88 := (R u104 (R u72 (R u71 Z370 71) 72) 104)
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s20145 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5270 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1394,Z6394,Z1394,Z1394⟩,(R u121 Z2547 121),Z3782⟩,⟨⟨Z436,(R Z5474 u112 112),Z436,Z436⟩,⟨(R u65 Z1689 65),(R Z6884 u70 70),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2766 u119 119) u125 125),(R (R Z4487 u100 100) u112 112)⟩,⟨⟨(R u7 Z716 7),Z5630,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1924,Z7178,Z1924,Z1924⟩,Z3071,(R Z5039 u112 112)⟩,⟨⟨Z1082,Z5759,Z1082,Z1082⟩,⟨Z2236,Z7589,Z2236,Z2236⟩,Z3505,(R (R (R Z5132 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5346,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1461,(R (R Z6715 u68 68) u70 70),Z1461,Z1461⟩,Z2602,Z3837⟩,⟨⟨Z509,Z5515,Z509,Z509⟩,⟨Z1732,(R Z6903 u70 70),Z1732,Z1732⟩,Z2838,Z4627⟩,⟨⟨(R u65 Z845 65),(R Z5658 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u72 Z2072 72) 104),(R Z7297 u80 80),(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R Z5070 u20 20) u84 84)⟩,⟨⟨(R u7 Z1146 7),(R Z5800 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2272 76),(R Z7690 u88 88),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3568,(R (R Z5153 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5380,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 Z1539 126),(R Z6775 u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2655,Z4091⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R Z5590 u100 100),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨Z1788,(R Z6953 u70 70),Z1788,Z1788⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4914 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z912 u84 84),(R Z5684 u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2136,(R (R Z7438 u80 80) u88 88),Z2136,Z2136⟩,Z3352,(R (R (R Z5090 u20 20) u84 84) u100 100)⟩,⟨⟨(R u121 Z1280 121),(R Z5843 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,(R Z7814 u119 119),Z2336,Z2336⟩,Z3651,(R (R (R Z5172 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5433,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1606,(R Z6814 u68 68),Z1606,Z1606⟩,Z2693,Z4243⟩,⟨⟨Z654,Z5609,Z654,Z654⟩,⟨Z1833,(R Z7012 u70 70),Z1833,Z1833⟩,(R u57 Z3020 57),Z4988⟩,⟨⟨Z1023,(R Z5710 u112 112),Z1023,Z1023⟩,⟨Z2189,Z7523,Z2189,Z2189⟩,Z3425,(R (R (R Z5115 u20 20) u84 84) u100 100)⟩,⟨⟨Z1358,(R Z6002 u68 68),Z1358,Z1358⟩,(R Z2427 u63 63),Z3719,(R Z5215 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5294 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1407,(R Z6526 u88 88),Z1407,Z1407⟩,Z2556,Z3801⟩,⟨⟨(R Z462 u12 12),Z5486,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1698 65),(R Z6888 u70 70),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2771 u119 119) u125 125),(R Z4527 u112 112)⟩,⟨⟨(R u7 Z723 7),(R Z5635 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7203,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z3118 u128 128),Z5051⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5770 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2242,Z7594,Z2242,Z2242⟩,Z3522,(R (R (R Z5136 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5352 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1475,(R (R (R Z6720 u68 68) u70 70) u88 88),Z1475,Z1475⟩,Z2610,Z3854⟩,⟨⟨(R Z518 u12 12),(R Z5524 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1755,(R Z6913 u70 70),Z1755,Z1755⟩,(R Z2851 u63 63),Z4679⟩,⟨⟨(R u65 Z853 65),(R Z5664 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2089 57),Z7322,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 (R u62 Z3275 62) 64),(R (R (R Z5076 u20 20) u84 84) u100 100)⟩,⟨⟨(R (R Z1207 u8 8) u20 20),(R Z5817 u112 112),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z2295,Z7741,Z2295,Z2295⟩,Z3589,(R (R (R Z5158 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5395,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u126 Z1545 126),(R (R Z6791 u68 68) u80 80),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2662 u119 119),(R (R Z4131 u20 20) u84 84)⟩,⟨⟨Z609,(R Z5594 u100 100),Z609,Z609⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z6972 u70 70),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u121 Z2955 121),Z4927⟩,⟨⟨(R Z916 u84 84),(R (R Z5689 u100 100) u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7446 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3372,(R (R (R Z5095 u20 20) u84 84) u112 112)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R Z5850 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2347 u125 125),Z3672,(R (R (R Z5176 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5440,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1623,(R Z6841 u68 68),Z1623,Z1623⟩,(R (R Z2715 u84 84) u100 100),Z4279⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5614,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1844 u40 40),Z7060,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u57 Z3033 57),(R Z4999 u100 100)⟩,⟨⟨Z1054,(R Z5725 u112 112),Z1054,Z1054⟩,⟨Z2212,Z7540,Z2212,Z2212⟩,Z3443,(R (R Z5119 u20 20) u84 84)⟩,⟨⟨Z1375,(R Z6030 u70 70),Z1375,Z1375⟩,Z2461,Z3737,Z5238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5320 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z1426 76),Z6622,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2581 u54 54) u58 58),Z3809⟩,⟨⟨(R u76 Z477 76),(R Z5491 u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1704 65),(R Z6892 u70 70),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2807 126),Z4547⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z5640,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1955,(R Z7227 u88 88),Z1955,Z1955⟩,(R u126 Z3205 126),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R (R Z1125 u70 70) u88 88),Z5781,(R (R Z1125 u70 70) u88 88),(R (R Z1125 u70 70) u88 88)⟩,⟨Z2247,Z7608,Z2247,Z2247⟩,Z3534,(R (R Z5142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5356 u100 100) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1495 u125 125),(R (R Z6727 u68 68) u70 70),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2617,Z3862⟩,⟨⟨(R u76 Z529 76),(R Z5529 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1759 u100 100),(R Z6925 u70 70),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u104 Z2916 104),Z4715⟩,⟨⟨Z864,(R Z5668 u100 100),Z864,Z864⟩,⟨(R u121 Z2117 121),Z7355,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 (R u62 Z3279 62) 64),(R (R (R Z5081 u20 20) u84 84) u112 112)⟩,⟨⟨(R u57 Z1248 57),Z5826,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7750,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3596,(R (R Z5162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5400 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1554,(R Z6798 u68 68),Z1554,Z1554⟩,Z2667,(R (R (R Z4163 u20 20) u84 84) u112 112)⟩,⟨⟨Z635,Z5599,Z635,Z635⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z6982 u70 70) u88 88),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u121 Z2962 121),Z4955⟩,⟨⟨(R Z940 u20 20),(R Z5694 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2173,(R Z7472 u80 80),Z2173,Z2173⟩,Z3382,(R (R Z5100 u20 20) u84 84)⟩,⟨⟨Z1337,Z5869,Z1337,Z1337⟩,(R u126 Z2391 126),Z3707,(R (R Z5183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5448 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1633,(R Z6859 u68 68),Z1633,Z1633⟩,Z2719,Z4307⟩,⟨⟨(R Z701 u80 80),Z5619,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1903,(R Z7072 u80 80),Z1903,Z1903⟩,(R u121 Z3047 121),Z5013⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5734 u112 112),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2222,Z7550,Z2222,Z2222⟩,Z3456,(R (R Z5123 u20 20) u84 84)⟩,⟨⟨Z1381,Z6138,Z1381,Z1381⟩,(R u57 Z2509 57),Z3750,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5341,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z1436 76),Z6694,(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2589,Z3825⟩,⟨⟨(R u76 Z481 76),Z5504,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1723,(R Z6897 u70 70),Z1723,Z1723⟩,(R u126 Z2815 126),Z4591⟩,⟨⟨(R u1 Z814 1),Z5648,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),Z7253,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3209 126),(R (R (R Z5066 u20 20) u84 84) u112 112)⟩,⟨⟨(R u7 Z1135 7),Z5794,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,Z7644,Z2254,Z2254⟩,Z3550,(R (R Z5148 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5361 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1530 126),(R (R Z6749 u68 68) u80 80),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2637,Z3868⟩,⟨⟨(R u76 Z576 76),(R Z5570 u112 112),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1764 u100 100),(R (R Z6938 u70 70) u80 80),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z2941 57),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨Z899,(R Z5677 u100 100),Z899,Z899⟩,⟨(R u121 Z2125 121),(R Z7415 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3324,(R (R Z5085 u20 20) u84 84)⟩,⟨⟨(R u121 Z1274 121),(R Z5838 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2325,Z7799,Z2325,Z2325⟩,Z3620,(R (R Z5167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5418,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u127 Z1583 127),(R (R Z6805 u68 68) u119 119),(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2677,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R Z650 u69 69),Z5603,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1826,(R Z6993 u70 70),Z1826,Z1826⟩,(R u126 (R u121 Z2996 121) 126),Z4974⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5699 u100 100),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2185,Z7502,Z2185,Z2185⟩,Z3388,(R (R Z5107 u20 20) u84 84)⟩,⟨⟨Z1341,(R Z5974 u68 68),Z1341,Z1341⟩,Z2401,Z3713,(R (R Z5188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5457 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6867 u68 68),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,(R (R Z2743 u54 54) u61 61),Z4391⟩,⟨⟨(R u7 Z707 7),Z5626,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1920 u69 69) u103 103),Z7097,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u127 (R u121 Z3057 121) 127),(R Z5029 u112 112)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5741,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2230,(R Z7578 u88 88),Z2230,Z2230⟩,Z3472,(R (R (R Z5128 u20 20) u84 84) u100 100)⟩,⟨⟨Z1387,Z6226,Z1387,Z1387⟩,(R u121 Z2538 121),Z3775,(R (R Z5251 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5278 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1395,Z6410,Z1395,Z1395⟩,(R u121 Z2548 121),Z3783⟩,⟨⟨Z440,Z5476,Z440,Z440⟩,⟨(R u65 Z1692 65),(R Z6885 u70 70),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2767 u119 119) u125 125),(R Z4499 u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z5632 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,Z7184,Z1931,Z1931⟩,(R u64 Z3088 64),(R Z5040 u112 112)⟩,⟨⟨Z1088,(R Z5761 u112 112),Z1088,Z1088⟩,⟨Z2238,Z7590,Z2238,Z2238⟩,Z3506,(R (R (R Z5133 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨Z35,Z5348,Z35,Z35⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z6716 u68 68) u70 70) u80 80),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2605,Z3839⟩,⟨⟨(R Z514 u12 12),Z5518,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1743,(R Z6905 u70 70),Z1743,Z1743⟩,(R Z2847 u63 63),(R Z4651 u112 112)⟩,⟨⟨(R u65 Z847 65),(R Z5660 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u112 112),(R Z7299 u80 80),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u112 112)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u7 Z1148 7),Z5805,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2278 76),(R Z7693 u88 88),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3569,(R (R Z5154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5383 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 Z1541 126),(R (R Z6783 u68 68) u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2659,Z4115⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R Z5591 u100 100) u112 112),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨Z1790,(R Z6961 u70 70),Z1790,Z1790⟩,(R u121 Z2949 121),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5685 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2151,(R (R (R Z7443 u80 80) u88 88) u119 119),Z2151,Z2151⟩,Z3353,(R (R Z5091 u20 20) u84 84)⟩,⟨⟨Z1282,(R Z5844 u112 112),Z1282,Z1282⟩,⟨(R Z2342 u125 125),Z7828,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3653,(R (R (R Z5173 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5435,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1611,(R (R Z6818 u68 68) u88 88),Z1611,Z1611⟩,Z2694,Z4247⟩,⟨⟨Z657,(R Z5610 u112 112),Z657,Z657⟩,⟨Z1834,(R (R Z7015 u70 70) u119 119),Z1834,Z1834⟩,(R u57 Z3021 57),Z4989⟩,⟨⟨Z1032,Z5712,Z1032,Z1032⟩,⟨Z2198,Z7524,Z2198,Z2198⟩,Z3427,(R (R Z5116 u20 20) u84 84)⟩,⟨⟨Z1368,(R Z6014 u68 68),Z1368,Z1368⟩,(R u127 Z2439 127),Z3721,(R Z5235 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5295 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1419 u12 12) u20 20),Z6538,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,Z2560,Z3805⟩,⟨⟨(R u76 Z467 76),(R Z5488 u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u65 Z1700 65),(R Z6889 u70 70),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2800 126),Z4531⟩,⟨⟨Z761,(R Z5636 u112 112),Z761,Z761⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z7204 u88 88),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R Z3119 u128 128),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨Z1107,(R Z5771 u112 112),Z1107,Z1107⟩,⟨Z2243,(R Z7596 u119 119),Z2243,Z2243⟩,Z3527,(R (R Z5138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5353 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1484,(R (R Z6721 u68 68) u70 70),Z1484,Z1484⟩,Z2611,Z3858⟩,⟨⟨Z519,(R (R Z5525 u100 100) u112 112),Z519,Z519⟩,⟨Z1756,(R Z6918 u70 70),Z1756,Z1756⟩,Z2878,Z4683⟩,⟨⟨(R u65 Z854 65),(R (R Z5665 u100 100) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2095 57),Z7328,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 (R u62 Z3276 62) 64),(R (R Z5078 u20 20) u84 84)⟩,⟨⟨Z1235,(R Z5819 u112 112),Z1235,Z1235⟩,⟨Z2310,Z7742,Z2310,Z2310⟩,Z3593,(R (R Z5159 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z5397 u112 112),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u126 Z1546 126),(R Z6794 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2664 u119 119),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨Z621,(R Z5595 u100 100),Z621,Z621⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z6974 u70 70),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u121 Z2956 121),(R Z4945 u112 112)⟩,⟨⟨Z917,(R (R Z5690 u100 100) u112 112),Z917,Z917⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7449 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3373,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),Z5855,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u126 Z2380 126),Z3674,(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5441,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u64 Z1624 64),(R Z6844 u68 68),(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R (R Z2716 u84 84) u100 100),Z4283⟩,⟨⟨Z685,Z5615,Z685,Z685⟩,⟨Z1871,Z7061,Z1871,Z1871⟩,(R u57 Z3034 57),(R Z5000 u100 100)⟩,⟨⟨Z1056,Z5730,Z1056,Z1056⟩,⟨Z2214,Z7542,Z2214,Z2214⟩,Z3445,(R (R (R Z5120 u20 20) u84 84) u112 112)⟩,⟨⟨Z1376,(R Z6070 u70 70),Z1376,Z1376⟩,(R u64 Z2464 64),Z3738,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5325,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z1430 76),(R Z6626 u119 119),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R Z2582 u54 54) u58 58),Z3821⟩,⟨⟨(R u76 Z478 76),(R Z5492 u112 112),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1706,(R Z6893 u70 70),Z1706,Z1706⟩,(R u126 Z2809 126),Z4555⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z5641,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u104 Z1962 104),(R Z7240 u88 88),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u126 Z3206 126),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R (R Z1126 u70 70) u88 88),Z5784,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2248,Z7614,Z2248,Z2248⟩,Z3545,(R (R Z5143 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5357 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1496 u125 125),(R Z6732 u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2620,Z3863⟩,⟨⟨Z535,(R Z5530 u100 100),Z535,Z535⟩,⟨(R Z1760 u100 100),(R Z6928 u70 70),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R Z2926 u88 88) u119 119) u128 128),(R (R Z4905 u20 20) u84 84)⟩,⟨⟨Z881,(R Z5669 u100 100),Z881,Z881⟩,⟨(R u121 Z2119 121),Z7366,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 (R u62 Z3280 62) 64),(R (R Z5082 u20 20) u84 84)⟩,⟨⟨(R u57 Z1250 57),Z5830,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7753 u119 119),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3606,(R (R Z5163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5401 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1574,(R Z6799 u68 68),Z1574,Z1574⟩,Z2668,(R (R Z4167 u20 20) u84 84)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5600,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1820,(R (R Z6986 u70 70) u88 88),Z1820,Z1820⟩,(R u121 Z2963 121),(R Z4959 u112 112)⟩,⟨⟨(R Z942 u20 20),(R Z5695 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2177,Z7489,Z2177,Z2177⟩,Z3384,(R (R Z5102 u20 20) u84 84)⟩,⟨⟨Z1338,(R Z5958 u68 68),Z1338,Z1338⟩,(R u126 Z2393 126),Z3708,(R (R Z5184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5449 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6861 u68 68),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,Z2735,(R Z4375 u100 100)⟩,⟨⟨(R (R Z702 u70 70) u80 80),Z5622,(R (R Z702 u70 70) u80 80),(R (R Z702 u70 70) u80 80)⟩,⟨Z1905,(R Z7074 u80 80),Z1905,Z1905⟩,(R u121 Z3048 121),(R Z5014 u112 112)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5735 u112 112),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2224,Z7553,Z2224,Z2224⟩,Z3458,(R (R Z5124 u20 20) u84 84)⟩,⟨⟨Z1384,Z6162,Z1384,Z1384⟩,(R u57 Z2512 57),Z3754,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5342,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z1439 76),Z6702,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2590,Z3830⟩,⟨⟨(R u76 Z482 76),(R Z5509 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1724,(R Z6898 u70 70),Z1724,Z1724⟩,(R u126 Z2816 126),(R Z4595 u112 112)⟩,⟨⟨(R u1 Z823 1),Z5650,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),Z7268,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z5796 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,Z7645,Z2256,Z2256⟩,Z3563,(R (R (R Z5150 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z5366 u112 112),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u126 Z1533 126),(R Z6757 u68 68),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2642,Z3875⟩,⟨⟨(R u76 Z582 76),(R Z5587 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1765,(R (R Z6939 u70 70) u80 80),Z1765,Z1765⟩,(R u57 Z2945 57),(R (R (R Z4909 u20 20) u84 84) u100 100)⟩,⟨⟨Z909,(R Z5678 u100 100),Z909,Z909⟩,⟨(R u121 Z2126 121),(R (R Z7423 u80 80) u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326,(R (R Z5086 u20 20) u84 84)⟩,⟨⟨(R u121 Z1276 121),(R Z5839 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2330,Z7801,Z2330,Z2330⟩,Z3642,(R (R Z5168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5424 u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u127 Z1586 127),(R Z6808 u68 68),(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2678,Z4211⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5605,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1827,(R Z6994 u70 70),Z1827,Z1827⟩,(R u126 (R u121 Z2997 121) 126),(R Z4979 u100 100)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5700 u100 100),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2186,Z7508,Z2186,Z2186⟩,Z3413,(R (R (R Z5108 u20 20) u84 84) u112 112)⟩,⟨⟨Z1346,(R (R Z5986 u68 68) u88 88),Z1346,Z1346⟩,Z2402,Z3715,(R (R Z5190 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z428 65),Z5465,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z6868 u68 68) u119 119),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R (R Z2744 u54 54) u61 61),Z4399⟩,⟨⟨(R u7 Z710 7),Z5627,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1921 u69 69) u103 103),Z7129,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u121 Z3058 121),(R Z5036 u112 112)⟩,⟨⟨Z1076,Z5750,Z1076,Z1076⟩,⟨Z2233,(R Z7580 u88 88),Z2233,Z2233⟩,Z3498,(R (R (R Z5129 u20 20) u84 84) u100 100)⟩,⟨⟨Z1389,(R Z6318 u80 80),Z1389,Z1389⟩,(R u121 Z2541 121),Z3776,(R Z5255 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5283,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1398,(R Z6502 u88 88),Z1398,Z1398⟩,(R u121 Z2550 121),Z3786⟩,⟨⟨Z459,Z5479,Z459,Z459⟩,⟨(R u65 Z1694 65),(R (R Z6886 u70 70) u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2769 u119 119) u125 125),(R Z4503 u100 100)⟩,⟨⟨(R u7 Z720 7),(R Z5633 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z7194 u80 80),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R Z3095 u58 58),Z5042⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5766,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2239,Z7591,Z2239,Z2239⟩,Z3517,(R (R (R Z5134 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5349,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6717 u68 68) u70 70),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2607,Z3840⟩,⟨⟨(R Z515 u12 12),Z5519,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1744,(R (R Z6906 u70 70) u88 88),Z1744,Z1744⟩,Z2848,(R Z4659 u112 112)⟩,⟨⟨(R u65 Z849 65),(R Z5661 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2083,(R Z7300 u80 80),Z2083,Z2083⟩,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R Z5073 u20 20) u84 84)⟩,⟨⟨(R (R Z1203 u8 8) u20 20),Z5809,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u76 Z2284 76),Z7734,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3570,(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z5388,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u126 Z1542 126),(R (R Z6785 u68 68) u80 80),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2660 u119 119),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R Z5592 u100 100),(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨Z1791,(R Z6963 u70 70),Z1791,Z1791⟩,(R u121 Z2951 121),(R (R Z4918 u20 20) u84 84)⟩,⟨⟨(R Z914 u84 84),(R (R Z5687 u100 100) u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7444 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3355,(R (R Z5093 u20 20) u84 84)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R Z5847 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2344 u125 125),(R Z7829 u119 119),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3656,(R (R (R Z5174 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z5436 u112 112),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1614,(R Z6819 u68 68),Z1614,Z1614⟩,Z2697,(R Z4267 u100 100)⟩,⟨⟨Z663,Z5611,Z663,Z663⟩,⟨Z1838,Z7054,Z1838,Z1838⟩,(R u57 Z3022 57),(R Z4993 u100 100)⟩,⟨⟨Z1044,Z5715,Z1044,Z1044⟩,⟨Z2207,(R Z7530 u119 119),Z2207,Z2207⟩,Z3428,(R (R Z5117 u20 20) u84 84)⟩,⟨⟨Z1369,(R Z6022 u68 68),Z1369,Z1369⟩,(R (R (R Z2449 u79 79) u103 103) u112 112),Z3722,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5296 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z1423 76),Z6602,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2563,Z3806⟩,⟨⟨(R u76 Z469 76),(R Z5489 u112 112),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u65 Z1701 65),(R (R Z6890 u70 70) u88 88),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2803 126),Z4539⟩,⟨⟨Z762,Z5638,Z762,Z762⟩,⟨(R u104 Z1951 104),Z7207,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R Z3120 u128 128),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R (R Z1123 u70 70) u88 88),(R Z5772 u112 112),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2244,Z7598,Z2244,Z2244⟩,Z3531,(R (R Z5139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5354 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1485,(R (R Z6723 u68 68) u70 70),Z1485,Z1485⟩,Z2612,Z3859⟩,⟨⟨(R u76 Z522 76),(R Z5526 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1757,(R Z6922 u70 70),Z1757,Z1757⟩,Z2885,Z4687⟩,⟨⟨(R u65 Z856 65),(R Z5666 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2112 121),Z7353,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z5079 u20 20) u84 84)⟩,⟨⟨(R u57 Z1239 57),(R Z5820 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7747 u119 119),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3594,(R (R Z5160 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5398 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1547,(R (R Z6795 u68 68) u88 88),Z1547,Z1547⟩,(R Z2665 u119 119),(R (R Z4147 u20 20) u84 84)⟩,⟨⟨Z625,(R Z5596 u100 100),Z625,Z625⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z6975 u70 70),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u121 Z2957 121),Z4947⟩,⟨⟨Z935,(R (R Z5691 u100 100) u112 112),Z935,Z935⟩,⟨Z2166,(R Z7461 u80 80),Z2166,Z2166⟩,Z3375,(R (R Z5097 u20 20) u84 84)⟩,⟨⟨Z1328,Z5858,Z1328,Z1328⟩,(R u126 Z2382 126),Z3675,(R (R Z5180 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5444 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u64 Z1625 64),(R (R Z6847 u68 68) u119 119),(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R (R Z2717 u84 84) u100 100),Z4291⟩,⟨⟨(R (R Z699 u70 70) u80 80),Z5617,(R (R Z699 u70 70) u80 80),(R (R Z699 u70 70) u80 80)⟩,⟨Z1879,Z7064,Z1879,Z1879⟩,(R u127 (R u121 Z3045 121) 127),(R Z5005 u112 112)⟩,⟨⟨Z1058,(R Z5732 u112 112),Z1058,Z1058⟩,⟨Z2216,Z7544,Z2216,Z2216⟩,Z3446,(R (R Z5121 u20 20) u84 84)⟩,⟨⟨Z1378,(R Z6086 u70 70),Z1378,Z1378⟩,(R u64 Z2473 64),Z3739,(R Z5240 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z1432 76),Z6638,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R (R Z2585 u54 54) u58 58),Z3823⟩,⟨⟨(R u76 Z479 76),Z5497,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1712,(R Z6894 u70 70),Z1712,Z1712⟩,(R u126 Z2812 126),Z4559⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z5644,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R Z1975 u70 70),Z7249,(R Z1975 u70 70),(R Z1975 u70 70)⟩,(R u126 Z3207 126),(R (R Z5064 u20 20) u84 84)⟩,⟨⟨(R (R Z1128 u70 70) u88 88),Z5786,(R (R Z1128 u70 70) u88 88),(R (R Z1128 u70 70) u88 88)⟩,⟨Z2250,Z7628,Z2250,Z2250⟩,Z3546,(R (R Z5145 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5358 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1497 u125 125),(R (R Z6733 u68 68) u80 80),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2632,Z3864⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5551,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1761 u100 100),(R (R Z6932 u70 70) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z2939 57),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z882,(R Z5670 u100 100),Z882,Z882⟩,⟨(R u121 Z2121 121),(R Z7403 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3318,(R (R Z5083 u20 20) u84 84)⟩,⟨⟨(R u121 Z1265 121),Z5833,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2322,Z7764,Z2322,Z2322⟩,Z3611,(R (R (R Z5165 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨Z267,Z5406,Z267,Z267⟩,⟨(R Z1575 u63 63),(R Z6800 u68 68),(R Z1575 u63 63),(R Z1575 u63 63)⟩,Z2669,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5601 u112 112),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1821,(R (R Z6988 u70 70) u88 88),Z1821,Z1821⟩,(R (R u121 Z2964 121) u125 125),Z4961⟩,⟨⟨Z958,(R Z5696 u100 100),Z958,Z958⟩,⟨Z2180,Z7491,Z2180,Z2180⟩,Z3385,(R (R (R Z5103 u20 20) u84 84) u100 100)⟩,⟨⟨Z1339,(R Z5962 u68 68),Z1339,Z1339⟩,(R u126 Z2394 126),Z3710,(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5451 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6862 u68 68) u119 119),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R (R Z2740 u54 54) u61 61),Z4383⟩,⟨⟨(R Z703 u70 70),Z5623,(R Z703 u70 70),(R Z703 u70 70)⟩,⟨Z1914,(R Z7075 u80 80),Z1914,Z1914⟩,(R u127 (R u121 Z3055 121) 127),Z5021⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5736 u112 112),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2226,(R Z7563 u119 119),Z2226,Z2226⟩,Z3469,(R (R Z5125 u20 20) u84 84)⟩,⟨⟨Z1385,Z6202,Z1385,Z1385⟩,(R u57 Z2518 57),Z3756,Z5245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5344,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1442 u84 84),(R Z6710 u119 119),(R Z1442 u84 84),(R Z1442 u84 84)⟩,Z2596,Z3833⟩,⟨⟨Z483,Z5511,Z483,Z483⟩,⟨Z1726,(R Z6899 u70 70),Z1726,Z1726⟩,(R u126 Z2818 126),Z4615⟩,⟨⟨(R u65 Z840 65),(R Z5654 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),Z7270,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 Z3256 127),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u7 Z1139 7),(R Z5798 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2259,Z7661,Z2259,Z2259⟩,Z3564,(R (R Z5151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5371,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u126 Z1535 126),(R (R Z6764 u68 68) u80 80),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2647,Z3881⟩,⟨⟨(R u76 Z588 76),(R Z5588 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1773,(R (R Z6942 u70 70) u80 80),Z1773,Z1773⟩,(R u57 Z2946 57),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z910,(R (R Z5680 u100 100) u112 112),Z910,Z910⟩,⟨(R u121 Z2128 121),(R Z7427 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3341,(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R u121 Z1277 121),(R Z5840 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,(R Z7802 u119 119),Z2332,Z2332⟩,Z3645,(R (R Z5169 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5429,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u127 Z1592 127),(R Z6810 u68 68),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2680,(R Z4227 u112 112)⟩,⟨⟨Z652,Z5606,Z652,Z652⟩,⟨Z1828,(R Z7005 u70 70),Z1828,Z1828⟩,(R u126 (R u121 Z2998 121) 126),(R Z4984 u112 112)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5702 u100 100),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2187,(R Z7512 u88 88),Z2187,Z2187⟩,Z3417,(R (R Z5112 u20 20) u84 84)⟩,⟨⟨Z1347,(R Z5990 u68 68),Z1347,Z1347⟩,Z2423,Z3716,(R Z5201 u112 112)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5466 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,(R Z6879 u68 68),Z1659,Z1659⟩,Z2755,Z4415⟩,⟨⟨(R u7 Z713 7),Z5628,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1922 u69 69),Z7130,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u121 Z3059 121),(R Z5037 u112 112)⟩,⟨⟨Z1077,(R Z5754 u112 112),Z1077,Z1077⟩,⟨Z2234,(R Z7581 u88 88),Z2234,Z2234⟩,Z3501,(R (R (R Z5130 u20 20) u84 84) u100 100)⟩,⟨⟨Z1391,(R Z6334 u80 80),Z1391,Z1391⟩,(R u121 Z2542 121),Z3778,(R Z5256 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5285 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1401,(R Z6518 u88 88),Z1401,Z1401⟩,(R u121 Z2551 121),Z3789⟩,⟨⟨(R Z461 u12 12),(R Z5481 u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u65 Z1695 65),(R Z6887 u70 70),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2770 u125 125),Z4523⟩,⟨⟨(R u7 Z722 7),(R Z5634 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z7195 u80 80),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3117,Z5047⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5768 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2241,Z7593,Z2241,Z2241⟩,Z3519,(R (R (R Z5135 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5350,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6719 u68 68) u70 70),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2608,Z3841⟩,⟨⟨(R Z517 u12 12),(R Z5522 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1746,(R Z6907 u70 70),Z1746,Z1746⟩,(R Z2850 u63 63),(R Z4667 u112 112)⟩,⟨⟨(R u65 Z851 65),(R Z5663 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2086 57),(R Z7303 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R (R Z5075 u20 20) u84 84)⟩,⟨⟨(R (R Z1205 u8 8) u20 20),Z5812,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R (R Z2289 u100 100) u112 112),Z7737,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3585,(R (R Z5157 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z5390 u112 112),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u126 Z1544 126),(R (R Z6786 u68 68) u80 80),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2661 u119 119),(R (R Z4127 u20 20) u84 84)⟩,⟨⟨Z599,(R Z5593 u100 100),Z599,Z599⟩,⟨Z1805,(R Z6967 u70 70),Z1805,Z1805⟩,(R u121 Z2953 121),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨Z915,(R (R Z5688 u100 100) u112 112),Z915,Z915⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7445 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3357,(R (R Z5094 u20 20) u84 84)⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R Z5848 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2346 u125 125),(R Z7851 u119 119),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3658,(R (R (R Z5175 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨Z387,Z5437,Z387,Z387⟩,⟨(R u64 Z1616 64),(R (R Z6829 u68 68) u88 88),(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2703,Z4275⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5613,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1839 u40 40),Z7058,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u57 Z3032 57),(R (R Z4995 u100 100) u112 112)⟩,⟨⟨Z1049,(R Z5718 u112 112),Z1049,Z1049⟩,⟨Z2210,Z7539,Z2210,Z2210⟩,Z3430,(R (R Z5118 u20 20) u84 84)⟩,⟨⟨Z1372,(R (R Z6026 u68 68) u119 119),Z1372,Z1372⟩,(R u64 Z2460 64),Z3733,Z5237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5308,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1424,Z6614,Z1424,Z1424⟩,Z2576,Z3808⟩,⟨⟨(R u76 Z470 76),(R Z5490 u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1703 65),(R Z6891 u70 70),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2806 126),Z4543⟩,⟨⟨Z774,Z5639,Z774,Z774⟩,⟨(R u104 Z1952 104),Z7217,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u126 Z3204 126),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R Z1124 u88 88),Z5777,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2245,Z7605,Z2245,Z2245⟩,Z3533,(R (R (R Z5141 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5355 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1487,(R (R Z6725 u68 68) u70 70),Z1487,Z1487⟩,Z2613,Z3861⟩,⟨⟨(R u76 Z523 76),(R Z5527 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1758,(R Z6924 u70 70),Z1758,Z1758⟩,(R u64 Z2887 64),Z4711⟩,⟨⟨Z859,(R Z5667 u100 100),Z859,Z859⟩,⟨(R u121 Z2115 121),Z7354,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 (R u62 Z3278 62) 64),(R (R Z5080 u20 20) u84 84)⟩,⟨⟨(R u57 Z1242 57),(R Z5821 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7748,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3595,(R (R Z5161 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5399 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1553,(R Z6796 u68 68),Z1553,Z1553⟩,Z2666,(R (R Z4151 u20 20) u84 84)⟩,⟨⟨Z631,Z5598,Z631,Z631⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z6976 u70 70),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u121 Z2961 121),(R Z4954 u100 100)⟩,⟨⟨(R Z938 u20 20),(R Z5693 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2171,(R Z7466 u80 80),Z2171,Z2171⟩,Z3378,(R (R Z5099 u20 20) u84 84)⟩,⟨⟨Z1336,Z5866,Z1336,Z1336⟩,(R u126 Z2384 126),Z3677,(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z5447 u100 100) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u64 Z1626 64),(R Z6856 u68 68),(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R (R Z2718 u84 84) u100 100),Z4305⟩,⟨⟨(R (R Z700 u70 70) u80 80),(R Z5618 u112 112),(R (R Z700 u70 70) u80 80),(R (R Z700 u70 70) u80 80)⟩,⟨Z1902,(R Z7068 u80 80),Z1902,Z1902⟩,(R u121 Z3046 121),Z5012⟩,⟨⟨Z1067,(R Z5733 u112 112),Z1067,Z1067⟩,⟨Z2220,Z7548,Z2220,Z2220⟩,Z3454,(R (R Z5122 u20 20) u84 84)⟩,⟨⟨Z1379,(R Z6094 u70 70),Z1379,Z1379⟩,Z2507,Z3741,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5340 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1433,Z6646,Z1433,Z1433⟩,(R (R Z2586 u54 54) u58 58),Z3824⟩,⟨⟨(R u76 Z480 76),Z5501,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1720,(R Z6895 u70 70),Z1720,Z1720⟩,(R u126 Z2813 126),Z4583⟩,⟨⟨Z811,Z5647,Z811,Z811⟩,⟨(R u7 Z1992 7),Z7250,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3208 126),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),(R Z5789 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2253,(R Z7633 u88 88),Z2253,Z2253⟩,Z3547,(R (R Z5146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5360 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1498 u125 125),(R Z6738 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2635,Z3866⟩,⟨⟨(R u76 Z575 76),(R Z5569 u112 112),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1762 u100 100),(R (R Z6936 u70 70) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z2940 57),(R (R Z4907 u20 20) u84 84)⟩,⟨⟨Z897,(R (R Z5673 u100 100) u112 112),Z897,Z897⟩,⟨(R u121 Z2123 121),(R Z7413 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3323,(R (R Z5084 u20 20) u84 84)⟩,⟨⟨(R u121 Z1268 121),Z5835,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2323,(R Z7765 u119 119),Z2323,Z2323⟩,Z3613,(R (R Z5166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5413,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1580,(R Z6802 u68 68),Z1580,Z1580⟩,Z2674,(R (R Z4179 u20 20) u84 84)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5602,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1822,(R Z6992 u70 70),Z1822,Z1822⟩,(R u126 (R u121 Z2992 121) 126),Z4966⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5698 u100 100),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2183,Z7493,Z2183,Z2183⟩,Z3386,(R (R Z5105 u20 20) u84 84)⟩,⟨⟨Z1340,(R (R Z5970 u68 68) u80 80),Z1340,Z1340⟩,(R Z2396 u112 112),Z3712,(R (R Z5187 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5452 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z6865 u68 68),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R (R Z2741 u54 54) u61 61),Z4387⟩,⟨⟨(R (R Z704 u70 70) u80 80),(R Z5625 u112 112),(R (R Z704 u70 70) u80 80),(R (R Z704 u70 70) u80 80)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z7078 u80 80),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u127 (R u121 Z3056 121) 127),Z5025⟩,⟨⟨(R Z1074 u69 69),Z5738,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2228,Z7568,Z2228,Z2228⟩,Z3471,(R (R (R Z5127 u20 20) u84 84) u100 100)⟩,⟨⟨Z1386,Z6218,Z1386,Z1386⟩,(R u121 Z2535 121),Z3763,(R Z5248 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5345 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1447,(R (R Z6713 u68 68) u70 70),Z1447,Z1447⟩,Z2599,Z3835⟩,⟨⟨Z491,(R Z5514 u112 112),Z491,Z491⟩,⟨Z1729,(R (R Z6900 u70 70) u119 119),Z1729,Z1729⟩,Z2826,(R Z4623 u112 112)⟩,⟨⟨(R u65 Z843 65),(R (R Z5656 u100 100) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),(R Z7293 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R u7 Z1143 7),(R Z5799 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2271,(R Z7689 u88 88),Z2271,Z2271⟩,Z3566,(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5375 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u126 Z1536 126),(R Z6769 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2649,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R Z5589 u100 100),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨Z1787,(R Z6949 u70 70),Z1787,Z1787⟩,(R u57 Z2947 57),(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R Z911 u84 84),(R Z5681 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2131,(R (R Z7436 u80 80) u88 88),Z2131,Z2131⟩,Z3351,(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R u121 Z1279 121),(R Z5841 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,Z7813,Z2334,Z2334⟩,Z3649,(R (R Z5170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5432,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z6811 u68 68),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,Z2683,Z4239⟩,⟨⟨Z653,Z5608,Z653,Z653⟩,⟨Z1832,(R Z7010 u70 70),Z1832,Z1832⟩,Z3018,Z4985⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5703 u100 100),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2188,(R Z7514 u88 88),Z2188,Z2188⟩,Z3422,(R (R Z5113 u20 20) u84 84)⟩,⟨⟨Z1349,(R Z5998 u68 68),Z1349,Z1349⟩,(R Z2426 u63 63),Z3718,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5471,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),(R (R Z6880 u68 68) u119 119),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2764,(R Z4483 u100 100)⟩,⟨⟨(R u7 Z714 7),Z5629,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1923 u69 69) u103 103),Z7133,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u121 Z3060 121),(R Z5038 u112 112)⟩,⟨⟨Z1079,Z5758,Z1079,Z1079⟩,⟨Z2235,Z7588,Z2235,Z2235⟩,Z3503,(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112)⟩,⟨⟨Z1393,Z6386,Z1393,Z1393⟩,(R u121 Z2544 121),Z3780,(R Z5261 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20145 ok20145)
