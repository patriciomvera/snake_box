import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s33926 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391869) (lf 96761989693466) (lf 155653)) (node (lf 3288719403) (lf 128653330300956) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882073) (lf 126459138850916) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023603) (lf 91267720101926) (lf 2023603) (lf 2023603))) (node (node (lf 117108525703317) (lf 128654404042796) (lf 90166933405732) (lf 117108525703317)) (node (lf 499771) (lf 8043618178033072422952) (lf 499771) (lf 499771)) (node (lf 69825364451415) (lf 8634058123372137234508) (lf 69825364451415) (lf 69825364451415)) (node (lf 1941693) (lf 891787497707765768) (lf 1941693) (lf 1941693))) (node (node (lf 33537051025429) (lf 123159932829786) (lf 891817186803892286) (lf 33537051025429)) (node (lf 1468229559387799623) (lf 7896161321232462676012) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 57731273252903) (lf 9372026971011221946454) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195163) (lf 747678904554258444) (lf 3195163) (lf 3195163))) (node (node (lf 10847144907794660253730) (lf 9150422813661565763608) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12396716465226540220432) (lf 9371927873127721943092) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 69826572574823) (lf 137997836697608) (lf 69826572574823) (lf 69826572574823)) (node (lf 3211601) (lf 720657307058569236) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 6979928090) (lf 4630814725)) (node (lf 91882494582086001678942224) (lf 8412634117704157593628) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101272277) (lf 8486421110491804434490) (lf 15101272277) (lf 15101272277)) (node (lf 8523817079) (lf 138003608223786) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 139650057355316) (lf 936839987327483942) (lf 1253401)) (node (lf 851282596235411612) (lf 8486529186987256873000) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 53332689952801) (lf 9150639015030982262860) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099734106302) (lf 74769609474056) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2214846487) (lf 136354743648356) (lf 999907975907491910) (lf 2214846487)) (node (lf 118760544960648) (lf 9371954890327439704108) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129454243881) (lf 8855491117547673960538) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227941) (lf 4966268940) (lf 3227941) (lf 3227941))) (node (node (lf 7046766631) (lf 9371909843336049639448) (lf 7046766631) (lf 7046766631)) (node (lf 102157552558725185994768402) (lf 119859250413626) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139654084813030) (lf 138001997414412) (lf 139654084813030) (lf 139654084813030)) (node (lf 3277151) (lf 855765300040679444) (lf 3277151) (lf 3277151)))) (node (node (node (lf 385041) (lf 116558702215196) (lf 855771895097180192) (lf 385041)) (node (lf 93091568025196665124454420) (lf 9150566931048665137180) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584816600607743361050) (lf 8486484160886587736122) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466164312) (lf 1130517868430622782) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893705) (lf 119859250413626) (lf 972881979022753834) (lf 5972893705)) (node (lf 516129) (lf 8633886968994110799916) (lf 516129) (lf 516129)) (node (lf 141302345441441) (lf 9150593983432754987092) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293443) (lf 7010510420318724866056) (lf 3293443) (lf 3293443))) (node (node (lf 123705863938201) (lf 8412417942723020161048) (lf 123705863938201) (lf 123705863938201)) (node (lf 59928820162635) (lf 119858847760436) (lf 59928820162635) (lf 59928820162635)) (node (lf 109412288176133265261609002) (lf 8855473108646722584676) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3522861) (lf 118753161723916) (lf 3522861) (lf 3522861))) (node (node (lf 32438747504683) (lf 92369446043676) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311307415701) (lf 136353133035596) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107185) (lf 137999849668634) (lf 132507192107185) (lf 132507192107185)) (node (lf 3424615) (lf 855766396733571094) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1812111379) (lf 125355600674856) (lf 90164919877668) (lf 1812111379)) (node (lf 1405189057927249944) (lf 94569274638376) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 15101305051) (lf 9371999934020294885434) (lf 15101305051) (lf 15101305051)) (node (lf 1007709) (lf 16442523722) (lf 1007709) (lf 1007709))) (node (node (lf 32437673631771) (lf 139651667968076) (lf 855780693203468336) (lf 32437673631771)) (node (lf 55531042086981) (lf 7527109346167288709164) (lf 55531042086981) (lf 55531042086981)) (node (lf 55531981545509) (lf 8412697199984778100822) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162383) (lf 855758700957646856) (lf 3162383) (lf 3162383))) (node (node (lf 55528088969221) (lf 8264952076524132401176) (lf 55528088969221) (lf 55528088969221)) (node (lf 5436465227) (lf 8043735278220454035508) (lf 5436465227) (lf 5436465227)) (node (lf 7315693613) (lf 16845283370) (lf 7315693613) (lf 7315693613)) (node (lf 3547567) (lf 6979928076) (lf 3547567) (lf 3547567))) (node (node (lf 33538124898317) (lf 8633850931400998748188) (lf 33538124898317) (lf 33538124898317)) (node (lf 122610110881991) (lf 131955757547606) (lf 122610110881991) (lf 122610110881991)) (node (lf 974947) (lf 1130512368859136032) (lf 974947) (lf 974947)) (node (lf 3506545) (lf 972859989864153110) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 104458571202586) (lf 548883)) (node (lf 3154468903) (lf 7527109337371195686940) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769369) (lf 139653278580836) (lf 66526963769369) (lf 66526963769369)) (node (lf 1859795) (lf 137999850209318) (lf 1859795) (lf 1859795))) (node (node (lf 116558702772373) (lf 1474612) (lf 792724798848761894) (lf 116558702772373)) (node (lf 499765) (lf 8265060171711282511912) (lf 499765) (lf 499765)) (node (lf 123710025195735) (lf 8634085144969901506636) (lf 123710025195735) (lf 123710025195735)) (node (lf 69826975227999) (lf 6124985639985762959368) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 85837127663781805736280076) (lf 131956025983066) (lf 104460584566846) (lf 85837127663781805736280076)) (node (lf 14027382981) (lf 9371900847131911159852) (lf 14027382981) (lf 14027382981)) (node (lf 135805726941383) (lf 8634085152666482901082) (lf 135805726941383) (lf 135805726941383)) (node (lf 3326235) (lf 882786895388639244) (lf 3326235) (lf 3326235))) (node (node (lf 1376423) (lf 8412634115505134338072) (lf 1376423) (lf 1376423)) (node (lf 15101206733) (lf 8634103146174271488052) (lf 15101206733) (lf 15101206733)) (node (lf 61030076833871) (lf 134699302060040) (lf 61030076833871) (lf 61030076833871)) (node (lf 3391829) (lf 720657309206052884) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1188972292932182020) (lf 116558433779736) (lf 122052770775066) (lf 1188972292932182020)) (node (lf 16107577516) (lf 9371864809538799108124) (lf 16107577516) (lf 16107577516)) (node (lf 136903762026649) (lf 7896161328929044070458) (lf 136903762026649) (lf 136903762026649)) (node (lf 8523800663) (lf 1130507971886301232) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 1753174) (lf 1071947978161864742) (lf 2214797335)) (node (lf 8523341883) (lf 9150620980841263448104) (lf 8523341883) (lf 8523341883)) (node (lf 12986944728738600452128) (lf 8043744303011894837332) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249067257) (lf 6125039683181291503624) (lf 17249067257) (lf 17249067257))) (node (node (lf 4228112411) (lf 136354877866086) (lf 1071978764487606346) (lf 4228112411)) (node (lf 58829174317131) (lf 9371972904725949218860) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500738601) (lf 9372026973210245202010) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227943) (lf 792721498568917004) (lf 3227943) (lf 3227943))) (node (node (lf 3288670217) (lf 9371927857734559154200) (lf 3288670217) (lf 3288670217)) (node (lf 119861130461395) (lf 128655343566906) (lf 119861130461395) (lf 119861130461395)) (node (lf 62129856946257) (lf 138003608223756) (lf 62129856946257) (lf 62129856946257)) (node (lf 3408225) (lf 936830091722833940) (lf 3408225) (lf 3408225)))) (node (node (node (lf 647215) (lf 126454307012636) (lf 855771897110446112) (lf 647215)) (node (lf 1098981675319574676) (lf 9371954881531346681884) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 137453853434066) (lf 9371927876426256826426) (lf 137453853434066) (lf 137453853434066)) (node (lf 136905708437720) (lf 104461457227838) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88520954929289) (lf 128655343566906) (lf 107757106135082) (lf 88520954929289)) (node (lf 401441) (lf 102266124582956) (lf 401441) (lf 401441)) (node (lf 9445746397716005191840) (lf 9150611997831264501844) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3514795) (lf 7969741112153366380552) (lf 3514795) (lf 3514795))) (node (node (lf 123156108116120) (lf 9371648634557661675544) (lf 123156108116120) (lf 123156108116120)) (node (lf 44535388872717) (lf 128654940913716) (lf 44535388872717) (lf 44535388872717)) (node (lf 137454927315179) (lf 9150639028225121796196) (lf 137454927315179) (lf 137454927315179)) (node (lf 3424565) (lf 972874282441244684) (lf 3424565) (lf 3424565))) (node (node (lf 58827831894059) (lf 7895963154052764991516) (lf 58827831894059) (lf 58827831894059)) (node (lf 9003002017000365523092) (lf 123159530176596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057660081) (lf 138001997414426) (lf 132507057660081) (lf 132507057660081)) (node (lf 3391851) (lf 7305766419586253045782) (lf 3391851) (lf 3391851)))) (node (node (node (lf 5570256915) (lf 136350717116456) (lf 7010555471708161441828) (lf 5570256915)) (node (lf 34638576115739) (lf 102265856147496) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305045) (lf 8043735291414593568844) (lf 15101305045) (lf 15101305045)) (node (lf 14020074998952721350716) (lf 1130525566220091472) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 50031738740763) (lf 125358553464916) (lf 972874282441457712) (lf 50031738740763)) (node (lf 11953940561512599404548) (lf 8412553061706957799468) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 107598678076771388835266596) (lf 9150566962934502342742) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293455) (lf 7305793433487435923464) (lf 3293455) (lf 3293455))) (node (node (lf 88255274414891845003001860) (lf 112160387203096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302214727) (lf 8855392017465150701620) (lf 5302214727) (lf 5302214727)) (node (lf 15906726093) (lf 137997836189704) (lf 15906726093) (lf 15906726093)) (node (lf 3162439) (lf 675621310784782356) (lf 3162439) (lf 3162439))) (node (node (lf 33538393350157) (lf 98966515908636) (lf 33538393350157) (lf 33538393350157)) (node (lf 9076798002144061571270) (lf 125358956118106) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007699) (lf 1130525562998865952) (lf 1007699) (lf 1007699)) (node (lf 3506547) (lf 972865486348091418) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1409359877) (lf 3408255) (lf 1071961172301299738) (lf 1409359877)) (node (lf 7449468967) (lf 8264979100320919928860) (lf 7449468967) (lf 7449468967)) (node (lf 136903762043093) (lf 139653412798566) (lf 136903762043093) (lf 136903762043093)) (node (lf 991349) (lf 138001863180330) (lf 991349) (lf 991349))) (node (node (lf 10256777031044749778962) (lf 117659824472116) (lf 855775193632063526) (lf 10256777031044749778962)) (node (lf 4094074909) (lf 9150539916047970631720) (lf 4094074909) (lf 4094074909)) (node (lf 123160269373654) (lf 8634103159368411021388) (lf 123160269373654) (lf 123160269373654)) (node (lf 14093884496544902529118) (lf 6124994647185017716744) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 121506840682645) (lf 126458870415456) (lf 8191327250706466537534) (lf 121506840682645)) (node (lf 14027382921) (lf 9371909854331165917228) (lf 14027382921) (lf 14027382921)) (node (lf 1071983720075411622) (lf 8486529214475047567450) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490077) (lf 972858889278226444) (lf 3490077) (lf 3490077))) (node (node (lf 1884327) (lf 8265096191712208519192) (lf 1884327) (lf 1884327)) (node (lf 131956429430988) (lf 8855491096656953032756) (lf 131956429430988) (lf 131956429430988)) (node (lf 110621361574202983892762670) (lf 16844537868) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3490135) (lf 738671707715567636) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11275534473) (lf 131951596797976) (lf 7969741125347505913888) (lf 11275534473)) (node (lf 3959857203) (lf 8486457122796149047324) (lf 3959857203) (lf 3959857203)) (node (lf 16711884953) (lf 8634031091878768312378) (lf 16711884953) (lf 16711884953)) (node (lf 16712130775) (lf 1130522265537675312) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972893719) (lf 1884262) (lf 855780690384781354) (lf 5972893719)) (node (lf 1564858) (lf 6862999537914772619308) (lf 1564858) (lf 1564858)) (node (lf 123710025179297) (lf 9150548947436481200212) (lf 123710025179297) (lf 123710025179297)) (node (lf 17249018081) (lf 8191075019440519381000) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375858207) (lf 139653681234026) (lf 6375858207) (lf 6375858207)) (node (lf 58829979607107) (lf 9371999926323713490988) (lf 58829979607107) (lf 58829979607107)) (node (lf 1925227) (lf 9371972933313251541088) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 855774093314916364) (lf 3162411) (lf 3162411))) (node (node (lf 97318121824421) (lf 9371954879332323426328) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933972254741) (lf 116561923440716) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129722695761) (lf 1130491477466808342) (lf 62129722695761) (lf 62129722695761)) (node (lf 3375461) (lf 999881586956779542) (lf 3375461) (lf 3375461)))) (node (node (node (lf 3288473613) (lf 139648446742556) (lf 972865486348435488) (lf 3288473613)) (node (lf 434217) (lf 9150611967044938924060) (lf 434217) (lf 434217)) (node (lf 6241869901) (lf 8855464078357723643962) (lf 6241869901) (lf 6241869901)) (node (lf 1007723) (lf 138001997447238) (lf 1007723) (lf 1007723))) (node (node (lf 119307817394325) (lf 116561923440716) (lf 118753161986090) (lf 119307817394325)) (node (lf 5570601027) (lf 119858310889516) (lf 5570601027) (lf 5570601027)) (node (lf 1859683) (lf 9150621005030519259220) (lf 1859683) (lf 1859683)) (node (lf 3260681) (lf 792708304429465608) (lf 3260681) (lf 3260681))) (node (node (lf 3422871587) (lf 7527046284777389129752) (lf 3422871587) (lf 3422871587)) (node (lf 100344827939109294114897932) (lf 8043618184630142189620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194667) (lf 9372063007504822370404) (lf 7584194667) (lf 7584194667)) (node (lf 3359035) (lf 999903577189629964) (lf 3359035) (lf 3359035))) (node (node (lf 10994736881380184383522) (lf 9150341751067296202780) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 52232775721031) (lf 131955623329876) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919390896) (lf 138003608223770) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 3244399) (lf 8191210135125922136086) (lf 3244399) (lf 3244399)))) (node (node (node (lf 29139004497941) (lf 102266124582956) (lf 855774094120435748) (lf 29139004497941)) (node (lf 94905178124558541550665754) (lf 119858042454056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832803997) (lf 8855392030659290234956) (lf 14832803997) (lf 14832803997)) (node (lf 2056381) (lf 138003608305758) (lf 2056381) (lf 2056381))) (node (node (lf 10404369013426501156891) (lf 136353669906516) (lf 8781650074967428808752) (lf 10404369013426501156891)) (node (lf 125908377247941) (lf 9371783753541599313964) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260004) (lf 9150593984532266614870) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293461) (lf 936823494653067272) (lf 3293461) (lf 3293461))) (node (node (lf 125906229502117) (lf 123155503644696) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731143) (lf 8265105214304626065460) (lf 7449731143) (lf 7449731143)) (node (lf 16175177901) (lf 1130494775062216712) (lf 16175177901) (lf 16175177901)) (node (lf 3293511) (lf 81366679240724) (lf 3293511) (lf 3293511))) (node (node (lf 90673421238059478307602444) (lf 102265050841116) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9076798002144061472918) (lf 136354072559706) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 111830139851395718072385586) (lf 134701181108260) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3408249) (lf 90164919828506) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 2483134469) (lf 3539327) (lf 1071965570347876378) (lf 2483134469)) (node (lf 3288703017) (lf 9150422815860589019164) (lf 3288703017) (lf 3288703017)) (node (lf 123709622509721) (lf 136355548954736) (lf 123709622509721) (lf 123709622509721)) (node (lf 2040053) (lf 8254996522) (lf 2040053) (lf 2040053))) (node (node (lf 14362542231) (lf 126455917625396) (lf 8781505954281794551846) (lf 14362542231)) (node (lf 12685107357) (lf 9150566937645734903848) (lf 12685107357) (lf 12685107357)) (node (lf 139652943790294) (lf 8855473095452583051340) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304358887647) (lf 675614715862499336) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 120958896832669) (lf 139653010145376) (lf 8781650082664010203198) (lf 120958896832669)) (node (lf 14564237449) (lf 9150566939844758159404) (lf 14564237449) (lf 14564237449)) (node (lf 62129454243941) (lf 9371972930014716657754) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244321) (lf 90162369609740) (lf 3244321) (lf 3244321))) (node (node (lf 57727112241189) (lf 9150539907251877609496) (lf 57727112241189) (lf 57727112241189)) (node (lf 5704933395) (lf 9372026952319524274228) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485287) (lf 16844668940) (lf 140203773485287) (lf 140203773485287)) (node (lf 3440987) (lf 936830091722571796) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9887797112474236461060) (lf 98966515908636) (lf 792721500313878560) (lf 9887797112474236461060)) (node (lf 1482805) (lf 9150548916650155622428) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 8855401027962940342330) (lf 52232909840411) (lf 52232909840411)) (node (lf 2039929) (lf 1130534360165761072) (lf 2039929) (lf 2039929))) (node (node (lf 5972893717) (lf 2080894) (lf 972874282441244714) (lf 5972893717)) (node (lf 17047216314) (lf 8043591158634331406380) (lf 17047216314) (lf 17047216314)) (node (lf 123709890961617) (lf 8634058127770183745620) (lf 123709890961617) (lf 123709890961617)) (node (lf 3187075) (lf 6493992579054663139336) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 6346382606463792283672) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 102266661453876) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 61030076801099) (lf 9150639026026098540640) (lf 61030076801099) (lf 61030076801099)) (node (lf 3309867) (lf 91264431472652) (lf 3309867) (lf 3309867))) (node (node (lf 96768366002340) (lf 9150638986443679940632) (lf 96768366002340) (lf 96768366002340)) (node (lf 102762974726246480931749908) (lf 125358016593996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312605488510992432) (lf 137998776221718) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3506533) (lf 720658410730946582) (lf 3506533) (lf 3506533)))) (node (node (node (lf 5435957257) (lf 102265856147496) (lf 7010510435711887654948) (lf 5435957257)) (node (lf 8120606745) (lf 9150638988642703196188) (lf 8120606745) (lf 8120606745)) (node (lf 6510321693) (lf 9150620990736868098106) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 1130534361642156102) (lf 2056427) (lf 2056427))) (node (node (lf 972865490711134356) (lf 126457528238156) (lf 122052770775082) (lf 972865490711134356)) (node (lf 1613893) (lf 128654404042796) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 9371999948313946046548) (lf 15504023779) (lf 15504023779)) (node (lf 3195149) (lf 999873890375516168) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 9150359763266782461976) (lf 1351717) (lf 1351717)) (node (lf 129756332400836) (lf 8043699249423435006004) (lf 129756332400836) (lf 129756332400836)) (node (lf 7584194661) (lf 9372063008604333998182) (lf 7584194661) (lf 7584194661)) (node (lf 3522875) (lf 108856617779212) (lf 3522875) (lf 3522875))) (node (node (lf 33538393350187) (lf 6862963500321660567580) (lf 33538393350187) (lf 33538393350187)) (node (lf 65427317907527) (lf 123159664394326) (lf 65427317907527) (lf 65427317907527)) (node (lf 974965) (lf 137999447048224) (lf 974965) (lf 974965)) (node (lf 3408241) (lf 936831191234461718) (lf 3408241) (lf 3408241)))) (node (node (node (lf 46732801122309) (lf 119858310889516) (lf 8781505953182282924068) (lf 46732801122309)) (node (lf 137451705696443) (lf 128654135607336) (lf 137451705696443) (lf 137451705696443)) (node (lf 53332690034767) (lf 8412679180088710447180) (lf 53332690034767) (lf 53332690034767)) (node (lf 2007277) (lf 738665108095467528) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236565) (lf 128657222615126) (lf 882809987549134910) (lf 18143888236565)) (node (lf 56630687948871) (lf 8633995055385167888428) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 9150621006130030886998) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 1071931485487448072) (lf 3277079) (lf 3277079))) (node (node (lf 125356406538405) (lf 131951596797976) (lf 125356406538405) (lf 125356406538405)) (node (lf 62128917192783) (lf 8412697181293080428596) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855504637150434525356) (lf 1130512367248523272) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3342667) (lf 972858889278275604) (lf 3342667) (lf 3342667))) (node (node (lf 1062952877965025444) (lf 119857237147676) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 66526426882133) (lf 128657893703776) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007219) (lf 1130507971215212582) (lf 2007219) (lf 2007219)) (node (lf 3506553) (lf 96760244813850) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 972874282441244698) (lf 286725)) (node (lf 3288719399) (lf 131951865233436) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 128658162139236) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056419) (lf 137999849963558) (lf 2056419) (lf 2056419))) (node (node (lf 117110136316053) (lf 131952938975276) (lf 891803990382428198) (lf 117110136316053)) (node (lf 4094124085) (lf 8412553059507934543912) (lf 4094124085) (lf 4094124085)) (node (lf 105784551419033653416149022) (lf 8855419052257054507084) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1810621) (lf 74771756843016) (lf 1810621) (lf 1810621))) (node (node (lf 18143888187405) (lf 125358956118106) (lf 8781541996272953114686) (lf 18143888187405)) (node (lf 12027736550504854511682) (lf 8043735273822407524396) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 61029808136231) (lf 9372062999808240975958) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244315) (lf 81366679191564) (lf 3244315) (lf 3244315))) (node (node (lf 1324114368224616482) (lf 7822338305145354944536) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 101553901350691461298487312) (lf 8412724202890844700724) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856897071) (lf 1130517864806744072) (lf 62129856897071) (lf 62129856897071)) (node (lf 3342673) (lf 6493974571253223391252) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 1245208) (lf 130849266286618) (lf 1122313)) (node (lf 132503030833321) (lf 8486421093999130017820) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709622493337) (lf 8633995063081749282874) (lf 123709622493337) (lf 123709622493337)) (node (lf 8121147495) (lf 16442523690) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768341) (lf 1523770) (lf 972868784883318822) (lf 18143619768341)) (node (lf 1564735) (lf 8855464068462118993960) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 9150666036628746534988) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445881521099733975230) (lf 891787497707880456) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4228128799) (lf 139653278580836) (lf 8781650087062056714310) (lf 4228128799)) (node (lf 118761216065672) (lf 8634103141776224976940) (lf 118761216065672) (lf 118761216065672)) (node (lf 66527500754985) (lf 9150639022727563657306) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309861) (lf 118753161592844) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241161) (lf 8265123213309972791320) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430150867) (lf 123157785346106) (lf 14430150867) (lf 14430150867)) (node (lf 139654017663206) (lf 16442277900) (lf 139654017663206) (lf 139654017663206)) (node (lf 3318163) (lf 8781505944386189901844) (lf 3318163) (lf 3318163)))) (node (node (node (lf 647185) (lf 119857237147676) (lf 7674701306558673305632) (lf 647185)) (node (lf 99517816152213) (lf 8412724189696705167388) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967399051474) (lf 8634058113476532584506) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1153058410315284696) (lf 1130522266477199422) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88520954929301) (lf 123157785346106) (lf 999903577189629994) (lf 88520954929301)) (node (lf 4228259873) (lf 8855247897879028072492) (lf 4228259873) (lf 4228259873)) (node (lf 141302345375905) (lf 8486529211176512684116) (lf 141302345375905) (lf 141302345375905)) (node (lf 3318163) (lf 7305658325498614562824) (lf 3318163) (lf 3318163))) (node (node (lf 10805805208) (lf 8486204919017992585240) (lf 10805805208) (lf 10805805208)) (node (lf 44535388921869) (lf 123157382692916) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261412394) (lf 9150621013826612281444) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3178801) (lf 6979665932) (lf 3178801) (lf 3178801))) (node (node (lf 58827026571307) (lf 6862945485923151052828) (lf 58827026571307) (lf 58827026571307)) (node (lf 9003002018649834406084) (lf 139651667968076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363537) (lf 16844668954) (lf 141303419363537) (lf 141303419363537)) (node (lf 3309929) (lf 82468338483222) (lf 3309929) (lf 3309929)))) (node (node (node (lf 5570207763) (lf 126455112319016) (lf 972867685371428900) (lf 5570207763)) (node (lf 1531963) (lf 9150359772062875484200) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 9150666026733141884986) (lf 14832853205) (lf 14832853205)) (node (lf 893021) (lf 16845176906) (lf 893021) (lf 893021))) (node (node (lf 32437539397651) (lf 117661971955796) (lf 882802288954474544) (lf 32437539397651)) (node (lf 46734412128261) (lf 7822257251347178405932) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731139018789) (lf 8486484176279750525014) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 7969849198544423469064) (lf 3211535) (lf 3211535))) (node (node (lf 55528894341157) (lf 9150395792063801491480) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465223) (lf 8265096207105371308084) (lf 5436465223) (lf 5436465223)) (node (lf 7315497005) (lf 138000521404464) (lf 7315497005) (lf 7315497005)) (node (lf 3178821) (lf 130849266286604) (lf 3178821) (lf 3178821))) (node (node (lf 59926403964941) (lf 8855211860285916020764) (lf 59926403964941) (lf 59926403964941)) (node (lf 122610110881943) (lf 136353804124246) (lf 122610110881943) (lf 122610110881943)) (node (lf 974931) (lf 137999447310368) (lf 974931) (lf 974931)) (node (lf 3359091) (lf 87963749056538) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 3539325) (lf 972881979022753818) (lf 548899)) (node (lf 4228243499) (lf 7822257242551085383708) (lf 4228243499) (lf 4228243499)) (node (lf 12691792317210438565912) (lf 128658296356966) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1859763) (lf 1130534359494672422) (lf 1859763) (lf 1859763))) (node (node (lf 116560313385109) (lf 102266661453876) (lf 792724800862027814) (lf 116560313385109)) (node (lf 499757) (lf 9150503887250951602216) (lf 499757) (lf 499757)) (node (lf 140202833862875) (lf 9150593979034708475980) (lf 140202833862875) (lf 140202833862875)) (node (lf 69826975227967) (lf 7010429355525432049672) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 85837127663780156267462668) (lf 136354072559706) (lf 7969930293024530235454) (lf 85837127663780156267462668)) (node (lf 14564253893) (lf 8043744281021662281772) (lf 14564253893) (lf 14564253893)) (node (lf 131407143297191) (lf 8855446081551400173658) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375389) (lf 891794094777597964) (lf 3375389) (lf 3375389))) (node (node (lf 15436415143) (lf 8855355973274968883224) (lf 15436415143) (lf 15436415143)) (node (lf 16174948557) (lf 8855464075059188760628) (lf 16174948557) (lf 16174948557)) (node (lf 69826438324303) (lf 137997836943368) (lf 69826438324303) (lf 69826438324303)) (node (lf 3424597) (lf 7969714097152671875092) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1188972293469052932) (lf 119856968712216) (lf 738678302637850656) (lf 1188972293469052932)) (node (lf 16107577512) (lf 8043735265026314502172) (lf 16107577512) (lf 16107577512)) (node (lf 16711950553) (lf 8043735281518988918842) (lf 16711950553) (lf 16711950553)) (node (lf 7986798679) (lf 1130512369932877872) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233367) (lf 1785946) (lf 972868785957175334) (lf 48930482233367)) (node (lf 8523341855) (lf 9150638995239772962856) (lf 8523341855) (lf 8523341855)) (node (lf 12986944727638820388896) (lf 8265105231896812109908) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 17249067249) (lf 7010483398720960593928) (lf 17249067249) (lf 17249067249))) (node (node (lf 6375596059) (lf 139653412798566) (lf 130849266532426) (lf 6375596059)) (node (lf 50032947060803) (lf 9150620983040286703660) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642281) (lf 9372063002007264231514) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 855771894291628044) (lf 3260711) (lf 3260711))) (node (node (lf 7046832169) (lf 8412724187497681911832) (lf 7046832169) (lf 7046832169)) (node (lf 1744981) (lf 131953878499386) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 16442523660) (lf 62129856913489) (lf 62129856913489)) (node (lf 3440993) (lf 972858890352525332) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1216014783430770704) (lf 128653330300956) (lf 8781505950983259668512) (lf 1216014783430770704)) (node (lf 1098977826827436180) (lf 8486529180390187106332) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 9150593969139103825978) (lf 1810525) (lf 1810525)) (node (lf 140754200461528) (lf 138001460822078) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 119307817394327) (lf 131953878499386) (lf 108856617779242) (lf 119307817394327)) (node (lf 1441185969645944864) (lf 112161729380396) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9445746397716005126304) (lf 9371972926716181774420) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178761) (lf 8191102041038283653128) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 92369177608216) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939109294114947140) (lf 131953475846196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 137454793089250) (lf 9371999957110039068772) (lf 137454793089250) (lf 137454793089250)) (node (lf 3522869) (lf 96764002959372) (lf 3522869) (lf 3522869))) (node (node (lf 10994520702001000833058) (lf 8043537106642709839900) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 9003002018649834291348) (lf 125358553464916) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303419117745) (lf 16844931098) (lf 141303419117745) (lf 141303419117745)) (node (lf 3441003) (lf 855766397539041302) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1220629) (lf 139649252048936) (lf 7969786163542802956324) (lf 1220629)) (node (lf 34638576050203) (lf 112161460944936) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 8265096220299510841420) (lf 15101305037) (lf 15101305037)) (node (lf 2105595) (lf 1130534362313244752) (lf 2105595) (lf 2105595))) (node (node (lf 50031738707987) (lf 126458065109076) (lf 999895880608333872) (lf 50031738707987)) (node (lf 14295867589) (lf 8633913990591875072044) (lf 14295867589) (lf 14295867589)) (node (lf 107598678076773038304034852) (lf 8412724221582542372950) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178773) (lf 891787497976676360) (lf 3178773) (lf 3178773))) (node (node (lf 99517413531813) (lf 116558433779736) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989323) (lf 9150539922645040398388) (lf 6375989323) (lf 6375989323)) (node (lf 15906726061) (lf 1130485978969063432) (lf 15906726061) (lf 15906726061)) (node (lf 3211591) (lf 7010438369321756573716) (lf 3211591) (lf 3211591))) (node (node (lf 90673421238059478307651620) (lf 6862999529118679597084) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8191327264458147414166) (lf 126458467762266) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811091) (lf 87969185464352) (lf 811091) (lf 811091)) (node (lf 3539315) (lf 87967909806106) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 2483101701) (lf 3441023) (lf 107757106135066) (lf 2483101701)) (node (lf 7449600047) (lf 8412553052910864777244) (lf 7449600047) (lf 7449600047)) (node (lf 119311441764505) (lf 131957099724906) (lf 119311441764505) (lf 119311441764505)) (node (lf 958565) (lf 138001997414442) (lf 958565) (lf 958565))) (node (node (lf 1252047977422454807) (lf 119858847760436) (lf 7969849215037097885734) (lf 1252047977422454807)) (node (lf 4094009373) (lf 8265105207707556298792) (lf 4094009373) (lf 4094009373)) (node (lf 1144037465621479638) (lf 8855464088253328293964) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 14093884496544902529086) (lf 675614713715015688) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 103364831715476) (lf 128657893703776) (lf 972881980096708670) (lf 103364831715476)) (node (lf 14564253833) (lf 8265123224305089069100) (lf 14564253833) (lf 14564253833)) (node (lf 1108012517094375590) (lf 8634103167064992415834) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3522845) (lf 1071938082556772364) (lf 3522845) (lf 3522845))) (node (node (lf 1384489) (lf 8412670144302153367576) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 9150639001836842729524) (lf 1728595) (lf 1728595)) (node (lf 132507192090855) (lf 87968782221324) (lf 132507192090855) (lf 132507192090855)) (node (lf 3178841) (lf 7674584206371291693076) (lf 3178841) (lf 3178841)))) (node (node (node (lf 42334217707533) (lf 136349643374616) (lf 792721498568998944) (lf 42334217707533)) (node (lf 3557187603) (lf 8855392004271011168284) (lf 3557187603) (lf 3557187603)) (node (lf 9150593986187843240088) (lf 9150539925943575281722) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17114783975) (lf 999895882152001584) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143619751945) (lf 1917034) (lf 882802288551657514) (lf 18143619751945)) (node (lf 17047216314) (lf 7527082324569524437036) (lf 17047216314) (lf 17047216314)) (node (lf 141302345490641) (lf 9371909876321398472788) (lf 141302345490641) (lf 141302345490641)) (node (lf 17248952545) (lf 720650714149552136) (lf 17248952545) (lf 17248952545))) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (node (lf 12175256455500821782594) (lf 9150666019036560490540) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 61030211084363) (lf 8855473106447699329120) (lf 61030211084363) (lf 61030211084363)) (node (lf 3195179) (lf 90164919828492) (lf 3195179) (lf 3195179))) (node (node (lf 92919941079177) (lf 8855464059666025971736) (lf 92919941079177) (lf 92919941079177)) (node (lf 102762974726248130400632900) (lf 117661435084876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 137998775959574) (lf 62129722499121) (lf 62129722499121)) (node (lf 3391845) (lf 7010483406417541988374) (lf 3391845) (lf 3391845)))) (node (node (node (lf 5435957261) (lf 94569274638376) (lf 87967910150176) (lf 5435957261)) (node (lf 434201) (lf 9371972895929856196636) (lf 434201) (lf 434201)) (node (lf 6241869853) (lf 9150611983537613340730) (lf 6241869853) (lf 6241869853)) (node (lf 1007707) (lf 1130517868967493702) (lf 1007707) (lf 1007707))) (node (node (lf 119307280490633) (lf 119860458373196) (lf 122052099522602) (lf 119307280490633)) (node (lf 5033746499) (lf 123156845821996) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 9371981933915436531796) (lf 6913040483) (lf 6913040483)) (node (lf 3293449) (lf 855758700152176648) (lf 3293449) (lf 3293449))) (node (node (lf 6644097059) (lf 7822194189957278826520) (lf 6644097059) (lf 6644097059)) (node (lf 121510062301381) (lf 9150422829054728552500) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742821) (lf 9150639029324633423974) (lf 7315742821) (lf 7315742821)) (node (lf 3391803) (lf 104460584468492) (lf 3391803) (lf 3391803))) (node (node (lf 10994736881380318601250) (lf 9371702679952213475356) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 52232775720983) (lf 136353669906516) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445818464107209818288) (lf 16442523674) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3285391) (lf 855766399552307222) (lf 3285391) (lf 3285391)))) (node (node (node (lf 46731190542357) (lf 112161729380396) (lf 7969849213937586257956) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 123156577386536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832738461) (lf 9150539935839179931724) (lf 14832738461) (lf 14832738461)) (node (lf 2105581) (lf 1071978764957499486) (lf 2105581) (lf 2105581))) (node (node (lf 10404369013426366930962) (lf 123159664394326) (lf 7305793463174249873470) (lf 10404369013426366930962)) (node (lf 125358554316997) (lf 8043699245025388494892) (lf 125358554316997) (lf 125358554316997)) (node (lf 1099004218327990436) (lf 9150611998930776129622) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162391) (lf 972852292208902152) (lf 3162391) (lf 3162391))) (node (node (lf 98967590600869) (lf 125354526933016) (lf 98967590600869) (lf 98967590600869)) (node (lf 7449862223) (lf 8412679166894570913844) (lf 7449862223) (lf 7449862223)) (node (lf 15906676941) (lf 137997836435464) (lf 15906676941) (lf 15906676941)) (node (lf 3342663) (lf 855765297221812244) (lf 3342663) (lf 3342663))) (node (node (lf 103915728511141) (lf 112160655638556) (lf 103915728511141) (lf 103915728511141)) (node (lf 9076798001593970114710) (lf 139652607492186) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 90168208719908) (lf 2056437) (lf 2056437)) (node (lf 3424633) (lf 855775192826560538) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 4630618117) (lf 85772107743256) (lf 114354578604058) (lf 4630618117)) (node (lf 62125695672361) (lf 9371783744745506291740) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711885015) (lf 139654083887216) (lf 16711885015) (lf 16711885015)) (node (lf 2007269) (lf 16844931114) (lf 2007269) (lf 2007269))) (node (node (lf 14362542231) (lf 128654940913716) (lf 882796791396335654) (lf 14362542231)) (node (lf 12685058221) (lf 8486511172588747358248) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 9150621000632472748108) (lf 1843297) (lf 1843297)) (node (lf 140204310388959) (lf 8191029983444245594120) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120958896808084) (lf 126459138850916) (lf 1071961172301643838) (lf 120958896808084)) (node (lf 14564335753) (lf 9371927868729675431980) (lf 14564335753) (lf 14564335753)) (node (lf 66527500755045) (lf 8634112174264247173210) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277089) (lf 2818785292) (lf 3277089) (lf 3277089))) (node (node (lf 3288670247) (lf 8043744270026546003992) (lf 3288670247) (lf 3288670247)) (node (lf 6107619411) (lf 112162668904506) (lf 6107619411) (lf 6107619411)) (node (lf 1144046262788374758) (lf 138000520839180) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3473755) (lf 792714903244111892) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9887797121270329483268) (lf 1277980) (lf 7969786161343779700768) (lf 9887797121270329483268)) (node (lf 3557187605) (lf 8265123215508996046876) (lf 3557187605) (lf 3557187605)) (node (lf 50033349713947) (lf 9150548933142830039098) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121147497) (lf 1130511271360757822) (lf 8121147497) (lf 8121147497))) (node (node (lf 2214797321) (lf 112162668904506) (lf 96764002959402) (lf 2214797321)) (node (lf 516157) (lf 8264952087519248678956) (lf 516157) (lf 516157)) (node (lf 123709890961569) (lf 9150566961834990714964) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195139) (lf 738665110645800968) (lf 3195139) (lf 3195139))) (node (node (lf 6509830173) (lf 6641530511643681980440) (lf 6509830173) (lf 6509830173)) (node (lf 1679437) (lf 112162266251316) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 9150666047623862812768) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375405) (lf 96760244813836) (lf 3375405) (lf 3375405))) (node (node (lf 92919873962120) (lf 9150666008041444212760) (lf 92919873962120) (lf 92919873962120)) (node (lf 102762974726248130400518164) (lf 126457528238156) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577312605488510795824) (lf 1130522263792844822) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3539301) (lf 738672807227195414) (lf 3539301) (lf 3539301)))) (node (node (node (lf 5436088337) (lf 112161460944936) (lf 747687703063347236) (lf 5436088337)) (node (lf 335897) (lf 9150666010240467468316) (lf 335897) (lf 335897)) (node (lf 6241820749) (lf 9371981919621785370682) (lf 6241820749) (lf 6241820749)) (node (lf 2056411) (lf 138002668585034) (lf 2056411) (lf 2056411))) (node (node (lf 972861642219094152) (lf 128656551526476) (lf 855780691190202416) (lf 972861642219094152)) (node (lf 46734412128323) (lf 131952938975276) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772459235) (lf 9150666041026793046100) (lf 15772459235) (lf 15772459235)) (node (lf 3244301) (lf 7010555456314998652936) (lf 3244301) (lf 3244301))) (node (node (lf 55528088969251) (lf 98966247473176) (lf 55528088969251) (lf 55528088969251)) (node (lf 129757137731789) (lf 8633995059783214399540) (lf 129757137731789) (lf 129757137731789)) (node (lf 7584194637) (lf 9150666053121420951658) (lf 7584194637) (lf 7584194637)) (node (lf 3350935) (lf 114354578604044) (lf 3350935) (lf 3350935))) (node (node (lf 26941055131661) (lf 7527046286976412385308) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 125358687682646) (lf 52232641372183) (lf 52232641372183)) (node (lf 958563) (lf 1130500274231050272) (lf 958563) (lf 958563)) (node (lf 3441009) (lf 972859988790296598) (lf 3441009) (lf 3441009)))) (node (node (node (lf 83417800140907063963435012) (lf 123156845821996) (lf 936838887815856164) (lf 83417800140907063963435012)) (node (lf 137451571470514) (lf 131952670539816) (lf 137451571470514) (lf 137451571470514)) (node (lf 69825498701915) (lf 8855401037858544992332) (lf 69825498701915) (lf 69825498701915)) (node (lf 2007261) (lf 747672307484426248) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236557) (lf 131955757547606) (lf 891817184790626366) (lf 18143888236557)) (node (lf 1468220762757849154) (lf 8855355984270085161004) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 61029942616135) (lf 9371981935014948159574) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293463) (lf 972852293282758664) (lf 3293463) (lf 3293463))) (node (node (lf 125356406571173) (lf 136349643374616) (lf 125356406571173) (lf 125356406571173)) (node (lf 62128917192781) (lf 8634058110177997701172) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 74774643032072) (lf 1957999) (lf 1957999)) (node (lf 3457357) (lf 1071938082556821524) (lf 3457357) (lf 3457357))) (node (node (lf 129754184655012) (lf 123155772080156) (lf 129754184655012) (lf 129754184655012)) (node (lf 48934106603545) (lf 131956428636256) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056439) (lf 1130512369261789222) (lf 2056439) (lf 2056439)) (node (lf 3187075) (lf 104457765732378) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 96764002959386) (lf 548869)) (node (lf 4228259887) (lf 136349911810076) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332377) (lf 131956697071716) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056403) (lf 1130525563401519142) (lf 2056403) (lf 2056403))) (node (node (lf 117110136348821) (lf 136350985551916) (lf 91264431505446) (lf 117110136348821)) (node (lf 4094124077) (lf 8486340035802906968104) (lf 4094124077) (lf 4094124077)) (node (lf 105785658228184424664121374) (lf 9150566957436944203852) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445858999802391134396) (lf 5534689829625983565832) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 33537319477269) (lf 126458467762266) (lf 936853181467017278) (lf 33537319477269)) (node (lf 15503909063) (lf 8265096202707324796972) (lf 15503909063) (lf 15503909063)) (node (lf 108203214782563847118798886) (lf 8412724223781565628506) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277083) (lf 792714901499052044) (lf 3277083) (lf 3277083))) (node (node (lf 1324114368627277863) (lf 8043699234030272217112) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 12396716473473078771728) (lf 9150593965840568942644) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 69826572574767) (lf 1130522262853320712) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342675) (lf 7010483405318030360596) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9740061028098951421956) (lf 102264782405656) (lf 972891874627551258) (lf 9740061028098951421956)) (node (lf 11879678120) (lf 8855355975473992138780) (lf 11879678120) (lf 11879678120)) (node (lf 16711885013) (lf 9150503897146556252218) (lf 16711885013) (lf 16711885013)) (node (lf 8121147479) (lf 16845176874) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 1671244) (lf 999890383050194982) (lf 1677910037)) (node (lf 4228341807) (lf 9150611973642008690728) (lf 4228341807) (lf 4228341807)) (node (lf 12986944728738600517712) (lf 9372026965513663807564) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099197104318) (lf 74771756957704) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6375612447) (lf 128658296356966) (lf 114356189265994) (lf 6375612447)) (node (lf 118761216049288) (lf 8855464070661142249516) (lf 118761216049288) (lf 118761216049288)) (node (lf 66528037642341) (lf 9371999951612480929882) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 130849265893388) (lf 3162407) (lf 3162407))) (node (node (lf 3288670245) (lf 8412697165899917639704) (lf 3288670245) (lf 3288670245)) (node (lf 14698586323) (lf 125356808634426) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 16844931084) (lf 1974385) (lf 1974385)) (node (lf 3342687) (lf 882786895791685652) (lf 3342687) (lf 3342687)))) (node (node (node (lf 385055) (lf 123155772080156) (lf 7969849211738563002400) (lf 385055)) (node (lf 103915996881045) (lf 8634085118581622439964) (lf 103915996881045) (lf 103915996881045)) (node (lf 137453853442267) (lf 8855419042361449857082) (lf 137453853442267) (lf 137453853442267)) (node (lf 140754200477940) (lf 999903578733396030) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 84122774184073) (lf 125356808634426) (lf 104460584468522) (lf 84122774184073)) (node (lf 499761) (lf 9150395803058917769260) (lf 499761) (lf 499761)) (node (lf 9445746397716005191888) (lf 8634103163766457532500) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326211) (lf 747672309900558344) (lf 3326211) (lf 3326211))) (node (node (lf 15033704604) (lf 8633778871607937433624) (lf 15033704604) (lf 15033704604)) (node (lf 42336231399437) (lf 125356405981236) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288167125515646877738) (lf 9371981942711529554020) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309873) (lf 855780690384781324) (lf 3309873) (lf 3309873))) (node (node (lf 58826892337187) (lf 7527028272577902870556) (lf 58826892337187) (lf 58826892337187)) (node (lf 9003002018649834406036) (lf 117661971955796) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363505) (lf 138000520839194) (lf 141303419363505) (lf 141303419363505)) (node (lf 3342697) (lf 7010555464011580047382) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1812127763) (lf 128654135607336) (lf 999889283538305060) (lf 1812127763)) (node (lf 34638710399003) (lf 7822230227550390878248) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832853197) (lf 9372026955618059157562) (lf 14832853197) (lf 14832853197)) (node (lf 892989) (lf 138004682096714) (lf 892989) (lf 892989))) (node (node (lf 50029725442067) (lf 119860995244116) (lf 891809488209231920) (lf 50029725442067)) (node (lf 55531042021381) (lf 8043618180232095678508) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076773038304280644) (lf 8634058128869695373398) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 855758702970912776) (lf 3244303) (lf 3244303))) (node (node (lf 88253503491431971867082756) (lf 9371756720948718764056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6376005711) (lf 8412670159695316156468) (lf 6376005711) (lf 6376005711)) (node (lf 16175177963) (lf 138001460928574) (lf 16175177963) (lf 16175177963)) (node (lf 3195205) (lf 118754235842572) (lf 3195205) (lf 3195205))) (node (node (lf 33538393350181) (lf 9150359765465805717532) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311441649815) (lf 139652339056726) (lf 119311441649815) (lf 119311441649815)) (node (lf 974899) (lf 1130517866417356832) (lf 974899) (lf 974899)) (node (lf 3391859) (lf 855771894291628058) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1161964990027153412) (lf 3359103) (lf 999903577189629978) (lf 1161964990027153412)) (node (lf 7449468971) (lf 7896044218846057807900) (lf 7449468971) (lf 7449468971)) (node (lf 123709622509781) (lf 131956831289446) (lf 123709622509781) (lf 123709622509781)) (node (lf 1728691) (lf 138000520839210) (lf 1728691) (lf 1728691))) (node (node (lf 116560313417877) (lf 112162266251316) (lf 7231979452087373643814) (lf 116560313417877)) (node (lf 499741) (lf 8043735271623384268840) (lf 499741) (lf 499741)) (node (lf 140202833862871) (lf 9371954907919625748556) (lf 140202833862871) (lf 140202833862871)) (node (lf 69826975096895) (lf 666607516607741960) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 85837127663781805736230924) (lf 139652607492186) (lf 8191291221909447508030) (lf 85837127663781805736230924)) (node (lf 13356277897) (lf 8265105209906579554348) (lf 13356277897) (lf 13356277897)) (node (lf 1108016365720846534) (lf 9150593986731289870426) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391773) (lf 81368826675212) (lf 3391773) (lf 3391773))) (node (node (lf 15436415143) (lf 9150503878454858579992) (lf 15436415143) (lf 15436415143)) (node (lf 132506252353741) (lf 9150611980239078457396) (lf 132506252353741) (lf 132506252353741)) (node (lf 110621361578709332567834670) (lf 1130534357481406472) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3490133) (lf 8781370836397368541204) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1188972293469110281) (lf 126454038577176) (lf 738678304785334304) (lf 1188972293469110281)) (node (lf 131953275011240) (lf 8265096193911231774748) (lf 131953275011240) (lf 131953275011240)) (node (lf 15101272217) (lf 8265096210403906191418) (lf 15101272217) (lf 15101272217)) (node (lf 17114800375) (lf 138000521052208) (lf 17114800375) (lf 17114800375))) (node (node (lf 1677910025) (lf 1835104) (lf 999890383721447462) (lf 1677910025)) (node (lf 69823216705583) (lf 9150666016837537234984) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025212113) (lf 8412679184486756958292) (lf 123710025212113) (lf 123710025212113)) (node (lf 17249067233) (lf 7305631303900850290696) (lf 17249067233) (lf 17249067233))) (node (node (lf 4228112407) (lf 131957099724906) (lf 999917871512141912) (lf 4228112407)) (node (lf 58829979623499) (lf 8855491092258906521644) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196226605860044840) (lf 8855464099248444571744) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309863) (lf 87965896540172) (lf 3309863) (lf 3309863))) (node (node (lf 57727649128457) (lf 8634085116382599184408) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933972369477) (lf 136351925076026) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856913457) (lf 8255242252) (lf 62129856913457) (lf 62129856913457)) (node (lf 3490145) (lf 855766396733440022) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1140957193) (lf 131951865233436) (lf 891800692116209696) (lf 1140957193)) (node (lf 9002857884217955877012) (lf 8634103132980131954716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321755) (lf 9371954898024021098554) (lf 6510321755) (lf 6510321755)) (node (lf 2056315) (lf 1071961172771455038) (lf 2056315) (lf 2056315))) (node (node (lf 119307280507017) (lf 136351925076026) (lf 1071965570347876394) (lf 119307280507017)) (node (lf 4765294659) (lf 116559775957036) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397715736690848) (lf 8634112170965712289876) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3211529) (lf 747672311913824264) (lf 3211529) (lf 3211529))) (node (node (lf 2885984291) (lf 94568200896536) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939109294114947084) (lf 136351522422836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 137454927306978) (lf 9150666049822886068324) (lf 137454927306978) (lf 137454927306978)) (node (lf 3178809) (lf 104458571202572) (lf 3178809) (lf 3178809))) (node (node (lf 10994736874783114616866) (lf 8264898035527627112476) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1761367) (lf 126458065109076) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837136) (lf 138002668584986) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3457387) (lf 7674701301061115166742) (lf 3457387) (lf 3457387)))) (node (node (node (lf 46731190509587) (lf 98967589650476) (lf 792723701350400036) (lf 46731190509587)) (node (lf 32439015923739) (lf 116559507521576) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 8412670172889455689804) (lf 15101304989) (lf 15101304989)) (node (lf 2056429) (lf 118755511042136) (lf 2056429) (lf 2056429))) (node (node (lf 10404224882845128286226) (lf 128657088397396) (lf 96764003172400) (lf 10404224882845128286226)) (node (lf 15369609413) (lf 8855274919476792344620) (lf 15369609413) (lf 15369609413)) (node (lf 130307497435301) (lf 8486511197877514797142) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195157) (lf 8191246156226359771144) (lf 3195157) (lf 3195157))) (node (node (lf 125905692598437) (lf 117657945423896) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449731147) (lf 9371900851529957670964) (lf 7449731147) (lf 7449731147)) (node (lf 16175177957) (lf 137997836304392) (lf 16175177957) (lf 16175177957)) (node (lf 3227975) (lf 675621312932266004) (lf 3227975) (lf 3227975))) (node (node (lf 90673421238059478307651596) (lf 8043591149838238384156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9076798002144061571222) (lf 128657491050586) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811059) (lf 1130534359092019232) (lf 811059) (lf 811059)) (node (lf 3252619) (lf 90162772344858) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 4630585349) (lf 3473791) (lf 108856617779226) (lf 4630585349)) (node (lf 1450033) (lf 8633913981795782049820) (lf 1450033) (lf 1450033)) (node (lf 15101272279) (lf 136355146301546) (lf 15101272279) (lf 15101272279)) (node (lf 958549) (lf 7852343338) (lf 958549) (lf 958549))) (node (node (lf 1252047977422446610) (lf 123157382692916) (lf 8191210143922015158310) (lf 1252047977422446610)) (node (lf 12685107381) (lf 9150548923247225389096) (lf 12685107381) (lf 12685107381)) (node (lf 139653010940122) (lf 9150611993433217990732) (lf 139653010940122) (lf 139653010940122)) (node (lf 14093884496544902398014) (lf 7010438362724686807048) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120957017759892) (lf 131956428636256) (lf 8781623061066245931070) (lf 120957017759892)) (node (lf 14564335813) (lf 8486484153190006341676) (lf 14564335813) (lf 14564335813)) (node (lf 1108016365720617126) (lf 8855464095949909688410) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178785) (lf 82468338319372) (lf 3178785) (lf 3178785))) (node (node (lf 2751782949) (lf 8634031073187070640152) (lf 2751782949) (lf 2751782949)) (node (lf 5839167571) (lf 9371999930721760002100) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735787) (lf 87969184874508) (lf 140203907735787) (lf 140203907735787)) (node (lf 3359067) (lf 747678906970325012) (lf 3359067) (lf 3359067)))) (node (node (node (lf 42334217805837) (lf 92369446043676) (lf 87965896622112) (lf 42334217805837)) (node (lf 11289668610479358230546) (lf 9150539909450900865052) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1794139) (lf 8043744288718243676218) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 1130525564072607792) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214797333) (lf 1966192) (lf 96761989693482) (lf 2214797333)) (node (lf 17047216314) (lf 7822230229749414133804) (lf 17047216314) (lf 17047216314)) (node (lf 123710025113761) (lf 8265123246295321624660) (lf 123710025113761) (lf 123710025113761)) (node (lf 1157564758855909600) (lf 6125057697579801018376) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 2214830105) (lf 139654083887216) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094859710530) (lf 9372026947921477763116) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 61030211084331) (lf 9150621011627589025888) (lf 61030211084331) (lf 61030211084331)) (node (lf 3244331) (lf 972867685371379724) (lf 3244331) (lf 3244331))) (node (node (lf 97318121824393) (lf 9150611964845915668504) (lf 97318121824393) (lf 97318121824393)) (node (lf 102762974726248130400632852) (lf 119860458373196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129454063665) (lf 1130500273559961622) (lf 62129454063665) (lf 62129454063665)) (node (lf 3424613) (lf 720658408717680662) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2214731785) (lf 98967321215016) (lf 972865487422292000) (lf 2214731785)) (node (lf 991285) (lf 8855473069064303984668) (lf 991285) (lf 991285)) (node (lf 6510321749) (lf 8634112156672061128762) (lf 6510321749) (lf 6510321749)) (node (lf 1007675) (lf 1130525565549002822) (lf 1007675) (lf 1007675))) (node (node (lf 119307817394313) (lf 123158993305676) (lf 6979928106) (lf 119307817394313)) (node (lf 5570650179) (lf 125355869110316) (lf 5570650179) (lf 5570650179)) (node (lf 7181475939) (lf 8855491114249139077204) (lf 7181475939) (lf 7181475939)) (node (lf 3326217) (lf 891787497708011528) (lf 3326217) (lf 3326217))) (node (node (lf 3422904355) (lf 7895981166252251250712) (lf 3422904355) (lf 3422904355)) (node (lf 1062970472298815684) (lf 7822338320538517733428) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7315742797) (lf 9150666050922397696102) (lf 7315742797) (lf 7315742797)) (node (lf 3473723) (lf 1071961172301299724) (lf 3473723) (lf 3473723))) (node (node (lf 1417261) (lf 6641602571436743295004) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 139652204838996) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731607728) (lf 16845176858) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3342703) (lf 8781505945485701529622) (lf 3342703) (lf 3342703)))) (node (node (node (lf 46732801155093) (lf 116559775957036) (lf 8191210142822503530532) (lf 46732801155093)) (node (lf 94905178115550791936065562) (lf 125355600674856) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826911) (lf 9371900864724097204300) (lf 1826911) (lf 1826911)) (node (lf 2105565) (lf 1130534363252768862) (lf 2105565) (lf 2105565))) (node (node (lf 10404369013426501148690) (lf 125358687682646) (lf 882809985535868990) (lf 10404369013426501148690)) (node (lf 1630279) (lf 8265060173910305767468) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 9371972927815693402198) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211543) (lf 999873890375778312) (lf 3211543) (lf 3211543))) (node (node (lf 1026919682631073957) (lf 126454038577176) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1712209) (lf 9150548929844295155764) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 1130500272620437512) (lf 15906676909) (lf 15906676909)) (node (lf 3195211) (lf 891794094777647124) (lf 3195211) (lf 3195211))) (node (node (lf 130304007577765) (lf 116558702215196) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 125359358771296) (lf 1777753) (lf 1777753)) (node (lf 2007267) (lf 137999849701414) (lf 2007267) (lf 2007267)) (node (lf 3449251) (lf 91264431472666) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 2483200005) (lf 92369177608216) (lf 118753161986074) (lf 2483200005)) (node (lf 7583703085) (lf 7822338307344378200092) (lf 7583703085) (lf 7583703085)) (node (lf 14564384921) (lf 139654620758136) (lf 14564384921) (lf 14564384921)) (node (lf 2007253) (lf 138002668585002) (lf 2007253) (lf 2007253))) (node (node (lf 14362542231) (lf 131953475846196) (lf 891803990651093030) (lf 14362542231)) (node (lf 12685058205) (lf 9150593959243499175976) (lf 12685058205) (lf 12685058205)) (node (lf 53332690018385) (lf 9371981929517390020684) (lf 53332690018385) (lf 53332690018385)) (node (lf 140203773386943) (lf 675614717875765256) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 990895282853224596) (lf 128658162139236) (lf 108858631077958) (lf 990895282853224596)) (node (lf 118761216065732) (lf 8634085127377715462188) (lf 118761216065732) (lf 118761216065732)) (node (lf 57731273498665) (lf 8855473103149164445786) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178789) (lf 96760244682764) (lf 3178789) (lf 3178789))) (node (node (lf 26940786663433) (lf 8265105198911463276568) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107586627) (lf 116560715481146) (lf 6107586627) (lf 6107586627)) (node (lf 131957436268774) (lf 104461859536908) (lf 131957436268774) (lf 131957436268774)) (node (lf 3490139) (lf 855765298027413524) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9887797121271134789636) (lf 102265050841116) (lf 792721502327144480) (lf 9887797121271134789636)) (node (lf 4094074901) (lf 8412697168098940895260) (lf 4094074901) (lf 4094074901)) (node (lf 104576584825608357357961290) (lf 8265123232001670463546) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147481) (lf 1130512370872401982) (lf 8121147481) (lf 8121147481))) (node (node (lf 48930482233353) (lf 116560715481146) (lf 891817184522125354) (lf 48930482233353)) (node (lf 4228358177) (lf 8412526040109193527340) (lf 4228358177) (lf 4228358177)) (node (lf 123709890896033) (lf 8412724220483030745172) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227907) (lf 747672307753074696) (lf 3227907) (lf 3227907))) (node (node (lf 6509830169) (lf 85772107743256) (lf 6509830169) (lf 6509830169)) (node (lf 44535388921925) (lf 116560312827956) (lf 44535388921925) (lf 44535388921925)) (node (lf 58830516477995) (lf 9372026976508780085344) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391789) (lf 104457765732364) (lf 3391789) (lf 3391789))) (node (node (lf 96768366002312) (lf 9372062965723380514840) (lf 96768366002312) (lf 96768366002312)) (node (lf 119311307530437) (lf 128656551526476) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577312604388730732592) (lf 1130534358420930582) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3359079) (lf 747680006481952790) (lf 3359079) (lf 3359079)))) (node (node (node (lf 5436219409) (lf 116559507521576) (lf 747687705076613156) (lf 5436219409)) (node (lf 991273) (lf 9372062967922403770396) (lf 991273) (lf 991273)) (node (lf 6241820701) (lf 8855491099955487916090) (lf 6241820701) (lf 6241820701)) (node (lf 2056379) (lf 122053643190346) (lf 2056379) (lf 2056379))) (node (node (lf 972865490711134344) (lf 131955086458956) (lf 7969849220534656024624) (lf 972865490711134344)) (node (lf 55530505150531) (lf 136350985551916) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772475619) (lf 9372026969911710318676) (lf 15772475619) (lf 15772475619)) (node (lf 3260685) (lf 792708306174345224) (lf 3260685) (lf 3260685))) (node (node (lf 55528357404707) (lf 7822230218754297856024) (lf 55528357404707) (lf 55528357404707)) (node (lf 129757137707204) (lf 8855355988668131672116) (lf 129757137707204) (lf 129757137707204)) (node (lf 7584194605) (lf 9372063010803357253738) (lf 7584194605) (lf 7584194605)) (node (lf 3408193) (lf 118753161986060) (lf 3408193) (lf 3408193))) (node (node (lf 33538124898341) (lf 8043555121041219354652) (lf 33538124898341) (lf 33538124898341)) (node (lf 103367511432038939215151174) (lf 126458199326806) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958547) (lf 855771897982861344) (lf 958547) (lf 958547)) (node (lf 3457393) (lf 999881586957172758) (lf 3457393) (lf 3457393)))) (node (node (node (lf 83418980732527781374738436) (lf 125355869110316) (lf 972867685371691044) (lf 83418980732527781374738436)) (node (lf 137451705688242) (lf 136350717116456) (lf 137451705688242) (lf 137451705688242)) (node (lf 53332690034719) (lf 8265123241897275113548) (lf 53332690034719) (lf 53332690034719)) (node (lf 2007229) (lf 74769609359368) (lf 2007229) (lf 2007229))) (node (node (lf 33537319477275) (lf 136353804124246) (lf 7969885257028256448574) (lf 33537319477275)) (node (lf 1468229558850871362) (lf 9150503889449974857772) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 61029942616103) (lf 9150639020528540401750) (lf 61029942616103) (lf 61029942616103)) (node (lf 3326231) (lf 8781650052977196253192) (lf 3326231) (lf 3326231))) (node (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (node (lf 62128917192721) (lf 8855419039062914973748) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856929895) (lf 134699301814280) (lf 62129856929895) (lf 62129856929895)) (node (lf 3490125) (lf 6051252713483388846100) (lf 3490125) (lf 3490125))) (node (node (lf 129754989985965) (lf 125354795368476) (lf 129754989985965) (lf 129754989985965)) (node (lf 66526963769431) (lf 136354475212896) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023651) (lf 91267317448742) (lf 2023651) (lf 2023651)) (node (lf 3219847) (lf 4966400026) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286739) (lf 3473789) (lf 891817184522125338) (lf 286739)) (node (lf 7449485359) (lf 139648446742556) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865689) (lf 136354743648356) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056371) (lf 134701315325990) (lf 2056371) (lf 2056371))) (node (node (lf 98966516727957) (lf 139649520484396) (lf 1071947978161602598) (lf 98966516727957)) (node (lf 4094124061) (lf 9150422822457658785832) (lf 4094124061) (lf 4094124061)) (node (lf 105785658223678075989245982) (lf 9371927886321861476428) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 2089087) (lf 5903624711100845686792) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663781805736280084) (lf 128657491050586) (lf 972881979022852158) (lf 85837127663781805736280084)) (node (lf 15436792007) (lf 9150539918246993887276) (lf 15436792007) (lf 15436792007)) (node (lf 131407143526599) (lf 8486511200076538052698) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293467) (lf 855765297221763084) (lf 3293467) (lf 3293467))) (node (node (lf 1324114368627269666) (lf 8265060162915189489688) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12396716473473078755344) (lf 9371954894725486215220) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 69826438324327) (lf 1130525561388253192) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375445) (lf 7305631310497920057364) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1188963496839159812) (lf 112160387203096) (lf 118754235842586) (lf 1188963496839159812)) (node (lf 131953275011240) (lf 9150503880653881835548) (lf 131953275011240) (lf 131953275011240)) (node (lf 14564368537) (lf 9371864826031473524794) (lf 14564368537) (lf 14564368537)) (node (lf 8523800679) (lf 138004682096682) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619768329) (lf 1736788) (lf 91266445033510) (lf 18143619768329)) (node (lf 4228341791) (lf 8855473075661373751336) (lf 4228341791) (lf 4228341791)) (node (lf 12986944728738600517664) (lf 9372062994310682837068) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9408965512754617893054) (lf 999873890375385096) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2080595991) (lf 131956831289446) (lf 118754235842634) (lf 2080595991)) (node (lf 50033081294923) (lf 9150611975841031946284) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454227497) (lf 9150666044325327929434) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211559) (lf 87963749056524) (lf 3211559) (lf 3211559))) (node (node (lf 7046766629) (lf 9150566928849641881624) (lf 7046766629) (lf 7046766629)) (node (lf 14698602707) (lf 126456320278586) (lf 14698602707) (lf 14698602707)) (node (lf 62129856946281) (lf 138002668584972) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375457) (lf 7674728321559367811092) (lf 3375457) (lf 3375457)))) (node (node (node (lf 647199) (lf 125354795368476) (lf 8191210140623480274976) (lf 647199)) (node (lf 1098981675319574692) (lf 9150593952646429409308) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 137453719216338) (lf 9150566947541339553850) (lf 137453719216338) (lf 137453719216338)) (node (lf 1153058410315284696) (lf 1130525565012131902) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 119307280507029) (lf 126456320278586) (lf 1071961172301299754) (lf 119307280507029)) (node (lf 499745) (lf 9371756731943835041836) (lf 499745) (lf 499745)) (node (lf 8302034753247350751392) (lf 8855464092651374805076) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3482023) (lf 7674593206973476683784) (lf 3482023) (lf 3482023))) (node (node (lf 15033704600) (lf 9150287705672744402968) (lf 15033704600) (lf 15033704600)) (node (lf 59928820162629) (lf 126455917625396) (lf 59928820162629) (lf 59928820162629)) (node (lf 1126030764565946594) (lf 8855491123045232099428) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3195187) (lf 96761989693452) (lf 3195187) (lf 3195187))) (node (node (lf 58827831877675) (lf 7822176177757792567324) (lf 58827831877675) (lf 58827831877675)) (node (lf 9002984002601856041108) (lf 119860995244116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507191877809) (lf 138001460477978) (lf 132507191877809) (lf 132507191877809)) (node (lf 3359083) (lf 792716002755739670) (lf 3359083) (lf 3359083)))) (node (node (node (lf 3422773267) (lf 131952670539816) (lf 90166933143588) (lf 3422773267)) (node (lf 33539064422427) (lf 9371756729744811786280) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832853149) (lf 9372062984415078187066) (lf 14832853149) (lf 14832853149)) (node (lf 761917) (lf 999913474338046032) (lf 761917) (lf 761917))) (node (node (lf 50031738724379) (lf 123159530176596) (lf 936845484885622832) (lf 50031738724379)) (node (lf 11953868503918561476612) (lf 8264979109117012951084) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 107598678076773038304280612) (lf 8855419057754612645974) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260687) (lf 8781505937789120135176) (lf 3260687) (lf 3260687))) (node (node (lf 88255274378863047984037892) (lf 102264782405656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449747535) (lf 8634031088580233429044) (lf 7449747535) (lf 7449747535)) (node (lf 15906726117) (lf 138003608412254) (lf 15906726117) (lf 15906726117)) (node (lf 3227973) (lf 5903633724897170210836) (lf 3227973) (lf 3227973))) (node (node (lf 26941055082509) (lf 9371720694350722990108) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976533143) (lf 123159932829786) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007715) (lf 1130522264463933472) (lf 1007715) (lf 1007715)) (node (lf 3424627) (lf 87965896540186) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 872488965) (lf 3383707) (lf 104460584468506) (lf 872488965)) (node (lf 4228243495) (lf 8043618171436002656284) (lf 4228243495) (lf 4228243495)) (node (lf 14564384981) (lf 136354877866086) (lf 14564384981) (lf 14564384981)) (node (lf 9224480056518695862450) (lf 138001460477994) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1252017190694215698) (lf 116560312827956) (lf 7305766428382346068006) (lf 1252017190694215698)) (node (lf 4094074925) (lf 8412670153098246389800) (lf 4094074925) (lf 4094074925)) (node (lf 140202699612375) (lf 8486529206778466173004) (lf 140202699612375) (lf 140202699612375)) (node (lf 69826438225983) (lf 5903633718300100444168) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 103914654638229) (lf 125359358771296) (lf 936853183077679166) (lf 103914654638229)) (node (lf 14564335815) (lf 9150548925446248644652) (lf 14564335815) (lf 14564335815)) (node (lf 1108016365720846502) (lf 9371954915616207143002) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440925) (lf 936830091722391564) (lf 3440925) (lf 3440925))) (node (node (lf 15436415143) (lf 7896161310237346398232) (lf 15436415143) (lf 15436415143)) (node (lf 16175079633) (lf 9371972909123995729972) (lf 16175079633) (lf 16175079633)) (node (lf 110621361578709332567638062) (lf 137998775795724) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3424599) (lf 6493992585651732906004) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11342651529) (lf 128653061865496) (lf 747685504040091680) (lf 11342651529)) (node (lf 1466419) (lf 8412670146501176623132) (lf 1466419) (lf 1466419)) (node (lf 136904298930329) (lf 8412670162993851039802) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130791) (lf 1130517867491098672) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945346057) (lf 1867876) (lf 8781650069469870669862) (lf 48929945346057)) (node (lf 69823216705567) (lf 98967589650476) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025179345) (lf 8855401042256591503444) (lf 123710025179345) (lf 123710025179345)) (node (lf 17249018097) (lf 720650712136286216) (lf 17249018097) (lf 17249018097))) (node (node (lf 6375596055) (lf 136355146301546) (lf 1071978764487688286) (lf 6375596055)) (node (lf 58829979639883) (lf 9150638997438796218412) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860028456) (lf 9150612004428334268512) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326247) (lf 972865486348091404) (lf 3326247) (lf 3326247))) (node (node (lf 7046766601) (lf 9150593950447406153752) (lf 7046766601) (lf 7046766601)) (node (lf 46734814781461) (lf 139650460008506) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856716849) (lf 137998775828502) (lf 62129856716849) (lf 62129856716849)) (node (lf 3514795) (lf 82468338352150) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2214731789) (lf 136349911810076) (lf 936836688792600608) (lf 2214731789)) (node (lf 1098981675319459988) (lf 8855464061865049227292) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6241869909) (lf 8486529196882861523002) (lf 6241869909) (lf 6241869909)) (node (lf 1040507) (lf 1130534361105285182) (lf 1040507) (lf 1040507))) (node (node (lf 88520954912905) (lf 139650460008506) (lf 114354578604074) (lf 88520954912905)) (node (lf 5033730115) (lf 117659287601196) (lf 5033730115) (lf 5033730115)) (node (lf 9445746396616225063072) (lf 8855473099850629562452) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3227913) (lf 8781397851398063046664) (lf 3227913) (lf 3227913))) (node (node (lf 2886000675) (lf 6862963498122637312024) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939107644646129676) (lf 139650057355316) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 9372026978707803340900) (lf 1941613) (lf 1941613)) (node (lf 3277113) (lf 972881979022753804) (lf 3277113) (lf 3277113))) (node (node (lf 10994736881380318609451) (lf 8633832917002489233436) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 52232775721043) (lf 128657088397396) (lf 52232775721043) (lf 52232775721043)) (node (lf 1153054011731837104) (lf 138003205521434) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3162479) (lf 7969849206241004863510) (lf 3162479) (lf 3162479)))) (node (node (node (lf 46732801122323) (lf 1409068) (lf 7305766427282834440228) (lf 46732801122323)) (node (lf 94905178124558541550665770) (lf 117659019165736) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832804045) (lf 8486457149184428113996) (lf 14832804045) (lf 14832804045)) (node (lf 2056413) (lf 1130534362850115672) (lf 2056413) (lf 2056413))) (node (node (lf 10404368998033204142098) (lf 131955623329876) (lf 1071953475720003632) (lf 10404368998033204142098)) (node (lf 15369674949) (lf 9150422824656682041388) (lf 15369674949) (lf 15369674949)) (node (lf 1099008066820260036) (lf 8855446079352376918102) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227925) (lf 8781541966586139164680) (lf 3227925) (lf 3227925))) (node (node (lf 125906229469349) (lf 119856968712216) (lf 125906229469349) (lf 125906229469349)) (node (lf 6375989319) (lf 8043744285419708792884) (lf 6375989319) (lf 6375989319)) (node (lf 16175177933) (lf 1130491476527284232) (lf 16175177933) (lf 16175177933)) (node (lf 3260743) (lf 747678904554307604) (lf 3260743) (lf 3260743))) (node (node (lf 90673421238057828838834188) (lf 9150395794262824747036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9076770979996205891734) (lf 131956025983066) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 679987) (lf 1130507971080994852) (lf 679987) (lf 679987)) (node (lf 3375481) (lf 792723697592205338) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1409392645) (lf 3506559) (lf 972886377069330458) (lf 1409392645)) (node (lf 3288719405) (lf 8855274910680699322396) (lf 3288719405) (lf 3288719405)) (node (lf 136904298930391) (lf 139653681234026) (lf 136904298930391) (lf 136904298930391)) (node (lf 958517) (lf 16442277930) (lf 958517) (lf 958517))) (node (node (lf 1245335) (lf 125356405981236) (lf 855775195645329446) (lf 1245335)) (node (lf 12685107373) (lf 9371909852132142661672) (lf 12685107373) (lf 12685107373)) (node (lf 139653010940118) (lf 9371972922318135263308) (lf 139653010940118) (lf 139653010940118)) (node (lf 14093884496544365527102) (lf 7305586267904576503816) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 990895282853224596) (lf 136354475212896) (lf 999903577860980798) (lf 990895282853224596)) (node (lf 14027366537) (lf 8634058105779951190060) (lf 14027366537) (lf 14027366537)) (node (lf 9076870067985174806694) (lf 9150612001129799385178) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211553) (lf 87963077918732) (lf 3211553) (lf 3211553))) (node (node (lf 22542605918217) (lf 8855392002071987912728) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107603027) (lf 9150666023434607001652) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735783) (lf 137999446966284) (lf 140203907735783) (lf 140203907735783)) (node (lf 3391835) (lf 81368826855444) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9887652997286160605188) (lf 94568469331996) (lf 7010555469509138186272) (lf 9887652997286160605188)) (node (lf 12550840499) (lf 9371900838335818137628) (lf 12550840499) (lf 12550840499)) (node (lf 51133398212635) (lf 8265105217603160948794) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577781975) (lf 138000521297968) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893641) (lf 2031736) (lf 936845484885409834) (lf 1677893641)) (node (lf 2080959) (lf 7896017206044386557996) (lf 2080959) (lf 2080959)) (node (lf 141302345490593) (lf 8412697198885266473044) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162371) (lf 738665108498317320) (lf 3162371) (lf 3162371))) (node (node (lf 53328528777241) (lf 139654620758136) (lf 53328528777241) (lf 53328528777241)) (node (lf 12175328519692063703115) (lf 9372062976718496792620) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 59930564976683) (lf 9371981940512506298464) (lf 59930564976683) (lf 59930564976683)) (node (lf 3260715) (lf 90166933094412) (lf 3260715) (lf 3260715))) (node (node (lf 97318121808009) (lf 8855473066865280729112) (lf 97318121808009) (lf 97318121808009)) (node (lf 102762974708232082422267924) (lf 123158993305676) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488510992464) (lf 1130507970141470742) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3457381) (lf 8191075027137100775446) (lf 3457381) (lf 3457381)))) (node (node (node (lf 3288473609) (lf 1376296) (lf 6494001601647080685604) (lf 3288473609)) (node (lf 8120606761) (lf 9150620974244193681436) (lf 8120606761) (lf 8120606761)) (node (lf 6510321741) (lf 8855473085556978401338) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 138001997692998) (lf 2089211) (lf 2089211))) (node (node (lf 720660063086346376) (lf 125358016593996) (lf 118754235842602) (lf 720660063086346376)) (node (lf 6644392003) (lf 126455380754476) (lf 6644392003) (lf 6644392003)) (node (lf 7181492323) (lf 9150639019429028773972) (lf 7181492323) (lf 7181492323)) (node (lf 3178765) (lf 74771757088776) (lf 3178765) (lf 3178765))) (node (node (lf 6644129827) (lf 8264916047727113371672) (lf 6644129827) (lf 6644129827)) (node (lf 120960239378628) (lf 7896125296833490157620) (lf 120960239378628) (lf 120960239378628)) (node (lf 7315742765) (lf 9372026979807314968678) (lf 7315742765) (lf 7315742765)) (node (lf 3506491) (lf 107757106135052) (lf 3506491) (lf 3506491))) (node (node (lf 26941055131685) (lf 94568469331996) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641470535) (lf 119861129461846) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153054011597390000) (lf 138004682096666) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3375473) (lf 882787995303313430) (lf 3375473) (lf 3375473)))) (node (node (node (lf 46732801187861) (lf 117659287601196) (lf 855774096133701668) (lf 46732801187861)) (node (lf 1126004373065261234) (lf 126455112319016) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690034775) (lf 8043744298613848326220) (lf 53332690034775) (lf 53332690034775)) (node (lf 2105533) (lf 138004682096744) (lf 2105533) (lf 2105533))) (node (node (lf 1286173) (lf 126458199326806) (lf 8191237178713918963774) (lf 1286173)) (node (lf 56630687883331) (lf 8412634126500250615852) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099008066820014244) (lf 8634112172065223917654) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227927) (lf 74773770616840) (lf 3227927) (lf 3227927))) (node (node (lf 125355869667493) (lf 128653061865496) (lf 125355869667493) (lf 125355869667493)) (node (lf 53331750412365) (lf 9371909858729212428340) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906480301) (lf 1130507969201946632) (lf 15906480301) (lf 15906480301)) (node (lf 3244363) (lf 81368826724372) (lf 3244363) (lf 3244363))) (node (node (lf 103365905588388) (lf 117658213859356) (lf 103365905588388) (lf 103365905588388)) (node (lf 53332287348821) (lf 126458870415456) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007251) (lf 1130500274633703462) (lf 2007251) (lf 2007251)) (node (lf 3473785) (lf 972868784883023898) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 4630683653) (lf 94568200896536) (lf 122052099522586) (lf 4630683653)) (node (lf 7583703081) (lf 8265060165114212745244) (lf 7583703081) (lf 7583703081)) (node (lf 136903762043033) (lf 8043699252721969889338) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007221) (lf 138003205521450) (lf 2007221) (lf 2007221))) (node (node (lf 1753239) (lf 136351522422836) (lf 8191246172719034187814) (lf 1753239)) (node (lf 12684992669) (lf 9371954888128416448552) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018337) (lf 8855491109851092566092) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445881521099734106334) (lf 747672307484540936) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2214846491) (lf 131956697071716) (lf 1071965570347909190) (lf 2214846491)) (node (lf 114362498449544) (lf 9150593961442522431532) (lf 114362498449544) (lf 114362498449544)) (node (lf 66528037642343) (lf 9371981937213971415130) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 104457765601292) (lf 3195173) (lf 3195173))) (node (node (lf 2751782921) (lf 9150548914451132366872) (lf 2751782921) (lf 2751782921)) (node (lf 6107586579) (lf 117660227125306) (lf 6107586579) (lf 6107586579)) (node (lf 139654084813034) (lf 138001460477964) (lf 139654084813034) (lf 139654084813034)) (node (lf 3244383) (lf 7969849205141493235732) (lf 3244383) (lf 3244383)))) (node (node (node (lf 253969) (lf 112160655638556) (lf 8781442900588476366880) (lf 253969)) (node (lf 3557072917) (lf 8855419025868775440412) (lf 3557072917) (lf 3557072917)) (node (lf 104576584825608357357961242) (lf 8412697184591615311930) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121032793) (lf 138001460576318) (lf 8121032793) (lf 8121032793))) (node (node (lf 5972959257) (lf 117660227125306) (lf 104458571202602) (lf 5972959257)) (node (lf 516145) (lf 8486313016404165951532) (lf 516145) (lf 516145)) (node (lf 123709622460577) (lf 8855446078252865290324) (lf 123709622460577) (lf 123709622460577)) (node (lf 3252619) (lf 6494001586253917896712) (lf 3252619) (lf 3252619))) (node (node (lf 87046200935750735069642768) (lf 8264843990133075312664) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 51132727140427) (lf 117659824472116) (lf 51132727140427) (lf 51132727140427)) (node (lf 109412288176133265261609034) (lf 9372063005305799114848) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457325) (lf 4966400012) (lf 3457325) (lf 3457325))) (node (node (lf 96768365985928) (lf 6641584557038233780252) (lf 96768365985928) (lf 96768365985928)) (node (lf 121510599237781) (lf 131955086458956) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192107217) (lf 137999446966298) (lf 132507192107217) (lf 132507192107217)) (node (lf 3408231) (lf 792716001010860054) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1543675923) (lf 119858042454056) (lf 855774093314965540) (lf 1543675923)) (node (lf 991257) (lf 6641602578033813061672) (lf 991257) (lf 991257)) (node (lf 6241755165) (lf 9150639005135377612858) (lf 6241755165) (lf 6241755165)) (node (lf 1007725) (lf 138003608223818) (lf 1007725) (lf 1007725))) (node (node (lf 972865490711117960) (lf 136353133035596) (lf 8191210149419573297200) (lf 972865490711117960)) (node (lf 55531042021443) (lf 139649520484396) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 9372062998708729348180) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 792708308187611144) (lf 3293453) (lf 3293453))) (node (node (lf 55528357437477) (lf 7896017195049270280216) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062970472298815684) (lf 7896161325630509187124) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7315693645) (lf 9372063014101892137072) (lf 7315693645) (lf 7315693645)) (node (lf 3522881) (lf 122052099522572) (lf 3522881) (lf 3522881))) (node (node (lf 24741897609229) (lf 8412490002516081475612) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151126) (lf 128657222615126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007735) (lf 1130507970812559392) (lf 1007735) (lf 1007735)) (node (lf 3482023) (lf 82470352011286) (lf 3482023) (lf 3482023)))) (node (node (node (lf 99516339658901) (lf 126455380754476) (lf 999889283538567204) (lf 99516339658901)) (node (lf 1548349) (lf 139649252048936) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 8486484170782192386124) (lf 69825498701911) (lf 69825498701911)) (node (lf 1941725) (lf 792708304429219848) (lf 1941725) (lf 1941725))) (node (node (lf 15944730714125) (lf 139652339056726) (lf 8191246185913173721150) (lf 15944730714125)) (node (lf 1468229559387742274) (lf 9371864818334892130348) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 65427989127207) (lf 9150666042126304673878) (lf 65427989127207) (lf 65427989127207)) (node (lf 3162395) (lf 738671705165299724) (lf 3162395) (lf 3162395))) (node (node (lf 1324083581899038754) (lf 8633913979596758794264) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 12396644407632502292496) (lf 9150566944242804670516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826572574827) (lf 74775045685256) (lf 69826572574827) (lf 69826572574827)) (node (lf 3178833) (lf 6125039689778361270292) (lf 3178833) (lf 3178833))) (node (node (lf 129754989961380) (lf 126454307012636) (lf 129754989961380) (lf 129754989961380)) (node (lf 53332287348761) (lf 139653010145376) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023635) (lf 134701315080230) (lf 2023635) (lf 2023635)) (node (lf 3375485) (lf 130849266024474) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p33926 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5542b1914e9baf48b49158dd6a51b14ec19c52638416498a945c293229d499632b865924c90cc6105826b0012002c07a833103a54a261608dda8d7306b435c51e1a3c239641b48e64a50f1b840255285a4d2081470752839b86053c8df528186d6372a93fc36b1c7d084693f8211042637e293fce0b041e393a93ec2c31bb149ee02586e10ff649e63658028a4ef387c1878e1ca4eb196c32b8e0f1c361a3c21c8d1ea4e714ec62151bfa37e0602938c36d1bc549be29d8e0e8fcb200c3f285f0a4db0aa45344197832e004c012526b879a126c2495269841608047145267858237a2932c50b0b45498e1098e269bc319ac33685cf0a1638ac6f082c31c79479e2508384a397479c3d1872d02fe001c00191caa3cf1b4c37d91e6a3730dcc8dc52618cb6195c32e8bf305522e8292fc1a31c9549760ea8224a4b70194093826b01da49248f28702a3a3003402591d10d7549663d18738a4a7494c6eb52578eda0bea92ac3e30131494e1358e268ecf1fb43b347738eb61dca8ffd1ff009549461b186e8a49f1b8c02551d384d6012c8e980ec87e3012c1bf83f10dc11bb6008805501f2009c376807aa49b38341358e289b0b02ac6c2524b8d9e1b6a924c065011d491e13581caa48b11341cd8477087d1d4e40187528e33479438c52438fa61cda6f3c1cd1b7700dc39c87a30dbd36c63d186c09ad719a43f88803100102ae0558db1017a35aa055c0af015635ba6c2cdbb1bce029c6c252418eda48fe16982faa47b171c2cf46c98d921e3291dc8110f2f200c3cb5239a3ca1cd23f9c7f50fe51ba6374804aa46f1e443d788168f13200c3c452319bbe0b247144ba98cb219749188ba8a45b48b432c865d175148be9178dc68d2b18a423f8694a46b38fc1b68e4ea45b48b4918c2a9246148ce00a8028a463195c32c8c16a45f0afc6e2522da38a371a376c6ed0ffa1b32915cdc30a76372a914c0c90061456e8ad8d6ca44f2c642408b0ea44b196c32b866b0cda19648aa921aa44706ac73852218cba0ad290fc6030bf6195c32c85130b45487610082031be9486e2eb859e8e631fec3985219a37a06142818e12a42f1fb439446cf8fda1b3a907c19d241d485602591e30129484e02e804a8ea3203c3a85211897e051a907c0110049483670185031ca1395e3fe86d89c13140c27e8e569bf737ec27d8e08a29f17c4334914f0fc5482e4068694a41318448d4880d8cd2453c4065207997e1ec2902cda123d636a2901c14f23e2073439392018ffa1cca8ffc6e10ff61b5a8fec65d0cb2195c62d857f18a947861b683711ca11afe372804a8d73012c37086e50d721afc365876d23c200a28fdc04b05fa1b948fcc7ed0ed947de712863f1c3d47d639687a30ee147ce1698e5aa3e3053c0c051ef85a60bf28f6c2d307b60c0a8f5c65b0cae0f9c24c51e986da38b28ddc00f009a02b48dd51e7804a000404747458e8a012a8f2c7ed0ded478e37b87ed0dc91d16373917b011d1b0e3618744a3c3001417e51df8ff61bca8ddc025009646ec36551dd8fa61c128edc0f702854766093808e8e4b1fec39251d78ffa1c028eac7fb0ed1474e38091d18ffa1b8a8e7c6bf0d9e00b28e6c6f90fa61caa8e5c08f004a472637987fb0d95471e3fe86eca38b197432b82b4a3871b0c39651c190221f2640187c8a37f1cb402586c30dd146f60a7817ea3771fec37051b986d639928dbc8150fbb16e4363c6c70fb946d63108693227f44fc32051b386ea0d528d8c6ab0b2e1a828d7c61d05d611bc1e147f98c32109432146c98d921fe28d6c459026e129a8d5c0e7020d46a631091988c93186420d8648a33b19a4254919d1001469e30c86af0c85469630c86488f57129c30a83950f561e2c1da51a3853201fc8d0c619046e09228cfc4a50f12467640187a8a33718741d1841308e202041e251998c9e1a528cbc3750b99465630e8237010609223f3c7e70be11c3e387878b8fea1e2a8c9c6190c5e19123cac80f0f291d8e30c86428e9317c43cc87f50fcd1ade3fa8748873f0e5c1cf82e7001a1d8c3fd86b68faf193c34885b7101a203c3eb51918c82463e252918d8fe61fd43d5518b8c3613bc33f83c2a3131aa43225187836e00c28c2c3e10921460e8c191850a32149464d51859946146c64c5183992a324c28f8c8e8c971ac4325427b8cba0a5c13d51818cba09ea8bfc3e7092145f63b7917b8fa61be28bcc295046e091a8bbc55922eb184c27591738cd21ed43fa8804a2e3190c3178631060d45be0648142a2db11ac1ad516b8bfa18241f65169800a0bec8ae8380a2cf18bc324516588d60d7a8b1c42b0c95458630c864aa2bf18643168646a2bb1da41f8c7fb0efd0fae1f885ff07d5130e26184bd0d0912b625984ad0d09456e6c084391b0d456630f816f09ed455e18483eaa2ab12d424a515388e61a128a8c4510ca60cb42aa843d0cd21e548a7c80f0ffd150e3298555065a150a8a6c7f10f67200c3d9514b8ca611442b1914983d6451e334873f0fbe201a8a2c46b0d09450e3298451065a11028a0c44d087d44fe3f78cbf901e2032657ccaf197e0fe46774caf87fa100c657513d85020a3450b513b8aba08742de5095a23243fc2819094a27311343298477073610f289bc55b08ae0d2a89ac25d14e60ff4537513384ba29ea898c21d0aba07aa320c6110c81) (ReplayFast.packedGroup 6 0x1b943f6876d06c602ac2fd82f50c06145c71882fd243b382c2808e769c63196c32b82d305ee397c732868f1a3d055617a82fb06020b4c9068e64817b04a4055800905a603d41358e1a8157055496a86570cba0ad490e80ab017a38c471e8e2924ca4a1491a92d8a43b195c32e82b9042a02f405592a5253a38c491a92e681574714055857b1c6248d497040ab9c62393c8e281551c62196c32b8499092a4a9497280bd09360f340118df91c7a390471492df25ae47ac8aa921d0156047c71f8db71c1e4b641978065029e055c37986f90ff61f4c38a8737027e039c0e952e58cde195c3358659243e47f41f0859f0b8e133a952d1c51c6202f495292e51c9e0d9c973d26325b14b9632b865d24ca0ae471e52a59c624a947278367238a4b82971c77f07094b8610892d9817a055432d865709320f3471892a99c7a47ac1f08db71c86019409380af23c7012c8f18090a54b0554103c65b0cae126432c921f060a168a05ec1550cb6195c24c83cd092a38c495292a925b2393c8e283711c524b7c96b8207023e02f402586e10dca1fec3f686cb0eda009c00282faa5b3055432b8e310cb2168c96c84f9244a4b748e28e2924d2392c95c8e3ea5af196c32b92d6a5bf39042578e42a5b70bd490f52d79c8245546ef52a585ea196c0aa8657092a1264718865d255247f496b8e4f23c24b6410692dd00964b6c95252dd8cae197408f82b91bbd4b6e16983cd0dca495e3f69256a5b3195c32e82b91c1d4b5e33786570cd619642cf85c7082a133a954ce31255238c40aa865b0cae12641e6849509364a5472783630cb2197416982fb0ed21db43fd87ed0efe1b941bf8343065a4b5c02580e911914b5e1068d98a52b0d8c32b86590b3e168c2d2915d89f245728fec65b0cae45548e28e40a2bb0c048ae83848f0319748fe8c568db3003c169834300721b6c36c87ed0ffa1db43c092949c63055471892d580aa013402c865b0cae369c8aa8d96a5a7196c32b8ddb22aa38ba737c65b0cae369c8aa8dd89b4b09ac17a836906c647846d28e5a9bc3196c32b8495093619642cf85a325a648946f04dbd8cb6195c24c83cd1cb236f41f08065012202bc73752d3842a195c32c929d0b3e16941c24e319c624b4613592d09b7b39648f58dbca55704a495552d18cba228a967c26b0cb21974966c53b11914b2624d8384a52b196c32b82fb24d60dfa718c155258a4a5496482130252055432d865700961b943f6876d0dee386c71892cb9c2647ac6d9849900ca0f341f08091015e387a718c2d30cb6195c96540939c6236d40578092a59712641e682faa42b084c094804b0dca1fb43b6865b0cae386c6fa92cb1c2647ac90a8db2a597196c32b82d30a060c0c1e68498a59305549628e26a42b126403283cd24294b16094865b0cae196424a849b258a49942cf8e132592169496087690eda1fec3f6877f0dca0e14025820525354b1632d8657093204a495f92c7258a4b248f583e11bea387c7068db3015e06748e552c99c260da470d52c7840a083c6fb52c58252012c37287ed0eda4b0470992c38cb6195c24c83cd025247ac9558db2a583196c32b8499079a48fc70d52bf8cb6195c24c83cd0252180c2fd8659042a167c2d1851323d6386c6fa929b1b66083c1b092ab80ca48520aad2ab02aa01346d452b59c0a39d430185fb0cb2197472a8517035b140c62a4155a556397c95a81ad255639d41b681290426012c37187fd0e021ccc3ba8e210a7609ac0aa92bd83a6001c0764e4fa38a393a95dc00f00754ade15f8e2c98b7399430185fb0cae197428b920d18b54aae21c81ad1c364aa473286570cba09ac34788ce989b396c33786570cd619742658de309423132950c0291cc71b3c39a41ada56e398c72f92a10cae196432e859f0b8e38d47388e21255608040d680570cae19642d184f9257239549328e05029e47c48df8729065e1fb439a81d2a573015c1b486b8a56f398c73486570cba388495b92ab82524aaa95bce631cbe4abc95ad1c51c8d47be1b091eea55f195c32c85a309f20d8402c820b00961b8c37287fd0fda1c04399876d0e520cc417e8e5524ca38149578e70a567015c0268d9aa54f012c37087fb0efe0e02731c6571cc64a9a958c4a11185369632c86570b3e171c71686710cda19746d24e6388724a8433886570cda196432e8e630b3e171c70d8e2d1b4b36940fe81db10e14a7e1618de29cc74a7c10584390256195c32c8e5b00b20d9402586e10dca1fec3f6877f0eda1ca42cf85a30b4a13e49568e5124ca380c73192af834647c2956c36500b20e1423b8300a5470f340508098a5434a8432b865d25464aae15a8e46a54f10e495352a1a54210e4954c657254f1974952c2b51c7d4a8e1358e20a54309ac947529f8872386a94ec6570cb2167c9328e2b0b8e394a94dce0d0b8e387293bc26b01e936e66db8db91acf0cc494643358dce1f4c3d08e0f1c2637647108e270d1e1214250849f24ed0556229826b0c9a195c32c865d0a7610e421d833118c2073c0e983351ace1a2c1498154a53339d421c8e64a52f384c9329294a4c7498c105820d1c7a499472752639c1e384c9329262a52b386c1b68e26a457498c91552938cae19642cf92650b8e39541b28e52a523391c21c8e3ea51f386c21c8e20a457383c1068e4e82af029c048415582ae)) (q (ReplayFast.packedGroup 6 0x38b40498e0d249a019c71a433f800a38a4094800980123832133c0050cd619b41ba82670bae0d9c1b08e650cae19642cf4267a38a0dd4002866b0cda35942e98db50156196c32b865d04ce48ac36c812900961b943f686f707b216bc6de8c45067e09ac96543d99aca48ac0558375000a19ac33685d304ce1b64094804b0dc61ff439987010dc21fec36583d88db3196c32c8e4f1c1e16bc36c43d99c4e494c1ec4dbd8cb6195c2d7868f1a51099e1ba80050cd619b46b285d30156099a049c65b0cae12641f383cd07c2024a6dcc0051a4134761028d1c9b6b47141ba80050cd619b46b285d30156196c32b82671b6a04a46d08e4f093212542d780bd079a126c8ae4db59aca02ac00283750cd619b42e982670cb636d472785af121136d66b2922b00961b8c3fe87330e021b843fd877f0d9602ac00283750cd619b42e982671b6a09ac1ec4db58cb6195c71385af1a520e14347849b092a388205ec5af0179359600283751a43195c335866d0cb2486a004c00524d2012c37287ed0eda1b8c3fe87010dc21fec36580ab249a03d4004800100ca0bec01392a31b69347602586e50fda1ca437087fb0d9637d40ce8029000605fa36cce3f0a7634821ecc0ab0cb6197407a8c450002001c014821b0395099e32d86570cb219749268e39188631242bf8c44817b196c32b86591a5234842c38d1c800b02ac32d86570cb2085400280bd04ce0f6494b929d0d12393c486858b120d1a2605583d687b3099c17a83691cb60cc48f0426786c60d9c1b08e6524ca394205ec0bd04ce04a496e91c523fa3682133c6570cba0ad413380bd000a0854055929d24c6012c37287ed0dee0dfc6b2833707af196c32e8e30866f196c32b8e27254a383a16bc65b0cae1974135868f1891099e8e280bd01560b5c915804b0dc61ff43ba83370d1202f416b922b009602ac32d865d1c62099a16bc2150cae19642cf85a306624a6c27c8e4123e6082c8fd42678dce1f4c3d086e30ffa1dd4055865b0c9a195c32c865d1c4e358434792d51892349424283d907ae386c13482650a7214cc169833308ae453a05ec0ab0cb6195c32e80bd0252049c8e28da11b6e12641f388c11c7a367c71f80e10db102f68e28005015602f4931804b0dc21b943fd87ed0efe1bdc13382d706fe3596055865b0cae197419f84991c620f3470983e707c236cc70f8065015e024219fc65b0cb219747108e7504d649cc72f42d7a4ca378472a4267800a02f4931804b0dc61ff43ba80ab0cb6193432b86590cba0cfc16b8d651c1e393c1338e3e867f0014055865b0cba499471e8e311c2502f605580bd067e48ac02586e30ffa1dd419b86898dca1fb43b686e30ffa1dd438080ab0cb6195c3448499079a0bec6dc800924ed1a260558e751c4209b472f433f86820cfc72343418cb6195c24c8495079a126c94a433f9c424abc72f40bd815602f4915804b0dc61ff43ba82d7066f383c727826d1c7d0b5e055865b0cae1974460890d0d1e494a05ec375015619bc32d866d017a367c1ad8e3f055b0d0c46940bd8cae19642d184f90156196c32e88c1121a02f4156804a85ab1284480426d85a64a32133c53b24be310c692833705aa0b5c13682670d120cfc1a0914e9b731b943f6876d25813686094812b1c8d07261ba866f0cd604cc25084cb0391343e6ef820b1bb1072632d86570cb2197461e8d0f1a1207241568e0e817b1b943f6876d0dc61ff438091ef05fa02f471f40058cae4884002468d841246f2002c005040e3904055833106ff393c71f865b0cb249bc48343318cae196491e4207815649820aac68f1c41019e0a783311886312407880f503960ccc29b853d0d1a117c034806725150016002815506ce0d841038e6482ab0dfc6fc80050156196c32b8499092a081c1e6849b0422393c954865b0c0617ec32b865905ea055428185170ed2347c68d87fb0afe4b8a1bfc00501560dfc1b38361241a39921bfc129000a02ac32d865709320f34906821100961b8c37287fd0fda1c0439987750eda1bdc0aa837f1b7a47ac9558db924290dfe32d865709320f34055920d0252012c37287ed0eda055437087fb0efe125424d837f1ca20d0c6d0520d8cb6197495f8e3184d62302002c0ab241a38c47238df9025638fc96c82111c9e012c37086e30ff61ff43658775000a497a96cc6570cb2168c27c8e0f04124b62906c36506c2397a718ce310156196c32b92df04224b849068e051c164a96347890ca41b04a402586e30ffa1c0437087fb0d9604a405592a525ca09ac07a800124194b9637387d30f421b8c3fe8775025202ac7138e210d1e121424e8e1b1c3e0ccc185833d1c214b8632d86570cba395472c868f189209ac70952df825202ac32d86570cb2197490f859f0b46169427c92df1c0a37d4105826b0096312437083050ff630d43bf847f07094b7e094820f25b3067c02586e10ff61b2c0148003237d497e9468e0e800b001492f8028a5ab1a3c24352a58dc21fec3658005241b067c0144e318156196c30185fb0cae196417a8363243e084428b8e311c8e37e4727812b0a06012c68f8d1b0dc21b942bf87fb0fda1dfc3b6838508fe0552718c2f5243e08441b1812900961b943f6876d02aa1b943f6876d0dc61ff43ba85fb05ea180c28b8363015638c417e92a5241a140c9468df4a54b) (ReplayFast.packedGroup 6 0x99421d84370d1614e4299914e835b19bc336833105aa48b46e58dcd035a081a16ac65b0cae196416a921f0b460f64182849887b30cc4337865b0cda0d6c9688e3f252239041568d9e868309ac45142d5866219bc32d866d0cb2386c45988ab035b0d6c19688a480cf19bc335806705aa375c0d683d923d60f84064834107ca051c18884c487c3019c16a8dd707b247ac0d683e11c7e4a44727853b0d130c447238ddf0cde196c3358659099639042508d0887c347ac6eb826b07c24b3c72f868f062231321f0d1eb25320c4473a866f0cd60f821ecc1ad07b2162e064809687b317ec30185170cb20f6471f8df91c7a393c281853b12490f662fd86030a2e19bc32d86570cd609ac1ec8e031ca2399462d85030d1e1e0472f849509320f8c242c38f099d0f6613585fb0c06145c337865b0cae19ac32c865d07b2125424c83e3099e121429d8c551c1237ea242c5fb0c06145c32d86590cba382c72c8e770a02310462a832d071230821ecc26b0cae196432e83d90a76318434792b487b317ec30185171cb239d421c83d887c3132c735865b0cba09ac16b8c3d094237b21ecc65b0cba09ac16b921d188106b6002865b0c0617ec32c865d1ae235dc6c08d8d04d614ec621915b23d6145c0d68d7885ab019c00286570cb20b5490f85a323d60f841ec8d6c87c30c141a043d9800a196c32e915b1c6235da1ebc0c906ff10540a343418192027216ac3310cde19ac33682d5245a372c6e68dbf243e47ac10384cb1ba20d6c19684a111a90b5619880670012195c32c921f0b4647ac27c82d51c0a397c6f48e691ce2053c1b081a100b646fa16ac3310cd619bc8f584cb0cba0b54948843904d6396c9588de285ab0cc4335866f23d6132c32d86d904d6390416a8dde866b396c02d8de284cf390402d8dde82af00146b7805b1b05019e004865b0cae386c0ab8e2706da019c133804b066a455419fce1d00a6366219acdc31c36383c710830388724982133ce1b1c4e0db432d86570dca1b9c3f687d30eda1e8418182671c410c0e0028d730192386c713836d1b86383c32d86570d1e10e41818485090e26a41ff83131c3d0c0e71386030bf6384c28b821124e9019e70d81571c4e0db46e180091bb2019c025804f1b310abe062803080cf389c1b6865b0cae1b943f6876d00ce099e8f584991c260f3416982110605019e713836d1bea383c710843900ce0cd20abc0051ae6195c32c81570192487c2d183050131055e1988e1d1b86386c707866f0cb619ac6ec805b257e132c710843905a90026004820b041237e2004c1571c1d00168e280050012371a057c36924ca38f2004c00904cd02ae7168e0d0a7638e2004c005055e02ac1578009015d0cde1c785d6815f4b1c002865b0cae37146e48dc100ae067419b849907ce0f846d78dcf025a02bc8e54337800a370c6e2819d00ae00546e8928100961b943f6872923790bd625883ee855f0024002865b0cae19646e28dcb040a34842d184f91baa4ae4091801522aa36fa004c00904cf00146eb42119c4e140c6fa4009866200146e6800906620014103c66f0cb619b46c8835b055a372a0abc20f1be900260028dc7066200146e6800502ae0024055d2651b91002632c8657066200242d184f90156082c002922d0cde19b432e8dc11b9637541ad8361065a068c45d88e1055e4a0a0abc6590cae0cc4004859f0b4a168c27c80ab041600141b18341002a012c37086e50ff61fb43bf876d255a37420aad1d50d9502ae0028dc2802b04c46e84005a38a02ac00a837f01560f5c00240939bf2393c32d86030bf6196428b8e3d0a06346a002c0ab000a013402c801500aa39bc19b8e2080cf196c30185fb0cae0bd4281851702aa347a00ac01506624acc0024015800a002602c804d1b4d00168e28009000a02ac32d86570cb2197403380152372024c19f815704d6310c624858b07b1055e0049235002b019c004801524ca1a2471e83691c7d00566dc86b90012011c13380230cb6195c68e820724fe37e47238e3d033a126496b915507ce0f841e68db71b0a01940ab86f30ff61b2c012801504213476033800906d238fc6d280088d7300141038e2880cf0024002865b0cae019c8dc8093067e1ae41b68e5f22aa49c41618e3e8d73196c32b8e4f07b339d48aa82c31bd90cfe00482671cd60db472d4093a3d238e2033c0091c1e386c1b592c51c4100268e280ab00ce00241eb837e8013002415f8e0e80cf099c0338009000a024c94286570cb20cfc34485a324ca13e471e86b91c950cfe32b86590b46499427c8e130d723892108c3091c75024e19f826700ce024c108804b0dc21fec3658009040e0f64720433f84ce019c049821100961b943f6872900120cfc68e826b1bf2393c0ce850323e1347605586d98cb61974460433f9bea099c04980670422012c37287ed0e5200240ce82f52432389a049c26700ce002400292db012649a402586e10ff61b2c19f868907b338f46fc819d061248cc71d433f84ce02ac9308e408127383c13380671a3a0022033c129023e4b5c6d04009a38a00140558e290252002471c821300961b8c3fe87010e661dd47168d671c1900260028e290252099c03380092539019e0028e290252358c055865b0c9a195c32c865d258e37dc02586e30dca1ff43f687010e661dd437b833f1c56))) (q (q (ReplayFast.packedGroup 6 0x2400281ad1ad9012e00480050ce217cc32d86070bf619ac336804b015635dc71f8e0f015e38a40ab81b30c8a37bc0fc824703ae061c21c8e47244a393c29d8066830f2ae412a8b1882af062400440af800a06b46bb40ab809604cc00485f30cb617ec32b866b0cda055c0c3826b015e07240d98645256e062c8aa85d7244a0afc32c865d1c6e02ac71c92d30b5631720c5c6070ce217cc123826b057e38d421c818a815f061c1358157009602bc9309225256e197421c8e35244629a20e4c157000a0afc6ba418782ae0afc70641578012055c0c381ad04d6001432c865d1b024b346c64187801200140d68d7282af00240028157035a36020abc00902ae061c0d6c1b50311061e13581868317196c32e8c4704aa2d420c3c0050662360c337866d0cba35a41ad83431175055e004804b000a35cc0da92651c2617cc2fd866b0c0a48a40188db301aa387c32383ef07aa47dc5f140679c9e383c71480051aee19c4335866d0cb206cc2e78e4b1bde07e42d681d71659012e033804b2461019e02583030096019c057c2bf067d019e02586570cb2019c2cf81870cb6195c1c7849480cf3484025c009000a180c2fd804b00ce35dc0da815700ce00240258005015e35da033c04b0012001430185fb00ce36040da815700ce00146c08009009602ba033c04b0012180c2fd8067036a02bc0abc3110a1a062a05ec30507dd02be335866d0b9a06d41154067800a196432e8d8d1ae614ec13588c88097002400286570cb20cc4932859f0b46169427c804b1aee38fc6ef80af1c82099c71e82d305fa1da43fd877f070a0e04251833d1c860c6471d404b8012195c32c80670b4613e42cf85a524ca0cc432d8129017a386c72d83351ca2082c1b1804b0dc21b943fd87ed0efe1db41c2926b060102f609480090cae19642d184f90b3e16949328331017a06d411281ad02ae07246f280531b2d0726198805b009e369a0abc26b041607540ab81290b4a012c37086e30ff61ff43bf87010e66073c9238007000603d419680150702369a0d6c1571bb23874709805b05a60bf43b487fb0efe0e141c084a3067a387c18c8e1082af0da41b08e52817b00146b981571b0635e4105836105a647ea033c0091b42019c71f8e0f1bbe391c1b58439017a393c915853b042238f413687750ffa1b8c025804f1b3d02f6723836b000a35dc0da8ddf0662499472082671c7a0724250804b0dce1f4c3d0848307b60f446db8e43019a00c2033c0670582378a033c06724ce10e405e82d7058237b205ec2c11bb1019e6d080090be6196c2fd866b0cba0cc403380bd035a06d4112822b03aa16943228269040e016c6ec8de904d610e4623825d150109a61608de4840f012c37187fd0e661c0437087fb0efe499c21c820723ce3762103c26b248e001c07a41ad8416343c7108e1d0872072205ec3692525019e0028d7304d6019a004c0bd001248ba05ec009000a196c32b866b0cda06b46bb8e3f1bf238a410183f1026609a47279235040e455496b85d300ba16bc05e82ad0dc21b943fd87ed0efe1bdc1ec80a1019249246db40bd9c9e37e430185fb024e36dc8f585171c7a02f428180e90f0109a66fc8e290406196c30185fb0cae19ac3368659040e45541c181271b6e47ac13443838cb6195c24a849b02664b5c02e8361055a1b843fd877f07c20e0c1a18d9e840f38a46fc8e470872081c2fd8439000a35dc2f9865b0cd60c6c72186471c9618fc5f842079c8e36840028d770406390410386e30dca1ff43f687010dee0f5c6db806501de023c07b843b8142050a1ebc66f0cd6032404e814707ae13121f8c1ad001248c21f0c5b51c950f66964814686db10ec21b914e867f02ac5d44303a53e38b20d6c009035a4ada103c05d06ca012a0d6c009035a0c0c15f865b0cae45541034303857e002494442d58dce012a103c3031c69061e338866f0cda07f408c818704d6081c16a8439058637a216ac65b0cba2b9416181db1b2d081e32d865d1bb6366c71a80fb0872283a0d6c009040e06b2156c361242509a62eb85130b35081e32d865709320f3424a849b08ea4b1c338866f0cda196432e81fd06b6081c13582691c5e369c0ed8aeb15ca0cb4570426982520d841348d9b00ba012c95586e51b1e1fb4920920484d30d84094805306860fc2103c65b0cae12641e692c7025238346cc8e1d00a20d8402592c30dca384c3f69240835b19c4337865b0cda19740fe835b035a09ac13482071c5e39a40ed843915c909a61818da8840f196c32e834315c2307c0ed84391c6906b632d8d991c42387421c82ac830f49f47064093885a133a033c66b0cde132c002865b0cba456c6c38d831ade128461e4015a3fe00ea004c6030bf6196432e8009002a375c09481271b4238fc6fc8e0f1c9e36dc8f5853b0a2e38f4049850301d2315200ac1871b8e04b400a80671b5d061e09481271b4236dc033d1eb243d00260048067035a375c10392d11c7e37e47278db70a76061a108c0051aee4a44344418780ca053c32d86570cb22fb49488499079a025437c87d30e56061c27e8e4a840f06b46eb80670012001432d86571ae6383c70d8db31c4e0db4103821109320f349558311067d084632d86571c424a3c95242079c4e358432d86030bf6193432b86590cba384c28b8211174e2fac6088c0b04d2) (ReplayFast.packedGroup 6 0x175a403c5590dc920163ff8fb4900715a434248019eda1ffe34691cd0d4d1ff63ca843c800700dc00181cc8ff7019408f87f58dae1fae05187f901d911e63ca8479087908860e68e630049002e00582208f9f15ac0fe47ad803205346f34221859240ba005cf3903b6014400587f503261f347ca80ff002e00dc36d91e5245200c47de80a10d4d002e79c805103b6002c7ca80ff002e00dc36d86cf04423b1405b802484433ce47ca801700a203fc01b86db23ca088405080c904b31a9c7de42218286051c236811b0cee0a7414f878f10da221412c881e80173ce4028800b1d8a003c11080a101861fac7de422180a2076c1104743824e46ec1b28367214a1b0e854869d056d0886007814301ee00dc3d686da801701440ed8201019e429c0a1814701ee1d0c8ea8731039a002c00180370dbe1b0c11085b521420c6c25a83112146429484e836f07a20bea3a1c0510dae1d0c01b8221003616d43e747f984c60ac23fac1a91d891fb609587748fd700948e486a68fd31aa48af47e78d5a18d4246854c8fc71a1c2c790a88fbf1abc8b047d5829a08fc0e681650fa71c8439a47cfa1360c5c85047cd819e00c23e3c0ff0f6d1f16373876d09491f0e3a786e68f83485c34647bd83aa05ca3dbc06107c11ed68fa82fc8f5f0ec44ae47ad8d9e00a2299c20b0a650e7e327920a873b0e741cf47a586c645a21f0c20b07c11e8e1b591ec8ddb018437647a18c9e4822090c61922e1012e090804a8f3b082490147918c9e46d23c7c61922c5151632885448a8319442a0453f8ca214fa21ec653087913a630984e88f1b0dec89b42418c2e09021dbc615076d0eee30a83ba877318541dc43b58c2a0ed2348c64f0d2109be32a826e8883194c220443f8ca610fa3c2c653228109d632a827484e7195413942718caa09c21d9c61507651a4e32786928d2f193c34b4783851644c2275c61309d5139630984e489cf184c27345f38c3217ca108c65704211e063fa87e68efb1fd43e0477b8fea1e3a3bcc7f50f691b9640186e48e7b200c39e470d90061c3235dc7ed0d751c863f687208ddf1fb437747758ff64a1a3b0c7fb0f9d1d7e3b0875e8eb31d843ac474b8ec21d2a3a0c7610e811c4e3b087128edb1ebc3d647698f5e1e723b2c7af0f211d6e3d7878c8e9f1ebc3be47118f5e1c423a3c7df0f991cfe3ef877a8e731f7c3db46c1901e1b02399c80f0f8d1cb640787bc87431d6c1d047298eb61f52391c75b0f891c7e3ad87a48e371d6c3c147058f461f0a380c7a30e451bfe3e9874e8df31f4c38d42358ffa08d235cc7fd0d711bde3fe87648de71ff438f4669901619a2373c8090cd11b9640086688dc71ffc33446e1900e19a236cc8050cd117c63f585f08d8b1fa42f846c18fc617c21d0c785074108d63a38234801b1b1400646bd8d82003235dc6bd00191ae635d800c8d4f01948ec466d823e19b2352c65324891a5632786948d4718bc3fc46a1852a468234fc65723611a3e14a91948d1718648c4468989624612325c6190c95191630c916689e3186c278424b8c3e092a126c61f0499180e32b86a68ba7195c350454d8cae1a7a2a5c6570d450f1630e83c48a9319642a544458cb61112223c65b088d110e32d844289df186c27744f78c3613da279c61b09e513d630d84f4879718741e543c78c3a0f1a1e1c61d07850f2630e83c88a8f19642a445178cb21532224c6590a8d092630f8248849f187c12742478c3e091a1c1c6190c8909f632e827c84f3197413c42778cba09da19fc65b08910cd631791a68663187c8bc42d7800a3602103c0051af108160028d76835b00146c5419d8d5a1a1208ac335022a42440ce838321b5067685f814f2012436c101866f1f3a3d3402881db002e03fc6f34115866a045430181ad05ae081c198820504d6053c0e9833f033a145a19fc2051d5e174c7414207840a4214762902f1e7209ac02b80fb001e076c19f41ad840e06b2302c1bd02e5081e3378205040e3ddc7fa8ea51e4200440a78057033a076c95081cc840f19bc102812904d6081c0a781d30e6a1fb430246719d1a03fc74142079e723e540ed806101fe073c10380ec8cdf030c04b4603a002422485a826b041e053c301466d80c203e4076466b86de49ea326c7df0e7d180e0e987350fda180a323c0570c87473c39a4605840a180e394818b2379061e02b920e822b0cd42c5818682270454341811286070d941b783028be7106c31886428ba701440ed80fb0a6514e629c80fb01f23c3229ccf2d01fe3e22299c26b03a61ce43d186df07c2000401b45178e6a1fb4394820523790fc60e687390f461b7c8ed803687c304a4135826984d203b21ebc71b0e2e1f4c3fe87370e024af219fcdbb039d0cd619a909121b60cfc85f43838592410219fc14f04063d34156c1db039a1cd43f6872905590cd615f9001211242d47e3812904d60194107814f03a61cd439c87ed0f461bdc383826d01da028409a80f7028640e2198c2c320690c0e8658311219d0b5e1618fe6855b066c8de426d82524922134c20703a5099e24a8497074e111a108c5950d561a92103d2430e09062e0cd818a8393049c8e541ad857e42d20c5c19f1db9061e15f82c12071055e23f8b0a815f1d6c3bc40ab87160d52051c7fb0dfd019e0068db10e59012e02f80a3011d0026025922f0096)) (q (ReplayFast.packedGroup 6 0x9ac09487c701da0534381870720b61bbc92c807b039e08e43de4d67853e1fd62b881fe8dbb069c853425983ea07cc2a4860b09b609240bc402d9fea4214016902f1e72002c36e825920b606dc07d87f51a4320d4432807f02e605e40fa8d648feb40bc79c8ff501f6044c41a466da4ba00da12cc04f01f600640ef87ad006e19b436d8f9523ca031412c46dda05e3ce40278ff501f6047c8c3905b029a00640ef90a7006e1b6c36e87210df2059c09f84e321360c6418b87f48cdb0534030801d047e017437586f101461c0433681c102c91fd685084a321451f4e0a681cd0fa6059a3eac5a10b3e0bee26e85488317103c1d191ae822b0b3417d402d801642147fa802d1e72045406a80c9019e428c7de8f950316010402990a103a2416c0db82250456429c0fa85c70b9618fc302c54722c224ba0e8c0170fa9062e07f801700ca428c0c5820d2152074482d81b70456171485391610c7e21a20e8c01703be359a0c5c065024e1eb482d81b7044a07543fa8036822b461c0a1905b01ee053400c81df022a010402981cd21421cd418b87212136059c27190a6822b077c00c814d006e1b5c39887f903a100b68428ff5001642441358f39005a416c0db87cd1f2a03fc53489c1053209e2016c12904d6082c0a6801903be074c39a92010e42059c85384e321360c3418b909d2142014c1b1924e8017002c800802d022a3b7405d80ad016e40e40c58fc6822b42246b89089022a010c6b790b4822b028484490b5029e082408a9039023e02fc05490e91f8e495404c90eb07ca43b4872850106de46fa08ad089022a1812394c7290e5d062e3378f9a822b082409380b121d21a3418d83132386439c92890e4805b002c84481151dba062c85a802d009a3d1a016c02d0e2f1b2c335c7250d19045600590891ae2002c3359039211242d408a87170086016c6904717a112400481c811f1e8e03ec104814f21da1c5c872850123e246fc393837106de480487790eb03a61a7413182b48e2f0c44189830d21ce43a487184a30692006c09f80391cae1c5a335c00b211219ac6b8c1a121d935be7a380531a43439c18b8d2121c51f560ef87d49a43082418890ed1a364392335c00b216a422480087ff0c0b162c7e341e981fe1eb202ec01d047e01ea005c00b040601747fe819b03d202843028ed700ae030405690d11f863cfc04c9255001e0f9486990cb025619aa302c0a10c0a40d40548d6e8c0b18147fe8d21024e35c2690cf3f1a4235c66b88fc29ad335a48aa4d71814219bc04e8f9701720dfc8684d21840602c486883192192435418d8313219e432c1a48d2083d301740f482c9206907a602e81e90c0b014479f41e9801601740cd8ffd040607a476b81c91f863cfc00780250d9a395c8e38d7101863e5c03080ff00f600dc11c823f03aa18148304d7183363b5c10181c91adf025c7e14d6d8a0243526b4c46704cd359626d854883d301747fe81e9024e35926b3c23f006e01ec37786da83d3017479f800b1ffa045415188230192033c7e181e91f2d35962c58fc29ac7137428942ad8c7e20ca100c5650a9107a600b80ff00c2066c70a8e1904061a9c37a86fb1cae471c8eb91c3006e01ec03e80ef01da05fc0c290d503d208ec1cb826f02a613fc100405d8016053c10182ad00ba3c82690c5b506c64a9a3d6c1df0f5931361a4803880173fd4005908487e30fc40164719893e0f4c09f87190121191e280879c84031d642f8405d859201720c3c54909b605ea02ec00b0336002c0a7820100ba015c0c38f2d03b6003c0e687350d9e1dcc01243f18d9608860a78646830f017402b800b029e08040c383f10142030c5d481db001e08821f8c14f07e23134056866f1e2931360a783f105f319bc5d4418780ba002c0a78201189a028417c81db1e1a061c68ec6cb0e4a05fa17cc0a105f10fc602b820103b6003c1f84c55816e3c32626cc2102291dce05080ad18a9191e39882ff8ff2074a17cc14f0402191c0e6405d8016053c100811505f2017468e8f2c80bb080417f804300ba01447418f5b062e3d5c7b08311237a3d643978501059a1dcc17e42ff829e080417f8d1d1d050bfe05082011ac6348418b831b062231340ed8f611eae3d747ac91bd059a02c4280872f1e2a1dcc17f80989ac702840a78201189a076c7b085b5237a1c9c39792010e361c8c0e9826304be051c296849b09fa0e147b183651ebe358634e82b49a43053c1008f5b1a3b076c4074d1b859a14043da91f085ff0f3417f4d0f824e02c4346905123860c4c374836320991f063e087349a1302e49088ef298b704ac77a4c4d829e0804407c1cd0e6a485c0bf42f980160be40288f2d189a3a0a3e7c7ff1fb10be6005814f0402045417c8f2d1d5e076c0e692590dbe1f3c40787ff18ab025c7da47cf9e5a14e40fd8f8885f3053c10087cf1d06076c3ce81cd09f21cd492c91e50dbe31043378e99024e019404886e9079a0be41838eea98833a0c33881fb1d192d463af86688f9f2d440678c41021e1f3c0ed8c4d8b162ea23e7c81f0f9e20ba620c0cf02852d465a88c219502050a5a8c0c91752076c5a84ba98ffe3c525a8c14f0402073492c86df0ffe3db478a8b19802e03fc01b4a81828e11b44aec11b05320ac20fdc017006d07de0fd868103ed203e062880490170bb427748098716) (q (ReplayFast.packedGroup 6 0x40b411c801903be088438e8164808b07ec10486cf0f5a1d0c3de81930412053c02286a68f7b06847ef4793844a08ac15a81f509411d8626d84ee8e871ba439bc1b7230e20d469081128dd31ffc7dd46cf81f63ed43ff866b8342414a0fdc20903f603248b7814701ee0adc3d686ad230e02643c78415210220cc31f907c83f708240a781fb03261f3411281d5039a1cd492c91e50dbe2c64205c6a71ed907ee10482210dae0f5c3d681871f7606dc3e682251eda07540fd43d781ee03fc0a180cf100103361eb82ff019a102c299c097018a044c017883489db1594250c5950a8d102e796820901ee14e4062808901320eac1e6840f02763d741108793081511e692e81cc87af2ea417fc1a11ec1033606680c9028e026420a8f610c960ab47ae41e38412053c374925905fd066611086ea830f08240a7812702eb0194078c7f904d1033678a8209029e2ea43538193008b1bd4112920103aa0732016c003001600b480480451d4901a6104814f03be073439a92170d1a06648104045808a0b047f340458412053c79080691f5e03248c38ff103be0112034c209029e04b40348f770f9a064c0db868d1fe21c9c0ef9201039901a602f808f0df6470c346804783424082022c195101d00b60018209029e002c02386cf008a1c640668d7b1afe3b84757826b07c214cc01683d703a6000403481e103c61b5c09f8737240200e422b91dd249e1b8c23c80f0819b08243d684a120e206dc8c38387055e03340899107039e08247ce8061002e1eb483889cf04b205d433586ea82eb01ec03e82390762061c0ba84ed21e9128610487ad029e1f1c92d83d9094203148c382c120591c66104814f01ee03ec29c8eaf208209ac0e9873523ca1c841368fb5018a0abc8c38087032640b411c801903be0592367c14f0b1e1b3c77087c724b63a34369c66f1d311b3e10487ad0d9e41c40db9229070d1b3e104814f04d61f1c92d81d30e6a485c2c581c08b1f08240a780f701fe14bc770867104d6074c39a91e504da3a6406181428a5f14bc7ce87cd03261ffc8b78fca8a5f08240a7826b03a61cd48f2921704da45bc0e0cf6d03821f32023c0471e9a0b047964387870e3f2a250c2c11f110f661608fb4808f3a0c0238f4d24b6162c78a43878ffe073e0d09108808f000c02381cf06ef3b841608eae839f08240a78f4d0a7209ac0e9873523ca485c1368f15055e07060c9868c808f03dc74180030412053c7a6826b03a61cd48f2826d22de3c52022c129023e4102001c00b1fea42140018ec51e72073c1c38045205e011c10690a9023e01340078e011bfa009c36586cd0da2028c72b86f9006e00e409f81d503c2078c0e08457045203b407886e30b8e01a43ca90a1094210f2023d08500163fd40018ec51e72073c1c3804d008a40bc08f800f1c0237f43f186cb0d9a1b4436987751cae1be43828037007204fc0ea81e103c6115c1bb822504521b9437090a1032616942e387a90e7e172485390a90696151c425882f06e6044c04084a511da100c170852e808b002c7fa908500063b1479c81cf070e013400780470b1e0114024820d2152009c36586cd0daa028c72b871b006e07540e0822901da16942e3806521423ef406183d88b1f002c84280031e72073c0238ff51d8a0e1c026800f1c0637fc3678111021e009c3668e57006e075411282290326163c85086898b961724342458f9fea1d0c3378fbc808f3fd47628387009a003c7ca80610e323fd47628f9500c21ef41c3804d001e380c3d687e30d961b3436986d50ec2395c8e387050e3600dc01c807d03aa07840f182250452064c2d290a70ff642842e390a90d12011c095858f214a1a1c25a8d688d13028c7ca80610eea03bc1b98371086a429484e84b50d12051c8bf80da8ff7116c0268e011bfa1d0c1a48fbd0ff6011c1c2849b028e032c85184030db214bc296877909a613a23fdc0a30eea03b41b3836504c642a46b090a48fc7013400780268f7b0e1c026800f0d9e1c6602280270d961b340518e5701da070401b46cf828a0e1c026800f004e1b3472b803703aa089411481930d9e0e3c85046cfa14e05140a187431f7a032c851864b0fc50e1e026800f01ee03ec07f902f1f2a05140a180d10186428c7de812700ca009c36586cf23be02441e982b7214a1a7425a90a921420d9c10686be839f000c7628f39009a003c8428ff52122073c01686cb004d073e7fa908500063b1479c804d001e002c01380fb205e03dc848812904d6082c02686cb0daa1cc43ba871b039e075401a82290b4a0e1c85085c721520dcc38390a4870f0e1c24d81448e0f12d40a246dd88de1a12016c26b0416028c398802d000e074a361c1bb044900b6135812901d9000e8428ff5001600b479c8707205e047c07d804f0582424436e905b230e1ef406280d31f7a428c0328719214a000c10686c28fc718fc4274003809e047c07d82c121221b7482d9187018a3ef403280d321461fec0c9925d006e000c00d873521364794186809107aa42723dec00b005a3ce47fa8707205e03ec0c9804f1f2a19b603080170cda1b6c377825100f51c1e79c8193210a1f347ca8061002e03fc3839091044a08ac0ea85a524523ef409387bd0db61c0c3e8803701da0104021805304c6428415a85c70fc51ef68f286a68e0f03fc00b80610416) (ReplayFast.packedGroup 6 0x190c00b80cf230e0c5c18890612192432c86a814b0a020b343da8180802f000c00080071e7e190c7fe803f00163e5c07f8017008e41840db80690449011e030805d0fd61baa00bc0071ffa3cfc7cb80ff002e000402990cf0082000c00580471f8645bc0648147230e0c5c23684bf20c2432408d90d1079608fc14e87ae808f42fc030826d0dea1bec8e391c300f605fc11c814b20c206dc0fd8172800f0004003804d1e420004003804d00aa01040018f2d008e067c17c4047808e068c7b040479e1a00f47a6801104421b2c015403d833e00e2003c001007e0104001800b000e3a947908053009e406c7f38047007a3ddc067831b028e407432582ad204100f60e8868d1fe21cac0db917b24523ebc02f808e800f0004001800b000e00f403e80cd007a01f4741804f1d5e1ffc369407d80fa064c3e6815280fb03bc062807c81e3022c238811881df033c8c3814301ee061c2c5804117521ba47ef80530032077c3e787d3062e138c7eb403d829e00fc020803d1d1a19c4078403d808200f429c813f02a61cdc0b3804f01de3cca0b3cf2d03a240b20a9c66b009e0bfa0a8c151009e016c7ad41519e5a014c827407d9752013c402403d807a0324540916e807b053c0208151032608940ea81cd0e6a496437791e50dbe102c030815300a603fc00b818700fa1aec01e8fd905b60c5c7eb41538d4e3c520a8c14f007e01045d483d7030e3db40e880611f7609a40db82630f262192077c19900b9030e18d80d8800f030c0778007000600041bb804300820544820805b220a073c18b9109062243d468d90fa82a3053c020826b24b6074c39a92170d1a064c15783d8818703bc003800b0006000402081510cde030a0a8c041019e1f348c3819302a23d34838910900a600640ef87d3220a138c18b90f482a301ac0a7826b24b6074c09cc735242e19bc0e040ef800e01ac0018001001603bc38c81391e5903be07b858f0a5e3a0a003c003029e0004020800701de04fc03083e11e9a013c820413f9f12013c78640ef8006053c00580010082001c07980ef0192461c08f80a300c20f840ca9070823f00e47ce8f4d03a241c201cc14f007103be077838681e73b843db8e8c81df053c92d8478800f001c29c40a3832a3e42003c0070326163c05192291d05028e0a78f4d01463c52061c14f1dc23a64051c26b04da48e40e940078146053c01c80068147012407b858f22de2ea2024c14f1dc200e613587c103a5001e7ce80f920810006001800b042a000470b8e1b1c3238547fe8049000e067c0518f9701863cfc00780250d961b3436891df1cae1be4353803700723f0c2b180ef02b21b3c81a811f027e0b1c22b914881df000400580030092001c0cf8f3f001e009406186cd1cae00dc0ea80230d85030e0518f97033e3ff407b8f3f001e03ec01290350d96050c8ef80c30da9028e0cf82a31ffa08540308011004a1b2c36680a31cae471c077805d00f601f411e823b1e7e00dc01c856308b607ac39d87510f2a09bc07680f302560e5c21e40ef81fe3cfa003c04900023ff4001800b21aa42fc107819f02ce07247e181291c2a08540a88f971e7e003c01286cb0d9a028c3928e5702fe001c0a9803701da03bc01c82652295054e07d866f20690546107819f02ce04a470a8e19042a018400880250d961b3405187251cae471c0bf818502a6054427f8f3f01fe00e407680ef006e01f42b18265072e07ac3a085f082cf052c68e819680930004001800b0c863b5c7fe8f3f00920894115857102ce19b40ff91871a42461c7fe8f3f02ce07547cb8259002e273c01b81130db603248f286d58d4e3f0a336c5710cee0a7c14d89cf137e09542a489d1070317f41c1416781fe03ec7cb87cd206901260db906121aa01247e181671f2e0316062809682cf00640a5823f01fe017437887010e0a05940b481d509c608a486485a506320c3486890cb0c7e14042964049836e418400c814b21aa1a9c37a86fb0dfa1bcc8e1871b02fe060c024850121960c44867830d2192138c1a48167070207542d282288c87068486a41fba30e06dc067806984b229e202ec06100b90006001800100d2067c0fd43f186ce3d8a0fdc20907e101a600081fb0006067c0348f208c0b18d4356848d0a9507ee0008003033e07ea2e5c6d50e360e12299cf330f8e3e4223ccf150f8e3db20fdc003000208240a7864303a609ac7a68069801e1c5c0124045845215bc2e28684805b15a42a440018006002c01680011d4a011c7908209029e1a3403487271fe248040db8478800301142998eaf023e053c10481fb1d323a0c07d80971dee000411082290e2a19b409f80c71de618fc2518ef10b92171c2e58604800303ec08f8209029e075411082b10dae098c01b800104d114ce02280cd008a3bdc022874302563bd410481fb1d32088436b85331d061eb475d8d7d05ae16342d2822903aa1b3c620458d84120adc343869d1df213f42c6872923e11d0e104804503f63a640a785331d061eb475d8d7d05ae19b4367c0c3028e050c41782b708da043c356868503ea1594114466d9d1a03c603080f08a6703dc0a180c30ce107ee3ff80cd83423bda022c0cd03f60114367853303260abc089819304121eb4336822504b2212a336c1930cda3e42367c209029e03dc07d8539055e03140c981b7010e))))) (q (q (q (ReplayFast.packedGroup 6 0x61e26d8448830b0aa41394183854609da0c0c465088505fe38886e682eb00bc1924169883a0fb20b3c2ef2315055634086770b99054e3c583b4818b113c0624151884213120a5c309078504e63a8870a826335ac320412d884a469a092c085049d047e3f987ca82130a34079c13b021103be26a8544819302141e240c5872e1102051c6350c050256340868306a9023e232844680fb023c093807c811f023c7d6812f2019023e096812902623ec203ec12b02523f42034ce570ed5019e16982fd02aa00a202ac3db0f4645f404a40498c3e186c0bc40478b8e1672021c57706b9010626e859e807f10b401dc4cd0cea131a00ec64b0289002e1d384610912110a003c05300360d2401d40038ace3592000c00b0002001c84280031dae02840cf80c1015a43447e1809924aa0f341f290d321960dbc79f800f009a00a436591d51ada0c02001c0a1230e41840a58003206a02fc054819521a23f0c92a90d321aa0c6418983032192432c28082cd05fa1dc48e18182800702848c3906102963ff40ca80031f2e3cfc00c90d5003a19bc7e1403d8d5a03ba00ec0650162434418c83132192432c28082cd00ce060a001c0a1230e418403080b9003a08fc86883192192461c83090d50626138c00190ca800f000401e800700aa01640268f2d1eb6028406092111eb9001e01f803d0082001c757804f1d05001e01e80070002028400591870062064c188831b024a013c05f8f5c808300fc0a8803c807f00f4020803f1d4a03247908053203500fe02080010142051c01f80c9097e3bcc05886d2807f002c00080070082011c050814702860adc356811101e600fa020c00704120004050800b00823a947bb918700d1010600380010142002c0208c2100fa08240508049230e047c02180c5014501f60509210808300f4003800100160104029807d1d060284104814f230e3c3479980b9003a08fc0ca8f5d04420c6438e8f5702d2138c7b0407d807a002c00080070082014c10480a10092461c7998195023d00fe01e8151011e00f401f80070412053c00080a10016011c0a180f702ea01f2047c03d000e0004005804100a63c540528f0c80fb3f640298f14808f0284024918702861f3407b8193011e01f201ec03d008e000405d877280bb141c284860e807b011c000803d016e3ddc056866f1f5d00f60058047000e0004050803d00ba051c25f80ad0cde03047ed405d801600040038047007a028409c8147015a19bc0608fdb096201747ee812b03c504e609c80ad0cde3f2a09cc19f007100f610480a1007a050c0a3846d18aa046c007829f044a064c1109278807b082401e80b71f3901767ec83651fb9011e000804700ba04e4757413f88e21a1209cc0a10152025c74c405d800e0004005805d02723f9c18d80bf203904e60509187041200c40c983110636049405f813901f63d72092cf2d205a414c82681df0c8d01760038209029e00040508031032601747f3901b204202fc054901d1f5e0c4c80a92550a020d8c80f8125237d0176005800100ba001a09ccf5d0f5a41f201cc2090071017605080310326461c04b820900ba04e40548f150f5a3eea09cc05d015203ec78a405d8412413c6878fb4808f001c10480010142002c02e804701920b5c6be8143028e03dc0878e8309861eb42e48ebb03ea08a2064c0010142002c8c3831b0286043c0508147071e192c11481ff0ad6097c49740478142011c6848e8c808f011c7bb831b01724072023c0a1230e050c0238147097a2572062c0b9220d0176005800704120004050805d018a0b5c7528d7d1de2050c0a380f70222043c74187ad1d76012415b86ad0d0a07d41128229032616942e08ef71df20d9c0f1858d18b50126104825b0091031600382090002028400591870f9a064c0628ff120423c8400c81df0fa61e74271850120260c3480a40c580161f340c980010142461c0038209028603dc088810f011e01f415b81470d5a126c06287ad20f603247dd80f3813203be20a80cd891a1312064c1270162078c83e8365096241fa062c20904421dfc8e2814f1eb6368c34291bd0e4e48040e681d5045216942e083f10709023e0358209029e09ac1f081d300ca04e203ec2091e9a41c4884801903be1f4c3ce84e30a0243d418690fa80bb002c003814f00020284020805d1d4a3a3405c8ef3028603dc079814709623bd4095836503c501760058001000e0824050918700ba3ddc034cff1032a0744790405d801600040509187000e10ec02382b7028e1ab4236811b0d020a7c14e82290b9a1654129889a808f082408f80a300863d340f490708087053c0ca8532808308240508ef11f52461c83d819503a23d6a003c001000e3b1402080bb205d010600080a1000e3b1406090a3015a3ef41bf8098806f082c8e940078002001c01b902f00b6428418d80bf214500de003804100160004050918720b600dc7ca87cd03263ce485380530032077c85087d3062e138c84d4037800e00040508f3900a642840a384bf0172428a003c0010142001c81780a9012e3ef200bc29d048d001e0058001014200c40c9918720b6053479c801903be050c07b80370db61c84129816480070b340b487010d790006000800700063b5c0268f3e8007001c0008003206a013c79f4003800e000402180410006002c79f8053219e) (ReplayFast.packedGroup 6 0x77c83b47d383be075c7a247cf9e62076c834438d871a0d6a3e5c4d509cd1f1e0e384a08f83122c22244a189421f0407d80ff1f011f062508f0301f23c9a3dec65705730ae4004472d81ce00d43968f1d03ae3c6a3bfc5570ac21dfa3dbc32d08791ed620287af872e0ed2085c46302151eb63d687af104201dc41447af80e601c444747ad903620e403a88408f3b1954156475589aa071c196854481e303c4089472d9e323fb40ed8fee82170e942234025801e0092065c7550216032c45182b10e591cde14d87368e5b025c04f88b7083e09cc33a86b10df6051439688aa8eab042c4518097013e0cbc45b841f0d5209ca375c6e10d8e16da1f3c57103f909d62ab81c704ea15043a3875487c71f74370420f883e09ca085c0cb1146027c08586eb1076083c1f383e301ce0cbc3b988aa87c7027c41d82a3089619d4308832f0c6a18142a585d307c615ec11481450f3a11bc380900305863fa23cec8ad050e195445288b510de08741bd879c8f571b8439c84e489433c6c7f181031ee10f9e10788a3013e032c08586eb10760a8c33f832f0ee6181425088ab028a22b407383e68f4b1d1c2a043e790de22cc09d81c71fc5083e37588a3041e0cbe15488b8841f042c33f868303fa1eac11181890b4a075404f88a301961bac41d82a30cea0f3431a87730c0a152c2e984a1115605141f383e30b8e039c45988ad0f5a0cbc19688a508de1c047fb8fe9202e3c8c812820f0246013c3d280148f5b40747f384a32035019e1b480668f57042c33f868303fe07f4115816b0e091e8e406869284df1954142826e8f3b1e4c37086c70b751e4e2a8855b0ab21dfe46d800311ad1dce1d3848f067d1dc63a1892d0aba22023a1c5510aae220a38dc71b0ab2154c496471b923a154448f46eb82161a0c33f870504ba215c375871b10de1cde0b581fe8dd7228c08582b1019620ec382828708961a0c3088655013e1b9c33487590dd61ba41248145045e002c13880e711551bae3b4875b1146042c15880cb10761c142258097013e01ac33780c70106229c375800b08d622ac45280e7072e031439b8f1e8dd71c04456813b20891ba637486ea8e6f0d141dc472d907622b4073813b1fc9095e444825710ad042e04b810b083a027a085c09f0df6042c45547299f3e03fc7a746e98dd23e1407f8f2a8217027c08581a30196228c158883b01ce1ca430288b90552402c395c63f201d1ca60a287288dd71bac7f2472990761c040738f791fd2040c791410b8562042a390c48d0991042e08587290cee1c8404b47298e3621bc14d87048e37155c2b087291165042e38d867302151c6e00480cb0e36025c342854f0e431c8404187048e43027c37d88ab0cde01ac30880cb1146195441d88a7050e114c07383970dce1c443b48107087e04ec23a84c911591c6e30f861d0119042e04f86fb021622ac06588a3013e20ec45680e70c0a1acc3ea88b9116a151c15488b30afe4042085c0970cde027c37d80cb1146042c041883b114e22ac073840302763fa238cd00b208a03ec7a746fb874e111a085c889013e032c04683a3088e0f0c03588a311561844226810a804f003c013924b2575042e11882830caa20ec07382eb05de2294457855f0dce1b6438886b70216090401a815903fe21ba065c8a3012e027c06586fb0e420ac438c86750cee1c6a394c003115d1c9e46a840311a11c96472840312011c8633f86810e370464337811a8e3300248cd87050c3e0a7403f82490d0a1c5c305847308ce152445388ad114a22ac4598403065a4344883826b20391c5e236871582820462382c25511111c064568403114d1bee04b80cb013e1c0433b86fa8e03025c065809f0e0a19bc380811a8e0b025c065809f02321c0633a86fb84e622da364c6c90769032e06380cb02251be636386e082a7054c36c46f1855a0eca377c6110c821fc43d986e50bce139a375cf7302063c7a374c0f901f63c1a36fc0ff1e5d1b6e23d88c08dab193c2ab85870dca2044367426f8aae071c371875104dd1b4e03291e28d9f189c34941a983523b7c0cf908a835306ac0cd81a91d991b0e2ac8508819311b420683a301911af626a84e88d730d0c19e8f088d1b16e436387f68ce348ec21f466d8a160642335c76d0dcd191e2b484488c87119c08d45f18d721b32113c1b5044d17263b488170f361d1c2bf853f0bc21a422c7c1c70afe431a263c47302390b1e16384c68b1b32fc348458b885e192a299c28d141514be33383f70f55142626984e689ff0e541fb83b4899b141439687b088770e5421d44c78cce0fdc25ec47f0d2a121625384798eda205a21dc3f70d2a0ed4205c78b10250fc603f824887cb020c12443e188d20f0a1ecc6af07050f5e1d38442870f15fc349438589de0b641d9437f87860dde30484ee86df0e948d74355874a0f0a0c2c28103090c0e2b2868486031de43e542ff8d5e1a1217cc56d0bad0b5e37086c70b790b363b185fd09e10abe30584f4855b1d6c37342738c621d8a136c463074a0f12134c159049d099623f86950582129a12cc237230108fe3c487b309ca17ac1d9423d874a0f2211dc237049108860b7824a83f70bbc0f4c3a3078d078e0b781be83a70bbc1e541d18d661a120e7c6b30909073601780de83831b843a3854483470e8c1e2419988420f0a0cbc1710661)) (q (ReplayFast.packedGroup 6 0x1de46f14c91992215842af8af899232c8c2b18c90943f155c2aa8af6943b287c7848a1d08ae28b2784c45908be31aa50fc45b08aa117450f4f07946a117c6394ef997a63bce12a8b3c9de30dd41a64ee184aa281276fc51b1b193b762aa855319293b362bd91969d771d6c1dd4eaf84aa2d22752cf7b1f1a03ec7894e3f8aaa38fa74cc2230bad36de23f8db709fd0ab615683ba9d1f11fc62d4e8d8736453a743c629073d3a1632884d50aa63a0e8b984e69b33194426a85531b3139de09d81351355047e6be811f1cb539d6240843c9ce31de435e4e6f8c5212041cf4e6b88f21292734c5e32331399609d89449cc7129c8c6864099c311fc6704b8d8c22184c5c64e5f8c321ac434240ef8aa603ba6c7c6ad1b1d38160ca85048bbb0ee42edc75b0f71151670285db0bba15146cb84409c0b1b8c0e087951c092d8e5b08b6316cd396e28f8d8c9cb318dc2864e578c1217f41f44e5585da35fa729c2d91afd2d8e5b18b6c9ca317ac0e04e4f89b238e2725c17f0219391e3ad83b89c83134c28c85590f5538fe26b81c096d3189c2c0869096c72da42e48b629c6f38dc66a4e3d832206f271dc191037538e6317850c9c6f16046664e3584a229fa718c57f0b0e333a654c47b08fe32a2717c3970f8533b62408cec9c5b1e543d342ff8c320bfa265c6b3099538ae04f80dc9c530a245a8cb510595334e2be8cd29c4f135c3604c39855230e26dac47f07ee0aa409d869508f236d26e6c3f700ee04ec6e684fe9c4b15fc3c84e218e8e20543494b6b8c2218545b54e1f8b021b3a0e0c651038138761fa91a49c3704ec3354e198c9e1b943f88d829c2f0c042734e138aa23532708c7f10c81263e1fe898e9c1f04ec0834e0d8ca2154c26a81c09af7356c2ac8d488fa70c1c18e44cd88060fdc5ba435188ba35ea094c45f06a100de09480368393067c0e442e78a321332024c67900910b3e16782e68f9f1f4c3e74275850a09d202ac12f00a9378e2a98de29bb70a1c6ed47b5889e1ed22e4c57f0b913136232835c9013014c62647218d5a1c8219bc6b3066d1bb62b78808816702cc376419988d20662684c6311a111af62a986bc829718d40a54d7d8aa235f21f8c29d07e11b0e28c86c289ff115427f43d788ce0f5a705c04d25751e3e358878e830f159c0c34d6d853635b220bc6b1082d20162b188049ad719546b54d918d563642704c65d0f7938162f584409c0718348c04e01886245826ffc6290d2137f620783c29bf71f642dc4df98a3a057c2b085089bef15642724df58c16144a6f7c4db0ace13c26f6c237052a09da6f4c1b10311379e24783d68a670a042994de58a4a147c6274de385c21af26e5cdcb1bc6156c2ac8c909bc7372c6a3855f193d372e2a885550aa6324a394c72920151b7e6e586df1fd1265e23483c4931726cc4c582e1132d37860db822a993733441708c9a9bbf35cc2dc401580a60d9c00a4ddb88a646aa6ecc621227e1a426e1c46d053e1acc6e144cd89a61b0c2c084cc9baf0fec1ff8401198137562af84e49ba311bc1e44dcf889e0e5c1d94dcd8f121ea4255466b8cd612aa6e5c10301f23c8a6e4c6ab0d091c7e21181428dfb11941ad448389061c7c37e4dc78c1217f41f94dc5841247c26e1c5710d091ebe22787ae9b8313542a984e69b7f13642784dbd8c1217f41f74da18c3e368228ac4d309c9144628a85fd0a2136ee31086908da7049c3694db9811a035a6dbc7890f5236d622a84a69b6715b42774db18ab2316a6d7c3950765010628980410a2936a60548e849b4f3a3c0528e869b4b02ec05b80ad1ecd368e6d190ad213e13ec8574da39b46448427e91229b471404281912e8b1b16343d344c7853e131a6d0c29d22a5367e8cf83b28d1718b4345477789b2144a024c67d009207fa3b3c1b500610cce14b827685cf0d8419e833305ce1d9c3bb4d658af614ec6b288c9118e366e26e85169277251c12a893a8bab0a648a945d18ba219cc2ea414b891a1ab420684c50746052c1f44d998dc21d1c29f4d978e8e1e6a6bdc035052635ea6c8c5971b1f18cc2a64d8d8c4619026c5c3070641361e21291ae9b0b135427245c98aa211ec2e485eb0bc614fc8e086908b9311ec2a885c90f85360e3108640875f17ac1d784e88877115421d435185260d426c0c6810cfe04626bfc4d909dd0d462b180350dc21cfc1a847c3889a11ec21e478d88ae1f0c3c64d7d8afa135c29f4d7b821a1c3c1dc4d79884609b26bbc06b049d35d612b88b69ae71de43ed4d718a5635be28f88629adb15d40b881fe9ad7193c32888cf09da23226b4c02f037d35962c08587119620a44644d618bfa18bc316895c9a4311ac4074d1d871245b234fc6330d3d1d562aa87549a37134c309914e9a1f119c22249199232240423f890c923311dc24089189a1317fc3168497067d316e33584a698ab0ab427f4c4188561d8a20bc41704e50e36235838c901f15a44074c218bd6093c03583b88d8b1b145d4c75b07652c662b68684950300bc06d4a798a4a211a3bfc5630efd273e23a87a092bb152428b85650b4122b6017841d060a0c823e0c4610f8120a62b28546871b15bc1c6480f87120d6a402c55f0aaa21f400188809003117c22988d28fff05b40fb47fb80d6046a3fcc469081a068a3f5c7eb10c2146c43147eb8a4614a448d47e39ea6) (q (ReplayFast.packedGroup 6 0x4cc6bf867f02390e1614c90cf16b60cb42a68403072e44e421e84751e8a2d2c08f8b470c660e144b1830507d210748c0860d1fed0e161cb86e70eb60ed41c2806b1a491536201856d0d562ad43cc879b0f2e1e2c3a387a91b9e0b646d984d10bfa14fc2bd85cd0a9a0dd423a84a4956b15b41cb843d08ea414c8c08d9105b208bc7c68dcf1fba1e1c3118e268d77136470146b78af6153203cd04f00de2e445b5889516b6433c634829900f208cc20190fb0c162d3c23d82e305b236cc5ae82db0afe1b8c65f8dba85c73e346e78ab30f0e0cb471742dba1221724559423396aa2ad48698b6c80f3433c5b38b9516f62e6420187a10582316a037d04f04aa242c144806e80eb0c14191406fa11241c430b8b9118d20a64373874f22420e5c03783f5182a2ff42028bc1065a454423a849d06960d341d8807507d22b74171832d0c2e41c484486d90d6e0b6c60782331c7e077c12040758c2e4212037d121072e2e446348617211241c4373875b1f1a0ed403a806f00f230545fe8add0c2e0b6e1cb908920e21b9c3b4829901ee098c5e0908512f6450c16d832d22a2107423a847d07d203b460787031c7e071435d512197222f4a39ac14d0d761cd40e54e03860a39621f4c3050c6e380c1f451058ada36fa63ed13b17a131a663e8c689ca30cb41a5834f093a077c728843ca1f70a648c04d258cfe046a5adcf1f16b62b023c2c3970f0931ae1cb914298d331ac22b844d18d131ae6358451196932262f186f0963b19446924af5963a15542ab8af4963b32242b18b1ca1eb123c1eb50ef85120a2c56250eb8c462f32872c2ed21c943a63379156a1cf11542278d0c92b7426c4ad50e58ae60a64829504f85da413a871c3950de1436e2268cbaa09f11cc82750d58c42188c6084b7b972a11ec5bd50d385162dc25c2c08101e12ace1458ab2956f0a2c55c496385162ada4b0c47107ea0f2c0408961170a2dd41ff8962a1a3135c2be8540a19f194c3288b7aa197189459f50c98b3e1432857c237010a09225c0d0af170211dc5bb50af88fe11ec5b7509185162b1a5ccc28b15812e468488081010a2df614c80f096bb2be45ae8b7d17222e648528b71865a1f0a52fc28b14bd25864af896108022dc2852c28b1585257e20483fd12bd428e23d8587065a44a25adc56316b5428622b844d16b103c60a380f0a13f051c08c509b84aa094c4bd509188e20a6408d50898ca61944691508597e22f8c5e08c1508ee4542840c44d176941fe2b984eea0fb18945ec507b8ce6174a83bc6e30f2a450a6e4c61b0ada37222e4c32d0b913fd62388ff49bfb0e8c6fe4af995f215542ab855115f532e665c85570aa22cca838d0710aaa155c57e5071965e158c65050698afe3f5c34b506188fe0ff47358dba930b31dc8cd8984a0b711c4040842707950ef62ff83bd0ec537fe2408dfea0370cb480d50539e8a13ba828c4811b75413e2b9835ca09b09545fe504185de3f2a817c2f106b939562b98e548f87113432886e30f2a11ec3e185e31fae0e7a816c47f07fa3762812cd2922723402810cbe708a22eda80dcfd7203539d61cd8e74a03f10a4322501d84a625c27fac4291fe9406e2bf853f0bc21a4a692c64f0ca634923fdc6170db21adc3fd8240a02f01ac0998116a02b106c322501388621912806c631234940261fa86449f1b194c7c64db787ee36da801c21d0b7532e66ad855d165d327e22a844d19712cb623f91ac95f32be464f85631659400609b8c5a95f3156c2ae8af89e5f11ec5b44d4785820e7a354c6a91e5d2c8e6a3855d0ab22c8a6a3cd470ac22cb27fec62302613fde04b83f29903115c2268c809feb02041e54ff187ea09b2707c56d09ed293622c8e0e93c329342b089e099c311ec6704fef8d5e10948b04fed874a361a7f4cfe908a211346454fe99a1a115c6424fe5890211ec6784fe39fc634342298a469fc7113422c8a409fbf097c4ad4fdd85162afa55dc28b15752e1e5c0844d170d2e0e5bc844d17053f6e5fa844d17d13f668a68640826318440984fd7854609e2675c48119d53f1e35b877904823f1c27440f3806a03ca7e5c56d1afd327631086231939277e2a9855713bd3f1e16c806b079132366468a2708ae291a646c45f08b2322a524cfc7191a117c5244fc788ae11645144f4d8ade3d3278cc56d1e3128b65e3844d179128ae515844d08a628b2515ccb508b228aa7e1d18f1b053ef679191c11f293eee2b086e49f6b36145d4cba90f713ec61cb8faf872a33a27d6c13305953ea6146828b13a928ee22e8a3a9f3f113c22d8b589d9b1a4476684a49f3b09545974f978abe0b843784a3b889e115451d45d58cba17527cac5870c4e1a427c6c3970de13dee170823e9ec70a3c7b14f7385161b9a7b8c02f064531f6227845b08aa31f2717c7951c5d3db601a810c9ecf100c5fa4f6382c63a127afc6010c1614327aec2b704f13cb6326873f0e8e07c41a68f2d0a7d3d663288f589d773aec3dc4f5b88fe1a427acc45b1c193d5e22a89fa9e9b1abc7984f458c164602378c6150de13ce631b830507d13cc61c585cc9e5f18b42a64f2d8af60dd410a85d09c1b0b842aa86150dce1b64706874f0ef20d3c0ef8de29e570fe42018cea943f154c50f4f2389ae161c29f4f1f8aae15545594f198d5e173278ac6af23253c4e1c785cc9e13) (ReplayFast.packedGroup 6 0x306c14482da956b1cf423d844d0c260a641458e170dca1ea44088b69177a0dec25283f5130a191467b49859fae1a5239ec6130e7a2bfc5988b111c662b1a39ecbc3182e1134309828b0dc61e5419691390f1a3d645bb82d919663fd458142cf80de1a2c1c28045190e287c58e82cf079a1cf455a8457214231a41298984956b184c55a8af315722c5c1bd82890afe1b943ec85b70a32405458a4ab597da184c14586e50fb208742bf82330b720dec28c841b0c8a31fa39ec68b070a2fca167c06f0d160e140228c87143e2c745f98ab50cce115c22a8c81214231dc57984d50afe058c314847f043a1a4440888150f661cf43e486c70d7a07c429f82cf0b752ad63098b8302ae2c2c55c8b170c520a2455a4b838c260a2c37288111d0e15fc672847f17053a1e14586e5102208cc1bd8b8308fe31da719c39b08ee0a248a84e1798360a3c16d4ce786f619aa60dc44d0c261b94408847b20d10b3e00d82ce9717087c5c541e582b2091a0ecc4d50b7207640f28e1720492e2e29385b8883f107c80647838516184c33487410f061b8439c86bd0a760b6478f8232808b19240224b23964615442ab855316492e0e5eb86290d2215fc5f64b7d85b23c7a5b9c43123491636314857f0b1a129a5b6c47b08fe339a581c25312f910f610e8ca50595011632e829908e60bfc037843d202e01bc1c2868b163a197414c847305fe10f45be8c090c32124c8d18ce1008a0a24601861719c22c0c7ed86e510221a442bf8c04960718a45ed404588e62af45b98b8b17122e0c1458629043a15fc34888110dca38cc0228e72887b197414c847305fe01bc80182991fae10f23fdc1630ff510f6345838509262df45b68c1b0c2611cc0378289160610f48298bed17be11347434b03870a055c87d860d172a2c0c226839f0c522b3a581c15716162c0c3148455073d055e23d8156887b306c14c8b1d08e60a2430991a302c643ec306822f02f6414c8329085089a1f0c372853b0879421626a861317ae18a434a839f102611547e38bc6a0a711ec714c47f17ad306e14c8fd723462e1c5c08613053211cc557828b230218341cf8b9516c12e1e3148b3e96db184c5be91a3053211cc345838516da3f5c5c34b95810210a41e24b878cba0a6423982ff163a184c5f98c1b15be113410e86971c512db614c8b95158e2ddc5c38b550eb6046c035808109fe2db25bed0fb046e2df24cdc47b08fe266a827c57f043a43c2710ce2120490bfe2b782fea04b13542a0501b88ce111a80bcb230aa2155c59250038aa62c8a7eec5ff23493dce32891731b092d8622a844d16c13cbe14c90ae9ae735cc2de4f1f86ea0d5a3d2c6e109aa1e92784c25312dd3b36175905a99233c2436c4b598516316a55bcb7916de2d6455b82e121c5287e50f8c9095670a245594e2f8bae461c18f4e278c263a12701c2e11f692e4624a83ec96c710c43f4406f870a01ba5aac6510aae3dca1f4c2d9236501be0378c870d160fa208fc6330ba501be037811f15f3321c44d406f80de047c643889285c71ea44088af8846708742dd87d905161b92037c06f023e321c44a406fa1ca01bc08f8c87114101be1198c8700dd08ce23d811f17220a646438f1f05c62d545b18233065a1abc72e85f309250b8e78f844d053218541cb90fb0c02182c7018b5d234e36cc1fa82d905c5380e23d82db22a22cea279c16f09e5349610d85b8994b0a8c6f64b1b8f162c6a64fc3f113452d9e310828b1a8e316a58dcb1b07692d8e5aa8b6116ce0cb45b143e3843a0f8a643c23721f5304e3ca843e96d71e546354b1b80d6092208fc239023d2be6314847f1d992bd623f8b688fc31db43f0411f87d21a2c14c8af508ce047a57ac28915ea0fa45c88c13193e2c6c3178e5518d2321c5f9862f190e185c58e8af90dce1da414c8b6b17860cb43c6913905b235fc33985f317c92dae30b8b1d15f21b9c3b48cdd194a0cb45b58e032049321e58e861715f21b943ec8c8717de15fc5688d251769321e30b8af905321f0c1968f2f17612c6e64f8c13163a2bd430b8b9121ca2be463486e50fb2321c58d8af91822185c37187331836389c5e14c878c2e2c7457c8b9118d21b944088299190e2fac31385871fae1a4a643c7c308f60cb47ca8bba9637321c6948d1f16360dec2be90029a4b0dec8014c9f853234941f44c13963a2bd41f48b911c5e304c72a8af9182e327c3178bcf17da3cbe30b86d90f160a641cb847b16d619cc33f876307ea0ed480b8c5a96d72dac8294c139c5e2e4464f8b1d0c2e439457c86e51022304c60b4e2f85323492713c32d1af9373e10e85b898272fb46098f2f18152bd61f4868b17fe439457a82890c2e0fa414c864f17f234946e786e50dc620443998e271a1e11d483489149c4f0a6457a8e27176e406c5f34e279a4a2fea701c6730be5373e6e7845b11a9373e5c888e69a4b1abc8c0860107051926318864896f71abc2f94b6b85b238747c6480b8ae6202a5adc45708aa2d5255ac57f0f371b9440886908d2f04cc08c454d8c9e19446ae443d90221a5a1f4c06f070b119c14c811fa302183422340798ca21b92037c06f168201bc44f904f00de2e445b58079112a2d6c8678b9118d20a645a4888f072e100c59d832d0a9a0e143cc87690f2e1e2c37387a9076a373c852806b05b20dec08f84ab1fba)))) (q (q (ReplayFast.packedGroup 6 0x8dc55d45bba1f62e0c55f82370b762aee8778b8f15822f4c5f88f8d05c22f022ddc06f15760f5c8448abf046e184c236829921de2f4c2dd8bf1089e0e5c373875b076a01ac55e81168b7743bc8448abf17262e5c5628b7f089e0e5c2dd8b7d0af61f9c60e4abb957e08dc1178abb0a9a2f4c5c78bbd09aa30525ded0ef0c262fc43d8844f229e2e665b08c1c957701bc3568b4d08da2aec84d4b8f8c1a01bc23684469713022c08d4b8380de180458b4b81882a073a066c6ad01990f5e24483d696fb15fc2dd448582be12125b8c78f00dd2dbe60986e296d700bc5b3c42d0649258e31489630d2116ee2dd86f109c607625b0c62917c52d7e3178b168ce318a4240839b0ce21a425abc6b1085e1d8a58bc6b118812be62bf85ba95832b04227845118e52b0665d845b19092af60a0909a95770504049c38901251ec61cb839b1961133623883c4870b365c8a1406f957a0e140378aba870b0e14022904d21f608dc5a18385899a09541c280451829133657c8385870a1ec487d8045099a466c84d919b046e3f7a266cb5721f608dc55790fb162e08dc5b080a30f622c0c266895f88062cf2266c5530ca2184c5af8b1c870b2d5c1c290fb046e2dac87d82370f620e142668aaf16de2e042a986510c2601145608b0312be2d9a5b7c7b104aa1a1c87d823715822aba5b5c44d16812b0626683850f6243ec11b80451606257c56044cd899a2d5e12a87b0899b028c1c287b10aa6194487d82370c2601142668b6117022c745b38aae8f63011456e804516ae0a243d8847109aa154c32890fb045e183430981631f8e1b64226838517e12d5e87d8237008a227a585c65108a241da055c56f05d602aa0c1c1831cdd258e91b83de8bdf17bc21f49618afe2c2a4afc4d50aa60ff422686530c26257c4b089631d9a0b645aa86d916ae1d3c3b487791ca213a25afc47b16cd2b065a7861d2196154c22686530c262cfc1458477073604c48a8852516762b045a544cd87fa13345af4b5d87fa100c5804b59a1362d3235bc4750d6d2d2620781a2963b09545a747b180de011460380450f62245a3fdc56f1e611ec60228885070a011405187b1190e2afc2a690fb045e305422a828b05322c7423987fb16992cc6182831c963b0a2c5f8873d17812c5e306901a962b0e2c588c56f06bd2afe2b08553165d1ec602288f081471ec403780a31577321c4c2c25516891ec6051806f008a301a051c0a30f622614559c25516851ec60518ad31576261455980a321ea2fe414582370c3e0a6455f8bfb158231a43d8840716211ec63098b550eb60a2c2b087b1176d2c4664f873d07e2261a55fc28b0a4a0b6c30981e51d092aee0518bc8930b2afc051cc87157a028c34bc255155d028e4c28abd1566321c55d825521ea0a648678b030ac2100c22a828b1f1a0b8430986e50fe23b7c5a48b4716761a7c5a585250d2e07646d8857b01452c2e29281d89577261455e8ab3190e43d414c82a31606095420186130ca6158422a828b0dca1fc476f8f8d05c22cec5a38b0b16961aac2b78aba9617184c329856108aa0a2c372875d043a1a5c1654b0384aa2d02051c47501452bfe0178320957317e48c0469788e61a5a3e5c7950f091ec61708ab715720eea0eecb6b0f6107662b0861303b21b943718e850fb21ccc2dc81d7204907660ec87d90f661f243e581dd20492b0635585d495672acc55f8255190e2acc5a14abf808a2ff2559cc87008a2acc2b085531f3a2b02559cc87130a2af412a840308aa2d243288aaf21960a2c0988b3f0a4a0e545a586f115660b8459d4abd808a22da55dc5971e612ade309865119212ace35585d50bf243ea4c2c045190e3be23fec40707f226723e1c25f12dd17562b785d48f07097c4b542ff8ffa1ec2022c04500de2fd402282ff17f11cf63288afe8b77154c32886130f06366217fc64905fd12162a98527043e377c3e543bd8c520e6c240867123310bfe02286130aa60e1464383bd05fe1a2c5ff8be7204219443718795176e2f641968e7485ff0114643868b070a0a6423982fe877b0a2455d42ff8cba0bfc5698bfb043a2f9c5ff857f1686058c1de8dff17b10ef62a98811102a1ecc36386bd16fa16ea1b6c431234d0b6e2278be6859f1de436142bd88ea0e7a13bc48523310116324838500de011413b8a1f0d16124c15e8be9190e0b6c6708bb906da185c1678b8886db0a645b88c0285b7325c6a58cf5171e0e6c23b861722a10b3e1968e5c857b09dc0378289190e0a2c55e427785b61a2c022806f059e321c1c286490c26287c58e829904ee0db415e8b7117be113430986e510220a644c242bd88f61134144828b1732258c5ae832d1f7a44e455f87690f2e0cd440b87a907ea1a5415e84a686db0db42268613163a1b8c3ca8c17065a44e45f2436d8512424213bca1f0c262c7414c8ab317862ef426a87c31766113437187950dca204431486950d4a0db4151822f04ed0b6e1c282cf0e7a321c167806f008a1a2c1c28b1d17e62b445da84570c26287c14582db17de1abc5f684570c26287c3708739156e2f1c2388ff5077a2e5255bc4571bc6058c5b783f7156d0b6e71482da95ff0cb47064ab980d62ad60ac824c8e7b18c41ec890885b725bc5eb8ad1027a0ffc5ac42cf80de011450f868b070a2c7464382cf0c920a6439e8ab515b2) (ReplayFast.packedGroup 6 0x7f217fc44f072e13541708dd5065a0bfa3dbc39b0f6d339626e8ce49eeb15cc27b47d78a32160431387d68357077c1a28872832b06540d581a70342415a0cacf75032a06948454f75a0da066c82e4f6f88de0f2a788c61508ba1b92785c5251ee530e661c8d009e03358c853911d0a0644aa6b1cd63213a13ec8544d638a0213f488f4aa7954e3c2a551caa31e01350e2cf8d630b4135067888f7901f63e2a553cf8701f63dd2551cf6f01f63dfa550caa11a862a94556851915512a866a08aa71546147c5504aa78a3614945534d418a4614a42958d409a8743cc6a685211a8543ce28e85271aa9227e490888502c6227a878c84710fa077c25050ef9dda10e477550e58842265a6d4c0b5026636946d4508d862e0c64267506f82f205cc2ba84eea0b34164280906f09c643ca82cd05909c64232871c6b1099d434e34085d6a19f11842458442a197095459d50b988c6379a857c083049d0e060b790af048e1a0433b838109e142be300860b070619cc27850a5805e3e7a850c16f09b2091c34084f0a13714942ac86130dde17842ef8e8296cf0e3c5b350918106109c1e341d983060762844c6830789421618283eaa0ef387c90386c2a02b0a1c37244e789aa1ce480a84e6a0d71ea440884a50b561a423d2c6130f4925564aa8251169d41a60d98188a0cb0da491f506386f64672829c59508913f7e26e8fde8f1b156c3c6503b88ae1b92813c0e70d494096118828304e14086213826ca03745cc6ea4fdb884e3f6a80bc22f0d8117c62f880288d931b24320501582b207e2801c595030d3f963c48dae9fbf15ac2244fdb85de0d527ebc375063d3ea61778d7e949b0a3452642e78c4e0b9a672c56519c92e3e14e8b8e92cb154c4b24b9588e22e526e4c553204902ae23780aa9477195c6e44a2b947628aa6d8c2891f5136162a98d84989b15a4626423b852a08ea624c64f189131863278c6086ab118c1aa4b8d8c2e2e320a5c46902950d663098db086af0d6433f83569f77184c7dd4fc7894a11e48cc4fbd8caa11547d7c61505020ab27cfc305083a0c8a7cec22302d606fa7c6c4510db13d8e14d816b048d3d66216802f1c553d2614d86849e83097c4bb4f358846265a798c28b043a0b2a797c16b06611c5628f87148e1f114c1cb8073076a1c3c6ed4f1f827611642534e878b4617325efcbcf07f22f7a742ce851ab6156c6504e858aa215546514e7585323d724d4c9a921ba0b248224e5f8196037272ed04d16853946154839e96b3256c5ac4e35889e3e32719c4670df538a61548966970b11c45c2811a97273f945c98d0c9c2f0cb471f47c588fe1f12706c0811bff05040894ddf84de33f26ccc29d0231365e0e3818499ef071c0f54c618caa19446304c498ca619546244ce58b26112265accb51982115c6394cb588aa116c6454cb38ada13c2654c7cf21623cf40f3905e993f327c85c8f4903be41aa64fcc9f03ae079c7a04c9f9e6a076c8314c9185522b22643c2a904e1320637d84970889202613384448037006c4044c7f80be024263bc3c9188318341244b7f96fe466260dc609088d2fe65fc8b36982f071c0f741c9815a07223d8c25d14fd102e3d88faf19750eee20583ba8a831ccc2a04c13838e305a5fccd5d038e319a5dec4f10c16091a5cbd0d7222609ac8134b9388fe33a24cecca91339074623681d0971f01fc1274b8985522e7a5c1c40317392dfe3138c0e96fb435432049a9857e0b0481d49a3813e036a4ceccab090232d24cdc99b134612044ce49a1935211dc4d04b7792f6096c53e4b7184be09744a54b6184be25f25aac2a9175906a60d481af0356068475f4b3188da397a580c67507052be63108b6095730464068811a94cf11cc02149559c6a299a4a9c2a91c3d1c562ad81308bab136c2b5854887af0bcc190411780de0a6408b86b31572175208bc11707ae3cbc037829908da2df44ad43d7990e0a64037871700de11b414c8b888307060c1fc840712a9060e580840112a5045e5918c87022e2dc456e806f16623054877806f08da060c1eb8bd3169a058c5f8844f183a2be460c418396aa305426a854d21de184c14c8bd317e22ef4227822f183a060c5f145bb872e113c5b74117990e045c037846d05321c545ac411780de1ab408b83f522bd07665838b0f07f6256208bc1d900de11b408b90fb0c1a2ddc1e280810b750fbe04b83ee96fb020408e4b3185d60e2423683568b7716ec4adc63904be256a08bc1d90b762df4037846d16fe0a64598811696ff01bc0a08b5896fb2ddc03786b1158643ea5bbc1d9084201ba598c08116b104760a0811c958718043b1496589aa14fa2ddcf2f03b316ec87d82371d5e2cc487d82370bf216ec03781d90d6617545c7825512c92aee227845b176925967cf8b3b155e0a2c39e8b0283b32cc42a990fb046e16ec0378b5504aa07644b28abb1585259612a8965089e2c0a0eccaaf0aa601bc581844f03b22d2a5aacb8f21f525962a9865112ca2d2a598c5bb21f608dc7794ac7860a10541904ac5882a2cc255dc525158e389415f868c92cb0a2c292861312c22d54098875b04be09742f18625076a25945338b7700d610640a081cc83b319442928613051607647b181310af61f9c865468d8afe1a346c145bba1f62e0c55d85ba957b10b40e74abb80de17e435985d5157e)) (q (ReplayFast.packedGroup 6 0x121e3bb8633056d014671c8050885710ac2438e7903ae39fa243c1db03be3ae216ac4591c3501460288046806f011c00185a3032220b47698036842f000c7278f150b3d078602380031d263b4c49280378a0200da028c8b70d1601540f080cb11720aa416a80031166071c79e90bd217e3fec8588fc103ce01441b48219042e049c032905f10ae1d140b7833981420bf6063888885ab21bc6b687ff1112094442b42d3855208742c790df122611ec48341e19146015613e82790c0219dc1c1404780aa011a0d5c29703f9015602a88b681e318046fa405580aa1abc0788e01006103c601780550d5e03c4345838322c218043178d610636168c0aa85d1036e091a078c05503261abc2d2868b070645843c7862f1ac2109418d81910b46055407881470f5a021c41d84a115462a9c2808dc50a5a1c8c39740558d16015207ac1131f223e9427190f11e19024635c8090815f3c0c77f81d71e0902461ab80ae80ab382402a8189006210c40f088f7035623dc0188431162e01046a187630ce619d42a380f5012107860768b170ec619d440440ed8bfe0784684405581da17fc318805511ee125c0f0c461088d01560768055035717fc19f8d610c5e192c8b080910ce619d407ac35b062e0d7202ac5ff067e18bc0c886011ac21e3c04880550cfe1a042bb8229037205ec12480d3213e1094044405580aa1a0c237847301ea37840fe817b0492034c04440f59d5a06e2048c59b012103b670491a5070619cc33a86b10faa151c1338055088a02441c186770d6219d433991a500aa1f542a38041219206d40d9860b03fa091c15b82791c12099c222802f213e03b4467890d11c2221c396885081db031c44e889b112a224c2e4888c818f094c41140af9f263e6478781ab1f4d024604880af11ae146446e40af815e24d448a892d21462422057c5191246243c48e85c9120502464938911124a24ac48285c911b1015618d835a809f0e2c1ad404780aa078431680471da200de0c88ebd1d3e00dc2d1895d0c160adc760827d068100de0c88ec506d239ec74f8ebd1d4e3b3c27d8929124a151c339856b0ad21d8c43f88d9056e013c01a8033006e3b02023c1910d0e011c0488ebd1d8a3a9c767836905a613ec106859105fa1f42023c047012314043458928809f3a7c03080651d123a440638096808f064474f80471d22025c02780611d12031c3f488b6809f06440238e91013e0f3406582631d3e3b14027869d1d9610e4095869a809f06440238e91019639f404b827904fa3a8c340860b02f6152475a859d06da227a023c1911d8a0b4c1b48e7b1d3e3af43438065024e121c765869d1d82082c135804f079a0f547648091092210d407a870923ba02bc16a833900a2014c2988ebf008e3b1a048c4af09623b1c754805301f600da027cebd1d3e3b04135820b024e019476283691cf641943b5876f23f2475c8bd86bf01da024402780f70142050c754469b9d8a0b4c1b48e9f01ea495c38144879d3e049c76282d306d20f6c21c848724ae1e7a316c1911da618b431a8929013e23f428084fb1d223b3c1ed869b1d953b4e2fe8e9312ba22ca749c1910a62168c7498ea71da314044584ea79d7a14ec7674e938322358c458405580aa38e674082b680ab3a040f08055116d0bf68fc82fc91ef125420b849880ab18bc00484f9070619cc33a86770d621abc17d87d504ce09e471c8511088a032c304818907e63adc0d881fd00aa3b4c7738edb0b5a23da02ac0cb00aa3a4c750c8cf1826221a749cb8912323bd47538efd04d6359202acea11dae3a4c76c806500a93ade0df8ead83fe08a2751c29704f13a5e73e82b09d031a2c45b4e7d852a096247bc883125a071c465442b9cfa3adc0f38ed0840f0e44179831e83c3078445b8ea31daa3bac103862f0d160e0c33986750d621abc17d87d504ce3bbc87784451d2d078621588f71d023b5477589210a3a146443489331d5a448c77684ed125e0784774831f068a0e2c46f41e19242154c16c912907420bac1c5856f110a23c419186fd03c20fd471a890aa253237c179832d0216242a891c38f071a44861918f8b063d3bb649b8921040e245c7768267092a119408588df05e623c41708ee89ddb3a8c77690ef08fe242c47e8ec3874e0cfa756cea3040e19d435586b304ce1114877890a91ef3a8c76a8eeb040e1a2c47b83830ce619d435886af0faa099c2228eef0a8e43bc74bc53b120d23de6b085a3032220b677784fd1d8510ae494842b0fd224ac8d2864b0c62244424b88f708fe3bb2215c431083610ac41680991d2e051c0548eaca23f000c76a8eeb1dde14ec4978e4f12493a6633b86811d3144760b58b8e9417447450884551415447622c845d18593f667ec8d848fef149431086630c821a3427387f6a1f728d422a8a46833b195c0ce50f3852e07fa0fcc29b02d607e20e6c41d039942a61708d849ee726bc1bd898c9c17492c70549b78a3626da1d0c2230dd900361d0800c999f134c3d549b185521e824d0c5531ee5266e663851b199d261e4cd89a11361255e4ab8035130d429e26e85990891139e10a84e6827f187414f813e99ef0a1467b423f847e384284ec57502e236fa845c16d0aea13c282ec46f05e20f0a82bc56d0b993e2e21082f29f0f003c93d4a4b8a4a292a7bfc62508ee46427bcc67f0d06) (q (ReplayFast.packedGroup 6 0x71c3da43359cfa35ac002861109da15946728547066a1dfc2a0857b051a18843f5869310221b9439b852c8fd700143f5851b10130aa446247eb8552231a3dac0351e7e3c6c19680e711911b7e4218879059a12820d5c38b035507e636f8d408117112c04587b503f236643f541f9912607e4226838d112920163da87eb90861f4422880ab107d022e085808b02261f463e8845d08be116446887d3871a239a3e8c84108b6115441f838d10891ed622c845310020e3448047ad90ca000c430476f800a244c0018ce5121e146c48845398a721dbc7f381031e411e7e21081ce8eff0014495851b12451dbe29c8f7686ef0bbc1bb81988ed7153c17d871a8e7719fc397c2ef0e5a0e446bf87d28e5b11bc8174723800a2274292851f112e395444c4709800a242429289028e07001446e852511ad1afe1778dfc8d7311a421081d28d53194c32a88c08d471a8c84088d48d47114422b89008d3b0bac1ae469b800a214c294852310fa441443f462d85060a3c43845c9800a235c294885a83f3224c228888c82f307e40bc459184aa00122a0c7eb000914b63bf880510e5074600481d08a1f097c41845078ae63472257c005118a1494465442b9576239422888d086db097c41243698a3614944934341800a24d42928922866b0014424851b108d0c3e00288830a4a21f2169c0050557097c411408b82160224045827588ce3662135ce7d119a0a7448b844d0ca620cc0a3909f0502044c238847300d623c446f86150f6a1d6c37388050abe35b4490421782763f9a0fcc22302f50786175835683570bb41ab412d8d563f2c2b683090b99048613e82790c1a03d63418446815f16646cd40a78c121522002c005116d011622a835b06ba0dd416c8d9e800b00140228649060d026633a8677213d0246339867703fd01c60b58228808b18bc580800503560c1402280710c8a0c3c18583570862051c212862f1b3202243458383092e19cc33b86af088a0bec3ea8249049e182c2878189036207e410b883b056a128437482ab090d01c63178b7305f901464458895111e223444b82e11f79011673e8045014e02bc21882fc808b011478a886f00aa0142022c005060a06ac02284350922366c3548e751eba051434086770d060a5c090812d061e0d6c10b4045835601c40488d9b008a078475140459cfa21b443c887b008a22040858145011a20dc43a813b00ee12847c4853b1d4902460388e7d000a0c140d580af061e1094218830b028e022c1ab81131e2a0244436887b10ee21d443988371106115c1bd8dcc812339f402a8ea304f6167c34e860d067e3c2444940719cfa00140d581d5014e141c057830f084a10c4185814701160d5c08987ad00e236cc0bd80f50122235c413883f111a058c25740719cfa02bc21284310116044c0ea82290132460413c860d056e1a7419f8893108620ac484821d00e102be31787e90ec60cd433987d4814f075473e81ab000a366c0228145025a08a4135809983aa0c14340867702421a8c21883130616023404c87ad1afe05ec21580af014e077c0ed8f8e84d709e40f0c68b056d04b673e862f066a0db4096830f0616021c3d68f1906ae05ec452809101e906ae00288b7082e2d7c18340ed8d663c4a033c6b30b2e3c4a02ac56b05f501061118e9907cd00de81a826b1fcd008e78b826b1e4d00160028055035600dc0118041116e39f415881910d1606ec0de834102d609d411486af070618c46b080ed0932168c78081e1212a10e41668878808322c4002c0551cfa06ac0c98037000a008c27c88b7070218bc020868b07060adc33986750cee1ac435780cb05f6099c75b871b0b3e4324222816b1bd218241f98067119224c444082d31259019e03388bf119e230c465887108fe413a033c2b70682019c0e3887d110e21e443d88770c260a042268e6e86830aac45c40679e7a003c02690bf00ce42f2105ccf7038e150439d4055806e06ac45b868b00aa032c011820b0c5e14b417e420b8d160adc02a8341004606440de81bb1162082c111817b0006168c0f082751d420aae15488a284eb401c2808ff284171a2c02a8023032206f40dd88b1056e0d042d0822903ea151c45a81930a32082c45088cf1262248c11884d70afa05b413a8886841716047ff901120323c94811820b05560da40268f8686830bf4011868b00aa0ad4065852d0c5e18c46b080ed0322168c24c88b103c2358c1a09095087222aa296d1a5070610bc21486750cee2ae40a28db880ab0adc02a41ab835600da053c4a11f023da4053881a80e304d40388f82895f04d40388f7c835706bc42b40418d1618bc1ec804081c739f40fb81ab02f1038607080e323a10d162b98344890f304c467434585da0d72166c8c1038e241a10bc8811106221c43d88790b9221ca0f0c1e109fa13ec84141e1a19a140484340518d16167a023c21b038e3cec85a8345068642cc18b90b6806f011c028803709b2085c0f0908b1d46062424341e1845207848828de9090d085e26c82b103c2422c0c487770c5e22da0f0c2290d3e085c45b40379d02011c02882cd0006168c01b81e1223d0b362578575059a422c0b685fd03fe19dc1c188b6859b12bc2ba8d6d000600c411588b716c61abc218836d1d0e0b342fe831720dd12be11281b7045215b427885fd07b222da0d5c5750355) (ReplayFast.packedGroup 6 0x1430880a30a7a35ac1c688e51182240414084550356240c294851b10be24141c5804119ca0d5c43c890705b2155c15640a380a20014051867f08ca043c384890902de0442051c05101460d1438440a3811e182401681f301461c6c6b6877083e739f41a28121850212ba051ce7d011e182401688e907260014169861101461a042b988c502a6117422a80e30e2e29e442640e391420012051c08f0c1217fc222865b0c3e001431c86fd06ba028c34284ad0d6a1a641a2883106121432051c35d05b21bf473e808f0c1200b44748393088a11d400286110cee0a7438383e7068a231402282ad08ba2112028c00501c601ac0518121011a3604250846702321bec223827f0cee0a6414f86090a920144114877103e61bf41ae83e711ae0d140bd830f062a327a1f3c09305a507ce002863f03e5099e406888e83e7152447480050c22164444e81f30a4a0b64277889680a3023423384470c12046414f82990df6343c32d8d8100d60b4c002853d0a5a0f9c0288abd04ce1a7e158869e8c771a5c00243e7811a119c08c82991ad609fc37d806b05b20f9c1fa81cf11ad0f9e12a861103e7223c446845b0559014629e82d3000a13bc2a0802f16ce235c12a8050822314ac42f410f800a1c244848dbf0a3e2412051c0e3000a028c046810b1605028e05182d301c604cc035800502820444040810f1606343c37d844708ea18348c08591000a235c447889d0e462244446889511161e4c1bd852f0caa21da051c0e305a601ac00281f302820444040810f07ce2c0c29e86fb190214b446b84ed1476028c2c8805087cf359c1f381791476320458141f381c60234090c10b0941038e07184a10242051431d86bb024207cc296810b0266001423386430df609fc14c88d71ad621241ba825510ed231e22b845511a121de0858611112a2d6c33548498242119c6408447000a042c37d88d70c8619dc340827f05a618ec35d81f30a5a05542eb8597044a0c1c42480d5063e0bcc12a88f3167921261838609109213c40db832290930b4c3b9c2f302e907ce0a2829f0c85048635d863b0cb60b4c00281410d661f040058461088a111c25a85f70c120804090854f0a5a175c3428e87044607cc88285c90543157c2aa891c8243111c1c9810b0fa2048415082551072223c44b8891111a0b841fc828d0de10a8632786511261048622386090bee111423a810b0fa2196c2b684f105f21a140f9827f0542048415187a116391aee45a863b10ee000c0858793118e238c37d8773074e38cc225859f067e11d435d80050a3e22644758925122224ac42486510806188483582911e21238e002810b118e235c31d879310ee000c099861111c623cc47688e711a2194447bc45719cd23ce3088ab3000604cc22a81451a1e190c23a829918b623a632a86511191238e13f86430289235e46b83f9080623ca46bc8e307fa239a463c2d30016118422284b1118e00bc4d148c7800a14ac45fc25510a921de0028985000a149445a463b82160014047846507260e9c22284750a7a18ec37e835d07120bb44628877008a228648a8525121d21de65785251e5518ee29e808f0c1a119434085730aee046c8c0830f02f612bc0a287c104520d0415a82a9195114f62b7838b0df914e62b7838d07160d6c23981448a6f0dec25540e381c612862c8889281c7044c00286110216038c3e8853d000615b42c88839111e226c25085390a6e14ec31d88a10ee621dc406c3f9112118ee3288611051a203431d48778a6e1944085888f0f821dcc44a8891072a0a3416a86f106ea0cf437e888c8f8f088c3ff453d8226001429e80e3000a128429c82550216001444788971056146c44d88990ca214dc29d828d1e221ea4408810b111e18ec45087c11b22225423a84031e3d18ee310869305460aa4090888a839b0e541fc83b481c7042c08980050c22038c41888bf118a1dac0e68525112e211c48e829100ee128429c845d0ca214ec3738ea50eb6167c3e08773121e13fc47a41cd8226184444e892d109a0a4403b8651094214e422e81cc81c7042c08980050c22000c071889d125a213447782910ca2128429c807708ba14dc0e6c53b1d4a167c3e08773122a315447d40e38006042c08980050a3e038c2ce8849124a23ac44c84a10a7214ec03b8ea481c70014089852b09b2073429e82d301c608a42c8872310aa21b4446802f043a00d47948e7f1e3a02cc78240e3a116216411580e2839b001408981cd0a7b095441c41cd8caa1364002852b09be042c30882870942231c0e687ad10ba1f1c2a8807708ba15d46bf863f05b20ab20e6c23109420a1c32a80050006042c169861121161dc429e81c711da01dc22e86e70c7e1d6c0e683b5072a23e229ec7710a72128408580050c22220443a853b0a7a01dc22e8ea50b3e18ec3b9914f072a21da463c0031136215484581c710d91f1e089883510a61f1c3d6472d8ae61cb2462c00511de149447448bf821620c43b580050c220bec02a8d9b0cfe1a042b4830f0af6166422284470e060d0423a860d0c9e36ec8c08811095e0a14372845f08b62102418c00506d30da448f851f12350da61b480048fd7097c40f477f800a13b467285470efe15ec31087eb0d2520b6415889b0eaa02ac446482b800a000c67288970a362262413c25f103520962b887368f6b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcb42a185ad216900de002852b04560b4c01b8229024d00de16980230456044419d80050a56147c150833500061dc422886530c2201443718795065a01140508229021e031415880cb01ce00dc41b433581420a7403f811b0562032c33f8229116200dc6df816f10a50146115800305a60cd419f82290502014219fc62d11160a14436433584fe39f46d883298e2e01ba150c22b00062204150828f050a226c73e88c88543000c19a8023008a23b4194822b0ee2001415082d90c7e38d2150c00309b213cc75741118006044446d8e550669044615088dd0ae60bb4088835d20fe232c3418f44822308ac15088830516001446e8573004601144778397089e000c3b886530c2239541768111124e456431184d7067e08c48a742a180460114002834504560a8429580030ee2194c16986110452087414583410dc2049c3268cf702b222941f3c2ed1ee90d1621a844b068a10aa150c0050a3e0a8443f43418b220cfe391888c85433954439422b808a000c0118435000a15d4115816d211607fc6df84f709a209fc16c82ed08560cd415088dd0a3e236219ac005125a147c49242a1800a008c3298611065a155437186e10e661cfc29f834b0b5622d2115c0050aea35b402280030046194c21a8611045604440fe8e551afe09fc14f842b05b20a84194832d0aaa1b8439f834b116a0234002852b0b6a217441a885500ee3e6a194c005125a14ac43242a1800a2374295885a822300146b888670a46249a022c0450e5a0b4c2ba8377084e0bbc1c8872f02ea37f41158f78808b0b4c0888081008a08a445a800500461a5c3968003043a0954090c89b111a20e419680351e8d0446169842703f61ae439d81d2808b1cb416980a11cfa35b411482b101960114028803710dd019614e84710235014673e82d3000a232c2958126808b000c1698005125a14ac090403780ca22d2011c2d30142014473e80230216230401b81110e1224240018d6d120e21e411482b10196019201bc0511cfa008c08582d3010600dc42f84270083032c54040378046042c00285290a46240c82089048047014473e82d3008201140118d6d0ae20a6c41281ff0b9215040ac8ce5057a0a8401b828d0502230441e830f88ce07ba15ec44b0fa207be03f811a806f150467280051ad6184436c877904ba218442e8de310c9008e0288e7d008a35ac02082d3000a184429682bd0fa2038c0f78215065221d44398871106e0c3c372814510f61d74201813b05aa0b2c0118343006d0ca616980510082011429682bd01c607bc10a88a5107600d473e80051ad61f4430886e510220b3430886e10c9a07b473e82c39166071c45142bd853a01fc32188aa83df010429680511cfa011400287d1057a0c3c0f78843107a1f0423082c310a10c3e43c88710f82118444382c3888a0aa44e741ef808a0af435987d1008214b40288e7d1ad6001430886e50dc21b9c408864d0e7e1c4416688ab0f82118415a8445088e11d4306830f006a07bc24387a11b760aa42bd8d651de217420f7cf3d1e760b0c0f7430f917626c447041ef83de0434793815900d61c1c869824c859b000c2b2877e857b01143e8804100a239f40a282bd061e19d43558c8111a621e442182cd120200d409d8f26861f20ec1878159008a01040288e7d028a0cfc19488d50ede230c01a81c71e760b24793432980a2010402287d11cfa14b4002830f02b20cfc15e813b1ad60ca41ba82f90bae174433f857b066a241c16687a512050cfe1698d690d350c3e0288041008a1f4415e8e7d1ad614b400286110dca1ea4187888110ea21cc41b887b08062adc09d84ab10fa0dd417c430f80a2010402287d1057a39f46b5852d000a1844370864d03e60c3c09d832906ea0be42eb867f066a23944698903156e241a19ac611088a1bec23a88d718b50ca630886e50f5212a4335847511ae3b0c392430f80a239f402080450a5a35ac3e880050c221b843268145057a20fc420883d10962adc0e38cf7108e086441a82c902de40aa15ec003066907ce46a876f1186211401a8c16808b010402882d3000a011438489091ada14ac42f816f03c700bc089c229037d011673e82d3014200140228d6d04520ac406588b50a56048409380650226214a032c21d00ca2292093ce7d02262162090c00310ca044e01781e280cb071c85a8ff91f7e3cec8588329024e019401982a50e89043e11488ef11a2210445e887511da00d410e81c71e75038e73e80a3851a20f41428836808b2314381845b1cfa12bc32a88310ed6001430881210db21b943d4804501c6100c051868308ce043c23a833f0726183458d410f9e3e12941bd884c8147116c222844708ea0e4c25286f106f60b8448f404590621dac00286110f8211841a084450c420aa415e404180a239f41698005021e028c03580410222023c23281f3072618243068445005a11d44748113118a1c6c257804501c61f041c4842d056a0d042cf86fd05521a04394910b222a046c2d5884c808b184422a80450db21a0458d411388ca0d12020c0511cfa001429e81ab120614a428d853910be2414089838b0082339436f410f800a043c18784650df6235c1f388c507f223ec29288f487cf119422285730dfa12d425983e6861f043c088c0050e12242428f8e551209043e002853d071a1c92051c0511cfa) (ReplayFast.packedGroup 6 0x13d62b2856b045113c65c98d3e89a3100c09844b38ad643ca257c37b0b6d12b620e8afe894315bc3599144893b16542e943038cb20c0a243c2e11ba911162f185df08ba054a21bc3050eed0fce22e807302a5079e6eb83f3080e102465541d783ce3d2c79b81d71e850fce6eb83f319e110161c4916487e7375c2028cb0874311dc680437799c611fc683434f9a162db4694434b869626bc4cc83f7133d0d2e1a587fd13210d2e201898e868b0d147db80ad1d610d1605d80a91d350d066c98d951c950cd61d1905c8347104c0d143298cb61194185c61f1e910bd62a890d085ab0bac7b742d387f20b361ca82e108b60eca161c28b1f750a8609a821d207240fc29d9032853343ec22e8459198109f687390db198109e632986150b75082e2ae857d09ae082a133c57502da36fa0f3c1e72176077c83641e783ce076c83342358b8e08a2014c49d0b9600a2115c4db09e9088e3248a6e83e71acc2eb867f039d00a602c802883d70bd41f941218ca204820e2c407081232f20e1c2a9185d07066488ade837b38a44be417396aa3072096c2a9170600fa095cb371642100c58441218ca61954621405f80be1d12013c04d004d019630d867d0c3e15c40bc81fe808b0a3416a403f85522e8a01bcc81092900ce6d28da91b4d008e22e845f18dd00160028033008a008c12e8862804700fc01b8065006607540118005220a05cc73e807184ba2162011c033007e001401b8065008a008c12e828504c6137c3d688630aae071c062886b056a0aa485f8ffb086e10e43d0403f800a01940198071007e214a038c25d0009019e2aa8b0a808b0014291803300ca0114145828910a635b442a4045800a148c019806509be1eb401180370356216c196855509ae0b4c090856d0ca6184437187330a7e3c8c2bd886b0d56173c112803f9ada22fa019c12b006e00cc1c782d3008a0194033842d005e0c8c183848d007e04cc30282a30ada0cdc10a87c7035614b40118121000a1844038412b85a600dc0198065008a019c216802f071e0c8c18381bd0f8e038e0718db080e3194c5a84033806e019402280c511620b4c01b8065000a1f1c0d5852d004615b4019887b025621d4201825510da05bc5c7915901c601c2095c7c70ada0bbc8ac86968067001401b80650f8e06ac29682d30046048402280030c721844145812d0066244c46a84d7065a07040e388c31cfa3972019c6530242184414586e10e7e1b8c39981ab0d5615b400180331cfa05bc5c7915905b204ac71a88ed11a222f43da88408067194c308828b0dc21cfc371873303561aac01982d9044604ae0018727080623b426b832d0a7e0d2c2bd837520ad00ce0d5856d000636cc27b84d102b20954308865305161b9c3ad86e30e661e54370862311362234447832d1c7e0e5c2018c6b0a7e3cb40e381c5038645441da86c100c204ac2c48033046a493a096c03700ca1f1c0d5852d0046194c00282d30242184414586e70e221b843268045018a00bc2b682ef084e36cc27b915920b6362c30581591bfa07a4341806b230209540f988391116049e09d8dda80cf15b403340c589b2165c319812d0a1901161698023006e00bc03281ab000a15b421a80450196043c09380c50ffe0cdc296833f03d638f421a84951f960b64111908511ad088e71a8ef283d700bc087863907ea38f47e582d91c6a3be2062c2d3004600dc032802f008a043c09081ab000a000c3298215044614b419f863b03d6056406241eb8c221b8432682c303d506f60a0846d1701049e2b682ef084e0ddc6d98fcb064212548b58306821f05bc062d1051c75011615b802f0ada000c73e8ea3008a09f413c86010c1619dc27784f105de023408781b1018a3a1c3bb8f9f0616268a062c38f0189043e017856d066e0be4062c145062a037a032c2d3004600dc00288af0242146c06281270a52194c30880650a82214c672828b10ca1b8c399859110aa39f4087885880cb00140628065037a1a5a10bc46d02822af20dec1bd05a600bc0328005004600dc45781210a36031409386530c220a2c373875b04aa20ac44c889b111e1cf4446838b06ae3e7c16c82671b5e22420dec0c500ca001434b80050046194c01b88af0a36031409382d30242184403281bd1b621b8439f80ab02f60954415888d113620e401a832d069e138c79941bd806e0b4c0028023115e048428d80c5024e194c30884710102046c13f82990dc61ccc34b88a3000a008c01b88af04aa20b2090c435089e11344028121015602046ff86a282431f4c2154065806e008c21a82d302422014227844d00fe37fc03288e6824339f40028037115e146c06281270242228a093c5530ac22204672887e82430a0473e8005018a22bc01b80230ca6184437286e310221ccc16688b310de043e3aa81c71b9215ec452838b0ade1fec33a835a818b164401b8571000a22bc29480c503fa088c0874111810a0192087c8af000a14a442b40c5806e15c4011867705360a7c14b882b10aa20e4445889b04460e840738337111a22540a2832d042d01c616c8e3480a306f403881ba806f001445a8525115e22d4088822b006e08a40118003067639f416980450b2221b410e8120808b0a641944037800a008c115811108a20a8402880371146000c3b886530c221b8c3998229008a071c31d40458046)) (q (ReplayFast.packedGroup 6 0xc2a0a8c46902a1218623484c490bf114c2a1485d87a63f3a42dc4d30a32139242cc29509411e7e234879e90ab184c72048518cfe1522426c285050e2792424c54f0a92287a41ec39b17c50dfe17784250ec619cc33a837e8a7f15f429f85b6907317f42ff842502cd20de88d91090a76431241acb5d161a0fe458243019b0a0c044b247418e82203237bc5731b7d1bd681e8f4b01f64012174c6f50dee0ba21eac6130c2a33221a5c6251069079e0f3834a87a70f541ed83d321f90f5687f83d522211d5e537825d17c51cae12e8a6c8e2b0b041648fc4856b0a1c15a470b980e097453a46dd9382097450246d38aee101235fcaad043a298a1a1c34310e519ae22d83f90e2918ee327865518cd187605680a51d1504567b580b71d2901a614d816b049d001e08a8069000d17266758d308a7f0d1c19e853e8b23187436e4283850627622a5cf0708ba116c51345358a6a152c4bd83f912d9152e1fd840717c514d64b58bc508022f4a295c0b10da5127e6ac8d5f0a323542241ca7314fa100c53643d18cd618ea0bfca4d08b205fa1b7c45b05c23aec24342d587a20f4c7e44297852e32542b18b26852f15842af8afc84572afc59385571a9104e61cd80e70b91041e21382d481eb109c1b74077907a0a7c115884f00ee20f409c904d01ea20f4115890b107a08ac14b810701ce2eb2083c297053608ac09c883d0276120c083870b0ea2127c0b98677052e0a6c07a822b027220f409d8483020e1c2c3ca8751093e0a8c31a854b08ea1e14485449fa04a0902241c483045620f44784483827601dc115829f01ea20f47f181390c2e0a6c34184830caa1afc5a4818b00d61dfc2958c070abe2f02241c83d04560a5c5d6443f8c2615642a144398c2626821adc6830d020d6a15ac39701ce195413c8153093e14aa115c255027308ac03b80f505360a7c14b8005112a05144458893027604e2115c29b053e20e20c2c7851c5a3c7a09cc0e71fd5021e2cc8fde80fb0bb4115407785360a5c14f80f500fa105c120867706d609fc32182a900ee11d40438255140a2fc422980e7056a20da043cb4113d2021c5a64077855219dc34183f506d60acc6248681099204cc09c806b0ff2061413980771df106165a089e9169a039c3954139855204e45a089e9169a114c0738ddb0c221884385852b197e1d4434981850af614d42a3889a82731dfc13980e70272376a1b5c635091a150215ac7570eb21da440c8e69087d083e0a18b80819b1ba4427408781ce114c2c8407d841e021c341841900fa033414b8419056a00145cb420f810e19dc107829b052e0902139cee113d1090659c82551759023642489f080fb0a5c043829b0cee01f420c827305621814805864316aa0aa412a8b3880fb213442a808710a2090414f829b00fa1064050849b079a0014046912d1f563f84893843906d6120a42ac2970561214625a8241010e106414f829b109a023406c484d852e032a120c087052e032c20c81f90cee090425a831701b9009602680249087050c26740879086105414f829b109a021a0fcc3a307c1021e04381f8909b0a7c0a14843882a0a7c14d86771085212e0a184c8908709cc42148498552281a423c2a91415211630a861714c9210e49d884304be27ba421c2531275210609e8135142120fe13990cb17811dc63b88a45026a26b241ec6770be520ee4048c08827304e441bc2a9204903d61d380f4906b18845f24831972634aa416c55d1b9d090623482408e0f157c38341078522041a05ec637017920ae3148f5a901b155c67b47b788a21eda3ebc5590fad0d8e0888b84822f137c08b410988b2042208ac36302290ca62bb8328893b1aac24e450b8a161672402c56520a507ee20781fa8ec3159c3b047158c461c5221ec28b08791b1630a86c48a8b194c2a247ffa3522dfa3fec5531c411fee2a98e028fbb193c4b047d38abe2ada119c55d04651f462a98fb481e70a2c07947ad8c2238623d2c281190d1e4e5b88b76812711ac0494483890631fa3bfcb0317e1007600e8e2a8ee304f4732423f88ae0b84201823e8edf020c0d1476b88aa3224268475388e202040e9c42703a514de22b8536859b134c16685190bb6121a3a2c47f1f8d04fe2b8813e8e7f186c58c473d860e0c8a39dc6af1c0112be2ad84ae8e5f18540a9472988d60672392c45301ce2dba391c2bf0fb91c260b683e68e0f116c7bd43f38c2a0fca381c0730d91090621187f9074609041f046fd860a18dc86446df8d660e3c743435185c20e5403983508d83100409846bb8aa21a3234dc21d0a3e16045b4855d236d041e03b845d020d1a665a58255183119ae3358d550b0e356a335c57f0b02354a321cb1d183918ee6ac8d5f0afa3572316c6750ce615242a386090d32110a0f8c293006a117c8a381f08bdf1a0c33a83830c0209222e7c46f0785090626290e9099108c611882830481172e56182468b930cb41c2853e820b1da43cb86e70f520414253422b8ace08aa2e2c3ad229d060624783a7030116ee0168609011d0b361fb82cc8b5b0aa434a45978b8a17043424595874a023a26dc4db005916468d488110ea61e5c2f782708b130a4c1438aee855b185415645438caa40522a0c2b10a9514f60e382f48a731b642f384e48a570a1c0bf8dda89ef08bc55a43038d660c0a05ec41d0179) (ReplayFast.packedGroup 6 0x318437287f1000a14a46c18b60804f18cc5328b23000a184408088e90dca1d743d487d910822a9c1ad82d9004e0fd4098862520fa27dc567882d1e3e011409d84750c05009e19d802f014200140ba83750b7a20d477d8f6521ae076c0134835843a20d2553c41d060a42941ba85b70af63964541c0cb1b79210608088e914ca2c8c002884107ea107447dc1310c4a41f45e28bb30f0a2f6a420c10114ca2c8c00288fb15060d6c16c839102e90d6e30886d90ef21b943f888d70c8217842f1862509ca1bc4656410194ca2c8c002861110821b943f88aa702022ac429483050c221b943f880050c82426c2f181590f06054c035824b049e3d7c2bd86eb06ea0d6a558c6110dca1fc431c81e7149e19020e2c2b10ba504060e281010c812a9e31c8aa307ea079c541c2f315052a8e30886d90ef21b943f886410bc2178c0808783090e054c4b4807313e504062f18bcb12e604044fe4a85848e09240ac806b21361cbc5e54a83860a29e61c8831c917b001484d88bd0261299673e8a5f855600bc213808314ab032c06d41e18712078247dc6550ca223ec6d68a15006a308a529c25f127a11644b84a4f8c4a097c4b64841829219543288deb108225fa34ec46f0d3929361448a5e867f01bc19f41838516060a525c28d13fd291662b851b18a1285e1448b4494270a041468a1293c7291450b828513c52916143829315d928fe2bf882a8ff3020c3fc4a0d885a0e2451f44899a9e146c6ab43a789120e9a4dbc39b09021c924d9c9b7136527ae22e89fc93ab283428f8a4a925724ac4ea828513d528fe17681748a5314a4201840912d528f65fd840317a128de696851b1a65283652a851b149d277e4fa83f913ed257e5e683f917b923ae4af8b428047277c01188ea921b24345064a3397ea11644fe4a3197f60ff45f04a298b3a1f9a513cbcb07f22f6a512c62517b5288e3128be0886f062421b4a118bfe18248644a0d98e2117c5194a0b8a3622c24b0c2f3064923864b088e093c3178c31190eb13c22eea4f2c38b06ad27867cb8c009247188c491452992e2101c5e4437786ee11ec67645238a462a0c28d8a848a4714a42918c4e91c3238451749df804628c24ecc255168d239e5fb8403179907160e288e692b7256c017919b0102273e21389a2939318dc182840f07460fba463c8c7176e116c5e449c59df2115472e43a7874e3fda4d8c60d07dd26b65ff840317a926ae145828115912676144828b155d24a6494845908be2eda4c9c993146e116c514499388ba117c63a499184be25ac22e893c920f241c5e4845913e9263e22c84571389258622e845b1441037e0178083084e051406f493b92762b542a98ad89277155c2b08c02926b020c810493181120922496c9df13c124ae1498287156124a64f9845713f52356136838f11aa1fe424c4927884e0d5235ed1730d7924964928bb108be27d2492c45d08b627ca21bc637086d248e3128bdc8b2315dc2c8491d923a28942288a3e923b117c2298c82923705bc5c749159a3211dc67a4913a1120922094cad5180627f45dc865102512446140828b15d91bde0b786f6921f19543288c5c921b117422d8a249213095459f490788ba3d5a147c293051e27aa482c28105162ba2481c29d113b01fc44e490184be25ca47dc6550ca22baa2d3c4590b4d23e62b38fa891eb30a41fe8c2c8eef0c34834877687770eec4ce433588260cd242cc65d10b123ce1ca8f9691df0e3c21688ed860e3dc2475c45b1445239e4d584031325176e2ed84e891cb157c81d48e388c21a12061c0c301ad238622f8c6c8b93172468248dd94a62ca401a8c9691b715942c985cc878f43941e383c9081e118c24948d9851a283246ac6b302a1234e09d89c891a3039c03348c99fca2042462c28b15cd12e6359867f09721732460c38902e907c62b181f087e70e541f948bf88ba113c51e45a788fe184483585a70dc922f632786511a95169e2d885a720c1061607381848e070a34788440d880e1c0a0fcc40d03f115be2b78da09157020c6bc48a58afe139a450c46b11192276236811c868300d41a047ab8c261eaa092c29d02490e16073839b070a1d5244cc3a5219d225e073839b00cd224e10e86f48e3f1c7c0a24741889a3dfa14fc29f0e81224614e80851881223e0ac850890b3187c42c46038af616bc30182a3059522362bb830a8a6f04f429b488b82b2389a302c2b10c091f2e117824a8f0f149433382e10a5e17842f18ba91bed131e03f84c68f0b116c170823f0bc2178c5d48dd48a5f1c1c708418588ee0612217c42f0282438a082c60b1009040620383f281fb11dc08087af0a5e1e1c07e87ca8203040408287848f7715a485347418aee07fa273c6c70ab2139c2dc43019bf2057c10c87410f7503ae196830081d303a407591d090ab0a0442a44ab827612aa443c4610916182422147e180d61b22255c66109561f8489d43db851a114c5b7400787b6001a441ce9d01763ee2440c0ad01523aca364c5df0bd21b2243fc3950e5d21f62b7859090f70a1c392487988d2067243bc60d132d1ff62c387fc847b118c11e453ba1da14ec85d48758afa20b2439c60d079121c60b78dee8a03446c84c8501220521b63298f8c87a70f4c7e8486b853e15d4598411f8d5a047a11fc55f047d219e2af84d32035219635988638ae2))) (q (q (ReplayFast.packedGroup 6 0x28c6002895b14590ec632886110dc21ce420183b11b0a2fd2516c6391cba432c4c287411df1256e31c895b1ae928962a985551771288e1bd913a942b0aac509c083020d13463f887f30f661342230c4610339282603f829d0235280614e847303dd21661c581748f7b01dc30f88590f7a1282462c46f0edd173e5068d748827104c1d185ce8f8f1f1c6ba448d8d6618d42468e7d0a8105f60be81ba81d715fc07546b78502231217fc2ff0d6e03aa4fbc6391cba100c77c49eb82e22e3a263c141098d1cd64b280ef041a1cd24d0c10b0d4525fe0b7802f037e35b411448ef8cb618cc15e860e8f9723bc6b687ca91df009c47747cb8ada089419b41cd8f1218441ca81cd0fca01ac3e541e589aa19443d987e51b8208bc0f249538846268a067c4690846073c0678b66929f00bc7ce49418c7235d40a08f58921f39f4302490184ce10da432c65b08c2219246cc9070d662362474c00b02512366492832902512356146828913d10bd65e882f5179922f65d28953181122465e88bcd173a254c5ea486d85020a2c570456f8d56195c2b748638cae1aac43144af8afa12ba42dc555177d21065f08bdd10ea2b3a41acc0515aa21d460047fb8ca2249437287d38aae155456543e782de0f9a3c2c56d22b102561c480948ed720044f9886d13f10cfe19f8db08e83100c3c247258c4a2e62147c3fd0e810a16142828e8bb3156442d442f88da10ba29cc67f18350f5630883d48a671954392450b88061daa268c6130a7111162ec844480b31154268402980b200a2256c45b0ff50d6e22d87d281e7116407941539766115c5ec40bd9cee250409e8a42804f009c285815307ea02f473e80a300fe010205ec27f02d644747978f63215e14cc30683f9017a0a0446c4153804e0d6c285802704fe099c0b5911d1e5e20948578533142644f43c384ad02a501be03789aa8fc30a2c140894e8a17009c285835a8d1b0a2c1408ae28a17009c797828106d90ed62f183b513e91336042889109990f5e146828113e10d6e73e89aa838b0a2c1408aea82a70a341408a08804f009c256802705563d8c3068f2f017a009c15588250d1a099c6e58f630c023cbc14d816b215e44740028611124a0f5c0a9802f1ad223a40dd821506b60b5c0ff82d906ea19cc18f850b03890f5e01382ab053605ac8578f6304ce209434686011e5e1ab4017842d0376071428583d68d1b009c7b1860b0dfa009c1a582671b960aac7978c61053605ac857911d000a184449281310dca0fd43ec802f1ad2258410a83750b7a22d2256c5770e6d0af630690ce804f009c155816f220a078a013ce7d0556009c34f82bd095a16de01785b716cd12b6041842311a90af601382ab0d3e24ec474800514be12b441a8907053a0af2256ca5f004e0aac18290a5095a0e2c1794603907615840e045d38c7214d22dbc38d05e50e9e12f896886a71264262408b828e022a013c02711690b6e14e811d80fe04720a9ca23000a054c65781310ca2243c66a87e10475054e51180050d1e243c5188130825304a422e844f13f104a65e3845313e904064fe845317d100f65dc845717e9009e013829d164604a401e802f00fe2e3c1f881590c161bf41a589a307ea16dc45e403d9cfa04a45328b23000a18e401e85350202070456c8e2515bd04060028f410c7214d410e868d16c100f6094802714ca00141828637007a0d4c1d38101179e113c5f641018f06113c4b78bf31742101c1548e24807b04a45328b230202105401e4129804e0a7459180051cfa04a4017807f171e23a40ac815313460fd416d85b78896046a16dc131213628920a9c3f10c1a02f606580bc825318cc0138a651646054c16d835302521e0c22787c286a7112c14e909e85b72c8c002863905b604a4090884085b718e40f384331cda2ac20a9d0f502a618140d9ca2d08aa0b6a0a9d0f502420c1414e80050c221b643c583530262178c3c18a8502a60ecc7af80f100d60b642bd824f0dd606cc7eb43538c0a14a20d6cbcb1e2227f2013ce7d004d00de5278130804f29940028027006e26441a9892507122dac85282d9091606b41a58d851fb21ecc4ef87d908ba2b345ea857f1059122e4f58bca86a710b401786330d5a18147158541096a0d4a0d6ca0108ba2f3a094c6ad0916150201bc02714ca2c8c0028611006e31842db812907122dac85282d9069604c45138f0b17bd04a600285b7005e06b4013842d0c222c8c01b8c610dca1f6430f85790ba604a45b583750b7a08546b480cb1c562a0412284c2825300dc5918a65004e16dc216802f05b204a41ba89608253184463086e50fb200142de82151ad205648bb81288ba710b41828637150643222dbc03718c2009c5328b23000a18e42db83891e82174c1a586028ba700143088ac505b2268448045b7964600dc6308a65000a18e455183f50a6a00f6182863714220fba01bc02714ca2c8c00286110c661ab401b802f085a23a437287d9007a0dd41a9cf710562014428585d2807b1ab431985b70af6071201bc0050c720d4c01b838908d600f4420ca4f0c0714d40984353800a19542ef85e90ca22854618840d12fd00de00286391546181429a402794ca2c8c0028907004e31840808835083a0c1431b90a50c0612b41a990c9006e395a41ac34b11ae04c2301c02f083a0c141eb41018c22) (ReplayFast.packedGroup 6 0x23543ad814108da0b4c48484190e42190c10b800b0d3203ac5814069801a0aac002806901063cd430687f912a6092413f8639005e21cc3854069801a0aac002898500d2432c155800d12b6235431c8d75000a10e416c838916d501a64c2895b11aa154c23484230ca218e430884390dc20b643a381f907c20d541e5890907262c0c067832d22a21a644b28d7d08ea12042bd89d91b1e190a031c65111aa1b9201ec9fb08a62f9a006c03d089600341558063142628244834063807a00341558639138a397422c8ecd04e500f6006803d00c601a40cb840307ce07b612e8a72832f01a4155800d007a018c6b681970ca2001412e81fb026207b43118a73004e2fda0fdc55710dd07b612e85730ca2142c09882d90bc6188c397806b03da395453b41ed82de0abc1104069801a018c39688a680c700f400686510556001431c861100d2099c49d80630dca1b643ec87f10ef2268c6c282d903f609740f683f50906100c0138ad311ce21d442c8a3c83db194401e806904ce018c308893b0dca1fc44d180050db21de40fd8d8505b200340f686810d060d720fdc03d000a01a4328826700c6184449d86e50fe2268c36c87791b8205641988d8505b21b843a3800d05562b345ce825d038e07ec5368641004e0fd442c82f484cf01a401e865105560014308829b00de229c1338bf504ba154c26a843903da29cc37183ad0c7a405c7b14267855600f4034800500de229c14d8403115e07b632885531c4e04c40ac85e3049e01ac397406f8c720a34140825d00de0f5c79786dc80df01fc88e871c80d300f450a800c80c701bc071403d801a19440028639007a018c72e89f71df201a407781ed0aae1a5a0f6c1310a16188c16c89d909b241fa077c6391aea19443e382670d3227642a88ffc80d318e46ba800d0e120cfa031c03d0ca20aac0028639130a39746ba8ef90aa6018c21c805905b2188c31289d9115a2422031c639007a3be44fb8d75130a0034155800500c61fc43208d8d0bc618944ec87d112120b64456403d801a194415580050c7201a419a803d1cba242431283fd0262155c2a886990f8e1a5a01ec2f1007a299c19f4069801a18e472e80ef07fa01a2077c9850aa6003432882ab000a03bc21c813105b21894209890881df003400280630fe21904312806983162422031c7b3142e0cfc6e08159053e2352006c00d1342231a006c0630e020014155800d00c603bc034865104da1f4c098862304ba07b45358027177507b632880050262178c12e81fb0e5e01ac11d81530c46179430886e10c9a0b241a68a6914c227040e3826f006a0afc0f6434d804e22c2164c2ab123610dc53b426d800a0aac006806301de35b403441fb94da009c87540698ca218e43088e5d1aea432c77c855500b2142c37087ad0c46189416c86c70c86276403480c5115a1a645118ace81df003415580ef032f07ec071819707ad07ee4f5806e81df018c00680050c720cfc07781fb1aea432c133806913b21f6c3f98d8c83f70a2447540ef85122d0a031c00d0556001403180ef010635b4088868f0fa60b241fa826d03f627ec5db8ad317ce2e8c19680e7038e15120fdc08307fa07ec45442c985560034002806301de35b43e98651026209740a9876f0d0642bc0b7885682a7189431c8757004e248a077c6510c72184472e8d752196155437386e10e9e1b1c03480ef07ea1d4c177892704e62c0c0ba832d06ea0d3401a869681df184436c87f30c721eb46c6864313b2031434c837b11ee0b2416b40698c7235d43e382670d3212bc4ec4063801a0aac3a9803d81c635b446a400d8556001400688c71252466c04081530c4a1a8c136823d07ea0b647ec803c801b289432882ab000a18440778731101a1b8436c87470fe601a412e88fb079a268c26a8e270872253c0ac8021066207a4388806b049608bc393802713c218f41d8914f17622b3403182d102ba1d5400649e193c204c2393ca7314d61d04536471181de18443288a25000a0aac398880d0db21fcc03489a3129e097437087390dce1c441da8727215227d45e48acd02763db24d1c0050c721c2c0e580271b1a30024a7c0ef05360014034825d0ca2184451282ab0e62203437086c70e8e18e426a8e2708720564127824700d608bc1da863d0906453c013894f075a239c51e853f17610ed630886e70eb6001409883b513c211140138a6c91f7235c47d40698c2219445128005055603bc398880d0db21fcc37387110c72020c347806910e627f45fa8bb90e162b545d2802701e630040738d8d1fe22fa2439c0831c4e10e40ac82d9215e092c341887280d3020c14d8069215e222c385480d901a1a3c1eb480d851a27ec4f989fd0e8227d2398c0ef144a194415580050c2201fc39886e10c9a09741f88b8f047608bc0ac8e27174a29d40348ad504de0afc4064731855603bc03f828100de447412e871d847629a20f4cb9d17462e943a08b9a83973d9c5e540ef800a28b43288611144a28c446a86e70e220aac002863901de09cc12a8e5d1aea432c4c2813b155e10e401a82d9021a109c017806b03d2268a077c6510c22289451888d50dc21d1c37387690e220aac002863903aa09cc12a825d1cba432c4c2813b1c4e10e401082d9124e109c581832d01de259489c820d029a2cfc0b281e90e3a01ac3988ddb0395)) (q (ReplayFast.packedGroup 6 0x158457d43558a321494607434d869a0d3c28c8ce112290d3e1bb8d1f08ee33ea1a6c33f0a32172219fc3771a6d0cd62ae85611a99055e5c984f1106211dc681409583ae2b7404a834b0c821fc43f78cbf066a37640ab8b0d20a22c4a19ac9e7166a2ca421f8af085eb27543088c4913c6045c4d99001146d0b6e33781ea85a721342c48a18859305f455542bf94a2345c629870f19910abe2b285d6853f41540548fe084e7489c59b41b5836a03c2136c61503e1099e2d08448844315b45de41fb9102220a0f2c9230261073e14389b6839b15f42dc41ad8c2a23da0a0c43f1bf5045e08b814082fb2a2c1968a9882db26f469f813714b9054e0e38b06828333bc69e8481069d045e5b683a1069d04061828637136224c2077c45d0caa0a1c39740eb9ada32e2071c089049d033e0a181ce812b025422f845113b902564ed845315e501d64e5844f138d01be45f8cb708a628ba034ca8908be2732031c445026100a631283fd0261003600688b2804f15fc2c38c0c801b009c0148573001a0bb420240298052112c04a806f0df610aa014c00d0052141c0134029805201a403a8063012a01bc013800d05560014308897f226635b407187fb0fb2204448780cf0f6101d6155800d1206018e0148095001a0aac00280630c2219444ce87430dca20443ec86391aea1a6403a8643019f18842bf838700ef0afc2dc4075805e10643f3857b0dd608a41ba80751c79018e0148095004e0034155800500ee018c506825680c7184403480630f7e235431c89011aea1a6407789d902da00bc31e84d70afa05f42824077801a0aac04a80770e2d00a6155800d004e0254014848d0ada10641c786df0c6e3f2c882877700e900a631c82ab001a025435985a5083201bc0028611019e26741c6800b1aea3be441f8b0303260e5c196912722a200bc1c78ef7224a3d8400783650051033e01386390f8d02560378027001a025406785071249025604a806f004e194415580050c721844067815301d6038c0fd81010dca04c43ec825d044225fc53641018556009c04a87cb001903ae04a8d6d004d033e04a800d12060aaa04ac06f0c7202540678ef908ba09ca067c00d12820aaa04ac639001a0aac01385cf00de003432882ab000a18e44a088d5012a242477c862507f204c204ac555219501be013800d05561c1404186b880d3154442d4043900227cc22889f8804f003403480430556009c037809511d1009e155800d008601a403780cf09160aac006804300d201bc067800502a6097408b80eb02020a540a0845d13be281c4e0808d0f22009c2c389fe82830aac006804300d201bc5668bd514da2e7401381c705521ff45e6410181d60014155800d008601a403780cf022e04a432d89250c3e1284080845d13be275c5018a07043a1aea080c04305560034034806f019e04a432d861f124a1284075800502a6045c12e8611178a2f445668bd514da15fc10e8027105a1aec5e687d90d360f3c0f240eb85560034021806900de033c08b825d124a0a6c2bb88d901d611744ef810081d701a414d82ab001a010c037800514da03ac0138f2f102a224208bc7c10251040650187f7140d03ae5e888a517a9033e155800d008601a404ac44b05b501be22586630cce001430884231156020c1e582d9022204046c28779020e1daa034c043001a0aac31c806900de3be4227800b160501be31c919b04e6117c0c590ca80d3010c00682ab0c7201a477c845d128209ca034c63912b609cc22f8453219603d45814043819e01a40068651055618e430880eb00861c2c5e580271802045c4878c0900de025456a86d5054637b44044095898e1ef404a89fd0e361c0c40841178086033c31c870b004e300400682ab01d610640348651000a184451281170dca1f644088095106a0e3c3b94095904a3cbc30288bd1809010e00680eb019e01a432880050aa613540a084391c4e0b640ac81ad121e010c1c681cd012a08bc133862121aa009c3d842678c2217140984095812a091a0e6cacd17aa1f745e8404388d610e416c8042835b033c00281411c4e056419882ab171e18442a986510dc61d443708747087200340758069001606b433b807706d607341708acb176a2e6c4f98bc301ce365a0e6cbb1173a2b343aa8bc6835b001403486510c22154c0a0825d019e0aac7138159171e0034075800b06621b8c3a8843909aa093c123806b045e18141da863d229e0eb40bac9f5173a2f1c5ea80e70f490506067800d022f050415540eb819e01a432882ab000a18e4308815301d62f6c3858bcb144e0e54013864118021fc426b87e5039a08bc0b583f11276038c0d640eb82ea033c0a98069001a194400286390c22154c07581310dca10e43ec8117071a229c110c3f90eae009c420411785b21b4a075c00d055603ac08b4175819e054c0348651055600145128175144e04c4037c28b00de2b520baca25019e054c034800d0ca20aac002861109aa050409886e50dc210e41fa87d90e8e0b6412e8197176229b4013895f0a7e2f441c78174832f0fe41708bb2828309fc44e811780de038a075c4c7022e26aa067c98500d218e477c8d75001a0aac00280cf219603ac20c814108720b644604141801a0aac13f871711a903ae2a98651121218941fc813112822352067c9850c720b8485484390f72) (q (ReplayFast.packedGroup 6 0x342cd83d1222a02c47ea43118566105408083d50146187c200800b056610540568c490dca204418884750ffe050c24483cf879e127a188c41507d645ac18885490ce619fc2624401882a02b42a78365071211ac2028545061a0fac25b84890a0a16c41e3c50f18310e5e1ea80a3011a070441d8173116206642b086230a121ce44c886e10f0617a420640f1871215a48b240979cfa03c404b864903f20e5c12485ef0c020e0c339833102d618340b6c44702da259a198c60b0a9105b60de82b30292124c4c3894d208e430c0e3877081e3096407880970c9207e40b7816b02b2052401b82b30112092430083d9013605b42f240bd829202f20b6c90702da0cc461c83fb17a10eee1dd8692877f182c4ae4397806e0222198c0a3038220ec45881db0ac2134c28c84c682db028c04681c11076076c2b08331108e05b2198c08d107622c40ed84d3098e14640b340f1812e19240fc8149006e19140448249013600cc834831301e1025e73e809685eb00143c8409790460acc0a48063012e1792150c09709b108f609a84ae846f336c69d8cff0876357a113c6c9199507e601b80e2817b184c05e8ddc83b7193c32a8bae82db2f941f98bd482cf30e4089864f0caa3192089c3f317a102562ad85591929018e12f817280771b2403140379cfa025401b810b084211a40b7816b02b21e3c08981b702861e7c0b38499007613241c486730faa151c0068c150b1211920b3c4211392062c0fc82d9061a032c08586a9072e36f40a185a112ba003460a8833110a0a84427411385660014065814303f61e7c0de881f045206e2045c60912b900de73e8095006e059c0b587df02de022c04d80050216208c05580a305660524089408b812a05ac0518037029205bc0ac823913920014065810b0d52208c045816c8373431487081db1ea5066641d8a0b02e505b61598489038220ec458856109a6131a0b3ce7d006e02540b3834506360c4c18c8c770cfe19d47174167812a05ac05182b3081e109401b814902de0f041df809b068a0c6c58880050216208c089c489038220ec2b08112806f39f4159809502d605240b381b7006e026c0028823091202340e0832f0dea087446540378566052401b89c90c920014065810b104612542d0848922d6145c2ab4037812a05bc0b583f5084a103c01b824907820efc0b3831b1cfa0d5c085836501460acc04d86b50292187c00288230b9212220b3ce7d068900de11b803706320d1201bc09502d608dc05182b3081e026c121860d084a0fd40a4816f18ee37441e3823d08960d940b38033062641a407884eb107605cc01b852505e9059e159851e812b091c3068601012a059c0b684690332042c04881431096133c24c830907dd05b61238331012a05b404d814902ce18048d282b3000a208c39b84890ad6155a0b3c2470c161804306816708d206640a1879f045206fc0dc830d211a064433982fb2191059e19880a3048e1834305809502ce46bc30091a5056605240b6809b000a042c4118849044d0c2e249814905660034285817302ae122487b907509c6301a113c113091105b6300860d0196042c5c84113837a05cc01b840108122f6204ac2470c16093c2108425081e0f041df809b09e60254412860b09e605241fa83310566181c35a830b111a15ac0068173191a044c26c8489062605b43b381f682db00340788226822726ec4d7899f137a3dcc3928744812b093c1df82470c0e187c04a831b09e2044a04ac331049e103c04d8421084a05241df83c1056601ac2e78313012a2c44246819119ca003450f850b02da17960028488891b093c04d82470c0e01ac198861f01e206e42cb882902920acc0068a1f0a1605b42448227981e416460340958b9e0c4c127840f013610841df83c1084a0fd419882470c161804303860d0c3e1ad4342854f0bae089c223848d0af60d5c0028094891b124c35a80a302920acc286848d107605cc458851b0b91175e11481b88b9f108419883458566042c1a245c982e600dc2a2800c806f31240b98043006d17164bc897512e641dc4be45af95ba087460c4589910a213c15089328b0f335c1378c328aaf00340b945458cb2200a29fc65b11c5030643b8248815b03047e780ad1dc5030605880c11d2911960068464868b032c0a48495104613641a2832f11861b6c467451f837a1ba440d448b8566052405e8c051076122c824450b801a25ea282cfcd0152410a278c689037d13ae244834d09d505b6646814903822d540b6448d891a25344c387cf21851236246811709d73f44054904689b3136405d80a91d2913667d980ad1d55131e3098e82895f097c502448d891a02a438a448da06e412c2d79042891740dc2da904289133f4c054904888cb26e44a3899f134e26044da898d070a2562228cfb10e5d113e275850905c23262222c6530caa311a20cc6530caa30fa209c6530caa31121f3c387072634e423f8cfc87c3119464043cf8912147c2928d44869b0d3408b43b591ae0ec647883a1922e0fdc47e4397800a0d944f1891d22ea247a1c9caf9073d0d466818ca71aa2337c1a88a5c80472384486802320ee264a1a0c5a10a8d0a4e66387af1a2905b652e816d194e0a4c1a04039a22e42b4814803921b10dde1bd82d686cb0d942ae855b0ab22bda1b2c365164a158c64943658abe) (ReplayFast.packedGroup 6 0x83e046845d01b907ce5918c61001a028c1ea83d102e603ec372881103e61b3c59b83cf07c6357a0bac0190046162c01b805102d3003415980d382e6034a07dc8f108ba213a069c005125e167c41b405189ba00b201bc02312fe22bc1b28023003203040518051124a00dc3c78c61001a184c1e881730db21b8c3bc8cbf03e61b3c6ae8cdf079e42a4653403780a20d9401180190182028c159878f01f605640a1803501a600dc4ae40d38c261b643bc80d306aa460c0b482e109d2134c60641699336336a069c6130cd21d6436c877922ea131c28485e10bda326c09880d302e9050e458819909a6076c26340fb804600bc0288e3a81a70eb417080d31a362eea069cc9d17810146069802300320304159861f00a21914006857902e600bc10289610986397a060c42301810146011801901a6030401782f30642366c336805081bb2f541548b9c8183020c06040d3804610b400cc0230032007601784310c920072047c2470073182c01640378a720d0200cc037014600640ac816f07aa00e4006854d0532301c55f86d90ef2050c60a403981f6008c0178037003205bc0ac82b3032614c42b4802d0c12182c2fe84dd049201ac0478005028a032c2a38a2b092a0d040c880dd0af605a41c583f500720d5c0ab891905b2435406983bb11fd07ce0068c0e828700146e0412d99ae32844798cfc8257055c24990c317f22be48cc40fb916e008c01780fb056604ac01a8037143a008c05183f5083a0d2c002852d026104ae01b8a1d004600bc00c816f02b2034c07dc1451cbd034e301883b01460fd420e834b000a1bba01ac64f0caa367450d8c27006a2bc200cc03701460acc0118247045e182c069802f01f632cc0dd83d503223394006854d053205cc0bf801907163dc460a866d02850066123802f037606fc0c88ce5001a182c6598601049e01ac0c9829712c2171c2868019060a0ed207dc02301a600dc05182b301f604ac14c8173183218ec4bf83d519721b944088247045e05fc017860b049e01ac0c98019025a1bf41da412d87a2166c83c90c71eaa2fe40ef8e1f165500668398f4f1dc64304156872f003201340a682d1073217c2095c0fb02e600dc14c802312fe0f5406982470c16183405182b3005a07e41b281f30926055c88883931ea204ac653803514b903ee01b802312fe0f5401780d3048e182c117860d049e01ac05180a10326003401681f9143a0d9407d812d11ae07ce4bf82f3048e182c456895c825b312405183650cd21d6436c878b056641cc8058f4f1dc60064015804d0d9604b414988dd0c421e843d183730b0a1fb2096cc4902ea0ab43d782e1176903ee07d812d135903ee4bf883b18920f5437287f10c1a3b7c0f988b1092a3ce2069c2470c1608bc011824f00d600dc05183f501a6034420e80fb196606ec1ea819119ca00342a6829902e605fc0b3839512761cba0b3cc3b1bbe2c3a07dc60b045e1834051897f07aa083c14c81730c7603ec1f0802d197211440bf40fb82e608dc31d829907aa028c15983650dca19a4408875902ce03ec0fc817f0e5e178c1ca83e71a0503ee0ab84931ea20e4c82380fb14b9083e4bf860b0c1a028c006802d143a0d940f981f990a2111a0f9c34b18920014098417f8b0e2c1a0b3c271189605fc50c4143800a20da09ac5670a9100de1598023010609243068601006e0334071c173012d033621483c50cea1d8a04bc145019900de0118083001a109c124860b0c1a21441e24023806e008c044823a80df193c37782268047025c3c78037004605ac0714023804601bc080c16f044101be080897b006e04040de809700460e3c359800d0aca236c15780ed0af601bc09a81b70e7a0fd417a897c826b0cc4123406f80de038a080c03701c605bc01b80970046038c1c782b30c3e040404d81f9001a05cc0b38135015a06dc0a181f2826b00340b9854d07aa1acc05183f5026a0fd41a886e515f20e7c188875d08ea15ec25c85d1099608547d641358a9e2afc496853f026a0afa0fcc037012e008c071810101360e3c35982b30c3e0c0c46d82af036e1cf425d82a1033207ea080c037012e008c07182b3082a032c037800d041e05cc33f80ad036e0cda037c415071e1acc30f8659055e128417981b70649008e04b803703f205640b7802300de04044c8899908ba251a080c0a3106614d4287909b12e501be0de8159082a04042e24023806e008c037800d02cf12bc22e8bd280df112c04b80371322203c2a54023806e025c0fc815902de008c03783d50146059c0068cb90a9a1b9440885350a9a0d441cb8af9070e33f452c83f319ad059e0fc816f0046026c01b809702b201bc1598167015a06dc29a82b321ba097c2d74167806e025c0fc802302b205bc037816707aa028c1fa830d04be41a4189863b0dca20441a883110af614441cb8e1f19f2295c1f98cd0872f33fc66d83f314b50d466818cdf07e62972186c0a303f205640b78023006e025c03782b302ce097c31d83d50c3e0a8409984c1097608a471e8545061a0c441a88b3686232be43d1430d8af6366a0b3c16f1a420d92037c0a3011a070441d81730ac2003429a806f1a422492037d09b02cd008e01b81f902de056415980970c3e10540658101072e02b420083110896008c00580f10a8a01bc18683eb096e12241aa83c68803))))) (q (q (q (ReplayFast.packedGroup 6 0xaa45cd401b98c21af40ba401981160f22004c08d1492116401f400184b20064004846d0c3e0004181800d0d660acc00d8053094217ec1ec8173040a06dc3764055937226344da899903d60d6a029c00100360154029800902de0064236861f06060e3c02e81b70b46174202ec38f060e448202ac019001211b408d800100120e3c00c846d0c3e0c0c006878f02e6044400d816b02de0acc02a82751a1e12c44b08005110a06dc0dc405580320004004838f00a61acc23683530032187c00480010566006c0b5805300aa11b4181800d0f1e05cc0b784b1010a06dc7c5801b04860064088805307520172042c0050239017600c800908da187c0008303001a1e3c0b9838f05660c7c102805d03dd01566c081d080a70024000838d001200041c7801908da006c0b780c9082e187c181800d00a60bcc562401b80320024000846d0c3e0c0c00682b3048e181c25086b30e7e18041ec81730035014e2d181ee803704941c7860107b20bcc00281bf11bd000673e8000802f0a7c05880bf1f7100060048001001a1e3c45b40078c3a0452000c0090f1e00640b38249010a005c0b783f11ec60acc003800908da00040028d2112ba08a43048063088e126400d811c800300640b38249010a01ac00b816f07e214c41598007001211b41e6800501961bec690895d023216840c886090bfa000420a83ed096a015488990c522360834029405582e6435402a4053a21e3d4c7e9900f00a60d84295405582e6066406e81bd080e01520b3c007077d006e29a842b02cd001e73e800916be006c00c82b3000e3d8c1f882492142021400281691a4208a40bf8173037222120bfc005056605fc0dc87ea82ff0d2c002832f01ba20ec29a852f117504760dc8273222d0156320817f0fe1001e004801908da0474306800916be006c00c846d0136044408d84470232090c24c81690006001c6cd80550cda175a003c0050c1618041598f5f21921f5402a8d2109ea0bcc0eb80070382076425f911283d70a044c041e78b3e079a00dce7d00120064064846d0036005c12490a102320c1431b82db0c1228442898d2120d20bcc563401b8032002431b83050c1a11b406581eb1b31002673e80190566002400280cb025a19fc33a8547001a006c2e681ef22c210c418d921103f606f441b882e83df0014159892f02e620da00dc00900320d8c09684730cfe1cdc2a3800d08ce19d4065839103ce0e04324919322c20bcc18383f50035079e159892f110a233449b893302e6163a0e2c28115dd054e66b8153186505960b28e311c6d04be630868d0dca2044448409981ba07cc0de83fb0131045e27e84fb211d034e24490c5037e1f8c4a8401b892631a462482b301ee071403581e700360d3487f910d21ee44647a884fb0b560d2464c401b8926446c880910f21f23d4c88b8fd306e2014c00d80d3022e04bc36b85830ee9079e1b2883b01ba22c40f984d310fe079c28c891083cf21fc1b7886c838b17bc08d4101812a04046a641bf9ea6443c1a490f882cf0d94624800502cd05fe3c4883b01ba1c1c3d78bb482cf43545be81310fe22414346870710d9002600c800900df11cc096400980320024096867f0cea1cdc296806f001a168c8c988b680df04b423384950cfe1f5422580cb06c600140018ce504020c1c305916b083a106c00b824907ea0c4c0a3822702b201ac0fd90d50fc201ba096c1ef213d010637082ad0de21ce41d7400980320024239801903de427c00c4009808200241ec85fd0c5e08042d140999076037445881f3072a134c2ed83b68013010400c822100820acc0048019025a02640b385ff070619cc2a4859e813317f404c41678c3e183c3178d610b3904b6300809981320e0a020c019037e01fc0208019037e0fc4305911d03ce0804006817318c2246c1598849171e056411783f5005e109c20e83d5196a05d40bf81670e4a0e540fb82d9025a1b1426a81c483ef0c7c11a8add000a06e20f3c1bf03ce00bc13541e7803206fc48d802f084e081a0dfc1bf104a08dc0df8f6302d609ac0fb81b50b4106fe00c8237099a0a5c13881bf003208dc14982b300120a5c18b82d9099a187c127824704de01ac30686010c16165c2e0854907de112c0068c6120e2079c11d4297803208dc14982b30012187c18e85c30b7e1a1423382ab044d06fe00c8237099a0c84191823504e206fa149c019046e13341358a79062e08a4137827182de0bca137c019099a091c306860107de079c64f82b30382441c88583431e9d09ae1c88322846f08dc00c423b97a63ebc5d6423786c6032c84f84330cfe119c3ea8495044e00346e38200844f09ac485422187e218045b941f397122f92031c0630379001e15981d703823f4c887910121f2445c0038f52803339f400c416599ba334c66c414d8c9e1e6a069c34f067d01be03781308047193c3298bf28033008c00c8f630c022dcc06941018ab2157c6514013802600ac36686f302ca053486340d3856600640b58101001a1fd40694101803200de2b58736803300dc080803700320e3401b802300320304017842d071e25820bac00d180d04b636c8e71025903ee2b2859301d900de011801901820acc01b8d21001a05d41c0816f0dee0f440b980fb048e166c726822f125e2334137888482eb008c00c80371a4203040ba878f03e5) (ReplayFast.packedGroup 6 0x3794522408b9cfa0d94308850f104e0014529836d0a861f6412f8971129a288c4b4408986ca028c308850f104e0014529836d0caa150c09887a90c462fdc4ba85371775021612f897107fa25b203dc055146604c2031c51b0e810186443802c80bb1ab4006827f12222414346803f10da1e1c1b5818280ab2b542ae8c04809f158456d401980321adc482868d0e8221b2020c55905862b6a01fc5690e5100ee01f8bfe806b0b842ee848680670a2c1f1402b88b63e5a00ec28118bd006e7888bd28033244429289048023251c4dd889312b1002619a8b330ab22c9a003c28b038900060088007005e043c0008683000e00bc02080110b6e000434180110d02013c0008007005e006414e829500360914004401b805e38ea00cc00105360044003802f19ca0a7400e8683008200641ea800d04560bcc003802f0022000414d829519ca0a7400e86830082287413f82b3006a00343728811115a3204095401980020a74003829b003a1a0c017804100220a5413f8173001a33940a181591c75004e21487de8013032c0a280d6800f004400086830d020024009804f000d004e0b78cb30c16092a003c01305e6001a009c01100020a740038009052a0acc341802b1fde052400c8013063200ea00cc001052a018a003c009000e00440008683162a006c5bd87df07b21804125805d063600440008683053a0a6c0038b1500360a545bd800907b21804125805d0f0a1e3c159801902b200cc05e85fd143a1a0413f80551c7a171c22480611286252449c86d51289018615981490dd1017633b8681060e38ba02ac001053a0a54159800900220a6c3418007162a006c3c78b7b00320f643c2860104960564019814901360292019c08d01ba06f441d860300e6026417080531785006e00c80110f0a0024003800105360a7414a868304fe006c06782b30066052401dc00522263e847a990490172040a00dc001053a0a54159829b04fe001c00480110f0a006401986810cee006c1c78005037e017200dc033056608e40a4803b06260c6c71780051f4241240df801b016a254201dc033000a05241598fa120923b94059900e8067023406e8173037a101c039803a803300447f78009000e000414a82b3053a1a0c00c83cb001a05cc427871f0dd10026000829d0012022200dc7e321890026000829d00120a6c008809d052a0acc34183c105d600ac0a4806300260c5c00290491ea6444c88780bf0946255c49f401380020a5414e8683002200ac1a2400980020a74044800100220a74341802b000209140088e0f053a0a5434180091bfa3fbc009400980020a7414d8011048a383c00382950d0609fc1a28fef1bfa02ac0048dfd013602ac0a482b301160c6c00280d2801305cc0de8603033200240f981db21aa1b02003c01100020a54159829d0d0619dc8c9806101f6033c006841502e6026c019801b010a001c4bd401b80660044030838f00020a743418681066e033c20a809b0cee464c14a80fb001a05cc076801b05661e1403d8159036e001c4f2805480f7092c03d8313036901ee0dd866d063d0186000829d052a0acc008803319ca003433b919301c500ce00d81130001006e00086772326004414a82b305360a74341827f20822724672800d18c205cc01580bd003608ac1758c8d0dca30744088af92332042c0ab402b8842033a00dc0010cee464c14a801119ca00340b982b3053a025c0008677052a00444e48ce52082464c14e82450027026c085830a8023000414a82b30472064c01980a1005e006c058878f002602a4006859b07a205cc7738fa320220044030802b0d9a471c03d80ff1ea9004e000803301621e3c017801b01420a5415986810472064c1228341001a166c1e881731dce41e47aa801303be431a058c00104fe0a5414e829b00361a0c019802f008200744bf83d5023a003465c83d10231010604181a3139d006e019802f00020a5414d801b085a078c1228a548037000433b9193006625fc02082d905360a7414a827f01be0f540b48159016200346308cb9183205cc14c86e500361d7469c8a59165e04ec79840338082000414a82b3053a1a0c33b80330f1e02140648115001a166c1e881731dce0494122897b016e3e8a092c0851c7504560b380c9800200cc3c780c8810b0c6418b884280670104000829b053a0a5434186770d0202142f99193070645842ff85fd0632099c019809d8cee45848c982450139044e14e8088813b0c6471d4085822a000414e8149052a0acc0318125001a166c1e8850b047a412a020c001052a0acc14d829d0d0619dc340827f22b202143c785f3232600741c191610bfe0fd421280a918c22c8c0b48159048a05ac05e8033063606dc1af848b143a04bc370804105c22eec39c86c3131631ec0898a028067052404e803302d905ae04680dd03e60fcc0de41698002021433b9161084a0e0c300829d003a022412540a9810a000433b83830bfa464c3408266814b029405a80a91ed502967c280a51f6502160008295053604940424119801a05cc63082990dca303c40886cf0231050e41d8603041e050a0b3c11d0001022e04583c2824b000408a811d8d020d0201dc08d01ba180c1078199007605ca08cc00d1839040e081893c822b0004064c29b052a0214058c0010d020bea042c00d03cd01761d38bc080a7)) (q (ReplayFast.packedGroup 6 0x2e201ac3d51456028c1b280350172235c0f240178022024c022806b00060034075806d0171004604980450002020c04d8149023a2a840978017025a2a840a4822d011244d4008412f87ea0224096c08516ed02260448b76823b0114177808300021d8407840938f8204740008177008a03b400082470d06024c1c7842d025e2af2049c04501da020c08e86ad000210b40968093071204be3e6873c825b2a84116807b18322b7410e8c0720da057c53e407b86ca028c49287570d5201ec092c3f90e55047628380030f820462052c103014901d603a845308ba2a32089c21b0afa16e43ec87c90a7a2eb2022c24b008a047205ec4ed001a043c6038add181e2eb41808c14814b003436e8757025a044a046c15900020294020829901790106000808d226a0102052caa107aa05641b28a1d014a02a432a86e10e72049466d844f1a9904ae5488aad15162a745548aa5059a2a52089cbd3175a2ff4061c18517e10116089804501da092433b8001013e089417c8145018503fe56e8bd3178208641364045849605640008045025603fc0018114825b2f4c1fb8bfc81ff056400180fe8257136c0064125824a2ff43ab83f717a5049601b86dd17fa2eb45e98125178104a6899855d0ab62b2a092c13b0caa06b208fc00300190116000811304921a0c07681d30006003465c805d18321b743ab8bd317fa2f0430a837b07ee0112089c24b0226047600081768227044c28387c109da046600680988227092c0898003001a056408acc1915ba087c60a8c0f04162eb2089c24b02b20004001800d01ff03fc556410f801a29f2081c4910562084207fcaab1552298c54386bf041503ee5208a590f6e28e201bc03715fa156c59940f3963e33c46258d0d1a72291c1c28c8a81e300345bb40ed80022ddc071c00116e1037e5fe86a517c50376158811e8067157401940d79af6154c70940d3853a04b2067c44504fa1142064ca1908a6311a05cc059088a0a6436c80b90dcd02fe2ac8c18816f111405b40bd817a0f5400480a3016f1b8439c80b6817b195446640a787aa002405186e10db21b1c3c580a717a602f467f84ff1a7502f605f8d350a3202f205fc4ff17c502f669a8b1f10ea16ec69c40b98f161da405c80bd146a28e427f8a46817b02f405f82b517f902fe67484ff1a1902f66588cbb204e330205ccc33187613fc62540b79832303c3618c06816b0b3c36c4019807e28a2000c019000100d62f3803481630ac424e40a998b230ec6128c5318c6312c1668c32814f33cc66484ff1a5d0266497884f119a221446f87b5121500663458018811f093c3408548806b194c32a85e90832307c01a8c2a8033006445b408b85c22152037c72f17a501b630a8bd280c315f409c405d8caa194462f4059851a0a0450c40378ac615746514019803200dc006404f8ad607fa00cc01910e20032016c5fd1009006600c800109da0032010c5fd0059006673e800100321ab4006861f00aa008414e803f12061f04088806f06ca187c02e83690d5210ac4f040218002003400c80550d5a0da4027806107ea008402c86a9029601b428788270c22097c1b687c3129a25b442f80e7043a0e6c3ec83db0b7a11d41ba886080df0dac2e9405980c200640378059144d01be302800080b3028c030804f0c220064000800d00aa01bc01081290dc61e5436c87790dca1f641b4895f0a2a0b6407880210252022c0cb88a917622b341cd8059067a31f2045cbc707f22f5a030c04f0002003400c805506d2028c030814b00da209c44c86a903ca114c3e1406180320004006805500de013c1b480a300c204a469089e080f70da40f2406180de0da4000800d00c224944f0406f80421aa2036c0c101061a040538f3480431f040004019801a000473e808b004201b41b2801900de0da4047807b0396231c30886d90ef214a4473888f171d023e1b480b1118e278203dc655016a43d4059406f815e0002036c29d00dd00860068e7d000201540104059978e2e744fa80e70881015626e85990c661124158907a804339f40458001015202341b4804f0082235c0e5863d0c22241c05186d90ef2000400681810c6a0cec051861111ce14542848159011e19dc2a0847500aa008402c83ad17ce21ec4fd402180422f1c4fa8acd0a6605741ce405597062e8a020c04f120e028c020818100d9013e02a8099009d01b61b489070c221b9436c81310eba1ea43c585e30c4643ac37889ff17ee2b5c6068c0117d61ebc16f82e5008a3c7c09d8033213601b41bc837d08fa3cc4109815d23a101061b480a312460794320807b00821fc2046c0a3001a197c32a85df0cc21aa4046818101662e9432084d105b23132059c8f507f2100c61b40a99cfa028c04580010c220d9450e80a9015602d436c86690ef21c4c059863d0c7e072c47381e909a602dc2438bc7179227d456680e701e502de5d88059176d02ce50e80b2816b194c32a85df083230ac0468c1f047e30f2059c00513c102c632a809c8157123c31a8de70cea1502054c0a3014b0d944918a1d0c22027432a86e50fe2235c0028640813b02340f4408b82220034000808b0f76022c73e810b14260216051850f14a602640c580848133156402a4085800a1aa404281e48117037c04540978ca619542098ae5183e283c61a8c3d011a0ff41bd84aa811b) (q (ReplayFast.packedGroup 6 0x149c629402d8012005c84e8035180d006e01a80590012005c01a86570d5a22840438d6d000a187c0318c0703aa006c30f8009005a018e1d2888711dd00b63098009002e021c32b86ad11422f8c4598a0517e2225c5e0401b80ba3a140008a87143230ec62f8c47019230941cd832d0c261b8c713843900ce1ccc0b082dd01ca1cd200bc0090d3e01bc0048017008a00b460c8cb90002043c02e829901461b7456e8c1500e2301c0318001021e2b7460a821b045a14ec00d4063834e395407f401b9972043c02e80a30dba2b7410d85b900361f62022c0550019005e00080090f82005c006822d00c601f436e8add043622cc5d6804517e101f65998c6314b6356c69381c701ce08647fc406f80de1a7c004407189aa149c0af84c680df00d4000806f126a2dda037c06f005a00d465c805d05a600240008fe316ee020c0348071180e184c60c8527020e03cc5e0821f06ed01c60008b770106074c33f8fa880df0024016803500022264031806f01ba15ec499892f110a1214490406f913200b401a872d0131018e1168a6315562a1c4e886bf153201160e380e71ff100d6006802d80aa002200bc59901b9002601a802d0012195c00680450d56218c225801717a62f8c5d68bfd140a0e8403183290185018e0068bd317c60e541d0805d00b235b45e08f97180d018662c8c3b18be314c6258c33184a0e541fb851d0959005e0068001114221945e9810f002e35b46038c0f175a28145e08bf10a3a039c0ee90a8808b00b4006805d00b200d40048001008a0a6453e8d6d07aa035c55086e50fb2303c60a8c19043e0732022c02d0012195c35688a10f8200347428017181e135c5f18bad140a30645e0806117e100d6004804510c6118c225829b0cae1aac43e8063006a00b402e8d6d00b2005c76e8c070c2601bc26a822f17c63a345f84045805a018c00480451ada000455080d700d21c2c6078bad17fa281460a8c190afa11640384069800221a2022c06300d20112038c21f028101a6004829b0181018e016800c809f263c034404397a6303c0478bc0807f29b45398a6b00c629da016c4ed0c3e002414d856b005a1184021803f0762013c32a803f006a187c004829b0ad600b42308043053200046b68aa107aa301c5e98be3181e281460c839509a60a1c2ac80ef098e453c03584f6809f187c004829b0ad600b42308043007e35b4054862d065100fe0218009005a187c14d856b08c2235c49180010012010c016861f053615ac2308d6d154201c448386410fe21b74045870a805b010c004829b007e00b46b6804f180e0ec401a840b088a0f54515805917a602fc05b80b90db21bc40ac84e100d601f43c04093888a0f545158a19188e30ec6298c4b1866318c23b83f70ab203f4067835901f209e2027c009008600fc0168d6d0002013c89a870b12462a8451586410fe21b74045c43f2265013e01f80430166184451580090002013c03d8523174a2e745d08ba3173e27c45d586530ab203f4014407d845e093203dc17100f9013e021803f001235b404e403f80f6013c30f80090ad60a6c0ce844b007e010c049802d17a6301c2228c19181e022c5e0409380f601640218445009e0f5430f80090ad60a6c0ce844b007e000462c8a8718a630cc612808f8a3a0226170886680f701c432a8923009e187c004856b05360674225803f0086000403d802d07ae02240468131024a1d5a046c55f0ab22efa044cc0117b62f2c602866b177101ee0278001154200b601680b0809f002414d8171009d010e085807b045e0024001861f0ad60a6c43c8043088a00d45fe8bad180e184c5f18bf1181e28141cd902709a61d22038c00100e101ee085804300df002414d83e5008b00045bb404380120114021406d94de29ec535837b051d011630f856b053621e400081ed04ba248c53889c114de29dc226813b07fa11dc28d8e628087000c01cc0010e1500d65f1862b181d002602080350072002201ac043001a017401a8001180e29f436e861315ba08640af81f11781010e004860d0c1607e40228009020a00d41b28001154208b4051860b008632346038add0c2601bc05b8159011d010e1b280a31246025c89a80430261011600482bd0232002415e80a3006a18340008105045a2a841b2806d15ba01bc02283d515823064603821d016e2eb4802815f0dba039c54c406f8486075a036c035000200240828aa1045a18340c6806d008a090c0ca81d710a501b601a8009020a000415e807a808b11a44cb8f8b079100d601a8041801a22da01ac0090023182c09a4009800201bc05e806f006a00240518093008a01ac0008aa1011a010414c8011014e19546f98a8715de057c6294011800208b4008812a808301bc01a8093008a01ac000804100d901be01a8093008a022480181ab001a41c414c800100ba028c035875717a62ff41ca83f700dd022603580010112026c26d810f014a0452071c5210225029665c81a71832303c56e81131829026e000806b011200dc14c80a30eae2f4c5d68bfd0c2a1e7427f4089801a136c036c0a3143a04a43ab913504ba29b4534865510fd00d6022808300022ddc04180e2802300040c781948013024c00080090022029200bc00d182900460048093008a0004041810301e10026049804500d60004008801715420f5401a80410012) (ReplayFast.packedGroup 6 0xfdc415806d12c6204440988170f121dec3b684ff07ba129c00f804b05ee0ba2034c16302be01a45a6409b88523f745ca409985aa0f4a04bd26d14fd025633b876281271b9403140918d16001a014c64f005240b41fe85a91f8501863278060811f477c025408b8aba1be4692408988fe129423c8b68810f185430b8b64810b1564728407d8c26239202cc43b058236da021c3f7008500b62ac802c8087016415d82c6805b149c3138581005a1f6c2dc81a5008501ee23d8a9680ef06c40fe40758fb2204402740718c261564022406f8c9e1f12036c8c91055019e32785810dd5018e3d4881104c9011631585810089018631385810dc21c8c3d1404f8b02013a02ecaf5240e176202cc62908fe193c6a38e8e80ab134c30984e5199e1ee42f48e46809f01dc70f404588fe0532021c19b05cd01068808503212d00f601e8459089a27e201fc57b0c8d00e617083b8806f097442b82550002222201ac64f0db100b626987790efa3814284401d90720dfa00dc6290b4d006632a8854802f2624510800918f10056495828505220a0a008ce0b0049002e2bd818680130ffc59640079cfa0024076829d061e002432b80010c3e002c355856f0022001c4318dc3027e112c00a800d0d3e04841ea8a7d002e006c603401780c2309462c8c33188e314c62f86350a3a0b8417f400780161a7c0048015001a002c2b78011002e00b41ea8fe9000d005e004800b042e03b200ac4ed001500466b6800b001215bc14e84ed018a003451d847108960044003c007182a2f045d68add038e303c70b8bf08023185465d8c7319ae054c1968e1480170024076807f053a006400480ed001600544818017000200440168035010e30640808001043e00dc140801d00c630946258c3318a60dec6b990a8806f3fa4000870b182a2e3c293888a806b0f542228aad150e2a2c5488a9d154a0a04170878d00aa0b22016c111001100560058e55001203b44f58011802e002407689031fd204442228001000e001460c8037002a087c5e08bfd00222f4a00ac03715162a4454e86bf002318541bb400b801203b4500800100222a8400b8445001200547f4811107aa002c3858bad00370a04021400b87aa002c5524011801203b46b683f1002e00dc0008c19002200e453e4017801203b45008016803311cc08d4017801a02bc00a80ed0012000408f80170e16097401f4017a3360004550825d14e601b453840158012240c076400b95522a1c5458a9105020222004c0410016002431a80b08017002c00d8c188017002c19d801b006a0004004801900aa035c02e8059002e2eb401683d50532305437286690eba1f643898a7d043e1b745fe8c0717a604ec2938071059610e471382d70b720a9415382e505be056c1bc837d002a0384084400b806a006c04a80010012006402a805d00b2002c646804507aa1b6460a877914fa2f046038bd30a4e42a2022c0010012006400d80350016015400080450c261c2a022c05900ba025403483a3191a1b6460a8c070ef2149c6c282d921222722005c09500b21f9c0a5800b0af616642a583d50242301c37286e30fb21ccc4598965171605f201ac0190012000421b401b808a006601a8c19001200d430f801b0536013c00c806f000235b4550857700b2019c02e80d70e16184c60a86e109ce15f4607406f853242e47f140678c3e002400d829b009e006401a80590002060403d8fe317fa111460386130ab219a405b8bad0e26056436e8bf11aee049a027c03500120004033804f043e01645508095181e2eb45028bc1180e195422f861305ae02241bd8bd302962ff2033c069006b0004899825d0069013e6b6801a806b01d40068611003600240008067009e060403d8b71118a28ac385855914d2195436c87f30069013e004807d015601d4000804f003635b4550806e80fb000403a804f003600241d18d6d14d2195453b8a7510aa0b648488b7080eb006c006856b0536002432b80010c3e052c356800b114206746b6844b15420974037c61100ce29dc5368a7114ea29ac329808880cf0a0414689c28037006c0068c190002006c0068a7d197200e60068add182a038c607402d800223145bb401b916e0004899825d001202ac00b8001003601d4016804e80370004051801714c2157453486550c221b643f9801b005a00d653b84831cb500b600b8009118a000c042401b8146000400b8a6114d219546b786110aba1b943ec913b14e60dec53540178c0a0026004869f006a016401a801b005a005c14d8009000200e404380d714fa306402e8c1505322f4c5f183a1180e0e5439784d50a4e01ac13484c68073005c84e8008805b042c01a80590012005c01a801b005a00e42228fe30002306484e83d5180e156437187950dba2fc407380de80734274049402d806a016401a80171ada000401680391832149c53e402d806a002400b80870036195c0168d6d0072184c06b84451fc60a6c371879500ce164460a8e2702b20242033cbc1182a019c5208a47147211dc07d406797e2039c41e9142805b00d45d6401b8f8200d402c801b0012005c35686571142021c84e83d5006a00040338063005a102c60c85271556274454c88d11515019e00d80350012005c35686571142021c84e83d5005a152c02e8e850db21de45e988b321522f02031ca8718c6)))) (q (q (ReplayFast.packedGroup 6 0x116423f8629002e184c042401780a200a41438263002e021c6da8cc4810f116423f86290aa215fc51f814d10321854043875f00022a3c0e1813b043e0b2a00bc0510052005c143801b0126352451f88170eda002407a89b481273fb400b405180a201160228029002e0a1c22c864f0b5a36d44088093015e1654661405180a2116423f8629055204ec8048276815f0114014828708b2193c3cb8093204e3442028c017008a0a1c00d8051181d0276143801b08b2193c3cb8093204e345a022c029002e0a1c22c8af500e220443cb9027008a16ec5f4404595ea204422c828700e2160400f8797204e00a427c80170036169423f8687079a126c2cd809d0aa2011473983e1092502766628d131fda3522014c0170b4a0a1c22c868709be395401484db003a166c40585fd013a160457a88170eda002400f80af16e62652057c58108fe1a1c1e6849b0aa202c4022409d8b4a1a1c72a84db0b360074143845908fe193c1e6849b013a20ac40880af0aa21b94058c4971ce502be6da8ccc813b16943438e5509b600746da816480a7039c15483bc8053005c72a84df050e006c6078581003e3954143801b181e2bd440b876d001220443cb902717e225ec7ed8bd2802f02740578029050e116407b82630c9e0f3402986951022205c049876d191e404c00b409d805202bc00e809d1b6a31ba04ec029016600741548695102e1db40049013130500a6143801b08b200a40578c0f016631cc04e88f9131a328409b80b081670a1c22c847f0c52193c1fb80b30f52204400484a50d2216a402d40b38f123c446d7854f1ca500a6143801b08b2193c2d28c950202184c04980730f523214004805b021631ca00dc45908fe193c00d8028813b02bc14384590c9e3f6c05980e7204e19c43cc857f0fe6027460788f9194102ce23f8c85000a00a2057c459050e2bd440888170eda20643af826308fe1a1c32782a9027612a416582b30b6616d472486e4813b18a41fe801b0c81024e309880680fb04ec4e0403988b600e200dc3fd003501ce32981ce80d329cc1288b4280c710a404e405f84622eb202bc05715b9016621284270061015e0348c068043015c0108059203a2d0c12d800114e50166010805900e600c402f807d0c9e02bc09e825304b6024c4ce8aaf1f7602dc59f83ff00c5024e309864f00022984145856105861d7405a8a7b0fbe1abc1fa8383012618c405940b580023cc421e926c80bf017c000825b14e901f60188021016a00c405d86af015e00841ff80730ae20b8c23f86290c9e04f413b84a705761e9c03e8cbf017220ac2bd8f4c817701cc23f862900420ffc32780af027a094c13b82a305760aa41ac8b4b1bda2eaa058c3ff08fe1632039c03100421a2c058405980b20084018868b016201cc02b847301a60ce2058c25304b62d3c0008a7e80e7008405c80730c2e185402c803104b602c400e8b3c8173094c12d8b3b000229aa039c021027a01ca05bc649006101ce018802100e602d6129825b0c9202ce59f800114dd01ce057802107fe18a423f82770c9e094c12d82bb1d1e158c2aa8073000235b453040b1800204445364073955e175444d405980621a2c01080b104a602cc59e89e9169e01cc02c8649167d02ce010825b0d16000453689c114fe01cc02c82228163007401840af88ae116402b80ab006202bc4f98fed007902be02b80ab0222015c0558457089a00c40638b411fda2cea02fc253168900860188021084a1a2c4be8021005625b402b897122c21f7c8d286450cea25e42ff897507862bd416c88110f66176400e897280571044806402180ae25c4055896b015e0aac4bd868b0c9225f44b6864f07ee0e5402d805f12e600ac2ac855312d225e44bb802107b1017e2a7847f072a0fdc02f84a50f521e9c3c48cbf07660b646bf876112ea3e544bb405f89be153c1fb805f00da0b641a38d7f003e25d202fc3750af616a478c897880b718a423f839507ee193c30a8e8f10fe01bc373814d073e048c02d876506ce084c02f83de815f00c4332896b0c2a015c05589710d1619244be804312d902b630991750dce1eac0ac875b1841015e3c7803181da2d62012c0b1015e062400380b3012e390c84980311dc602dc3378057015a437405a8024816f001c05880b3012e02bc0188ee3208a02ec05b4031816600c405bc94b00fe00960578007016202cc04b80251dc61f3438c89c0804b02bc0c48007016202cc04b9093004a437402b89a8804b001c05880b3012e01ac0578215016e04cc3378fcf20160f5c4e0894b0d4e0b2c041917b0eba29b4368870d08ba009408640b7815e001c05880b3012e02dc31c87190db902de05980070162025c05782391e9e009436886ff04c1015e02b82030cde3f3c0e4900a816b01fc14e87930fbe08b40a38b310d6207d42e540b3815e062405987cd016a424c0d09112816b0624160903103424152059c189016606840cf8efa81673b240d790aa816337b4057c2b7000f1fa400340ab816202bc22a80ab17a502c6057845501563be4000872a815f02ac483844b01a63972055c1b308961a2c64040a985da299a04cc09910b9029e23f8e6b105502965a285191695021e3098086814710d4249409d8106033404ac60d0bfe02541244007800e35d2018c0a10061012e2ac80b4803f0e54313845508fe) (ReplayFast.packedGroup 6 0x3e542bd8b4b113605540024013802a2d7c5a38b450c260dd41c78b4b014a019a004c68b0029000600a86491d2e027c00a8001000e011440e8009002600ec00a80250266004c0008007008a20740318009006e02441fa80d900d601fc39d9013005a00f454d8a9f0b0216847ea4025802a00040048045000e20740098025006a09243008039007710c47e740399c3a0052012c015002600247d98001000e011440e8063006e034401d8024806b004c0048fb30002001c022881d006e024433b8683092e3f4401a8039002a03443b185ff001d00e600a8037000e002400980911f66125c7e880350d060004022881d0072035404a800e807300540008007008a207421880da802700e400a8001000e011440e8063001200dc0488239002500f6000803d007e10ec469403f8276271a01ec091000204ec4e94013800e29bc5398a7f002629b43a6808f087500e600a80370002001c022881d00c602ac0048091007200540008037000e011440e8063007729bc53983f714d900e65398a6f097a29fa004c0910002329400440378f1e005201ac091000200d403d8a92806b000411c847709020142019c08b002900c600e80148057191400a402785b2009a008c02b0029000e00883c508c6000a012c0010049009e1fb80268027001c009402d800229ea013c45500d9008e1fb80a6802f042c0014015806e22da009c03704c100461d28002801f110c0014005800a0c0a006c2b3002e07cc01d88b108ee368a005c00b084a3f746c3400b80620784029800b0b2a000c0c58107010601ac34e854f0ae615dc2b4800d1fc600545c686530dce19a43b4874b001e015c02f400f912a27bc5a9902716e9002e175846f00b20f0c306835d0d024602004c007012d000e00780271e12162c0048bc7004e000c78480a1051202ac5f38085004e01e45f9855900150026013800300f22fcc784800923363fd4706901f00262f5c16c8be717d601745f740039e12009c004809b004e2fa400180110d162fca008cbc71e120284144802700121a1c0118ad101522ed4215855b002200e44354023804e162c2ae8bc70142009c055801197ce002e02d802280130024008878f0efd000e5f4800317dd0026022800b0022009c004873b1041002e78480270e7600265f78be7001600443bf89f9174201f40048022801f00445a0400b804e00f45f3800b17da2fbc00780111682185c039881100fa28fc011c64917ad002e007801116822fbc30b804512de00b45f485d50d16107c568876117e6008c5eb855d0016016c5da82f1178d00b630b8079004600b40258086805b05640b184b315a1009e3bf80118002001c538400f800e003c000828d1395003e146828913d9001600780050c32187c0138d691ae9003e30f80050c3619f433c81fd02f5001633d85f90cfa186433c861f0bee00142239181006a064c01681d503fe06c40db8dd31c4636ac7308e071b12003c02282410efe053c104804d00220cac19380e8805b187c30d817b006600b201ac049044900ce2fa8201001a019430d86190c3e00140bc889f1be100b633e86791d59009e30c8030803f156c831401781322f7400b8500800715b435791611e2a0e0c34585fd1b660c540018e86802f045c020400b88ae0dec0058232800f001c12e88b6800f008421887df116a001c00b801f0c9e009c05c896900c6404c0578bb11776185401685210b022ee40198d6d1595009e013802908620082013c8af0b4a007c0109013008e001c03180890c9e00b42ac8bcd006a17ec30085fd0c620fc45ee8a4b13fe117438180430fb22fdc5c586b11142009c56b803f181500d600f8021202600b410f800700c62f342ac8047011210c43278b570ec602ac33986750cee024c05683e905ad00a6176907f0bfa469200fc007012222e200bc021000e024400f855b00c6404c0238089015e024c014806b0d42005c03088b0802f2f546088c09002e2eba014c55b00522f546088c0905c20152014c0890ab6193c01a86e30dca1de43c58cbf0fb201d4014804f1801024e8098007012602748d18a4b005a0a344fe40af8b1602aa04ed013000e024c1408ba5005a2e9a049c09105020a345d791a3140d01d65ea80751799022630986151795011e29385211801007e2d28007032635b4010822d202606340d48e7d000622cc43780471145001e1288193008a20840498b4d202610c40038b470fbe2d3c5a5802d0b022d1400e86490b1602ac59e8b3f112a0fdc044837b003d024e0c98256811719d48b040638852018c04185ff0c02244a043d01317d5021639d8bee80fb2fcc03cc0910d161dfa01fc03f011501ce2a8807880a73b340184051912a024454f40458142008201cc65d057100a624385eb0071006e2ad855f1809006603e8a72802f0b8400c4009850e116423f86290012156c72883cd0d0e126c24b800906760dec24d847f0b4a0e447334009850e1164131847f0c5200a400b800900a615442bf80870c26053200bc01700a200a4143801b0b4a035c04e8811147e35240398d228013005c0228029050e116423f86290c5e014c2a8857f147e053440888170c26185c3cb876d204e00244d2806316f1014e00b805100521164042855900a6344a042c3cd0d0e126c249828708b2098c23f862905520e7c1598e4480e7184c0394017850e)) (q (ReplayFast.packedGroup 4 0x2433980050bfa15242cd867703fe01dc00f80190026028c01580cb001900a600c80050c02008c199827b0565008e00e822900520004011817a805335a40104023800a007400985fd0002202c1c8802d05f900560148014803f403400a401d8fbe005200cc7e90029004e3258014802310c400a4009a2c20052002d1a50029000e01b80150006008c0048021000e00044aa80250c9e0044214801f0066001430b82890b161f7c034801908fe467400e800b002500ce0038a6e803f026c00a4003802a008c0108001003e009421480331c1a02040018068800b00144df4033800e270422f800b14d5007e01080150b1602ac214801e80071134001402d806a0052011c015001200840038001005a00cc01b89550072404c53b85810046162c0344039802a0eac055845d085e270201bc033079a008401b8014806700540108033006b00d401bc431202623b201ac649002900ce00a8007083e29ba016c015000e0084218873b14f6007e017801e804b001c536401f802a1924322873c803700044aa400580020012009c01b011a2ee2002c015051a007400584250c9e004459f8b451676184c22f8005112a04ec23f801f0fbe2d2a002c015003a2d14309864f00162cec2af86e5102200445c3842500661ac45af8b470026054423a814d16d2) (q (ReplayFast.packedGroup 3 0x293453d855d08fe1f5c0078031003602ac422806e800700ac009801d0006001400f800d001200040038033004201a45268a7b06f600640058015015601c40074005803a0004004802b0042007c0198007001a29ec2c08005001e156428c801300d220ac40a86c70b72008c055844d002d008e01082c500e10016000801f001200cc00680310aea001400980250bfa01a401384ee8043001c53b401b8002007c00480330062004c01283f700d100660038a6a801f001c53a400d8012006400d4009804200142ff80090cea007c0098019001a125c007400d8056007c017802d001a0c246c5400d804600a400e80190056) (ReplayFast.packedGroup 1 0xc000801105f9000e009801d0056000c1ba8005003e00340048001000e00cc530802100d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33926 : (runProg 6 (evenMask 217) (s33926,get4 s33926 0) p33926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h32 h64 h69 h91 h96 h100 h116
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R u69 (R Z3914 u27 27) 69) u91 91)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s33926 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R (R Z7347 u77 77) u101 101),(R u1 Z5 1)⟩,⟨(R u7 Z1132 7),(R (R Z4962 u27 27) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2252,(R (R Z5494 u27 27) u91 91),Z2252,Z2252⟩,⟨(R u121 Z2957 121),(R Z6427 u101 101),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z479,(R u69 Z4240 69),(R (R Z7555 u101 101) u116 116),Z479⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5107,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2413,Z5728,Z2413,Z2413⟩,⟨(R u126 Z3208 126),(R Z6724 u70 70),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z658,(R u69 Z4624 69),(R Z7780 u116 116),Z658⟩,⟨(R (R Z1790 u3 3) u36 36),Z5268,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2623,Z5815,Z2623,Z2623⟩,⟨Z3443,(R Z6888 u70 70),Z3443,Z3443⟩⟩,⟨⟨(R Z940 u3 3),Z4824,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z2053 u36 36),Z5396,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2830,(R Z6008 u101 101),Z2830,Z2830⟩,⟨Z3690,(R Z7070 u85 85),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u69 Z3988 69),(R (R (R Z7386 u77 77) u101 101) u116 116),(R u1 Z45 1)⟩,⟨Z1205,Z5006,Z1205,Z1205⟩,⟨(R u100 Z2279 100),Z5537,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u57 Z3019 57),(R Z6484 u85 85),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z546,(R u69 Z4312 69),(R Z7618 u101 101),Z546⟩,⟨(R Z1547 u96 96),Z5178,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2463,Z5748,Z2463,Z2463⟩,⟨Z3259,(R (R Z6767 u77 77) u85 85),Z3259,Z3259⟩⟩,⟨⟨(R u7 Z710 7),(R u69 Z4688 69),(R Z7830 u116 116),(R u7 Z710 7)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5297,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2673,Z5832,Z2673,Z2673⟩,⟨Z3491,(R (R (R Z6926 u70 70) u77 77) u101 101),Z3491,Z3491⟩⟩,⟨⟨(R u28 Z979 28),Z4875,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2105,(R (R Z5423 u27 27) u91 91),Z2105,Z2105⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z6076 u70 70),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,⟨Z3754,(R Z7143 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R u69 Z4084 69),(R Z7455 u101 101),(R u7 Z305 7)⟩,⟨Z1313,Z5034,Z1313,Z1313⟩,⟨Z2320,Z5561,Z2320,Z2320⟩,⟨(R Z3092 u64 64),Z6584,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u28 Z566 28),(R u69 Z4392 69),(R Z7656 u85 85),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5204,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2499,Z5772,Z2499,Z2499⟩,⟨Z3325,Z6809,Z3325,Z3325⟩⟩,⟨⟨Z797,Z4745,Z797,Z797⟩,⟨Z1927,(R (R Z5319 u27 27) u91 91),Z1927,Z1927⟩,⟨Z2741,Z5854,Z2741,Z2741⟩,⟨Z3534,(R (R Z6978 u70 70) u85 85),Z3534,Z3534⟩⟩,⟨⟨Z1025,(R (R Z4906 u27 27) u91 91),Z1025,Z1025⟩,⟨Z2177,(R (R Z5462 u27 27) u91 91),Z2177,Z2177⟩,⟨Z2908,(R Z6244 u77 77),Z2908,Z2908⟩,⟨Z3787,(R Z7229 u85 85),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z392 1),(R u69 Z4168 69),(R (R Z7506 u85 85) u101 101),(R u1 Z392 1)⟩,⟨(R u28 (R Z1418 u27 27) 28),(R (R Z5058 u27 27) u91 91),(R u28 (R Z1418 u27 27) 28),(R u28 (R Z1418 u27 27) 28)⟩,⟨(R u126 Z2377 126),Z5583,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u62 Z3182 62),(R (R Z6666 u101 101) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z602,(R u69 Z4552 69),(R Z7703 u116 116),Z602⟩,⟨Z1729,Z5224,Z1729,Z1729⟩,⟨Z2570,Z5790,Z2570,Z2570⟩,⟨Z3382,(R Z6850 u101 101),Z3382,Z3382⟩⟩,⟨⟨Z880,Z4792,Z880,Z880⟩,⟨(R u7 Z1981 7),Z5374,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2790 62),(R Z5906 u85 85),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3620,(R (R (R Z7025 u70 70) u101 101) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z1084,Z4933,Z1084,Z1084⟩,⟨Z2220,(R (R Z5478 u27 27) u91 91),Z2220,Z2220⟩,⟨(R u57 Z2939 57),Z6324,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3831,(R Z7288 u116 116),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R (R Z7364 u77 77) u101 101),(R u1 Z16 1)⟩,⟨(R u7 Z1141 7),Z4968,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2261,(R (R Z5498 u27 27) u91 91),Z2261,Z2261⟩,⟨(R u121 Z2961 121),(R Z6444 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R (R u69 (R Z4256 u27 27) 69) u91 91),(R Z7582 u101 101),(R (R Z488 u66 66) u73 73)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5141,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2428,Z5734,Z2428,Z2428⟩,⟨Z3228,Z6735,Z3228,Z3228⟩⟩,⟨⟨Z676,(R u69 Z4640 69),(R (R Z7785 u101 101) u116 116),Z676⟩,⟨(R u100 Z1845 100),Z5276,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2656,Z5819,Z2656,Z2656⟩,⟨Z3449,(R Z6893 u70 70),Z3449,Z3449⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u87 87) u91 91),Z4853,(R (R (R (R Z964 u67 67) u81 81) u87 87) u91 91),(R (R (R (R Z964 u67 67) u81 81) u87 87) u91 91)⟩,⟨(R u100 Z2067 100),Z5404,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2837,(R Z6022 u116 116),Z2837,Z2837⟩,⟨Z3708,(R Z7076 u101 101),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R u69 Z4012 69),(R (R Z7395 u77 77) u116 116),(R (R Z164 u3 3) u36 36)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5011,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2284,Z5542,Z2284,Z2284⟩,⟨(R u57 Z3030 57),Z6500,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u28 Z552 28),(R (R u69 (R Z4336 u27 27) 69) u91 91),(R Z7622 u101 101),(R u28 Z552 28)⟩,⟨(R u32 Z1557 32),Z5185,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2478 u64 64),Z5753,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R u126 Z3291 126),Z6780,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z719 7),(R u69 Z4704 69),(R Z7841 u101 101),(R u7 Z719 7)⟩,⟨Z1874,Z5302,Z1874,Z1874⟩,⟨Z2681,Z5836,Z2681,Z2681⟩,⟨Z3501,(R Z6935 u70 70),Z3501,Z3501⟩⟩,⟨⟨(R u28 Z987 28),Z4882,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z5427 u27 27) u91 91),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2881,(R Z6092 u70 70),Z2881,Z2881⟩,⟨Z3759,(R Z7158 u101 101),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),(R u69 Z4104 69),(R Z7459 u116 116),(R u7 Z316 7)⟩,⟨(R Z1337 u92 92),Z5041,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2347 u77 77) u101 101),Z5565,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6593 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z577,(R u69 Z4408 69),(R (R Z7661 u85 85) u101 101),Z577⟩,⟨(R u32 (R u28 Z1623 28) 32),(R (R Z5208 u27 27) u91 91),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2503,Z5777,Z2503,Z2503⟩,⟨Z3337,Z6814,Z3337,Z3337⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z4750,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1937,(R (R Z5323 u27 27) u91 91),Z1937,Z1937⟩,⟨(R (R Z2769 u85 85) u101 101),Z5858,(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,⟨Z3566,(R Z6988 u70 70),Z3566,Z3566⟩⟩,⟨⟨Z1038,Z4912,Z1038,Z1038⟩,⟨Z2187,(R (R Z5466 u27 27) u91 91),Z2187,Z2187⟩,⟨Z2920,(R Z6268 u77 77),Z2920,Z2920⟩,⟨Z3803,Z7258,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z405 1),(R u69 Z4184 69),Z7513,(R u1 Z405 1)⟩,⟨Z1459,(R (R Z5088 u27 27) u91 91),Z1459,Z1459⟩,⟨(R u126 Z2386 126),Z5709,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R u62 Z3194 62) u64 64),Z6680,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z615,(R u69 Z4568 69),(R Z7719 u101 101),Z615⟩,⟨(R Z1735 u36 36),Z5229,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2585,Z5794,Z2585,Z2585⟩,⟨Z3388,Z6856,Z3388,Z3388⟩⟩,⟨⟨Z888,(R (R Z4802 u27 27) u91 91),Z888,Z888⟩,⟨(R u7 Z1990 7),Z5379,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2806 126),(R Z5956 u70 70),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3642,(R Z7041 u85 85),Z3642,Z3642⟩⟩,⟨⟨Z1090,(R (R Z4937 u27 27) u91 91),Z1090,Z1090⟩,⟨Z2236,(R (R Z5482 u27 27) u91 91),Z2236,Z2236⟩,⟨(R u57 Z2943 57),Z6340,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3840,(R Z7303 u77 77),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3882,(R Z7369 u77 77),(R u1 Z37 1)⟩,⟨(R u7 Z1148 7),Z4972,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2271,(R (R Z5502 u27 27) u91 91),Z2271,Z2271⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6464 u85 85),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z515 u3 3),(R u69 Z4280 69),(R Z7599 u101 101),(R Z515 u3 3)⟩,⟨(R u62 Z1519 62),Z5155,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2449 u79 79) u103 103),Z5739,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R Z3232 u64 64),Z6751,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z691,(R u69 Z4656 69),Z7791,Z691⟩,⟨(R u100 Z1851 100),Z5284,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2662 u116 116),Z5823,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3456,(R Z6897 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R (R (R (R Z969 u67 67) u81 81) u87 87) u91 91),Z4861,(R (R (R (R Z969 u67 67) u81 81) u87 87) u91 91),(R (R (R (R Z969 u67 67) u81 81) u87 87) u91 91)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5412,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2851,(R (R Z6040 u70 70) u77 77),Z2851,Z2851⟩,⟨Z3722,(R Z7089 u101 101),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u69 Z4040 69),Z7419,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u57 Z1242 57),Z5016,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2288 100),Z5547,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u121 Z3047 121),Z6520,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u28 Z556 28),(R (R u69 (R Z4352 u27 27) 69) u91 91),(R Z7634 u85 85),(R u28 Z556 28)⟩,⟨(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),Z5194,(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96)⟩,⟨Z2487,Z5759,Z2487,Z2487⟩,⟨(R u126 Z3302 126),Z6790,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z725 7),(R u69 Z4720 69),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1888,Z5309,Z1888,Z1888⟩,⟨Z2719,Z5842,Z2719,Z2719⟩,⟨Z3517,(R Z6950 u70 70),Z3517,Z3517⟩⟩,⟨⟨Z997,Z4888,Z997,Z997⟩,⟨Z2151,(R (R Z5454 u27 27) u91 91),Z2151,Z2151⟩,⟨Z2890,Z6176,Z2890,Z2890⟩,⟨Z3775,(R Z7185 u77 77),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R u69 Z4120 69),(R Z7475 u101 101),(R u7 Z337 7)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5045,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u62 Z2356 62),Z5574,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6632 u101 101),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z585,(R u69 Z4516 69),(R (R Z7674 u85 85) u101 101),Z585⟩,⟨(R u1 Z1668 1),(R (R Z5214 u27 27) u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2507,Z5781,Z2507,Z2507⟩,⟨Z3355,(R Z6818 u85 85),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z825 1),Z4773,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1950,Z5332,Z1950,Z1950⟩,⟨(R u62 Z2774 62),Z5862,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3589,(R Z7006 u70 70),Z3589,Z3589⟩⟩,⟨⟨(R Z1048 u5 5),Z4919,(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨Z2194,(R (R Z5470 u27 27) u91 91),Z2194,Z2194⟩,⟨(R Z2927 u116 116),(R Z6284 u77 77),(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨Z3821,Z7262,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z452,(R u69 Z4200 69),(R Z7533 u101 101),Z452⟩,⟨Z1470,(R (R Z5094 u27 27) u91 91),Z1470,Z1470⟩,⟨(R u126 Z2393 126),Z5714,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3199 126),(R Z6704 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z623 u5 5),(R u69 Z4584 69),Z7731,(R Z623 u5 5)⟩,⟨Z1755,Z5234,Z1755,Z1755⟩,⟨(R Z2608 u116 116),Z5800,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3418,(R Z6869 u101 101),Z3418,Z3418⟩⟩,⟨⟨Z908,(R (R Z4806 u27 27) u91 91),Z908,Z908⟩,⟨(R u7 Z1996 7),Z5383,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2813 126),Z5980,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3649,(R (R Z7056 u77 77) u85 85),Z3649,Z3649⟩⟩,⟨⟨Z1102,(R (R Z4952 u27 27) u91 91),Z1102,Z1102⟩,⟨Z2240,(R (R Z5486 u27 27) u91 91),Z2240,Z2240⟩,⟨(R u57 Z2948 57),(R Z6394 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3859,(R (R Z7314 u77 77) u101 101),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3886,(R Z7382 u77 77),(R u1 Z41 1)⟩,⟨(R u32 Z1193 32),Z4977,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2275,(R (R Z5506 u27 27) u91 91),Z2275,Z2275⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6471 u85 85) u101 101),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R u69 Z4296 69),Z7604,(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨(R u126 Z1536 126),Z5170,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2453 u79 79) u103 103),Z5744,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3245,(R Z6758 u101 101),Z3245,Z3245⟩⟩,⟨⟨(R (R Z702 u70 70) u77 77),(R u69 Z4672 69),Z7795,(R (R Z702 u70 70) u77 77)⟩,⟨(R u100 Z1859 100),Z5290,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2667,Z5827,Z2667,Z2667⟩,⟨Z3471,(R (R Z6918 u70 70) u77 77),Z3471,Z3471⟩⟩,⟨⟨Z974,Z4866,Z974,Z974⟩,⟨(R u57 Z2093 57),Z5416,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2862,(R (R Z6056 u70 70) u85 85),Z2862,Z2862⟩,⟨Z3737,(R Z7113 u85 85),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R u69 Z4060 69),(R Z7438 u101 101),(R Z269 u5 5)⟩,⟨Z1288,Z5027,Z1288,Z1288⟩,⟨Z2310,Z5556,Z2310,Z2310⟩,⟨Z3071,Z6532,Z3071,Z3071⟩⟩,⟨⟨(R u28 Z562 28),(R (R u69 (R Z4368 u27 27) 69) u91 91),(R Z7639 u85 85),(R u28 Z562 28)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5200,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2491,Z5764,Z2491,Z2491⟩,⟨Z3318,Z6795,Z3318,Z3318⟩⟩,⟨⟨(R u32 Z772 32),Z4734,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1897 u5 5),(R (R Z5313 u27 27) u91 91),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2731,Z5848,Z2731,Z2731⟩,⟨Z3524,(R (R Z6965 u70 70) u101 101),Z3524,Z3524⟩⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z4899,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2161,(R (R Z5458 u27 27) u91 91),Z2161,Z2161⟩,⟨(R Z2900 u64 64),(R Z6212 u101 101),(R Z2900 u64 64),(R Z2900 u64 64)⟩,⟨Z3782,(R Z7200 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),(R u69 Z4136 69),Z7492,(R u7 Z341 7)⟩,⟨(R u28 Z1410 28),Z5052,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2364 62),Z5579,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6652,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z595 u92 92),(R u69 Z4536 69),(R (R Z7685 u85 85) u116 116),(R Z595 u92 92)⟩,⟨Z1712,(R (R Z5218 u27 27) u91 91),Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z5785,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3373,(R Z6826 u85 85),Z3373,Z3373⟩⟩,⟨⟨Z864,Z4782,Z864,Z864⟩,⟨(R (R Z1973 u70 70) u101 101),Z5365,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u62 Z2783 62),Z5868,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3596,(R (R Z7016 u70 70) u101 101),Z3596,Z3596⟩⟩,⟨⟨Z1078,Z4923,Z1078,Z1078⟩,⟨Z2206,(R (R Z5474 u27 27) u91 91),Z2206,Z2206⟩,⟨(R u57 Z2933 57),(R Z6304 u85 85),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3827,(R Z7278 u101 101),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z460,(R u69 Z4224 69),Z7538,Z460⟩,⟨(R (R Z1497 u77 77) u85 85),(R (R Z5098 u27 27) u91 91),(R (R Z1497 u77 77) u85 85),(R (R Z1497 u77 77) u85 85)⟩,⟨Z2403,Z5719,Z2403,Z2403⟩,⟨(R u126 Z3204 126),(R Z6717 u70 70),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z653,(R u69 Z4608 69),(R Z7774 u116 116),Z653⟩,⟨Z1782,Z5264,Z1782,Z1782⟩,⟨Z2613,Z5809,Z2613,Z2613⟩,⟨Z3427,(R Z6873 u101 101),Z3427,Z3427⟩⟩,⟨⟨(R (R Z914 u66 66) u81 81),(R (R Z4810 u27 27) u91 91),(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨Z2038,Z5391,Z2038,Z2038⟩,⟨Z2821,Z6004,Z2821,Z2821⟩,⟨Z3670,(R Z7064 u77 77),Z3670,Z3670⟩⟩,⟨⟨(R Z1124 u85 85),(R (R Z4958 u27 27) u91 91),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z2245,(R (R Z5490 u27 27) u91 91),Z2245,Z2245⟩,⟨(R u121 Z2953 121),Z6416,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3863,(R (R Z7332 u77 77) u85 85),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R Z7349 u77 77),(R u1 Z6 1)⟩,⟨(R u7 Z1135 7),(R (R Z4963 u27 27) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,(R (R Z5495 u27 27) u91 91),Z2254,Z2254⟩,⟨(R u121 Z2958 121),(R Z6428 u101 101),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z482,(R u69 Z4244 69),(R Z7571 u85 85),Z482⟩,⟨(R u62 Z1507 62),Z5109,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2423,Z5729,Z2423,Z2423⟩,⟨(R u126 Z3209 126),(R (R Z6725 u70 70) u101 101),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z663,(R u69 Z4628 69),Z7781,Z663⟩,⟨(R Z1791 u3 3),Z5269,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2632,Z5816,Z2632,Z2632⟩,⟨Z3445,(R (R Z6889 u70 70) u85 85),Z3445,Z3445⟩⟩,⟨⟨(R (R Z941 u3 3) u27 27),Z4849,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z2054,Z5397,Z2054,Z2054⟩,⟨Z2832,Z6012,Z2832,Z2832⟩,⟨Z3696,Z7071,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,(R (R u69 (R Z3992 u27 27) 69) u91 91),(R (R Z7387 u77 77) u101 101),Z141⟩,⟨Z1221,Z5007,Z1221,Z1221⟩,⟨Z2281,Z5538,Z2281,Z2281⟩,⟨(R u57 Z3020 57),(R (R Z6486 u85 85) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z547,(R (R u69 (R Z4316 u27 27) 69) u91 91),(R Z7619 u101 101),Z547⟩,⟨Z1553,Z5180,Z1553,Z1553⟩,⟨Z2472,Z5750,Z2472,Z2472⟩,⟨Z3260,(R Z6772 u77 77),Z3260,Z3260⟩⟩,⟨⟨(R u7 Z713 7),(R u69 Z4692 69),Z7831,(R u7 Z713 7)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5299,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2675,Z5833,Z2675,Z2675⟩,⟨Z3495,(R (R Z6928 u70 70) u77 77),Z3495,Z3495⟩⟩,⟨⟨Z980,Z4876,Z980,Z980⟩,⟨(R u121 Z2112 121),(R (R Z5424 u27 27) u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2877 u87 87) u103 103),(R (R Z6078 u70 70) u101 101),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,⟨Z3756,Z7144,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R u69 Z4092 69),Z7456,(R u7 Z306 7)⟩,⟨Z1322,Z5036,Z1322,Z1322⟩,⟨(R Z2342 u101 101),Z5562,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R Z3118 u116 116),Z6588,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z573,(R u69 Z4396 69),(R Z7657 u85 85),Z573⟩,⟨(R u32 Z1614 32),Z5205,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2500,Z5774,Z2500,Z2500⟩,⟨Z3326,Z6811,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),Z4746,(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨Z1928,(R (R Z5320 u27 27) u91 91),Z1928,Z1928⟩,⟨Z2743,Z5855,Z2743,Z2743⟩,⟨Z3545,(R (R (R Z6980 u70 70) u85 85) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z1027,Z4907,Z1027,Z1027⟩,⟨Z2183,(R (R Z5463 u27 27) u91 91),Z2183,Z2183⟩,⟨Z2912,(R (R Z6248 u77 77) u85 85),Z2912,Z2912⟩,⟨Z3799,(R (R Z7232 u85 85) u101 101),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z396 1),(R u69 Z4172 69),(R Z7508 u85 85),(R u1 Z396 1)⟩,⟨Z1447,Z5071,Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z5584,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u62 Z3191 62),(R (R Z6668 u101 101) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z605,(R u69 Z4556 69),(R Z7706 u101 101),Z605⟩,⟨Z1730,Z5225,Z1730,Z1730⟩,⟨Z2576,Z5791,Z2576,Z2576⟩,⟨Z3384,Z6852,Z3384,Z3384⟩⟩,⟨⟨Z882,Z4797,Z882,Z882⟩,⟨(R u7 Z1984 7),Z5375,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2792 62),Z5910,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3632,(R (R Z7026 u70 70) u101 101),Z3632,Z3632⟩⟩,⟨⟨Z1086,Z4934,Z1086,Z1086⟩,⟨Z2222,(R (R Z5479 u27 27) u91 91),Z2222,Z2222⟩,⟨(R u57 Z2940 57),(R Z6328 u101 101),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3833,(R (R Z7295 u77 77) u85 85),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R Z7366 u77 77),(R u1 Z17 1)⟩,⟨(R u7 Z1143 7),Z4969,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2264 u36 36),(R (R Z5499 u27 27) u91 91),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u121 Z2962 121),Z6448,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R u69 Z4260 69),(R Z7586 u116 116),(R (R Z490 u66 66) u73 73)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5146,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2430,Z5736,Z2430,Z2430⟩,⟨Z3229,Z6739,Z3229,Z3229⟩⟩,⟨⟨Z677,(R u69 Z4644 69),Z7787,Z677⟩,⟨(R u100 Z1846 100),Z5277,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2658,Z5820,Z2658,Z2658⟩,⟨Z3451,(R Z6894 u70 70),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),Z4856,(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨(R u100 Z2068 100),Z5405,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2839,(R Z6024 u116 116),Z2839,Z2839⟩,⟨Z3710,Z7078,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),(R u69 Z4020 69),(R Z7399 u85 85),(R (R Z165 u3 3) u36 36)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z5013,(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨(R u100 Z2285 100),Z5543,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u57 Z3032 57),Z6508,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z553,(R (R u69 (R Z4340 u27 27) 69) u91 91),(R Z7628 u116 116),Z553⟩,⟨(R u32 Z1563 32),Z5188,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2480 u64 64),Z5754,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R u126 Z3292 126),Z6784,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u7 Z720 7),(R u69 Z4708 69),(R (R Z7842 u101 101) u116 116),(R u7 Z720 7)⟩,⟨Z1876,Z5305,Z1876,Z1876⟩,⟨Z2684,Z5837,Z2684,Z2684⟩,⟨Z3503,(R Z6937 u70 70),Z3503,Z3503⟩⟩,⟨⟨(R u28 Z988 28),Z4883,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2136,(R (R Z5428 u27 27) u91 91),Z2136,Z2136⟩,⟨Z2884,(R (R Z6094 u70 70) u116 116),Z2884,Z2884⟩,⟨Z3760,(R Z7168 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u69 Z4108 69),Z7460,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1338 u92 92),Z5042,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2348,Z5570,Z2348,Z2348⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6596 u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z579,(R u69 Z4412 69),(R (R Z7667 u85 85) u101 101),Z579⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5211 u27 27) u91 91),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2504,Z5778,Z2504,Z2504⟩,⟨Z3351,Z6815,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4753 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1945,(R (R Z5324 u27 27) u91 91),Z1945,Z1945⟩,⟨(R (R Z2770 u85 85) u101 101),Z5859,(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,⟨Z3570,(R (R Z6990 u70 70) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R Z1044 u5 5),Z4913,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2188,(R (R Z5467 u27 27) u91 91),Z2188,Z2188⟩,⟨Z2924,(R (R Z6272 u77 77) u101 101),Z2924,Z2924⟩,⟨Z3805,(R Z7259 u101 101),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z440,(R u69 Z4188 69),Z7518,Z440⟩,⟨Z1461,(R (R Z5091 u27 27) u91 91),Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z5710,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3195 126),Z6688,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z618,(R u69 Z4572 69),(R Z7720 u101 101),Z618⟩,⟨(R u100 Z1749 100),Z5231,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2586,Z5796,Z2586,Z2586⟩,⟨Z3412,(R Z6863 u101 101),Z3412,Z3412⟩⟩,⟨⟨Z901,(R (R Z4803 u27 27) u91 91),Z901,Z901⟩,⟨(R u7 Z1992 7),Z5380,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2807 126),Z5964,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3644,Z7044,Z3644,Z3644⟩⟩,⟨⟨Z1098,Z4938,Z1098,Z1098⟩,⟨Z2237,(R (R Z5483 u27 27) u91 91),Z2237,Z2237⟩,⟨(R u57 Z2945 57),(R Z6343 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3841,(R (R Z7305 u77 77) u116 116),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3883,(R (R Z7371 u77 77) u101 101),(R u1 Z38 1)⟩,⟨(R u7 Z1149 7),Z4973,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2272,(R (R Z5503 u27 27) u91 91),Z2272,Z2272⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6468 u85 85),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R u69 Z4284 69),Z7601,(R (R Z518 u3 3) u27 27)⟩,⟨(R u62 Z1520 62),Z5158,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2450 u79 79),Z5740,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3233 u64 64),(R Z6752 u85 85),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z699 u70 70) u77 77),(R u69 Z4660 69),(R Z7792 u116 116),(R (R Z699 u70 70) u77 77)⟩,⟨(R u100 Z1853 100),Z5285,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2663 u116 116),Z5824,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3458,(R Z6900 u70 70),Z3458,Z3458⟩⟩,⟨⟨Z970,Z4862,Z970,Z970⟩,⟨Z2083,Z5413,Z2083,Z2083⟩,⟨Z2852,(R Z6041 u70 70),Z2852,Z2852⟩,⟨Z3725,Z7090,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z263,(R u69 Z4044 69),(R Z7423 u85 85),Z263⟩,⟨(R u57 Z1245 57),Z5018,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2291,Z5549,Z2291,Z2291⟩,⟨(R u121 Z3055 121),Z6521,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z557,(R (R u69 (R Z4356 u27 27) 69) u91 91),(R Z7635 u85 85),Z557⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5197,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2488,Z5760,Z2488,Z2488⟩,⟨(R u126 Z3304 126),(R Z6791 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z758,(R u69 Z4724 69),Z758,Z758⟩,⟨(R Z1893 u5 5),Z5310,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2722,Z5844,Z2722,Z2722⟩,⟨Z3519,(R (R Z6953 u70 70) u101 101),Z3519,Z3519⟩⟩,⟨⟨Z999,Z4891,Z999,Z999⟩,⟨Z2157,(R (R Z5455 u27 27) u91 91),Z2157,Z2157⟩,⟨Z2894,(R Z6188 u85 85),Z2894,Z2894⟩,⟨Z3776,Z7193,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R u69 Z4124 69),(R (R Z7477 u101 101) u116 116),(R u7 Z338 7)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5046,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u62 Z2358 62),Z5575,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6636,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z587,(R u69 Z4524 69),(R (R Z7675 u85 85) u101 101),Z587⟩,⟨(R u1 Z1672 1),(R (R Z5215 u27 27) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z5782,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3357,(R Z6820 u85 85),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z827 1),Z4774,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1961,Z5338,Z1961,Z1961⟩,⟨(R u62 Z2777 62),Z5864,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3591,(R (R Z7007 u70 70) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R Z1049 u5 5),Z4920,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2196,(R (R Z5471 u27 27) u91 91),Z2196,Z2196⟩,⟨Z2928,(R (R Z6286 u77 77) u116 116),Z2928,Z2928⟩,⟨Z3823,(R Z7263 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z453,(R u69 Z4212 69),Z7535,Z453⟩,⟨Z1471,(R (R Z5095 u27 27) u91 91),Z1471,Z1471⟩,⟨(R u126 Z2394 126),Z5715,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3201 126),Z6705,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z624 u5 5),(R u69 Z4596 69),Z7769,(R Z624 u5 5)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5260,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R Z2610 u116 116),Z5805,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3422,(R Z6870 u101 101),Z3422,Z3422⟩⟩,⟨⟨(R (R Z911 u66 66) u81 81),(R (R Z4807 u27 27) u91 91),(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨(R u7 Z1997 7),Z5384,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2815 126),(R Z5984 u85 85),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3651,(R Z7059 u77 77),Z3651,Z3651⟩⟩,⟨⟨Z1113,(R (R Z4955 u27 27) u91 91),Z1113,Z1113⟩,⟨Z2241,(R (R Z5487 u27 27) u91 91),Z2241,Z2241⟩,⟨(R u121 Z2950 121),(R Z6395 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3860,(R Z7323 u77 77),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u69 Z3976 69),(R (R Z7383 u77 77) u101 101),(R u1 Z42 1)⟩,⟨Z1195,Z4978,Z1195,Z1195⟩,⟨(R u100 Z2276 100),(R (R Z5507 u27 27) u91 91),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6472 u85 85) u101 101),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u73 73) u91 91),(R u69 Z4300 69),(R Z7606 u101 101),(R (R (R Z543 u67 67) u73 73) u91 91)⟩,⟨(R u126 Z1544 126),Z5173,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2454,Z5745,Z2454,Z2454⟩,⟨Z3254,Z6761,Z3254,Z3254⟩⟩,⟨⟨(R (R Z703 u70 70) u77 77),(R u69 Z4676 69),(R Z7796 u116 116),(R (R Z703 u70 70) u77 77)⟩,⟨(R u100 Z1862 100),Z5291,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2668,Z5828,Z2668,Z2668⟩,⟨Z3472,(R (R (R Z6920 u70 70) u77 77) u85 85),Z3472,Z3472⟩⟩,⟨⟨(R u28 Z975 28),Z4868,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u57 Z2095 57),(R (R Z5420 u27 27) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2872 u103 103),(R Z6060 u70 70),(R Z2872 u103 103),(R Z2872 u103 103)⟩,⟨Z3738,(R Z7122 u101 101),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R u69 (R Z4064 u27 27) 69) u91 91),Z7440,(R Z270 u5 5)⟩,⟨(R u28 Z1291 28),Z5029,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2313,Z5557,Z2313,Z2313⟩,⟨(R u28 Z3080 28),Z6572,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u28 Z563 28),(R u69 Z4380 69),(R (R Z7641 u85 85) u116 116),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5201,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2493,Z5766,Z2493,Z2493⟩,⟨Z3319,(R Z6800 u101 101),Z3319,Z3319⟩⟩,⟨⟨(R u32 Z774 32),Z4735,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1924,(R (R Z5316 u27 27) u91 91),Z1924,Z1924⟩,⟨Z2735,Z5850,Z2735,Z2735⟩,⟨Z3527,(R (R Z6971 u70 70) u85 85),Z3527,Z3527⟩⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z4901,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2162,(R (R Z5459 u27 27) u91 91),Z2162,Z2162⟩,⟨(R Z2902 u64 64),Z6220,(R Z2902 u64 64),(R Z2902 u64 64)⟩,⟨Z3783,(R Z7209 u101 101),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),(R u69 Z4148 69),(R Z7495 u101 101),(R u7 Z343 7)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5054,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u62 Z2365 62),Z5580,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6656 u101 101),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z596 u92 92),(R u69 Z4540 69),(R Z7699 u101 101),(R Z596 u92 92)⟩,⟨Z1717,(R (R Z5219 u27 27) u91 91),Z1717,Z1717⟩,⟨(R u121 Z2538 121),Z5786,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3375,Z6830,Z3375,Z3375⟩⟩,⟨⟨Z868,(R (R Z4784 u27 27) u91 91),Z868,Z868⟩,⟨(R (R Z1974 u70 70) u101 101),Z5369,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R u62 Z2786 62),Z5869,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3613,(R (R Z7022 u70 70) u101 101),Z3613,Z3613⟩⟩,⟨⟨Z1079,Z4926,Z1079,Z1079⟩,⟨Z2207,(R (R Z5475 u27 27) u91 91),Z2207,Z2207⟩,⟨(R u57 Z2935 57),Z6308,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3828,(R Z7279 u101 101),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z461,(R u69 Z4228 69),(R Z7552 u101 101),Z461⟩,⟨(R (R Z1498 u77 77) u85 85),(R (R Z5099 u27 27) u91 91),(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2404,Z5722,Z2404,Z2404⟩,⟨(R u126 Z3205 126),(R Z6718 u70 70),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z654,(R u69 Z4612 69),(R Z7776 u101 101),Z654⟩,⟨(R (R Z1787 u3 3) u36 36),Z5265,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2619,Z5810,Z2619,Z2619⟩,⟨Z3428,(R Z6879 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R (R Z4811 u27 27) u91 91),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2044,Z5393,Z2044,Z2044⟩,⟨Z2825,(R Z6005 u101 101),Z2825,Z2825⟩,⟨Z3675,(R Z7067 u77 77),Z3675,Z3675⟩⟩,⟨⟨(R (R Z1125 u70 70) u85 85),(R (R Z4959 u27 27) u91 91),(R (R Z1125 u70 70) u85 85),(R (R Z1125 u70 70) u85 85)⟩,⟨Z2246,(R (R Z5491 u27 27) u91 91),Z2246,Z2246⟩,⟨(R u121 Z2954 121),Z6424,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3866,(R (R Z7334 u77 77) u85 85),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R (R Z7351 u77 77) u116 116),(R u1 Z7 1)⟩,⟨(R u7 Z1137 7),(R (R Z4964 u27 27) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2255,(R (R Z5496 u27 27) u91 91),Z2255,Z2255⟩,⟨(R u121 Z2959 121),Z6440,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z485,(R u69 Z4248 69),(R (R Z7572 u85 85) u101 101),Z485⟩,⟨(R u62 Z1509 62),Z5110,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2425,Z5730,Z2425,Z2425⟩,⟨(R u126 Z3210 126),Z6731,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z664,(R u69 Z4632 69),(R Z7782 u101 101),Z664⟩,⟨(R u100 Z1799 100),Z5270,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2635,Z5817,Z2635,Z2635⟩,⟨Z3446,(R Z6890 u70 70),Z3446,Z3446⟩⟩,⟨⟨(R (R Z942 u3 3) u27 27),Z4851,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R Z2055 u36 36),Z5401,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2834,Z6016,Z2834,Z2834⟩,⟨Z3706,Z7073,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R u69 Z3996 69),(R Z7388 u77 77),(R Z162 u3 3)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z5009,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨(R u100 Z2282 100),Z5540,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u57 Z3021 57),(R (R Z6488 u85 85) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 Z549 28),(R (R u69 (R Z4328 u27 27) 69) u91 91),(R Z7620 u101 101),(R u28 Z549 28)⟩,⟨(R u32 Z1555 32),Z5181,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2475 u64 64),Z5751,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3261,(R (R Z6773 u77 77) u101 101),Z3261,Z3261⟩⟩,⟨⟨(R u7 Z714 7),(R u69 Z4696 69),(R (R Z7835 u101 101) u116 116),(R u7 Z714 7)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5300,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2677,Z5834,Z2677,Z2677⟩,⟨Z3498,(R (R Z6931 u70 70) u77 77),Z3498,Z3498⟩⟩,⟨⟨(R u28 Z981 28),Z4877,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u121 Z2115 121),(R (R Z5425 u27 27) u91 91),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2878,(R (R Z6080 u70 70) u101 101),Z2878,Z2878⟩,⟨Z3757,(R Z7146 u101 101),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),(R u69 Z4096 69),Z7457,(R u7 Z314 7)⟩,⟨Z1331,Z5038,Z1331,Z1331⟩,⟨(R (R Z2345 u77 77) u101 101),Z5563,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6589,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z574,(R u69 Z4400 69),(R (R Z7658 u85 85) u116 116),Z574⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5206,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2501,Z5775,Z2501,Z2501⟩,⟨Z3327,(R Z6812 u101 101),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z4747,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1931,(R (R Z5321 u27 27) u91 91),Z1931,Z1931⟩,⟨Z2744,Z5856,Z2744,Z2744⟩,⟨Z3550,(R Z6983 u70 70),Z3550,Z3550⟩⟩,⟨⟨Z1030,Z4910,Z1030,Z1030⟩,⟨Z2185,(R (R Z5464 u27 27) u91 91),Z2185,Z2185⟩,⟨Z2913,(R Z6252 u77 77),Z2913,Z2913⟩,⟨Z3800,Z7239,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),(R u69 Z4176 69),(R Z7509 u85 85),(R u1 Z398 1)⟩,⟨Z1450,Z5078,Z1450,Z1450⟩,⟨(R u126 Z2382 126),Z5585,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u62 Z3192 62),(R Z6672 u101 101),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z606,(R u69 Z4560 69),(R Z7712 u101 101),Z606⟩,⟨Z1732,Z5227,Z1732,Z1732⟩,⟨Z2581,Z5792,Z2581,Z2581⟩,⟨Z3385,(R Z6854 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z885,Z4798,Z885,Z885⟩,⟨(R u7 Z1986 7),Z5376,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2800 126),Z5918,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3633,(R (R Z7032 u70 70) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z1087,Z4935,Z1087,Z1087⟩,⟨Z2224,(R (R Z5480 u27 27) u91 91),Z2224,Z2224⟩,⟨(R u57 Z2941 57),Z6332,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3835,(R Z7298 u77 77),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3880,(R Z7367 u77 77),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1145 7),Z4970,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2269,(R (R Z5500 u27 27) u91 91),Z2269,Z2269⟩,⟨(R u121 Z2963 121),(R Z6452 u85 85),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R u69 Z4272 69),Z7597,(R (R Z491 u66 66) u73 73)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5149,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2433,Z5737,Z2433,Z2433⟩,⟨Z3230,(R Z6742 u101 101),Z3230,Z3230⟩⟩,⟨⟨Z678,(R u69 Z4648 69),Z7788,Z678⟩,⟨(R u100 Z1848 100),Z5278,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2660 u116 116),Z5821,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3452,(R (R Z6895 u70 70) u101 101),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u91 91),Z4857,(R (R (R Z967 u67 67) u81 81) u91 91),(R (R (R Z967 u67 67) u81 81) u91 91)⟩,⟨Z2070,Z5406,Z2070,Z2070⟩,⟨Z2847,Z6028,Z2847,Z2847⟩,⟨Z3713,Z7081,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),(R u69 Z4032 69),(R Z7405 u101 101),(R (R Z166 u3 3) u36 36)⟩,⟨(R (R Z1234 u72 72) u96 96),Z5014,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R u100 Z2286 100),Z5544,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u121 Z3045 121),(R Z6512 u101 101),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u28 Z554 28),(R (R u69 (R Z4344 u27 27) 69) u91 91),(R Z7630 u116 116),(R u28 Z554 28)⟩,⟨Z1568,Z5190,Z1568,Z1568⟩,⟨Z2482,Z5755,Z2482,Z2482⟩,⟨(R u126 Z3293 126),Z6786,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z722 7),(R u69 Z4712 69),(R Z7849 u116 116),(R u7 Z722 7)⟩,⟨Z1879,Z5307,Z1879,Z1879⟩,⟨(R Z2691 u36 36),Z5840,(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3505,(R (R Z6940 u70 70) u101 101),Z3505,Z3505⟩⟩,⟨⟨Z989,Z4885,Z989,Z989⟩,⟨Z2138,(R (R Z5429 u27 27) u91 91),Z2138,Z2138⟩,⟨Z2885,(R (R Z6095 u70 70) u116 116),Z2885,Z2885⟩,⟨Z3762,(R Z7179 u77 77),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R u69 Z4112 69),(R Z7468 u101 101),(R u7 Z335 7)⟩,⟨Z1339,Z5043,Z1339,Z1339⟩,⟨(R u62 Z2351 62),Z5571,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3124,Z6597,Z3124,Z3124⟩⟩,⟨⟨Z581,(R u69 Z4416 69),(R Z7672 u85 85),Z581⟩,⟨(R u1 Z1663 1),(R (R Z5212 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2505,Z5779,Z2505,Z2505⟩,⟨Z3352,(R Z6816 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4769 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1948,(R (R Z5325 u27 27) u91 91),Z1948,Z1948⟩,⟨(R (R Z2771 u85 85) u101 101),Z5860,(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,⟨Z3581,(R (R Z7003 u70 70) u101 101),Z3581,Z3581⟩⟩,⟨⟨(R Z1046 u5 5),Z4914,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2189,(R (R Z5468 u27 27) u91 91),Z2189,Z2189⟩,⟨(R Z2925 u116 116),(R Z6276 u77 77),(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨Z3806,Z7260,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z447,(R u69 Z4192 69),(R Z7520 u116 116),Z447⟩,⟨Z1464,(R (R Z5092 u27 27) u91 91),Z1464,Z1464⟩,⟨(R u126 Z2390 126),Z5711,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3197 126),(R Z6695 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z620 u5 5),(R u69 Z4576 69),(R (R Z7721 u101 101) u116 116),(R Z620 u5 5)⟩,⟨(R u100 Z1750 100),Z5232,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2605,Z5797,Z2605,Z2605⟩,⟨Z3413,Z6866,Z3413,Z3413⟩⟩,⟨⟨Z903,(R (R Z4804 u27 27) u91 91),Z903,Z903⟩,⟨(R u7 Z1993 7),Z5381,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2809 126),(R Z5968 u77 77),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3645,(R Z7047 u101 101),Z3645,Z3645⟩⟩,⟨⟨Z1100,Z4944,Z1100,Z1100⟩,⟨Z2238,(R (R Z5484 u27 27) u91 91),Z2238,Z2238⟩,⟨(R u57 Z2946 57),Z6348,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3854,(R (R Z7308 u77 77) u85 85),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3884,(R (R Z7377 u77 77) u101 101),(R u1 Z39 1)⟩,⟨Z1182,Z4975,Z1182,Z1182⟩,⟨(R u100 Z2273 100),(R (R Z5504 u27 27) u91 91),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6469 u85 85) u101 101),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R u69 Z4288 69),Z7602,(R (R Z519 u3 3) u27 27)⟩,⟨(R u126 Z1533 126),Z5163,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2451 u79 79) u103 103),Z5741,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3234 u64 64),Z6755,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z700 u70 70) u77 77),(R u69 Z4664 69),Z7793,(R (R Z700 u70 70) u77 77)⟩,⟨(R u100 Z1855 100),Z5287,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2664 u116 116),Z5825,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3469,(R (R Z6911 u70 70) u101 101),Z3469,Z3469⟩⟩,⟨⟨(R u28 Z972 28),Z4864,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u57 Z2086 57),Z5414,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2853,(R Z6043 u70 70),Z2853,Z2853⟩,⟨Z3733,(R Z7101 u101 101),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z267,(R u69 Z4052 69),(R (R Z7428 u85 85) u101 101),Z267⟩,⟨(R Z1256 u27 27),Z5019,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2295,Z5551,Z2295,Z2295⟩,⟨(R u121 Z3056 121),Z6524,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u28 Z558 28),(R (R u69 (R Z4360 u27 27) 69) u91 91),(R (R Z7637 u85 85) u101 101),(R u28 Z558 28)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5198,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2489,Z5761,Z2489,Z2489⟩,⟨(R Z3315 u96 96),Z6793,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨(R u32 Z770 32),(R u69 Z4728 69),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1894 u5 5),Z5311,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2723,Z5845,Z2723,Z2723⟩,⟨Z3521,(R Z6955 u70 70),Z3521,Z3521⟩⟩,⟨⟨Z1002,Z4892,Z1002,Z1002⟩,⟨Z2159,(R (R Z5456 u27 27) u91 91),Z2159,Z2159⟩,⟨Z2897,Z6192,Z2897,Z2897⟩,⟨Z3778,(R Z7196 u101 101),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R u69 Z4128 69),(R Z7484 u116 116),(R u7 Z339 7)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5048,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u62 Z2360 62),Z5577,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6644,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z590,(R u69 Z4528 69),(R (R (R Z7676 u85 85) u101 101) u116 116),Z590⟩,⟨(R u1 Z1677 1),(R (R Z5216 u27 27) u91 91),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2512 57),Z5783,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3359,(R Z6822 u85 85),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z828 1),Z4775,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1971 u101 101),Z5363,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u62 Z2780 62),Z5866,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3594,(R Z7008 u70 70),Z3594,Z3594⟩⟩,⟨⟨Z1076,Z4921,Z1076,Z1076⟩,⟨Z2198,(R (R Z5472 u27 27) u91 91),Z2198,Z2198⟩,⟨(R Z2929 u116 116),(R (R Z6288 u77 77) u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨Z3825,Z7264,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z456,(R u69 Z4216 69),Z7536,Z456⟩,⟨Z1472,(R (R Z5096 u27 27) u91 91),Z1472,Z1472⟩,⟨Z2401,Z5716,Z2401,Z2401⟩,⟨(R u126 Z3202 126),Z6708,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z625 u5 5),(R u69 Z4600 69),(R Z7770 u101 101),(R Z625 u5 5)⟩,⟨Z1765,Z5261,Z1765,Z1765⟩,⟨Z2611,Z5806,Z2611,Z2611⟩,⟨Z3424,(R Z6871 u101 101),Z3424,Z3424⟩⟩,⟨⟨(R Z912 u81 81),(R (R Z4808 u27 27) u91 91),(R Z912 u81 81),(R Z912 u81 81)⟩,⟨Z2030,Z5388,Z2030,Z2030⟩,⟨(R u126 Z2816 126),Z5988,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3663,(R Z7061 u77 77),Z3663,Z3663⟩⟩,⟨⟨Z1115,(R (R Z4956 u27 27) u91 91),Z1115,Z1115⟩,⟨Z2242,(R (R Z5488 u27 27) u91 91),Z2242,Z2242⟩,⟨(R u121 Z2951 121),(R Z6404 u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3861,(R (R Z7326 u77 77) u101 101),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u69 Z3980 69),(R (R Z7384 u77 77) u101 101),(R u1 Z43 1)⟩,⟨(R u32 Z1197 32),Z5002,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u100 Z2277 100),(R (R Z5508 u27 27) u91 91),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6476 u85 85),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),(R u69 Z4304 69),(R Z7612 u101 101),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨(R u126 Z1545 126),Z5176,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2459,Z5746,Z2459,Z2459⟩,⟨Z3257,(R Z6762 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R Z704 u70 70),(R u69 Z4680 69),(R (R Z7821 u101 101) u116 116),(R Z704 u70 70)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5294,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2670,Z5829,Z2670,Z2670⟩,⟨Z3488,(R (R Z6921 u70 70) u77 77),Z3488,Z3488⟩⟩,⟨⟨Z976,Z4869,Z976,Z976⟩,⟨(R u57 Z2100 57),(R (R Z5421 u27 27) u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z6067 u70 70),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨Z3739,(R Z7139 u101 101),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),(R u69 Z4068 69),(R Z7442 u116 116),(R Z272 u5 5)⟩,⟨(R u28 Z1300 28),Z5030,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2316,Z5559,Z2316,Z2316⟩,⟨(R u28 Z3081 28),Z6576,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z564,(R u69 Z4384 69),(R Z7653 u85 85),Z564⟩,⟨(R u32 Z1609 32),Z5202,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2495,Z5768,Z2495,Z2495⟩,⟨Z3321,(R Z6806 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4736 u27 27) u91 91),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1925,(R (R Z5317 u27 27) u91 91),Z1925,Z1925⟩,⟨Z2738,Z5851,Z2738,Z2738⟩,⟨Z3528,(R (R Z6973 u70 70) u85 85),Z3528,Z3528⟩⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z4903,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2164,(R (R Z5460 u27 27) u91 91),Z2164,Z2164⟩,⟨(R Z2904 u64 64),Z6232,(R Z2904 u64 64),(R Z2904 u64 64)⟩,⟨Z3784,(R Z7221 u101 101),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),(R u69 Z4152 69),(R Z7499 u116 116),(R u7 Z344 7)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5056,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u62 Z2367 62),Z5581,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6661 u101 101),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z597 u92 92),(R u69 Z4544 69),Z7701,(R Z597 u92 92)⟩,⟨Z1718,(R (R Z5220 u27 27) u91 91),Z1718,Z1718⟩,⟨(R u121 Z2544 121),Z5787,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3376,(R Z6833 u101 101),Z3376,Z3376⟩⟩,⟨⟨Z871,Z4789,Z871,Z871⟩,⟨(R (R Z1975 u70 70) u101 101),Z5370,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R u62 Z2787 62),Z5871,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3615,(R (R Z7023 u70 70) u101 101),Z3615,Z3615⟩⟩,⟨⟨Z1081,Z4929,Z1081,Z1081⟩,⟨Z2210,(R (R Z5476 u27 27) u91 91),Z2210,Z2210⟩,⟨(R u57 Z2936 57),Z6313,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3829,(R Z7280 u101 101),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z462,(R u69 Z4232 69),(R Z7553 u101 101),Z462⟩,⟨(R (R Z1499 u77 77) u85 85),(R (R Z5100 u27 27) u91 91),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2405,Z5725,Z2405,Z2405⟩,⟨(R u126 Z3206 126),(R (R Z6719 u70 70) u85 85),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z655,(R u69 Z4616 69),Z7778,Z655⟩,⟨(R (R Z1788 u3 3) u36 36),Z5266,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2620,Z5812,Z2620,Z2620⟩,⟨Z3430,Z6882,Z3430,Z3430⟩⟩,⟨⟨Z917,(R (R Z4812 u27 27) u91 91),Z917,Z917⟩,⟨Z2050,Z5394,Z2050,Z2050⟩,⟨Z2826,(R Z6006 u101 101),Z2826,Z2826⟩,⟨Z3677,Z7068,Z3677,Z3677⟩⟩,⟨⟨(R (R Z1126 u70 70) u85 85),(R (R Z4960 u27 27) u91 91),(R (R Z1126 u70 70) u85 85),(R (R Z1126 u70 70) u85 85)⟩,⟨Z2248,(R (R Z5492 u27 27) u91 91),Z2248,Z2248⟩,⟨(R u121 Z2955 121),(R Z6425 u101 101),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3868,(R (R (R Z7337 u77 77) u85 85) u101 101),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R Z7363 u77 77),(R u1 Z15 1)⟩,⟨(R u7 Z1139 7),(R (R Z4965 u27 27) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2258,(R (R Z5497 u27 27) u91 91),Z2258,Z2258⟩,⟨(R u121 Z2960 121),(R Z6442 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R u69 Z4252 69),(R Z7577 u85 85),(R (R Z487 u66 66) u73 73)⟩,⟨(R u62 Z1510 62),Z5113,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2427,Z5731,Z2427,Z2427⟩,⟨Z3211,Z6733,Z3211,Z3211⟩⟩,⟨⟨Z675,(R u69 Z4636 69),(R Z7783 u101 101),Z675⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5275,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨Z2651,Z5818,Z2651,Z2651⟩,⟨Z3447,(R Z6892 u70 70),Z3447,Z3447⟩⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z4852,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R Z2056 u36 36),Z5402,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2836,Z6020,Z2836,Z2836⟩,⟨Z3707,Z7075,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R u69 Z4008 69),(R (R Z7393 u77 77) u116 116),(R (R Z163 u3 3) u36 36)⟩,⟨(R (R Z1231 u72 72) u87 87),Z5010,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R u100 Z2283 100),Z5541,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u57 Z3029 57),(R Z6492 u85 85),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z551,(R (R u69 (R Z4332 u27 27) 69) u91 91),(R (R Z7621 u101 101) u116 116),Z551⟩,⟨(R u32 Z1556 32),Z5184,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2477 u64 64),Z5752,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3263,(R Z6776 u77 77),Z3263,Z3263⟩⟩,⟨⟨(R u7 Z716 7),(R u69 Z4700 69),(R (R Z7838 u101 101) u116 116),(R u7 Z716 7)⟩,⟨Z1873,Z5301,Z1873,Z1873⟩,⟨Z2679,Z5835,Z2679,Z2679⟩,⟨Z3500,(R (R Z6934 u70 70) u85 85),Z3500,Z3500⟩⟩,⟨⟨(R u28 Z985 28),Z4881,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u121 Z2121 121),(R (R Z5426 u27 27) u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2879,(R Z6084 u70 70),Z2879,Z2879⟩,⟨Z3758,Z7147,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R u69 Z4100 69),Z7458,(R u7 Z315 7)⟩,⟨(R Z1336 u92 92),Z5040,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2346 u77 77) u101 101),Z5564,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R Z3120 u92 92),Z6592,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z576,(R u69 Z4404 69),(R Z7659 u85 85),Z576⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5207,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2502,Z5776,Z2502,Z2502⟩,⟨Z3335,Z6813,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),Z4749,(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨Z1936,(R (R Z5322 u27 27) u91 91),Z1936,Z1936⟩,⟨(R Z2766 u101 101),Z5857,(R Z2766 u101 101),(R Z2766 u101 101)⟩,⟨Z3555,(R (R Z6986 u70 70) u101 101),Z3555,Z3555⟩⟩,⟨⟨Z1032,Z4911,Z1032,Z1032⟩,⟨Z2186,(R (R Z5465 u27 27) u91 91),Z2186,Z2186⟩,⟨Z2914,(R Z6260 u77 77),Z2914,Z2914⟩,⟨Z3801,(R Z7242 u101 101),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z404 1),(R u69 Z4180 69),(R (R Z7510 u85 85) u116 116),(R u1 Z404 1)⟩,⟨Z1455,Z5087,Z1455,Z1455⟩,⟨(R u126 Z2384 126),Z5586,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u62 Z3193 62),Z6677,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z609,(R u69 Z4564 69),(R Z7718 u101 101),Z609⟩,⟨(R Z1734 u36 36),Z5228,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2582,Z5793,Z2582,Z2582⟩,⟨Z3386,Z6855,Z3386,Z3386⟩⟩,⟨⟨Z887,(R (R Z4799 u27 27) u91 91),Z887,Z887⟩,⟨(R u7 Z1987 7),Z5378,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2803 126),Z5942,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3635,Z7038,Z3635,Z3635⟩⟩,⟨⟨Z1088,Z4936,Z1088,Z1088⟩,⟨Z2233,(R (R Z5481 u27 27) u91 91),Z2233,Z2233⟩,⟨(R u57 Z2942 57),Z6336,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3837,(R (R Z7301 u77 77) u101 101),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3881,(R (R Z7368 u77 77) u116 116),(R u1 Z36 1)⟩,⟨(R u7 Z1146 7),Z4971,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2270 100),(R (R Z5501 u27 27) u91 91),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z2964 121),(R Z6460 u85 85),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R u69 Z4276 69),Z7598,(R (R Z514 u3 3) u27 27)⟩,⟨(R u62 Z1518 62),Z5151,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2439,Z5738,Z2439,Z2439⟩,⟨Z3231,Z6749,Z3231,Z3231⟩⟩,⟨⟨Z690,(R u69 Z4652 69),(R Z7789 u116 116),Z690⟩,⟨(R u100 Z1849 100),Z5283,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2661 u116 116),Z5822,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3454,(R Z6896 u70 70),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),Z4859,(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨(R u100 Z2073 100),Z5407,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2849,(R Z6036 u70 70),Z2849,Z2849⟩,⟨Z3719,Z7084,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u69 Z4036 69),(R Z7417 u101 101),(R u100 Z187 100)⟩,⟨Z1235,Z5015,Z1235,Z1235⟩,⟨Z2287,Z5545,Z2287,Z2287⟩,⟨(R u121 Z3046 121),Z6516,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z555,(R (R u69 (R Z4348 u27 27) 69) u91 91),Z7631,Z555⟩,⟨Z1569,(R (R Z5193 u27 27) u91 91),Z1569,Z1569⟩,⟨Z2485,Z5758,Z2485,Z2485⟩,⟨(R u126 Z3301 126),(R Z6787 u101 101),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z723 7),(R u69 Z4716 69),(R Z7852 u116 116),(R u7 Z723 7)⟩,⟨Z1885,Z5308,Z1885,Z1885⟩,⟨(R Z2692 u36 36),Z5841,(R Z2692 u36 36),(R Z2692 u36 36)⟩,⟨Z3506,(R Z6942 u70 70),Z3506,Z3506⟩⟩,⟨⟨(R u28 Z990 28),Z4887,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2145,(R (R Z5430 u27 27) u91 91),Z2145,Z2145⟩,⟨Z2888,(R Z6172 u77 77),Z2888,Z2888⟩,⟨Z3763,(R (R Z7182 u77 77) u101 101),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R u69 Z4116 69),(R Z7474 u101 101),(R u7 Z336 7)⟩,⟨(R Z1340 u92 92),Z5044,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u62 Z2354 62),Z5572,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6600,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z583,(R u69 Z4420 69),(R (R Z7673 u85 85) u101 101),Z583⟩,⟨(R u1 Z1666 1),(R (R Z5213 u27 27) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2506,Z5780,Z2506,Z2506⟩,⟨Z3353,Z6817,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z823 1),Z4770,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1949,(R (R Z5326 u27 27) u91 91),Z1949,Z1949⟩,⟨Z2772,Z5861,Z2772,Z2772⟩,⟨Z3585,(R Z7005 u70 70),Z3585,Z3585⟩⟩,⟨⟨(R Z1047 u5 5),Z4917,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2190,(R (R Z5469 u27 27) u91 91),Z2190,Z2190⟩,⟨(R Z2926 u116 116),(R Z6280 u77 77),(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨Z3818,Z7261,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z450,(R (R u69 (R Z4196 u27 27) 69) u91 91),Z7532,Z450⟩,⟨Z1469,(R (R Z5093 u27 27) u91 91),Z1469,Z1469⟩,⟨(R u126 Z2391 126),Z5712,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3198 126),Z6700,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z621 u5 5),(R u69 Z4580 69),(R Z7722 u101 101),(R Z621 u5 5)⟩,⟨(R u100 Z1752 100),Z5233,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2607 u116 116),Z5799,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3415,Z6868,Z3415,Z3415⟩⟩,⟨⟨Z905,(R (R Z4805 u27 27) u91 91),Z905,Z905⟩,⟨(R u7 Z1995 7),Z5382,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2812 126),Z5972,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3647,(R Z7055 u77 77),Z3647,Z3647⟩⟩,⟨⟨Z1101,Z4950,Z1101,Z1101⟩,⟨Z2239,(R (R Z5485 u27 27) u91 91),Z2239,Z2239⟩,⟨(R u57 Z2947 57),Z6368,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3858,(R Z7309 u77 77),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3885,(R Z7379 u77 77),(R u1 Z40 1)⟩,⟨(R u32 Z1184 32),Z4976,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2274,(R (R Z5505 u27 27) u91 91),Z2274,Z2274⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6470 u85 85) u101 101),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u79 79) u91 91),(R u69 Z4292 69),(R Z7603 u116 116),(R (R (R (R Z540 u67 67) u73 73) u79 79) u91 91)⟩,⟨(R u126 Z1535 126),Z5164,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2452 u79 79) u103 103),Z5742,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R Z3235 u64 64),Z6757,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z701 u77 77),(R u69 Z4668 69),(R Z7794 u116 116),(R Z701 u77 77)⟩,⟨(R u100 Z1857 100),Z5288,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2665,Z5826,Z2665,Z2665⟩,⟨Z3470,(R (R Z6917 u70 70) u77 77),Z3470,Z3470⟩⟩,⟨⟨Z973,Z4865,Z973,Z973⟩,⟨(R u57 Z2089 57),Z5415,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2856,(R Z6044 u70 70),Z2856,Z2856⟩,⟨Z3735,(R (R Z7112 u85 85) u101 101),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R u69 Z4056 69),Z7435,(R Z268 u5 5)⟩,⟨(R u121 Z1268 121),Z5020,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2304,Z5552,Z2304,Z2304⟩,⟨(R u121 Z3058 121),(R Z6528 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u28 Z560 28),(R (R u69 (R Z4364 u27 27) 69) u91 91),(R Z7638 u85 85),(R u28 Z560 28)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96),Z5199,(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96)⟩,⟨Z2490,Z5762,Z2490,Z2490⟩,⟨Z3317,(R Z6794 u85 85),Z3317,Z3317⟩⟩,⟨⟨Z771,(R u69 Z4732 69),Z771,Z771⟩,⟨(R Z1895 u5 5),Z5312,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2729,Z5846,Z2729,Z2729⟩,⟨Z3522,(R (R Z6957 u70 70) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z1008,Z4895,Z1008,Z1008⟩,⟨Z2160,(R (R Z5457 u27 27) u91 91),Z2160,Z2160⟩,⟨(R Z2899 u64 64),Z6200,(R Z2899 u64 64),(R Z2899 u64 64)⟩,⟨Z3780,Z7199,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R u69 (R Z4132 u27 27) 69) u91 91),Z7490,(R u7 Z340 7)⟩,⟨(R u28 Z1409 28),Z5049,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 Z2362 62),Z5578,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6648 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z593 u92 92),(R u69 Z4532 69),(R (R Z7683 u85 85) u116 116),(R Z593 u92 92)⟩,⟨(R u1 Z1678 1),(R (R Z5217 u27 27) u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2518 57),Z5784,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3372,(R (R Z6823 u85 85) u101 101),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z830 1),Z4777,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5364,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u62 Z2781 62),Z5867,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3595,(R (R Z7010 u70 70) u101 101),Z3595,Z3595⟩⟩,⟨⟨Z1077,(R (R Z4922 u27 27) u91 91),Z1077,Z1077⟩,⟨Z2200,(R (R Z5473 u27 27) u91 91),Z2200,Z2200⟩,⟨(R Z2930 u116 116),(R Z6292 u77 77),(R Z2930 u116 116),(R Z2930 u116 116)⟩,⟨Z3826,(R Z7266 u101 101),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z459,(R u69 Z4220 69),(R Z7537 u116 116),Z459⟩,⟨(R Z1495 u85 85),(R (R Z5097 u27 27) u91 91),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2402,Z5717,Z2402,Z2402⟩,⟨(R u126 Z3203 126),(R Z6712 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z652,(R u69 Z4604 69),Z7773,Z652⟩,⟨Z1779,Z5262,Z1779,Z1779⟩,⟨(R Z2612 u116 116),Z5807,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3425,(R (R Z6872 u101 101) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R Z913 u66 66) u81 81),(R (R Z4809 u27 27) u91 91),(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨Z2032,Z5389,Z2032,Z2032⟩,⟨(R u126 Z2818 126),Z5996,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3665,(R (R Z7062 u77 77) u101 101),Z3665,Z3665⟩⟩,⟨⟨(R (R Z1123 u70 70) u85 85),(R (R Z4957 u27 27) u91 91),(R (R Z1123 u70 70) u85 85),(R (R Z1123 u70 70) u85 85)⟩,⟨Z2243,(R (R Z5489 u27 27) u91 91),Z2243,Z2243⟩,⟨(R u121 Z2952 121),Z6408,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3862,(R Z7328 u77 77),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u69 Z3984 69),(R (R Z7385 u77 77) u101 101),(R u1 Z44 1)⟩,⟨(R u32 Z1200 32),Z5005,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2278,Z5534,Z2278,Z2278⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6480 u85 85),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R (R (R Z545 u67 67) u73 73) u79 79) u91 91),(R u69 Z4308 69),Z7615,(R (R (R (R Z545 u67 67) u73 73) u79 79) u91 91)⟩,⟨(R u126 Z1546 126),Z5177,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2461,Z5747,Z2461,Z2461⟩,⟨Z3258,(R Z6766 u77 77),Z3258,Z3258⟩⟩,⟨⟨(R u7 Z707 7),(R u69 Z4684 69),(R Z7822 u101 101),(R u7 Z707 7)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5296,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2671,Z5831,Z2671,Z2671⟩,⟨Z3489,(R (R Z6923 u70 70) u77 77),Z3489,Z3489⟩⟩,⟨⟨(R u28 Z978 28),Z4874,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u57 Z2102 57),(R (R Z5422 u27 27) u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z6068 u70 70),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,⟨Z3753,Z7141,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R u69 Z4080 69),Z7443,(R u7 Z304 7)⟩,⟨(R u28 Z1302 28),Z5033,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2318,Z5560,Z2318,Z2318⟩,⟨(R u28 Z3091 28),(R Z6580 u101 101),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u28 Z565 28),(R u69 Z4388 69),(R (R Z7654 u85 85) u101 101),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5203,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2498,Z5771,Z2498,Z2498⟩,⟨Z3322,Z6807,Z3322,Z3322⟩⟩,⟨⟨Z780,Z4744,Z780,Z780⟩,⟨Z1926,(R (R Z5318 u27 27) u91 91),Z1926,Z1926⟩,⟨Z2740,Z5852,Z2740,Z2740⟩,⟨Z3531,(R (R (R Z6976 u70 70) u85 85) u101 101),Z3531,Z3531⟩⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z4905,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2175,(R (R Z5461 u27 27) u91 91),Z2175,Z2175⟩,⟨Z2907,(R Z6236 u77 77),Z2907,Z2907⟩,⟨Z3786,(R Z7227 u85 85),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z389 1),(R u69 Z4160 69),(R Z7503 u85 85),(R u1 Z389 1)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5057,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u62 Z2368 62),Z5582,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u62 Z3181 62),(R Z6664 u101 101),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z598 u92 92),(R u69 Z4548 69),Z7702,(R Z598 u92 92)⟩,⟨Z1720,(R (R Z5221 u27 27) u91 91),Z1720,Z1720⟩,⟨Z2560,Z5788,Z2560,Z2560⟩,⟨Z3378,(R Z6837 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z877,Z4790,Z877,Z877⟩,⟨(R Z1976 u70 70),Z5373,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u62 Z2789 62),Z5872,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3619,(R (R Z7024 u70 70) u101 101),Z3619,Z3619⟩⟩,⟨⟨Z1082,Z4931,Z1082,Z1082⟩,⟨Z2212,(R (R Z5477 u27 27) u91 91),Z2212,Z2212⟩,⟨(R u57 Z2938 57),Z6316,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3830,(R (R Z7281 u101 101) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z478,(R u69 Z4236 69),(R Z7554 u101 101),Z478⟩,⟨Z1500,(R (R Z5101 u27 27) u91 91),Z1500,Z1500⟩,⟨Z2407,Z5727,Z2407,Z2407⟩,⟨(R u126 Z3207 126),(R Z6720 u70 70),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z657,(R u69 Z4620 69),Z7779,Z657⟩,⟨(R (R Z1789 u3 3) u36 36),Z5267,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2622,Z5814,Z2622,Z2622⟩,⟨Z3441,(R Z6887 u70 70),Z3441,Z3441⟩⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z4822,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R Z2052 u36 36),Z5395,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2827,(R Z6007 u101 101),Z2827,Z2827⟩,⟨Z3689,Z7069,Z3689,Z3689⟩⟩,⟨⟨(R (R Z1127 u70 70) u85 85),(R (R Z4961 u27 27) u91 91),(R (R Z1127 u70 70) u85 85),(R (R Z1127 u70 70) u85 85)⟩,⟨Z2249,(R (R Z5493 u27 27) u91 91),Z2249,Z2249⟩,⟨(R u121 Z2956 121),(R Z6426 u101 101),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3873,(R (R Z7342 u77 77) u85 85),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33926 ok33926)
