import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s22274 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 819749698637578284) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 1053959968065929302) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 6051198665889813790732) (lf 62128917192777) (lf 62128917192777)) (lf 2056427)) (node (node (lf 14027202705) (lf 1026919679543509044) (lf 14027202705) (lf 14027202705)) (node (lf 1405189058732695604) (lf 138000521560112) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 122610245001371) (lf 999883789738688538) (lf 122610245001371) (lf 122610245001371)) (lf 3408201)) (node (node (lf 88521223397517) (lf 954865383100809274) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 1103489671851704356) (lf 35738356162593) (lf 35738356162593)) (lf 128108474179749) (lf 1053936880133685292)) (node (node (lf 127005875364007) (lf 8486511190180933402696) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399305) (lf 999876092217769996) (lf 14027399305) (lf 14027399305)) (lf 131407411994831) (lf 126453166243942))) (node (node (node (lf 11074117765) (lf 9150548925446248644652) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 119855224062042) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 6789122472035066576908) (lf 6107603027) (lf 6107603027)) (lf 14093884494345342271550)) (node (node (lf 12147925139) (lf 7822284278442500816950) (lf 12147925139) (lf 12147925139)) (node (lf 16711688377) (lf 1130484879725854732) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 8560027925209495666714) (lf 1826911) (lf 1826911)) (lf 3440987)) (node (node (lf 14966579355) (lf 1035930177333149754) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 1130504672948715562) (lf 13624729795) (lf 13624729795)) (lf 8781695141208057757862) (lf 112162668904506)) (node (node (lf 15637880997) (lf 1117002666804641864) (lf 15637880997) (lf 15637880997)) (node (lf 129207314768067) (lf 909811796251590682) (lf 129207314768067) (lf 129207314768067)) (lf 811091) (lf 8486313007608072929308))) (node (node (node (lf 147339658625037) (lf 1053936879261270060) (lf 147339658625037) (lf 147339658625037)) (node (lf 31339638464533) (lf 1035953266137808996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 8781478918390379118604) (lf 1761367) (lf 1761367)) (lf 3260685)) (node (node (lf 1237141) (lf 963870383332311094) (lf 1237141) (lf 1237141)) (node (lf 9224218816401005428890) (lf 16845684886) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1004422578034032798) (lf 1071957877524906040) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3441003)) (node (node (lf 123708011454621) (lf 9150548936441364922432) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571875973) (lf 138001998348344) (lf 125907571875973) (lf 125907571875973)) (lf 136904835916005) (lf 1026930675532202056)) (node (node (lf 129205167022243) (lf 1117004866230616140) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323595) (lf 130853024890990) (lf 130306155323595) (lf 130306155323595)) (lf 1859795) (lf 900805695837372444))) (node (node (node (lf 1302667) (lf 864790092018352180) (lf 1302667) (lf 1302667)) (node (lf 105015642841255) (lf 128651317084266) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101239497) (lf 7010483405318030360596) (lf 15101239497) (lf 15101239497)) (lf 3473717)) (node (node (lf 1269787) (lf 1053942376819408950) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 1130504671874973722) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772475619) (lf 936857586492899384) (lf 15772475619) (lf 15772475619)) (lf 3219847)) (node (node (lf 125906229436579) (lf 105561572900928) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575462789314) (lf 134705745281128) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9224444023324234498218) (lf 1117010364661170262)) (node (node (lf 103915460059301) (lf 9150639019429028773972) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898083468) (lf 909834885995774020) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986798679) (lf 1035913684658733084)))) (node (node (node (node (lf 1204363) (lf 837764097147093036) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 1117010363788755030) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 891794099475218444) (lf 123709085573321) (lf 123709085573321)) (lf 2056413)) (node (node (lf 12013707411) (lf 9150639001836842729524) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 134703328854084) (lf 12953526455) (lf 12953526455)) (node (lf 9224362949183415074970) (lf 882806692101259320) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457357)) (node (node (lf 88521223348365) (lf 8634058113476532584506) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421857) (lf 1130534359360454692) (lf 106115691421857) (lf 106115691421857)) (lf 9003074083391570215076) (lf 98965375549492)) (node (node (lf 11208532105) (lf 8486529204579442917448) (lf 11208532105) (lf 11208532105)) (node (lf 181425459003467) (lf 108861584375828) (lf 181425459003467) (lf 181425459003467)) (lf 1076488969238724782) (lf 1117021359777448042))) (node (node (node (lf 13221798021) (lf 8412724198492798189612) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 1026943867859796064) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 6789140486433576091660) (lf 14295916691) (lf 14295916691)) (lf 1040449)) (node (node (lf 14295474325) (lf 864791192469504054) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 1130493675819008012) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 8781478926086960513050) (lf 69825364451415) (lf 69825364451415)) (lf 3514795)) (node (node (lf 158333969637404) (lf 1116994970223247418) (lf 158333969637404) (lf 158333969637404)) (node (lf 15235375299) (lf 1130514568553513002) (lf 15235375299) (lf 15235375299)) (lf 1908841) (lf 123157785346106)) (node (node (lf 15637815433) (lf 9150539935839179931724) (lf 15637815433) (lf 15637815433)) (node (lf 8634058123378647646346) (lf 1071941382837223450) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2023669) (lf 7896026204447548293148))) (node (node (node (lf 112710479093893) (lf 7527091336166825705524) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387139475112755220) (lf 9150639028225121796196) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14967038151) (lf 828744804740825108) (lf 14967038151) (lf 14967038151)) (lf 3277089)) (node (node (lf 12416376969) (lf 981884782781349942) (lf 12416376969) (lf 12416376969)) (node (lf 12685107373) (lf 138001461198910) (lf 12685107373) (lf 12685107373)) (node (lf 123710025113761) (lf 8191183124523274141738) (lf 123710025113761) (lf 123710025113761)) (lf 3359091)) (node (node (lf 11208532131) (lf 1008911877164236864) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 1103509464403476536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136904835899593) (lf 981896878281670732)) (node (node (lf 8633913990596238000266) (lf 981901274516242516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510062301381) (lf 108863463424048) (lf 121510062301381) (lf 121510062301381)) (lf 2040053) (lf 8412679153700431380508))) (node (node (node (lf 1695903) (lf 954862084565925940) (lf 1695903) (lf 1695903)) (node (lf 7010591510958326464662) (lf 137998105640972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843401) (lf 6789140490831622602772) (lf 1843401) (lf 1843401)) (lf 3211577)) (node (node (lf 120407060603027) (lf 7896071256936496496698) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 1130525562596212762) (lf 106115691405487) (lf 106115691405487)) (node (lf 15772442787) (lf 8191264197013148352568) (lf 15772442787) (lf 15772442787)) (lf 3441023)) (node (node (lf 12148056197) (lf 918844282663174216) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874309) (lf 1130534361910591562) (lf 57729796874309) (lf 57729796874309)) (lf 15906726117) (lf 119856096477274)) (node (node (lf 6936768500368374268044) (lf 8265123247394833252438) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 114362497957968) (lf 16040730831) (lf 16040730831)) (lf 16712130775) (lf 1116978477548830748)))) (node (node (node (node (lf 1597587) (lf 864785694911365164) (lf 1597587) (lf 1597587)) (node (lf 1369155863667154988) (lf 1008926171754922074) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1008921229322191048) (lf 6051225687487578062860) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2007229)) (node (node (lf 14161207443) (lf 1116991672091082804) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 138002266390602) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 936856484699570244) (lf 14832853197) (lf 14832853197)) (lf 3424597)) (node (node (lf 8117414157133615939724) (lf 8486511182484352008250) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194305118368) (lf 134703329099844) (lf 869299194305118368) (lf 869299194305118368)) (lf 13208400242012188368994) (lf 864791193341919286)) (node (node (lf 15637815463) (lf 1026930674659786824) (lf 15637815463) (lf 15637815463)) (node (lf 120410416455883) (lf 13288784008) (lf 120410416455883) (lf 120410416455883)) (lf 62129856913489) (lf 9329164400))) (node (node (node (lf 1646729) (lf 1008900882987483180) (lf 1646729) (lf 1646729)) (node (lf 12550856883) (lf 1035951068054077536) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 7231889365801174908940) (lf 14698569875) (lf 14698569875)) (lf 925793)) (node (node (lf 12282159251) (lf 8265042165009354391606) (lf 12282159251) (lf 12282159251)) (node (lf 1414162721943142426) (lf 1103489670241091596) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162959) (lf 7010528450110397169700) (lf 123710025162959) (lf 123710025162959)) (lf 3457381)) (node (node (lf 123705863954589) (lf 9150485886046581620800) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505183301) (lf 1130534359763107882) (lf 55530505183301) (lf 55530505183301)) (lf 66528037642343) (lf 1116994971498381370)) (node (node (lf 1044936279761125512) (lf 981896877409255500) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535388921869) (lf 108862389682208) (lf 44535388921869) (lf 44535388921869)) (lf 2007219) (lf 8043618171436002656284))) (node (node (node (lf 7526974222789667537028) (lf 819754096684089396) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857884217955877012) (lf 1117018060370149476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 6789095454835348815892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457325)) (node (node (lf 1319061) (lf 1008906380545622070) (lf 1319061) (lf 1319061)) (node (lf 12953559197) (lf 138003608682590) (lf 12953559197) (lf 12953559197)) (node (lf 1859683) (lf 1044943976610463786) (lf 1859683) (lf 1859683)) (lf 3506547)) (node (node (lf 12013887651) (lf 1026926275673751616) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 1130517868430622782) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1117020816129425608) (lf 1117004867103031372)) (node (node (lf 26941055131661) (lf 8634085149367948017748) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 108864000294968) (lf 130306155323533) (lf 130306155323533)) (lf 2023543) (lf 981870489130188828))) (node (node (node (lf 10805715085) (lf 9150566944242804670516) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 137999447818272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 7674674278363839266836) (lf 1794139) (lf 1794139)) (lf 3359035)) (node (node (lf 8043618172539944263818) (lf 864793390553235514) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7084410014100092207262) (lf 1130496975696117792) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 57731139018789) (lf 8781695115361749106744) (lf 57731139018789) (lf 57731139018789)) (lf 85771236130844)) (node (node (lf 125905692565637) (lf 9150539933640156676168) (lf 125905692565637) (lf 125905692565637)) (node (lf 180326886932553) (lf 1103512766159634536) (lf 180326886932553) (lf 180326886932553)) (lf 15906676909) (lf 1053965467436007520)) (node (node (lf 8707709974640019669132) (lf 8486511197877514797142) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 936859782294929482) (lf 14966972615) (lf 14966972615)) (lf 16577650871) (lf 8486313016404165951532)))) (node (node (node (node (lf 10000343173) (lf 954857686519414828) (lf 10000343173) (lf 10000343173)) (node (lf 12953460909) (lf 1053962167089184858) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229322158224) (lf 7231817308207136849932) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1126034063100707004)) (node (node (lf 1220629) (lf 837769593765707830) (lf 1220629) (lf 1220629)) (node (lf 1515701) (lf 134705744773224) (lf 1515701) (lf 1515701)) (node (lf 14832804045) (lf 7010483408616565243930) (lf 14832804045) (lf 14832804045)) (lf 3359063)) (node (node (lf 12819112095) (lf 1008908579568877626) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 138003608813662) (lf 13356277955) (lf 13356277955)) (lf 135805726941383) (lf 1116992772475125814)) (node (node (lf 12416589989) (lf 1035937873914544200) (lf 12416589989) (lf 12416589989)) (node (lf 129207314784459) (lf 828747002958774298) (lf 129207314784459) (lf 129207314784459)) (lf 62129454063665) (lf 8264916049926136627228))) (node (node (node (lf 1663115) (lf 1035922479812231212) (lf 1663115) (lf 1663115)) (node (lf 12550824083) (lf 1117015860944175200) (lf 12550824083) (lf 12550824083)) (node (lf 186922681647124) (lf 7453313345080875483148) (lf 186922681647124) (lf 186922681647124)) (lf 3219847)) (node (node (lf 118209782210711) (lf 918834387998048310) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911211163) (lf 1130491477332590612) (lf 105015911211163) (lf 105015911211163)) (node (lf 8265145767599913156766) (lf 891820489365291044) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3408231)) (node (node (lf 12953329821) (lf 9150539929242110165056) (lf 12953329821) (lf 12953329821)) (node (lf 117111747289283) (lf 1130514568956166192) (lf 117111747289283) (lf 117111747289283)) (lf 62129454227529) (lf 105562445316160)) (node (node (lf 58827831877675) (lf 9150611993433217990732) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 93469629546538) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023603) (lf 7896107269240841109532))) (node (node (node (lf 1187979) (lf 837768494254080052) (lf 1187979) (lf 1187979)) (node (lf 105015777091763) (lf 1117019159479058534) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950551) (lf 8781343814799604269076) (lf 16711950551) (lf 16711950551)) (lf 3260721)) (node (node (lf 1319049) (lf 8634112154473037873206) (lf 1319049) (lf 1319049)) (node (lf 7084401006900703232156) (lf 1130493676758532122) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504023779) (lf 8560145035292481929272) (lf 15504023779) (lf 15504023779)) (lf 3408249)) (node (node (lf 55528894341157) (lf 1053947873438023744) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 1103496271069052996) (lf 127008023044291) (lf 127008023044291)) (lf 1630363545429098570) (lf 1117009265149542484)) (node (node (lf 1351106279510458380) (lf 9150611997831264501844) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8117504253868195217548) (lf 1044936277747367992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121147447) (lf 8486529180390187106332))) (node (node (node (lf 11879456905) (lf 9150593965840568942644) (lf 11879456905) (lf 11879456905)) (node (lf 66524279136309) (lf 16845684872) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558295504352788506) (lf 891820488291549204) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506491)) (node (node (lf 18143888236565) (lf 8043699252721969889338) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 1130534359092019232) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603336999258325028) (lf 1071984267951456360) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 954857688331354156)) (node (node (lf 12282355879) (lf 963880279876485192) (lf 12282355879) (lf 12282355879)) (node (lf 110514274869385) (lf 882782501905924108) (lf 110514274869385) (lf 110514274869385)) (lf 62129856929895) (lf 1035953267949748324)) (node (node (lf 12819243183) (lf 1026938370301657174) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 1071971069651173456) (lf 1712209) (lf 1712209)) (lf 1693419988264484920) (lf 7822239236948668891180))))) (node (node (node (node (node (lf 1204357) (lf 7084387488397454164012) (lf 1204357) (lf 1204357)) (node (lf 12819226791) (lf 9150639020528540401750) (lf 12819226791) (lf 12819226791)) (node (lf 1513262256791060552) (lf 747678911399362572) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 2056411)) (node (node (lf 7674638256168252833928) (lf 8634112153373526245428) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106115288719541) (lf 134702523547704) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029675210) (lf 101166211055672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457353)) (node (node (lf 86322065875085) (lf 954865384040333370) (lf 86322065875085) (lf 86322065875085)) (node (lf 35737953509409) (lf 1130514568150859812) (lf 35737953509409) (lf 35737953509409)) (lf 9003074085041039229124) (lf 1116987274916986924)) (node (node (lf 1035927981531652258) (lf 8634085142770878251080) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8560226109437932765320) (lf 765693309640589332) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 131407411994799) (lf 1117019160754192486))) (node (node (node (lf 13221601413) (lf 963864886713696300) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 1117012562812010586) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 7010483400919983849484) (lf 6107619411) (lf 6107619411)) (lf 1040505)) (node (node (lf 117108525670547) (lf 8043645207327418089526) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 137998776762380) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 765703206453198874) (lf 53332690034775) (lf 53332690034775)) (lf 3473755)) (node (node (lf 12819095703) (lf 1053944574903140410) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 1130507971483648042) (lf 14161600707) (lf 14161600707)) (lf 9076843046387410583718) (lf 918836587893719098)) (node (node (lf 15637717129) (lf 109959619412040) (lf 15637717129) (lf 15637717129)) (node (lf 8043708269824413548682) (lf 936833394015862810) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 811059) (lf 8633886960198017777692))) (node (node (node (lf 147339658756109) (lf 1116987273641852972) (lf 147339658756109) (lf 147339658756109)) (node (lf 1387139475112869924) (lf 9150621013826612281444) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1540295950055694418) (lf 7231979437793722482700) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3227925)) (node (node (lf 10805764233) (lf 9150548930943806783542) (lf 10805764233) (lf 10805764233)) (node (lf 9224227823600260169882) (lf 138000119021610) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 6789194546121779052586) (lf 1843297) (lf 1843297)) (lf 3457387)) (node (node (lf 12953329809) (lf 8265123235300205346880) (lf 12953329809) (lf 12953329809)) (node (lf 125908377247941) (lf 1130514569493037112) (lf 125908377247941) (lf 125908377247941)) (lf 15638257893) (lf 1035937874786959432)) (node (node (lf 6862972516324592599178) (lf 963886876006727764) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 108863060770858) (lf 114912724082829) (lf 114912724082829)) (lf 1859763) (lf 918820094346887196))) (node (node (node (lf 1433739) (lf 864790092957876276) (lf 1433739) (lf 1433739)) (node (lf 105015642841239) (lf 1117021358905032810) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843413) (lf 7231844334202947633172) (lf 1843413) (lf 1843413)) (lf 3506485)) (node (node (lf 50031738724379) (lf 1116992771199991862) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705591) (lf 1130507970409906202) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007363) (lf 1044943977549987896) (lf 15504007363) (lf 15504007363)) (lf 3416479)) (node (node (lf 12148121765) (lf 1116998269160849472) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575865450695) (lf 138004682817646) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 9224444023324234301610) (lf 1008926172627337306)) (node (node (lf 95119232770189) (lf 1117009263874408532) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 936856483760046148) (lf 14027448523) (lf 14027448523)) (lf 7986798647) (lf 1053928082228723740)))) (node (node (node (node (lf 1335435) (lf 8043645201829859950636) (lf 1335435) (lf 1335435)) (node (lf 62126769446957) (lf 8412724223781565628506) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556937) (lf 8781316788803793485836) (lf 123709085556937) (lf 123709085556937)) (lf 2056381)) (node (node (lf 14161191059) (lf 1053941277307781172) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 16443293832) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 936849887629803576) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342673)) (node (node (lf 6936696433977169445004) (lf 9150566947541339553850) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389105) (lf 138000119152682) (lf 106115691389105) (lf 106115691389105)) (lf 9003074085041038983332) (lf 1116991672963498036)) (node (node (lf 15637733541) (lf 8634103157169387765832) (lf 15637733541) (lf 15637733541)) (node (lf 181426532745291) (lf 936830095480979476) (lf 181426532745291) (lf 181426532745291)) (lf 131407344681134) (lf 128652189614186))) (node (node (node (lf 7231862348606289805445) (lf 8486511174787770613804) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550840499) (lf 1026943868799320160) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 7231862344203410636812) (lf 14698602707) (lf 14698602707)) (lf 991345)) (node (node (lf 12147925125) (lf 7822320307239519846454) (lf 12147925125) (lf 12147925125)) (node (lf 1414164371814629418) (lf 1130496974353940492) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195735) (lf 8191183119025716002848) (lf 123710025195735) (lf 123710025195735)) (lf 3375461)) (node (node (lf 158336117121052) (lf 102263038017594) (lf 158336117121052) (lf 158336117121052)) (node (lf 8338874188302428700867) (lf 1130517867088445482) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129454243941) (lf 1008908580441292858)) (node (node (lf 15637880969) (lf 9150548943038434689100) (lf 15637880969) (lf 15637880969)) (node (lf 8634058124478159274122) (lf 765699906710356000) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2056437) (lf 819740901605031964))) (node (node (node (lf 112711552835717) (lf 7822239241346715402292) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 1053967665586847844) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577716439) (lf 108861718691860) (lf 16577716439) (lf 16577716439)) (lf 3162411)) (node (node (lf 1237129) (lf 8486511180285328752694) (lf 1237129) (lf 1237129)) (node (lf 12685107357) (lf 16845947030) (lf 12685107357) (lf 12685107357)) (node (lf 15101305041) (lf 8560118005998136262698) (lf 15101305041) (lf 15101305041)) (lf 3391859)) (node (node (lf 11476967587) (lf 9150593972437638709312) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 1130534360702631992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16712016101) (lf 1008918476045942860)) (node (node (lf 8633913991695749628042) (lf 9150566961834990714964) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306155323589) (lf 936845488643768368) (lf 130306155323589) (lf 130306155323589)) (lf 2007269) (lf 963856089681149980))) (node (node (node (lf 1695919) (lf 9150539922645040398388) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 137998642511892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040033) (lf 6789194534027151147028) (lf 2040033) (lf 2040033)) (lf 3227961)) (node (node (lf 120409073885339) (lf 8043645209526441345082) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 1130531060154433562) (lf 106115691405471) (lf 106115691405471)) (node (lf 8634112179769926238370) (lf 8560199078488010473528) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 16644137080)) (node (node (lf 15369412773) (lf 9150503904843137646664) (lf 15369412773) (lf 15369412773)) (node (lf 1477237857751474244) (lf 1130534362313244752) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 15906726093) (lf 1117012563684425818)) (node (node (lf 8707709976289488486564) (lf 981902374027870294) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 122059079352414) (lf 13893198023) (lf 13893198023)) (lf 16712130743) (lf 85770363600924)))) (node (node (node (node (lf 1597603) (lf 9150485875051465343020) (lf 1597603) (lf 1597603)) (node (lf 11879702701) (lf 8634112174264247173210) (lf 11879702701) (lf 11879702701)) (node (lf 8265082710607389065360) (lf 747682209934295052) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1941725)) (node (node (lf 12013756563) (lf 8043618185729653817398) (lf 12013756563) (lf 12013756563)) (node (lf 12953526453) (lf 134704134160464) (lf 12953526453) (lf 12953526453)) (node (lf 14832853149) (lf 6051252716781923729434) (lf 14832853149) (lf 14832853149)) (lf 3473749)) (node (node (lf 8117414155484147122316) (lf 8634085135074296856634) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305052832) (lf 16845947046) (lf 869299194305052832) (lf 869299194305052832)) (lf 131407277777063) (lf 981884783653765174)) (node (node (lf 12416508041) (lf 8634112164368642523208) (lf 12416508041) (lf 12416508041)) (node (lf 129206509478091) (lf 114359276732496) (lf 129206509478091) (lf 129206509478091)) (lf 62129856913457) (lf 16644030584))) (node (node (node (lf 1155211) (lf 8634103141776224976940) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 1053965465624068192) (lf 12282388643) (lf 12282388643)) (node (lf 8043744303020015894674) (lf 6789194529629104635916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 925761)) (node (node (lf 12282224791) (lf 8043699250522946633782) (lf 12282224791) (lf 12282224791)) (node (lf 105016045559979) (lf 1130534357749841932) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245099727) (lf 6789194542823244169252) (lf 122610245099727) (lf 122610245099727)) (lf 3506533)) (node (node (lf 12953329823) (lf 918839884616663104) (lf 12953329823) (lf 12953329823)) (node (lf 55531042054213) (lf 1130504673351368752) (lf 55531042054213) (lf 55531042054213)) (lf 62129454243913) (lf 128655746220096)) (node (node (lf 1044936280432230536) (lf 8486511192379956658252) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 42336231399437) (lf 909815094786474016) (lf 42336231399437) (lf 42336231399437)) (lf 2056439) (lf 8633913981795782049820))) (node (node (node (lf 7527046280383705464964) (lf 8043618184630142189620) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424645268) (lf 1053968764158951526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101255893) (lf 7010456383720266088468) (lf 15101255893) (lf 15101255893)) (lf 3178801)) (node (node (lf 1220745) (lf 8634103147273783115830) (lf 1220745) (lf 1220745)) (node (lf 12685058221) (lf 138004279771240) (lf 12685058221) (lf 12685058221)) (node (lf 6913040483) (lf 1071965574374735914) (lf 6913040483) (lf 6913040483)) (lf 3539315)) (node (node (lf 15235113123) (lf 9150611986836148224064) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 1130525565012131902) (lf 127007083520195) (lf 127007083520195)) (lf 1925227) (lf 112159515197516)) (node (node (lf 24741897609229) (lf 1008922872280514644) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 909828288926007352) (lf 121509793800333) (lf 121509793800333)) (lf 8523817079) (lf 8412724189696705167388))) (node (node (node (lf 11879456909) (lf 8486511179185817124916) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 134701181370404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 8191183112428646236180) (lf 52232909840411) (lf 52232909840411)) (lf 3391803)) (node (node (lf 8043618171440365453450) (lf 864793391492759610) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864796144299327662) (lf 1130507970812559392) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1603338648727339076) (lf 936857587298205764) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 837764098019508268)) (node (node (lf 8412526040113556504708) (lf 954873080621727816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477237857751474244) (lf 666609719791747084) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 15906480301) (lf 123154631360608)) (node (node (lf 8707709976289488437388) (lf 8634085150467459645526) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 999910177078231114) (lf 16040714439) (lf 16040714439)) (lf 1117028512710705334) (lf 8633886968994110799916)))) (node (node (node (node (lf 11074084997) (lf 9150539918246993887276) (lf 11074084997) (lf 11074084997)) (node (lf 106114751766673) (lf 9150639022727563657306) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229187940496) (lf 891797398010150924) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8523735103)) (node (node (lf 46732801187861) (lf 9150422830154240180278) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 138004279656552) (lf 16711622837) (lf 16711622837)) (node (lf 14832803997) (lf 7231844337501482516506) (lf 14832803997) (lf 14832803997)) (lf 3490135)) (node (node (lf 14966595743) (lf 8634103149472806371386) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 134705745018984) (lf 13624713411) (lf 13624713411)) (lf 131407143297191) (lf 100064887291958)) (node (node (lf 11879620745) (lf 1053952271484534856) (lf 11879620745) (lf 11879620745)) (node (lf 120410416439491) (lf 855768600723046426) (lf 120410416439491) (lf 120410416439491)) (lf 974947) (lf 8486276978811053899804))) (node (node (node (lf 1155085) (lf 9150620983040286703660) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 123153758945376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531270608053633044) (lf 7674674273965792755724) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3514795)) (node (node (lf 963870386419851410) (lf 954863184077553718) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9224227824150620029098) (lf 137999045279770) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008928926708973726) (lf 1044943976207810596) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3424615)) (node (node (lf 15100813469) (lf 954868682575216704) (lf 15100813469) (lf 15100813469)) (node (lf 125907840311491) (lf 1130525564072607792) (lf 125907840311491) (lf 125907840311491)) (lf 66527500738633) (lf 1116998270033264704)) (node (node (lf 163834346438699) (lf 9150639015030982262860) (lf 163834346438699) (lf 163834346438699)) (node (lf 1495239061920055308) (lf 101166210940984) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2056419) (lf 8486403079600620503068))) (node (node (node (lf 1302673) (lf 7527136372163099492404) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 126452293828710) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843415) (lf 6051252713483388846100) (lf 1843415) (lf 1843415)) (lf 3375413)) (node (node (lf 1515681) (lf 1035927978309894198) (lf 1515681) (lf 1515681)) (node (lf 1564735) (lf 137999850618906) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 7453367412465659838520) (lf 15772459235) (lf 15772459235)) (lf 3449251)) (node (node (lf 11611185315) (lf 9150639008433912496192) (lf 11611185315) (lf 11611185315)) (node (lf 127008023109831) (lf 134704134668368) (lf 127008023109831) (lf 127008023109831)) (lf 1630363545429098538) (lf 116557561708628)) (node (node (lf 1351106279510409228) (lf 1035944470044786772) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707800064226900869260) (lf 1071957875511640120) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523800679) (lf 1026906484464451612))) (node (node (node (lf 14026940553) (lf 1008905281033994292) (lf 14026940553) (lf 14026940553)) (node (lf 66524816023607) (lf 134701584023594) (lf 66524816023607) (lf 66524816023607)) (node (lf 122610379350171) (lf 999907978860281876) (lf 122610379350171) (lf 122610379350171)) (lf 3211583)) (node (node (lf 18143888236557) (lf 8265060181606887161914) (lf 18143888236557) (lf 18143888236557)) (node (lf 860289795624386718) (lf 1130496975964553252) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603338648727093284) (lf 8781650089261079969866) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 963864887586111532)) (node (node (lf 15503581351) (lf 8265123239698251857992) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614601) (lf 108861047504908) (lf 114912455614601) (lf 114912455614601)) (lf 69826572574827) (lf 125353654616164)) (node (node (lf 16040468655) (lf 1035945569556414550) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 1044957168468295774) (lf 53331750395977) (lf 53331750395977)) (lf 16712130793) (lf 8043600165833586163756))))) (node (node (node (node (node (lf 1335429) (lf 8043618180232095678508) (lf 1335429) (lf 1335429)) (node (lf 16040452263) (lf 1117010363386036310) (lf 16040452263) (lf 16040452263)) (node (lf 1513271052884082760) (lf 6789068428839538032652) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 2056379)) (node (node (lf 10134659219) (lf 1035926877858742324) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 138001058431032) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675162) (lf 127554490122344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195211)) (node (node (lf 121506572230805) (lf 8265105217603160948794) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691421881) (lf 1103496268921569316) (lf 106115691421881) (lf 106115691421881)) (lf 9003074085041039229092) (lf 94567329153068)) (node (node (lf 11879637157) (lf 1008916275210747976) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 792714907404861460) (lf 1663051) (lf 1663051)) (lf 131407344877774) (lf 126453166358630))) (node (node (node (lf 11074183301) (lf 8634058105779951190060) (lf 11074183301) (lf 11074183301)) (node (lf 3959857203) (lf 8486529217773582450784) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 7231844329804901122060) (lf 14698586323) (lf 14698586323)) (lf 1040497)) (node (node (lf 10537312389) (lf 8633941017687197483062) (lf 10537312389) (lf 10537312389)) (node (lf 2039993) (lf 1130488178260787212) (lf 2039993) (lf 2039993)) (node (lf 69825498701915) (lf 8191183115727181119514) (lf 69825498701915) (lf 69825498701915)) (lf 3490139)) (node (node (lf 14966579351) (lf 9150639005135377612858) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 1103489672254357546) (lf 15235342531) (lf 15235342531)) (lf 9076870068535266164902) (lf 119859250413626)) (node (node (lf 12416589961) (lf 1117002667207360584) (lf 12416589961) (lf 12416589961)) (node (lf 8634004080183119200394) (lf 999883788799164442) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 679987) (lf 6863008536317934354460))) (node (node (node (lf 112710479126669) (lf 94566456623148) (lf 112710479126669) (lf 112710479126669)) (node (lf 1387139475112869908) (lf 1035953267077333092) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 188024407908434) (lf 936857583540109324) (lf 188024407908434) (lf 188024407908434)) (lf 3211553)) (node (node (lf 12416458903) (lf 963870384271835190) (lf 12416458903) (lf 12416458903)) (node (lf 12953559227) (lf 138000521674800) (lf 12953559227) (lf 12953559227)) (node (lf 53332689952801) (lf 7010555475006696325162) (lf 53332689952801) (lf 53332689952801)) (lf 3285391)) (node (node (lf 15101075617) (lf 981890280339488832) (lf 15101075617) (lf 15101075617)) (node (lf 125907840311429) (lf 1103496270263746616) (lf 125907840311429) (lf 125907840311429)) (lf 16712016103) (lf 109960491827272)) (node (node (lf 8633859947400709554314) (lf 9150548947436481200212) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 936842190108885034) (lf 112713566560397) (lf 112713566560397)) (lf 1728691) (lf 954848890426392604))) (node (node (node (lf 1695883) (lf 918833287546896436) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 136347898544240) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040021) (lf 891800697081954324) (lf 2040021) (lf 2040021)) (lf 3522869)) (node (node (lf 120407194837147) (lf 100064014762038) (lf 120407194837147) (lf 120407194837147)) (node (lf 1432213955031851062) (lf 1130514567479771162) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 15504007331) (lf 1071965575314260024) (lf 15504007331) (lf 15504007331)) (lf 3359103)) (node (node (lf 11611185285) (lf 8412634141893413404744) (lf 11611185285) (lf 11611185285)) (node (lf 1035945575865442498) (lf 1130517869235929162) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 9224435015574619766954) (lf 128657491050586)) (node (node (lf 97318390243469) (lf 116556689178708) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 999906878543347780) (lf 14027448519) (lf 14027448519)) (lf 7986667575) (lf 9150638988642703196188)))) (node (node (node (node (lf 1597579) (lf 8633941012189639344172) (lf 1597579) (lf 1597579)) (node (lf 167130062790700) (lf 8634085152666482901082) (lf 167130062790700) (lf 167130062790700)) (node (lf 123709085556881) (lf 693636815382593548) (lf 123709085556881) (lf 123709085556881)) (lf 2007277)) (node (node (lf 10403111059) (lf 1116991671688364084) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 16845947016) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 1071957876451164216) (lf 15101305051) (lf 15101305051)) (lf 3375445)) (node (node (lf 8117288054694580748428) (lf 981886981804605498) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 138000521805872) (lf 106115691323553) (lf 106115691323553)) (lf 1892455) (lf 98965375664180)) (node (node (lf 12416589991) (lf 1026930673720262728) (lf 12416589991) (lf 12416589991)) (node (lf 181426532859979) (lf 1044916486538067988) (lf 181426532859979) (lf 181426532859979)) (lf 131407076245678) (lf 16643981424))) (node (node (node (lf 1122437) (lf 8634085127377715462188) (lf 1122437) (lf 1122437)) (node (lf 12148170915) (lf 8634112177562782056544) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 6789167508031340363788) (lf 14430134419) (lf 14430134419)) (lf 991329)) (node (node (lf 14295670933) (lf 7896107283534492270646) (lf 14295670933) (lf 14295670933)) (node (lf 1414164371814629402) (lf 1130500272888872972) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195727) (lf 8560118000500578123808) (lf 123710025195727) (lf 123710025195727)) (lf 3391845)) (node (node (lf 158336117375009) (lf 1116994970625966138) (lf 158336117375009) (lf 158336117375009)) (node (lf 1613893) (lf 1130525563669954602) (lf 1613893) (lf 1613893)) (lf 66527500755045) (lf 128655343566906)) (node (node (lf 828759099600830600) (lf 963882478899740748) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 828750301493657632) (lf 1679437) (lf 1679437)) (lf 2007267) (lf 819740902544556060))) (node (node (node (lf 112711552966797) (lf 8633895980591412068404) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759972) (lf 1117018059967430756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038103) (lf 6051225691885624573972) (lf 14967038103) (lf 14967038103)) (lf 3375405)) (node (node (lf 10805747849) (lf 8634085132875273601078) (lf 10805747849) (lf 10805747849)) (node (lf 12953559221) (lf 138002266505290) (lf 12953559221) (lf 12953559221)) (node (lf 15101206689) (lf 8781478934883053535274) (lf 15101206689) (lf 15101206689)) (lf 3424627)) (node (node (lf 12013838499) (lf 1008911878103760960) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 138001998397502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638241481) (lf 1026932874555457612)) (node (node (lf 1417261) (lf 8412724220483030745172) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 1071953477465129008) (lf 114912724033677) (lf 114912724033677)) (lf 2007253) (lf 9150548916650155622428))) (node (node (node (lf 927837191354318986) (lf 954862085505450036) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 9076653869361651925142) (lf 16845553800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040009) (lf 7231952420594004721684) (lf 2040009) (lf 2040009)) (lf 3309881)) (node (node (lf 6862900449933387776138) (lf 8265006138411358617658) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691372719) (lf 1130534358689366042) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 8781587028970692018232) (lf 1876069) (lf 1876069)) (lf 1008892087766876188)) (node (node (lf 15369281669) (lf 918844283602698312) (lf 15369281669) (lf 15369281669)) (node (lf 180325276262468) (lf 1130531064717836382) (lf 180325276262468) (lf 180325276262468)) (lf 15906726061) (lf 119856096591962)) (node (node (lf 8707655931444491223180) (lf 9150566962934502342742) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 127556637491304) (lf 14966972619) (lf 14966972619)) (lf 16577781975) (lf 1116978477951549468)))) (node (node (node (node (lf 873787397950750852) (lf 8265060173910305767468) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 106114751783085) (lf 1035947768579670106) (lf 106114751783085) (lf 106114751783085)) (node (lf 941365585509941392) (lf 6789095450437302304780) (lf 941365585509941392) (lf 941365585509941392)) (lf 1941693)) (node (node (lf 14161240211) (lf 8264979114614571089974) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 138002669043792) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 747685509408751642) (lf 15101305037) (lf 15101305037)) (lf 3490133)) (node (node (lf 8117414157133615890572) (lf 1008908578629353530) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194036617376) (lf 138002266636362) (lf 869299194036617376) (lf 869299194036617376)) (lf 128108608413863) (lf 1008906381418037302)) (node (node (lf 15637880999) (lf 1035937872975020104) (lf 15637880999) (lf 15637880999)) (node (lf 120410282221763) (lf 122055858126942) (lf 120410282221763) (lf 120410282221763)) (lf 62129856716849) (lf 136348771008632))) (node (node (node (lf 1269899) (lf 1026915280557473836) (lf 1269899) (lf 1269899)) (node (lf 12282388627) (lf 9150639026026098540640) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 8781442889593360089100) (lf 1744981) (lf 1744981)) (lf 794689)) (node (node (lf 14429905047) (lf 918834387058524214) (lf 14429905047) (lf 14429905047)) (node (lf 105015911276715) (lf 137998776827924) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245099679) (lf 8781442902787499622436) (lf 122610245099679) (lf 122610245099679)) (lf 3539301)) (node (node (lf 123708011454623) (lf 9150503900445091135552) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042086981) (lf 1130507971886301232) (lf 55531042086981) (lf 55531042086981)) (lf 66527500755017) (lf 1053947875249963072)) (node (node (lf 1044936280432214152) (lf 1008918474234003532) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535388872717) (lf 1071944681372106784) (lf 44535388872717) (lf 44535388872717)) (lf 2023651) (lf 837755300114546716))) (node (node (node (lf 7527046286980976582794) (lf 8264979113515059462196) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1499191) (lf 9150639029324633423974) (lf 1499191) (lf 1499191)) (node (lf 1761493) (lf 7231817312605183361044) (lf 1761493) (lf 1761493)) (lf 3211569)) (node (node (lf 1515669) (lf 1026920778115612726) (lf 1515669) (lf 1515669)) (node (lf 12685058205) (lf 138004682424430) (lf 12685058205) (lf 12685058205)) (node (lf 7181475939) (lf 8781478938181588418608) (lf 7181475939) (lf 7181475939)) (lf 3252619)) (node (node (lf 8338730055520019054755) (lf 8634112159970596012096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 1130531062570352702) (lf 127007486189767) (lf 127007486189767)) (lf 61030076801099) (lf 1008922874092453972)) (node (node (lf 26941055082509) (lf 1008922873220038740) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 936849886690279480) (lf 130305886822541) (lf 130305886822541)) (lf 8121147495) (lf 1008892085954936860))) (node (node (node (lf 14026940557) (lf 8634085131775761973300) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 137999716253732) (lf 1515577) (lf 1515577)) (node (lf 1558297154224275530) (lf 8560117993903508357140) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440955)) (node (node (lf 8043618172539877081226) (lf 8265042167208377647162) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144299327646) (lf 138001998151712) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1603338648727339044) (lf 936859786455679050) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 105564659515436)) (node (node (lf 12282290339) (lf 8043744296414825070664) (lf 12282290339) (lf 12282290339)) (node (lf 114912455614661) (lf 82472768438284) (lf 114912455614661) (lf 114912455614661)) (lf 1067481769849749676) (lf 1117015862219309152)) (node (node (lf 11879702699) (lf 1008923971792142422) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1044946173352017994) (lf 16040845519) (lf 16040845519)) (lf 2039929) (lf 810742498443296812)))) (node (node (node (node (lf 13221568645) (lf 954857687458938924) (lf 13221568645) (lf 13221568645)) (node (lf 12953460881) (lf 1053962168028708954) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 6051252709085342334988) (lf 1728595) (lf 1728595)) (lf 8523604031)) (node (node (lf 151736094523413) (lf 837769594705231926) (lf 151736094523413) (lf 151736094523413)) (node (lf 16711622837) (lf 134706147426414) (lf 16711622837) (lf 16711622837)) (node (lf 14832738461) (lf 891800697484607514) (lf 14832738461) (lf 14832738461)) (lf 3359067)) (node (node (lf 10671579287) (lf 8634112156672061128762) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 138004682555502) (lf 14161584323) (lf 14161584323)) (lf 9076870068535266394310) (lf 105565599039546)) (node (node (lf 15637815461) (lf 9150639012831959007304) (lf 15637815461) (lf 15637815461)) (node (lf 129206509461699) (lf 882790198487318554) (lf 129206509461699) (lf 129206509461699)) (lf 974931) (lf 774704905331245084))) (node (node (node (lf 42334217805837) (lf 1053936878321745964) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 1117015861346893920) (lf 1482805) (lf 1482805)) (node (lf 186922681532436) (lf 8191183108030599725068) (lf 186922681532436) (lf 186922681532436)) (lf 3195149)) (node (node (lf 10805764245) (lf 9150539923744552026166) (lf 10805764245) (lf 10805764245)) (node (lf 9224227824150620029082) (lf 137999447932960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708908190) (lf 1071953479478394928) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3228009)) (node (node (lf 106113677893777) (lf 8265105220901695832128) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840344261) (lf 1130534360165761072) (lf 125907840344261) (lf 125907840344261)) (lf 66528037642313) (lf 105562445430848)) (node (node (lf 129205167038635) (lf 1117004865827897420) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 13288915080) (lf 114912724082885) (lf 114912724082885)) (lf 2056403) (lf 900805694897848348))) (node (node (node (lf 1433745) (lf 7822284277342989189172) (lf 1433745) (lf 1433745)) (node (lf 105015777091735) (lf 1117019159881777254) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761481) (lf 747685509006098452) (lf 1761481) (lf 1761481)) (lf 3391797)) (node (node (lf 1515657) (lf 1053942375879884854) (lf 1515657) (lf 1515657)) (node (lf 35738356244535) (lf 1130496975293464602) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 7674728341350577111096) (lf 15369789635) (lf 15369789635)) (lf 3473785)) (node (node (lf 12148056227) (lf 1053947874377547840) (lf 12148056227) (lf 12148056227)) (node (lf 963883583378350274) (lf 138002669551696) (lf 963883583378350274) (lf 963883583378350274)) (lf 1630361895557480490) (lf 1008923973604081750)) (node (node (lf 97318390292645) (lf 9150621005030519259220) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 108864402948158) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523800663) (lf 8634112140179386712092))) (node (node (node (lf 11879587985) (lf 8634103146174271488052) (lf 11879587985) (lf 11879587985)) (node (lf 66524816023605) (lf 138000118906922) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610245066955) (lf 1044943975134068756) (lf 122610245066955) (lf 122610245066955)) (lf 3350935)) (node (node (lf 15944730714125) (lf 8265096210403906191418) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1130504672546062372) (lf 1581121) (lf 1581121)) (node (lf 128108474425541) (lf 8781695136252470034526) (lf 128108474425541) (lf 128108474425541)) (lf 1008900883859898412)) (node (node (lf 15503646887) (lf 981894678385999944) (lf 15503646887) (lf 15503646887)) (node (lf 13490512009) (lf 909804099670196236) (lf 13490512009) (lf 13490512009)) (lf 69826572574823) (lf 1117018061242564708)) (node (node (lf 11745452199) (lf 9150621006130030886998) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 1071984263790706792) (lf 62127843418185) (lf 62127843418185)) (lf 16712130745) (lf 8633895976193365557292))))) (node (node (node (node (node (lf 1597573) (lf 8633913990591875072044) (lf 1597573) (lf 1597573)) (node (lf 16040583343) (lf 117656200806486) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 7010429357724455305228) (lf 123709085573325) (lf 123709085573325)) (lf 2056429)) (node (node (lf 10403094675) (lf 1053941276368257076) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297269) (lf 138001461084222) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029609626) (lf 828759098526203952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293515)) (node (node (lf 103914386186381) (lf 8265123232001670463546) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421873) (lf 1130525563267301412) (lf 106115691421873) (lf 106115691421873)) (lf 9003056068993060733092) (lf 837768496066019380)) (node (node (lf 12416508069) (lf 1008916276150272072) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 828743704423890964) (lf 58829979623499) (lf 58829979623499)) (lf 131407344877742) (lf 128652189499498))) (node (node (node (lf 13221666949) (lf 9150566939844758159404) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 8634103170363527299168) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 891800696545083404) (lf 14295916739) (lf 14295916739)) (lf 1040481)) (node (node (lf 12147990677) (lf 864791191529979958) (lf 12147990677) (lf 12147990677)) (node (lf 1531963) (lf 1130491476795719692) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 8560117997202043240474) (lf 69825498701911) (lf 69825498701911)) (lf 3318163)) (node (node (lf 14966841503) (lf 1053944575842664506) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 138001998233642) (lf 14161633475) (lf 14161633475)) (lf 9076870067985174806694) (lf 981886982677020730)) (node (node (lf 15637881009) (lf 954875278705459276) (lf 15637881009) (lf 15637881009)) (node (lf 8634058124478226456714) (lf 1044919785072951322) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1666396739890462770) (lf 7084369465202851627036))) (node (node (node (lf 112711552868493) (lf 1116987274044571692) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387137825643986964) (lf 1053967664647323748) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967038163) (lf 1044943974597197836) (lf 14967038163) (lf 14967038163)) (lf 3244321)) (node (node (lf 1319063) (lf 8634058111277509328950) (lf 1319063) (lf 1319063)) (node (lf 12685107381) (lf 138001058545720) (lf 12685107381) (lf 12685107381)) (node (lf 15101321425) (lf 8781442906086034505770) (lf 15101321425) (lf 15101321425)) (lf 3482023)) (node (node (lf 123708011454609) (lf 8634085138372831739968) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167502018) (lf 1130525564609478712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638257865) (lf 1117002668079775816)) (node (node (lf 8633913991695816810634) (lf 963886876946251860) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130305886871693) (lf 1044928581165973546) (lf 130305886871693) (lf 130305886871693)) (lf 9224480056518695862450) (lf 954848891365916700))) (node (node (node (lf 1433759) (lf 9150503893848021368884) (lf 1433759) (lf 1433759)) (node (lf 135802505322647) (lf 134699570757644) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950537) (lf 8781370836397368541204) (lf 16711950537) (lf 16711950537)) (lf 3359031)) (node (node (lf 102814874558611) (lf 1116992771602710582) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405495) (lf 1130517866014703642) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772442819) (lf 7674755362948341383224) (lf 15772442819) (lf 15772442819)) (lf 3383707)) (node (node (lf 15369347237) (lf 8486421118188385828936) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 1130525565817438282) (lf 1646665) (lf 1646665)) (lf 9224444022773874507946) (lf 1053962168901124186)) (node (node (lf 130304007577741) (lf 1117009264277127252) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 111063963074634) (lf 14966989007) (lf 14966989007)) (lf 16712130791) (lf 1053928083168247836)))) (node (node (node (node (lf 1335443) (lf 864785693971841068) (lf 1335443) (lf 1335443)) (node (lf 167133284016172) (lf 1008926170815397978) (lf 167133284016172) (lf 167133284016172)) (node (lf 123709085524113) (lf 765694409420652556) (lf 123709085524113) (lf 123709085524113)) (lf 2007261)) (node (node (lf 12013723795) (lf 98964503134260) (lf 12013723795) (lf 12013723795)) (node (lf 1515703) (lf 134703731507274) (lf 1515703) (lf 1515703)) (node (lf 14832853205) (lf 999903580947988542) (lf 14832853205) (lf 14832853205)) (lf 3391829)) (node (node (lf 8117414157133615939732) (lf 8412724206189379584058) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 869299194305118384) (lf 138001461329982) (lf 869299194305118384) (lf 869299194305118384)) (lf 13208400242012188368994) (lf 837769595577647158)) (node (node (lf 11879637129) (lf 9150611991234194735176) (lf 11879637129) (lf 11879637129)) (node (lf 113813212455107) (lf 87970997665824) (lf 113813212455107) (lf 113813212455107)) (lf 1076488969238724782) (lf 136348770959472))) (node (node (node (lf 1187977) (lf 1008900882047959084) (lf 1187977) (lf 1187977)) (node (lf 12148170899) (lf 1035951067114553440) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 7010528436916257636364) (lf 14698569923) (lf 14698569923)) (lf 991297)) (node (node (lf 7822230220957683957892) (lf 8043681236124437119030) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814563866) (lf 1130507969470382092) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195679) (lf 6789167521225479897124) (lf 123710025195679) (lf 123710025195679)) (lf 3424613)) (node (node (lf 106113677910173) (lf 900825486107148352) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734412161093) (lf 1130531061228175402) (lf 46734412161093) (lf 46734412161093)) (lf 57731273498697) (lf 102263910432826)) (node (node (lf 1044936280432230564) (lf 9150566957436944203852) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535388921925) (lf 882793497022201888) (lf 44535388921925) (lf 44535388921925)) (lf 2007251) (lf 7527109337371195686940))) (node (node (node (lf 6346382602072256233604) (lf 819754095744565300) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857885867424759956) (lf 125352782200932) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 747682210471165972) (lf 122609976533143) (lf 122609976533143)) (lf 3440941)) (node (node (lf 12416458901) (lf 1008906379606097974) (lf 12416458901) (lf 12416458901)) (node (lf 12953559213) (lf 138002669158480) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714698912) (lf 8781505956480817807402) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473779)) (node (node (lf 11476983971) (lf 8634103152771341254720) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 1130514569895690302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16712016073) (lf 112159515082828)) (node (node (lf 26941055131685) (lf 8486511196778003169364) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 882806691161735224) (lf 121510062301325) (lf 121510062301325)) (lf 2007221) (lf 8634058096983858167836))) (node (node (node (lf 9731940489) (lf 981883682330198068) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 137999045165082) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867253227720) (lf 891813891221684244) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3326265)) (node (node (lf 8043492070650799079562) (lf 8633941019886220738618) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691372703) (lf 137999850668064) (lf 106115691372703) (lf 106115691372703)) (node (lf 57731139264581) (lf 8781650079365475319864) (lf 57731139264581) (lf 57731139264581)) (lf 1116978478823964700)) (node (node (lf 125906229502117) (lf 954873079682203720) (lf 125906229502117) (lf 125906229502117)) (node (lf 180326886875204) (lf 1130534363252768862) (lf 180326886875204) (lf 180326886875204)) (lf 15906676941) (lf 1026943869671735392)) (node (node (lf 8707709976289488486540) (lf 8412724221582542372950) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 130855172374638) (lf 16040714443) (lf 16040714443)) (lf 16577781943) (lf 8043591158634331406380)))) (node (node (node (node (lf 9463472261) (lf 8265096202707324796972) (lf 9463472261) (lf 9463472261)) (node (lf 12953460911) (lf 1035947769519194202) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229322190992) (lf 7010456379322219577356) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1810621)) (node (node (lf 7748434236364146507923) (lf 8633913996089433210934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 138003608567902) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101304989) (lf 6789122479731647971354) (lf 15101304989) (lf 15101304989)) (lf 3539285)) (node (node (lf 10805829787) (lf 9150593969139103825978) (lf 10805829787) (lf 10805829787)) (node (lf 869298094524989600) (lf 138002669289552) (lf 869298094524989600) (lf 869298094524989600)) (lf 131407143526599) (lf 100064887177270)) (node (node (lf 15637733513) (lf 9150620998433449492552) (lf 15637733513) (lf 15637733513)) (node (lf 129206375243971) (lf 792718205939744794) (lf 129206375243971) (lf 129206375243971)) (lf 7584161841) (lf 7895981168451274506268))) (node (node (node (lf 1400971) (lf 8634112148975479734316) (lf 1400971) (lf 1400971)) (node (lf 12550824099) (lf 1053965466563592288) (lf 12550824099) (lf 12550824099)) (node (lf 186922681647172) (lf 7231952416195958210572) (lf 186922681647172) (lf 186922681647172)) (lf 3187075)) (node (node (lf 118209782145171) (lf 9150503894947532996662) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911276699) (lf 1130488178797658132) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708973774) (lf 8560118002699601379364) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3359079)) (node (node (lf 10805813393) (lf 954868681635692608) (lf 10805813393) (lf 10805813393)) (node (lf 125907571876035) (lf 138001998282800) (lf 125907571876035) (lf 125907571876035)) (lf 66528037642341) (lf 12885819456)) (node (node (lf 1400875) (lf 1008918475173527628) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104516) (lf 882795696045457444) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2023635) (lf 864776897878818844))) (node (node (node (lf 7527046286980775231620) (lf 8633913994989921583156) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1396180759832092722) (lf 1053968765098475622) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 15101255881) (lf 891797398547021844) (lf 15101255881) (lf 15101255881)) (lf 3244337)) (node (node (lf 12416458889) (lf 1026920779055136822) (lf 12416458889) (lf 12416458889)) (node (lf 12684992669) (lf 1130491477735243802) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 891817192172535864) (lf 7181492323) (lf 7181492323)) (lf 3375481)) (node (node (lf 1351717) (lf 1035933474928508992) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 1130534361105285182) (lf 127007486173379) (lf 127007486173379)) (lf 61030076604459) (lf 116557561593940)) (node (node (lf 1351106279510458404) (lf 1026937270790029396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854109071898132676) (lf 999900281473581112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8121147479) (lf 1008892086894460956))) (node (node (node (lf 10805715081) (lf 1008905280094470196) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558581) (lf 16443031688) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297154224275482) (lf 8781478922788425629716) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3473723)) (node (node (lf 1286173) (lf 900822188511789114) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 1130514567882424352) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13134550210374361710628) (lf 1044949476047650896) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 864785695783780396)) (node (node (lf 15503515811) (lf 8265105225299742343240) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 828739306377379852) (lf 13490512069) (lf 13490512069)) (lf 1957999) (lf 123154631475296)) (node (node (lf 11879702695) (lf 1008923972731666518) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 999913475613114448) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121032761) (lf 810742499382820908)))) (node (node (node (node (lf 10000375941) (lf 8634040091381441675308) (lf 10000375941) (lf 10000375941)) (node (lf 864788446912544912) (lf 1117012562409291866) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 747685508469227532) (lf 5839167571) (lf 5839167571)) (lf 69826438225983)) (node (node (lf 10537312403) (lf 7527136373262611120182) (lf 10537312403) (lf 10537312403)) (node (lf 1581241) (lf 138004682309742) (lf 1581241) (lf 1581241)) (node (lf 8265136760400524181660) (lf 747687708432039962) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3391835)) (node (node (lf 12819095707) (lf 1035930176393625658) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1130500274902138922) (lf 15235326147) (lf 15235326147)) (lf 9076870068535266394278) (lf 864793392365174842)) (node (node (lf 12416491657) (lf 1053952272424058952) (lf 12416491657) (lf 12416491657)) (node (lf 129207314800843) (lf 108861987029018) (lf 129207314800843) (lf 129207314800843)) (lf 974899) (lf 774704906270769180))) (node (node (node (lf 147337511141389) (lf 9150638997438796218412) (lf 147337511141389) (lf 147337511141389)) (node (lf 31339638579237) (lf 8634112179761805312100) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 8560117989505461846028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244301)) (node (node (lf 10134659209) (lf 8265105215404137693238) (lf 10134659209) (lf 10134659209)) (node (lf 9224227824150619963546) (lf 137999716368420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008928926440472734) (lf 108864000540728) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391851)) (node (node (lf 123705863938193) (lf 963875880890449984) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377215173) (lf 1130507972423172152) (lf 125908377215173) (lf 125908377215173)) (lf 13282196226605860044872) (lf 1008916277022687304)) (node (node (lf 102816082649251) (lf 112158642667596) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301387) (lf 111061815590986) (lf 121510062301387) (lf 121510062301387)) (lf 2056371) (lf 9150485866255372320796))) (node (node (node (lf 1695889) (lf 8633941016587685855284) (lf 1695889) (lf 1695889)) (node (lf 101717107859607) (lf 1117021358502314090) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040023) (lf 6789122476433113088020) (lf 2040023) (lf 2040023)) (lf 3424565)) (node (node (lf 828750302433935496) (lf 9150639002936354357302) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 69823350956091) (lf 1130500273828397082) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 8560172056890246201400) (lf 15369789603) (lf 15369789603)) (lf 3539321)) (node (node (lf 15369281699) (lf 1116998268758130752) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177416278210) (lf 138003609075806) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 9224444023324234498250) (lf 117657073221718)) (node (node (lf 97318390292621) (lf 1053958868554301524) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 108864805601348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523800631) (lf 1035913683719208988))) (node (node (node (lf 14027071633) (lf 1026919678603984948) (lf 14027071633) (lf 14027071633)) (node (lf 1405189058732695606) (lf 134701986676784) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 122610245066907) (lf 765696609114996762) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 18143888187405) (lf 8634031091878768312378) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356228145) (lf 1130507971080994852) (lf 35738356228145) (lf 35738356228145)) (lf 130307766132933) (lf 1026915282369413164)) (node (node (lf 127005875298467) (lf 8412724213885960978504) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638077641) (lf 936825697434468364) (lf 15638077641) (lf 15638077641)) (lf 69826438324327) (lf 125353654730852)) (node (node (lf 12819226795) (lf 1035945570495938646) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 675621317361434636) (lf 62128917192781) (lf 62128917192781)) (lf 1121531563521933496) (lf 819749697698054188))))))
set_option maxRecDepth 524288 in
private def p22274 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bec17d8d9704dd368e11382e30559042603881089ad30fa42c54ae595ba155c572407780b601dc6b44d139a2629ba6d0c6011abf0fd42c54aab9556357c10481e3040e18045898d9f87e6162a6cec6010b15366e1f4806c9b330fd425e4d5f8412078c103860b0c0218146af831702320bec6cbc17d0b0d357e30282f302fa357a55cc06f0f412a9e0438d8295432a9c55c8aa101f22a9255cc0ff01f62ada553cab915ae03f45534aab9556081c3008afb1b1701a42c54afb8c0a362a555c20903c52aa657d8aa915552bee0ea81d115f5364637386709b170bdc14482fa9b0301a417d4d7d92b6188c4ae4d778c022554329857d12b9359e302829f1acd2aa60e78aa89ae7180447088dd0afa23620f1c1e3012e2b026b3c28f05e518f6370863c9683096c5894ac78b4e360435547658042013a0f1c0970eca078c5854ab592ae1e820f1c1230c0a180401b81ff038e072c0f182fb02b609740d781230c16181c30281a3035607ac06181ff1acd1d960918ab504b606ec04b8adb1632362404b8ab5158e155c301860108e61d92569c141062d2b1e30086031a5e2c5212dc3f104b52ad604b8b1283c71814300803703fe071c0f18d90841f075410747a18066005c027479b8f361e840ac87d88fc315ec3f049218c0a1804490857b1239255e30586090186362a3fbc60b0c12005c00c81128deb0f8c37a41e38066048c302860103fe071c17d81e304ba06b237ac0330c0618046be464b8c1618142df85b304de0c5c179425b8c06096a227c0971619096e22784c0837700d46bb40979b121fdc04b8d911afe080c302825b02320bdc17d8265158a2a8c17e81ba84b736446bf860b0c0a096c18b82f304ca1bd455181d10c95096e6c88d7f0406181412d819305e60bec17e812315022a8c0ddc1d103751fde04b8d911afe080c30287f712ae096c6cd82fa8fef080c30281190fee0bea4abc60b0c0a0c5c17987f784ca2b0a3f9c5571685195631e86e10ca91fc601c83e300d91bd63058605062e0bcc1328ac48607181430088990ffe06e446e40978dea061c37a8d890c16181404b812302320c5c179818b02fa2af45628ac715a60c0c2c986538c0225844ac857f12ad192e55e8ac7060606ea31bcaf506062d0204bc2031b2e1bd40198d951b12182c30282f705f601b417e831704ca040404b81cd158a06ee3018601041a194c31b8ac31596192c69781ba812f052401080330c16181c2df85bd0b7616ac0298109049e025c0b98d2503160cec28146f5840600cc6ca8d890c16181c30285bf0b5607ac37a82f705f6096c132824d1b2e0c5c0848d73157e1fc455a8241158d1fc630087f70fe605f42bf87f09ae72b146cc8abe821300cc0848d729b33073c56146f582462afc0918ac51b12080c0198d951b32366c08c81230c16181c0f586050c0618042dd85b3039e1bd412d82f303060bf40ca820d0a3a194c69786370c9606ee0dd855715991bd63058317157a2b1c18186f49b37048c5614d99801e360c009860b0c0e080c0198d9503d6362430286030c0205d417d8069024e048c1d58ac3158a2afc55d8acd15a2073c2ab84731049365e305860500b601c46b34d958c0a18040a781ca9b27096c1794d8d83f2181410c82f69b1336343028b1d04060bec1328ad4820304046c446398252191431c863d007d364630586070c0a18040f781f3006e07fc0a581ca9b1f046430281f9061a0bda6c6c12315a935a630586051ad1362e05f810e9b1318143018d87806a03c26c2c2fb03f20c5a6c1c11f1ac5360637386c89aff18143008d7b806e35ea6bec3c3074d1afe37186be9aef18143018d769af707fc0e34d79889a13026bbc08d01e935d60ce83169ae7007c0274d7196c634bc5b44d6f8c0a35b602d8d6b80ba0bea6b2c2f51ac935a602e80791acf0c5c17b42f58c460bd26b2c8470c4a210a6b1c6050c06358601a80f485eb18ac42242f385ea019c1794d5f8c0a1804103858f00d20bda6a9cd530ce134f6168849d1a79357605a826e8cbb1b8c32e4d598b9e35626adc5e108853566114824e9aaf0b2c0538d548ccf1b9c3334d558b9208ac14e824e9aa71b9c32d4d51884210e2366c6cd0b4d1a4636d86909a9f1a9435486789a9b1a3434ec6e70d39352e221868d0d331b9c34c4d498c0a0af415f82370389351e122863b8cc618ec34a84388cbf1b6c32f4d4585460c426a1c42308ed350622c84c09a7f1274022813f022134f609e8045022134362dd85ad1a1934ee16886189a7307fc0e1441b83fa0712208c41100be106a69bc41f086d34d60018011069105360a6814b1a5534ce15e8d2b1a6300dc0a581ff038907860a581e1038534be01c83eb06420eaa696c5cf05260b3412642c18c0a0b241604d2b8c0a0b02694c2cf0c31349e163822b0499349603280149a470fac1ae4d2187ea01b268fc49507b9347624a83e09a37204416488f29a330f9c20c4d178c0218144934d1583f61632689ca9108e62a5a25dc3e506ea0c641af44b7897601a425b44c9823613241f384bc9a23127416b86189a1f16f42d78d0d85a2342e24e86189a13053c0e146ad8dc61ab2683c4950c3134162e285b7051e05f4137440f870e11e2204c409081e01b2372c6e70dc910a621384290029340e11382dd055534060a781fd030533fe251842308e9) (q (ReplayFast.packedGroup 6 0x180c3028035089d19c603b85bf0b66180430286711b4a1ff440f81bb109a047c57d82f704de08640be883d0b0e2ab441b481f80ee1ff43388da50c061804302883305e60bec10c8127104a2ba425484a5103e116c416483380ee19c42d585b30c0220cc10c830b107a2b6c0c8817d0bfe2bac41b8531107d20ce03b86710c0a36946d782f68ffb19c46d285ab0b7e16ec2d986070c021814420821914c20bcc17b811f02462574525826e8ce319c42d585bf0b7616cc3038601112e2b8c3fe8219114a20cc16f8a6112ba09ac525c185032205f4575850514ae14ac525495d8b5616ec30386010332069c1488aeb0a0a298c29b8a4a906719c444b8ae30ffa086445282130b7e16cc419817d04d6069c55b8aea906718042c38d7715d91ff644b8ae30ce216ac2df85bb0b66181c300884105be0b8c40687fd051220f41358185032205f45758505106e14ac41948978ce216fc2d986010376225c0c68273157e229410c88e190820b8c3fe48a58c02229416e82e312b9229630088e105be229255fc897034e2d5455b86010c5218cc5304ab78c0216ec2d581990c0e069c2828ab7031a16cc406894f042625642958abb12a92ade10c82a1107a20cc29b883e912f06ec01a860b0c0618146d685bf0b6609b43388601112e22944ae82e31591225e2df85b304da19c43008ac905be0b7447048578d1a3542338c5bf0b6618043028d17100e0864109892311de2adc42b81bb157e09b43388896957f181430089231a2e16ac2df85bb0b66181c0c68199034e09cc282889712360b845aa852b123a2aee28f8d9f0a45215e68b85ab0b76181c300860515c60b8444b88570332069c1488aeb0a0a249429b891a90af2b8c42b8ae0956f181417b811f1b5d222e170889690af345c30585ab0b7e16cc300860505c2225c1358185032209342ff885704fa2492338c2e1159101de302860100ee1cb2326c12304dd113e08f80f115f60bdc157c139062d01de30585ab0b7e16cc30080770ce21b9c32682af1b4a2adc55d81bb109a2a9c137824f02fa359c01a86030c0a047c078884d02fa36946cb8aa70376182c30485ab0b76181c3008d8f030a064408a85050b0e00ec6c4888b089e2afc0ac8a3f0afa291a445c6011116292c0ac81da9afb18ac5304abb855e36943028abb02460bec1328ada9acf161c0f14ab79ace0aba43ec22504850abe1578da8909b18146d28303823e0bea157c1cd0c16180430282db06060abc17182dd0f1625744268add038e07d442fc29f061d2136300878b039a18140dd8ac30392071c00780671ac50abe18182db0c16180c2df85b30c02181415782df109a21f401a81bb04da36b445242af86060b6c15781bb10f92136300884d05120a446be484d8c0236ac47040778b7e16cc300807705b60c0c1588227044a21f40dd82af05be217c42681871b4e09cc452484d837600d430585ab0c0616fc2d986010c0a09b4452884d0622093c08b808701e9217e2df85b30c02217c6d38d2d04da213242fc60b0b5616fc300885f114a0a14126487d839a18043028add006e07240a78ada86070b6c1818db31b6e0b7c43e8db114dd21f643e8db510fa182c2d585bf0b66180418788a504d605f40c589550bfe2bac4ad853112b1220e296895a90fb073430585ab0b7e16ec2d986070c022b640e781d315be2a946dc824d1b7609ac0be81910bfe2bac2828ab710fa220c2968888956f2b840e6860b0c020564120894f156e04241884dbb95c2182c30088a5109a0c441208109156d36e62d585bb0c0e18040d385051b72229446981591b4d36e6144828510be05644a74db785b616ac2dd86070c0223846db8ad9039e2b7c6dd81a7050a36e26ddc60b0b5616fc2dd85b30c0e1804135824d032236e6445850502b2292a6dbc2db0c1616fc2d986011b6e09ac570818515be0c3c17f895c9b6f18040cc828915be25741058a609b670c0c30082e305ba25746d9829f05b6182c1878db5830a2b6a6d9c5ab0b7e16ec303860115b234b40e7888b15be05645258505034e152c570827914c50c0e16d860106060b8c16e895d053e00d430586030c0a36b61888117027203c23d1c0350c16180c300860503320a841898a63022e03c40a0862d146d0c0e0dd82db055e0b7c0dd82af039a16fc2d987a304da189418147a383760abc30087a31b572294150862311bd1e8e30082890522188c4ad42af8b7e16cc30088e104da0a24148895d0c5e298a03bc60b0b5616fc2d98601055a0abc113822500ee23844458285049e09343d18aa7037609b23d1cae314de36940e6860b0b7e16cc3028189033609bc56f812303a20bdc5528109062d01de6d4844f14de36c403b8da5039a1e8c6c78adf03a22a946d587a08f4701dc30586090b5616fc3008dad021e093c3d08aa10f4536c60d2819f15be073c56c4dad9b5a36be0918aba9b5b369430585bf0b66181417d82f7062e063c05f826e9b57181408c813905ed36a65718ac9037704740dd4da785120a4c426444f9b4a182c30486030c0a00d408f8aa701e2365c17b844f007604e408a4da5840e07e40f1444f823e06ec553860b0b5616fc2d986010c0a113c10b830b05f6093c137817d110e161c4418aad8afa3622227c11f0c16113c556820702022bec18b4d97823e06ec2df85b30c02181410481e3040e) (ReplayFast.packedGroup 6 0x194e58e85bb0b660f9c1f88b170a4e194a064c60b05be0c4c37188b301922c62459c603153e29c46898a970602187c4a240c98b7e16cc06446538b2a194a42fc6010c0a2a7c53e8a710aae0aa44ae46e385be180437182011b16181c3058601006e080430281c70396052c0f98a7900de2b0c03646e38c021b8c3e7c06910bd1b8e16f87cf0dc6036454846e396520aa459c860b0c060c4c57b83010dc620de301860511d623cc5b384a9094a23a422d88ec906716fc2d98b3b019311cc3b382e1019209ca365c6030c0a29f45408a711a260aa436547cf94f2036458582a905be2c3430586030c0a0c4c577830111d611cc3718b188ecf182c2df85b304d60c3c17046e387ea28621bec06f15690b7e56d8b0f162a181416f80670c0201843b381cb002616cc3718b1300d216ec53c81a90a3e0df41af47678dc61d9a3d6c557089d1d9e53c85bb0b66180430281a90a3e2c2c154876716391b863058609153e344c54b8a71121a29f441b81110dc229a2371c89305bd0fde30484cf0c0618146898a97152a29c4262890685bf2b6c58783f7006e07d441b85bf0b662c4c4a787a714f20b7c13986e316291e9e04083e500d90b7e1fb8b13129e20dc30586090b7e16cc0d2826b017e030c089831115422afc16f47a58c56288216fc6050f5a1e9416f87a68e9302041f3806c8dc7181c30483dd0c06181446c8acf15460ec447c89b105c622ca1fbcb0f162a2c2c1fb86e311911c9e22d84c08dc7231c58e43f795b60fdc5858b1307e6253c44b81fb0c12180c3038a7900f201b401983dd0dc62d3c4668b510e922aba371c6030c0a0aa446c872687ef29e40618b0b106623241fb88e104b629e403c86030c02234c5a78af3119a2424371855700da255c56487cf01f62aba469c8c911a6231c58a48d38552096c03c86030c0a2be4469872700da255c56487b101f62aca493c21700d923865a68b150c0635e415486010c0a2d8c2ab89270c3e2c621fbca7901860fda3b3c55712350fde4198b0b16820fdc1f28767169e2d9c5b482a90c3e23823b3c609099e1d9c5a988c716dd1d9e301860108e61d9c5688af3121213142ab8a0c95a3180c30282a9121a241c2628af887ef0fdc1fc8b15163211cc3b34833958620ca564c07912ae084c3d04ac387e62c4a55fc25505c22c54420c47316311ff63fe85868ecb1d94420830b04dd2aee1fa8922956f16542024a15942a2b5252bcb39163e155c59e4a198982116c25e4a158aae2b0a44bc3e910651b2e18088ea85c30b8444b46b98a1e1b2c35c48a38c0618045108a190afe28523b3ca5711462adc55d8abf121a1d9a55fcb5107ca2d32486c6030c0a0aa430f890c9577228c5b583e516c52ade59583e5164d228e1f483f316b91f463188a208ecf180c300860516be2cb45b78d2f0552228c5b3474987621d22371c6030c0200dc37187668dc303ec3e846858dc21a12556c03703ea01b21d3c039074d248613282fa923f180c30083ab80720eaa48dc91f1236249a48fc6051242247a52bc3e707e22d72525c1f700d9220e102888292bb0c0447749238c02248a4aac3f51245253e30183f108921302491c2050b1524761fa88338c0220ca48dc57d124520de0fa88368fbb18042bd857d1242038c3ee49099b122d5a470cb650c1218142678af7098a246246fc2070b15231e15486010c0a231a46ccad108e62b32469cb6f08e6180c3008d70919b180c3008b4d16a634bc2398b4e919301dc5728aec8fa3180c30f84730fa1231e2ab861b124d220e3008882914b0c0415488029147155c484485f80ce162a371c55716451b2e37186cb0b4d0b86301860510be0b74170890c912f180c30288a3128a0b8c475489380d2019c6ce488b81aa043a441c51b0b1d217e301860511920b7c44948418c0a07e4181444f908223ba12ec25d089d20de01986010c0a077c0e3483383f6162a412cb1f05522cd240fc6051b251a3e01b868e900f188c52747fd8b7616cc3008aba8f47108c25184768ecb181408f81f905ed1a3e30086050d1d19ce37186728d3f00cc03981e50ec91a3e0a781fd0395113e302830b05e5045e371869e82031b8c34740f5844a0912078c225055901de03b8671089e20dc0dd8ac90376207c30586030b7616cc30386010c0a1ff4403882510660c3c18982a1022e03d40788101001e05040f781f30396061c0d0816700d6080428f84bd0f46217c301860105c6231c46f88cd11a623646b984a50a5a33f242fc6030c02181468b8909124a244c48d891d094a14b45b64807903e182c2df85b30c0e09cc13681791b2a061c14481eb100d1ff640f860b0b7e16cc30382fd100e2104139826d02f236543fe484185fa1804302885e906f113c300860515c620dc42082fd10bf22944458d169083182c338844f15c620dc42f88338c0218144194837906e05e456d480d8b2a248a403c6010c0a201c42082df101920de227867100ee2b6c571881f0c1618043028d95106e05f4441880710820b7c4068289061d220e56f8ae30c1616ac2d986070c0207ac0c3818b02ce2b8418785ff15d60bfc4a7888312a920de56f8ae30c16181c3008605104a07ac0c38ae1061e0bfc419c8a511dd2096300860511c2201a40fc60b0c0e180401b803303de1c02227c671089e2aac56f47fd830e07aa227cda50c16))) (q (ReplayFast.packedGroup 6 0x71601b81c4838f00dc0e344c9806e34220e4c03703910af630282bc890b180c24244bb8c021592243c603090d122630184888907180c241405180660142027c033009d015601980548917172c281444f8b96142a21fc5cb0a0d0fde2e5850886fb173421f437b8c02158a1bcc6010acd0c06300855e849f173c12742538b9e094a126c5cf04990bfe2e485fe8587181416142bf8c0a0afa15dc605057503be01a80ee81db00d407640f3806a03ca170c603091501f61c2807c85bf173c693425d8642348a12dc2071b3506ee2738014832715ac30c418d8cc204963638650821b15bc30c410b821a185c085411b85a603162b981ea818718c409640a9897a12fc215848880fb00642df85b300fa06ec3b2407d803207e4302807d05f6048c560407d803207e42df85b30c0a02a4137812305ee030c53c80190b6616fc054826f0246363c30586090b76046c08880c500ee01f412d891d0a4e36243018601024a063430080e30fce1f743f1418d8c02181448d407d80ee07e430185bb0b6618040d4807d0a3e362458c8473024b2874451857d1425046e2d985bf04de0df400c81231b19031600c80c5123a36242ab8b0a818b182400c8d8f0c0a07e42d985bf015209bc09182f70c0e031456b8ae915ba2324552889707ba2b9c26784c5076223ec0dc82191029031600c8a7903f216cc30185bb108206a403e851f1b12228c2bd8824818708646bf40a9803209745604019803206ec56680190152036409240a9803203846d48019018a02a4305830f018606ec55e8ac50602046a054c019024a064c0544125837629b208dc68f0c021ccc56582e11429031600c80e1018619c40c780c30d1e2a4453e80c50aae2a7a062c2e11519030e00c80a983762b0203ec6010ff900663058607018a1a3c00c8ae314de2b74464820500fa2b7c0c981891b420c3c5708ad903d62ba417f81cf0c3a204203ec019018a063c5374019818a1a3c30585ab0c0616fc2d9860700322a1c5a78b230e522cd40cb8193031217fc1878b3f15fe07ac12681cf00fa11cc5a98abb06f101f63f7882704fa202a00cc019018a1a3c30585ab0b7e16cc303807d01520aa408d8197032606242ff830f03d606340928abb018609b43718ad4831b181459c8b43031a2c0a092c5bf0c1616ac12682a90c06181409282df08e6201422781cf15f90b7e3028b47160e063617f81cf1005049659d8b3308e6113a08dc0a9055201f400c80c50d1e182c30186051502046c0c68125030e0c3c54282ff11d50496540860b0c06181c3028a7503d604920c6cabb1a25046e5408a910c062a7c30f84c905bd02a6062868f0ca6006203ec0c500fa02a40c78a91118e2a7a03ec0c50dc2031400c80a9031e01f2064c013069d01f6154837b00fa182c2d585bf0b66046c0198185031a2a142ff824d07ee0324227c6030c0a23ac485827d10a50fde2df860b0b5606140c6824d150a29d4019807d0c0618144498219149604241fa8a6b1a260904429437b83ee180428985868237225c54a807d0c12180c303860514d20f741d8872311f20326689811b07ea292a054c0c50d1e063c53e4019818a1a3c0648019169e2c8c05483799212155c484868f16462cd4543860b0c0e18040cb818916aa2bfc0f58593039e20f2054c601040a35a4579860b062618243018b5112460fd42678b5308e6131450886291285006630580c90626031434786010c0a006459c8af716520c0415488f311de20dc55d88cd16d1006630580c90626031434785bf0b66181c30286cb07ee006403d80a90c360dec1f28193031207ac20a83790f42255c136844f0dc62be431b8b0886f31a3c304860706f20f7c371817d0975186e30580c501920c4c36583f70c3602a231bc1cf1149186e15481930c6d0de6305860703de181459e8af915522292054c60b06261a3c58f8b3115e20c040cb8b2f0b261cda00cc3f7018a032430583130d961a3c2d585bb0c0e186c1548019032e064c0c481eb0a0a18dc38e806f0c161824303803300a61e841eb810f06f20c64054834c8e3b031434780c90c160c4c1fb861b0552182430186070c0218141ee87250e5a0e1c390461b963e2cc45788b2b0602165430d896087ef031430082051ad20fda31bc6050e3a18dc59b40198c12180c30386010c0a006400b87f7003a2a841ef87b10f660e1c3d743f7818a248c1fa868f05c20fda365c68f15021b2c55d885e8193031439480c50dc20324062818f0d1e2a7c4638a7c819303140fb86011abe03140648729831e2a1a064c0c501921b860c78a9081930314064818f0dc10326062868f112e063c06443f78c12133c3028b2716be2d7457a82a9098a1ca2170c3f31105032653e82a907ed031656d8b0f01920b8406246e38c02181415487ac85c3046c45942df8c02181453e8a950552155c40640d787e2149a062cb1501ae032416f8b190b7e16cc239876705c20314139461f94fa344c4868a9681af2c5416f860b061e032437185bb0b66035c53c8b190356147c301860108e6187c4518a1d104b15e450b40d781ae2a7a329c0d914f904960e7880481932c5432980c9024a2b02227c6010c0a295c412844e8193182c16f8313019220cc54046538ca62c52466c57b11e1194e30582df06261b8c58680c915de180c1808653143122ce589825b1581) (q (ReplayFast.packedGroup 6 0x1c4c24a878f0e2e1dac5258ac105f61e542c588eb0f111c5e3818aa10dde00dc01a80e30e2e1e240dc8c7e8e2f125438180390066000401b800b006a02742b58ac10efa347c25d85cd0816138430c87470f061544166852f0e1605cc0ac8ca08e271b8401c8033006e00d43a8803d0e2606e43c4809d0e2e1dac0718c0c8e2f1df43a8806300c200cc006800114961d641a782fb0f2a0cd41718c428e271b840198037181d104e56a84130d951bc6166824c8827117c20986f08dfb026421c46f18eba18c43af46ed807200d424984868827104c168829f00c6018417d8a7c8973179c17f441388821c54370806500c6018401a841309720bec3768c81191e0b8c38980e30de11bb6376876309521dda376c4a30c621da2209caaf00ca018401c8035082602a42434413853e110438b8a4b0e2a17941138033001a000401b861309222b5c1a484130e7e1bf437687550e960cbc01e841f159e30c40dc877088271244525829f08821c5c56b86e10c621d5c209874e95af153c17f441380ca0164006800108260d243a2832f07f6324238bc06500c200e401a85b7097e0b8238acad70e2a18c438b4ad795aa11ac38c4ad58c4618ac3c84ad1828a0c5a560c039006e0274019800d000215ac56048eb85c623aa567c039006e027425d876f09a20cd4566c563159718dc21b4ac98c6e158a562c58d06f12b0e62f8c5101f63012560c3df07ba102c1a646618bfe198255fc16703d12af6111824495430b44019803515412aee62d80fb18012ad610482db06252ace26a84f4955f018c030803905f60062554c62b0ef52a8624b814102212a7e1c38474949700e401a848f149529d6331863711a529a632986969497109424446e180c601845348a75153e2a8417d800900c202ec01a845f0dde1b8452580bf1735292e0638a4a954b128423b46e18012018405d803901c61dac37086ca95471cec314879495432a7c534800900c202ec22f8aa08cef06e4158855b0c3e19da365c6cb0ee92a8638c82e30f29295e2ff84f28edb187c2ad473d85c61cf2389c76d05c61c4a525c033006a292c52b4a9f8012018405d845b0c5a18ac3b94a4b9496318407e8c2294af295c64c48258b9e209254ac41907b92a1e1688a7d82720c4253ac033006a0304063810a94d3002403080bb08be1cc422d8a6894e3185c18b4a6d8c561cba534c62d0e55295e62980ff182d292e07c80fb180d28760118052943305440a985c6942f01cc0ef8052942b0fcc1b14a1383ea0774506c14b0385263629d8537132914c629885350a5a26324d8c62b0c46268a4aec95712ba1894314895e92bb2994319896292af18ac311862f12c1253e26a84f8928b11cc1c44943806e07fc03649238ad6140a48ec0931ac1246e02f805d0b15243608e808d0175242e22488f987e20d8a479c2b90a0d079e0f388ef80e6014a475c1b90af6333a474c2e704620aea470c1f905f50a7614e824e91b3134c27a48d3883e10e22d5c5ab0d552336053824e919310ac24248c7810e03b2459c1ff05f1229603a841686a3168c27c4347868e001c1a848a380ea014a44bc31b0691224e2da85049107194c121485f8b860fda429c22b1a55210608086ad09e6168421b483d852a094a41bc0b508a317c42284833859a05ac1294825859a186240ac34307ed20466a980f4901b136c180480b82820c42402c4910732120a401c4930ffb03ac24247f789be00523f7c6a10d2210e23f1c4df09ba005209fc2c90c3104c609f813100d91f7626d85048f67089415847b1829607123d7c219061d1eb626a855c8f430a8417f4767884211e23b2c1ff05720c0a3a4c49d1a7a0b44036803302211cde24884888e670c641bb835c8e5b008c028472989c20c02392c49702291c8e00b8050896712cc21584828e43047404680ec8e3b15cc1ef41ed80be01740f686e789c2162a371c093045603b2370c42b091a12ac241409d8ad2027228cc0ed1b0e025424141bb89d206ea28bc5170a32171a36dc49b0c310c96087849d00a50c8e19283230b8d1b5635084748da7127408746d1824a075a367c1f9043d1b36114824c8d9718c43c746c9824601b2363c1fb043d1b162b584ba8d87136c24546bd85ee0be416582311a551aee175806c8d6f07e409387488d63049c31f46af8b1a162c322c4e10975021604280ba84b7048c12d412b8256010431e86448d5309c41a646a787ea07b2321c26704c6171a31fc2071a41027626d84ba807f00fc04e86430c7d1a9627085228d3708941554695876a0102347c34d0ade347a345c3e506b91a2618c83488d07172430c41ed840e16320f4c1ed0c2a07a2324c6490ac50c7e18c834c84e30c7c18e85c684d309a42dc82708cff1814699467d8db61b32338c6db0d7519b636d86ae8cd71b5435e46658daa19aa321c6d50c85194e33f86648ca31aa435246498d521a6a31bc6a90d29187e36386c28c3b1b1c344461b8d8e1a0a2ffc6c70d61157e373855e8b571b9c35b45a78cfa1a2a2c9c6a70cd9159e36286488acb1b4c2d345638da2169a2b0c6cf0b4d157e36485a68a17369457d4509858e355220dc0370835141e01b8d3883c300dc0f043a380720e8a02bc03300ad014e01980528a0b172c28242518b9e09421d2c03907490ea601c83a88a0718042b041cb806e072a0e1c0370385) (ReplayFast.packedGroup 6 0xaf40ff81c482ff05fc29346718bda171a288c6c10ce214425b5cb6b038934ce11882c29a4f107c557c333155e2b2e56586b29a47107c4f64d21865e10b25b5c4df16d52b6e2108333086d22063028ada90f3220443c4d1f80520d32420c3351081345e2d485ad0a39342e0db87ac9a13026c35a894e99ff08c447482e70bd60a3420d826a98cf319c3594cfd8bd60a341354ceb8446178c2af47f7889e14141a287f699d3088c1214045859612441c880eb167212142e085c50cfe0af41fb83c5022201143b84ccf8b8619fa664c5ef04dd32860ab8504826f17bc6504045808a04dc0884b4d844609dc1214b3f8042015a59ec22304f2090a59cc49305962ce256cc32715b109161228c670cc5156626b857f0ab10ee601e83b8910318b45a647fd8c46220205ecb3d167e2cdc20d80390ffa0b2c075811100d601a41cd8d25090a044c6a481510b6e02f4067813904de0be25a7c62d169d3246162823105ce0af259ec00f00222cf235ac6b30d6a194c31b8c91048d32860be8522993b0f8c2674c9982ce07aa648c5a50875319e31b843c92b70ca4275494792b618b44a348799122189c43c4c0b98b2319c07d8c0a991f0f8c1d2413f8c0a04fa640c3e3083130361678c0c98ff0eac1f183e0933b14dc29c899c91ab09e446a4c73851209a2630c2cf0d0519b6360866d14d9314e6a782b098a3038c3d94c439862189431189e29863279431589e6927724ec312862713a524ee4f2863113a907f649d862903f924ee49d862f13cd309e60d8c23947a18943118a38947b306c51d862b1479306e31386310c5a299251bca37182f189c3188a60929b253451ac8770c4a21ea4a6c6270c62223a31ac635129718b43178623129918d64a586290c6a28f24a5c9630c4e252a4adc95b0c6a28d2607c62f12b1303610c81f2980f354c34d4c058c6e1aca600c4d90a86147208ec11d011a03ba5cdc6d90cba040412285a508712dfe67f8d4d11a52dbe03f841896ab150426c8b5496db08640b381f296ab179c28e49db826635123b3c57b0afe28ba228c57b0afe276a216c4210ece353421b40b7885a02dc22849618b5218624a4c9490c6618d45aa494992c2189c312894892c32584318894c96d7052c1fb4b698136234a5b3c3331a6d05c61a2817107ed2d963f4809b13c52d8e5b186250c46297a5b1cd7d14c52d7e311862b111d2d765a886250c5622425abca2b0c4a28a24a3c62f128d2d5651d8629129128de51b862514652d4e6388c5f098a31ca0fec6231271053e0a781fd03952d46447862311192d3e31187d6969b188c43d4b478c4e263631887ea91b314ac46c463f806618fa347c4950d1d14b6296898c9677124c59d448182421202466c2d511992486091892090670a4c4194b438c06181407980110c02361c03483ab023e0062597c22b165d20362b4880c88ff048423f42b383fe0aca395c2d30e5513260fe84c8966f2cdc59f8052968300840b947fd874e0e9400983270ffa072259fc005000e2cf60e2806b07492cee0758486967303ac24285c51a552cde02e805f038a004c1d24b3587ea08040364b3387e211243994b318a9e1e8244bc141112d2cbe16382ba965b136c2b48504965717141374b2980ea0152593c3f5024e12f2012c025015d290e6758cf10aae332a4cfc335129d26662f085d70bba29724cbc5390a6614f45214993932626642bc899e932715f42bd899283bb34ac0ee867e931314ac29c8537132d14c64c78531131111fe04a847e8c7f01bc31f472380de1c8a591c42509092c7e2728014963b0c64345485f85f60be41628d2a8837053c20d448187da120425e458785a6217a1cbc56b09ce0e5c18041498292060a2c2c58500d6161a58cc023009d2c5e24e8114962b12641be4b13884210da265c4cb0c310ace15981e0888f111c2e34b0f99de33a42ab8cc8961b12441ee4b0b883e1922584c5c106f92c1e5ef8be906d22fb2581c463015d2bfe0ea80428493056412486618cc213ea03ec07d15212bf65f883b316fd149626c85048a4314942da852095f72bec64e80fd184d2bee07f80f918352be61cc830095ef0b2c17b4aef82b213ea148c29115dd2bb61658aec95eb094c0ce830e880b12444124403880618c42024af38bd60a3417f4af18ae2186246cc73f11b11b9e29186e70a492bbe2f582fe95db124c075810e95d7124c30c4ae994ea03d2573ca6901e9217e2b8816f10be0932572c4d90a4519262f086491ab52b8e2e085c502a90b2616482bc95c334941af4adf8b02138428e49218406248256ec31b074511fe23f8d6095b70b2c6854ad98652171a56bc1f703be053c0e24acf828e103426741318262225a474c2c511d113be32d86530abe1b7c27785f8958318141628618955f0ccc536c4d509e523ae2ce859f1a8d225e24b84ce91070cc429d84f28ee304644a147638c2a184c3aec111021e007c02943418a0a122c0148896866f0cdc1a080148eab008c02b4645807200dc322474b8c621dd239fc8830d691cae01980370ae205bc0f84713806600dc10c816303d1104e209871314da1cc238bc033006a04e40854713882611ac39586310e5d104e209846b0e251a3e01c8033001a000434783d88e2b01940318039006e16d42f38ac48e27104c550871515aa2abc370806500c6018401b87030dde)))) (q (q (ReplayFast.packedGroup 6 0x2c5c08783d101c22a9444b4437859603ac6a3848881ab10dc06a461f90860564446443788b60112216c9a50c4a2682207cc051625035636886e912ba103c06a842d140626ec5318a1b083e0cd425484370d1a1a7423b80e1142d10b60228141092e0b2c26a861f119a19f42168335104e27b454a88708cfb0b2c4d789ab10ce1b0425485dd0dfa22dc327c2e705160c4230fc64f1445035602286d10dd225740a082cb092e03ac06a440f8da21ba44ae89c513c226a426a8a1701c203ac4e586c1070e103c35086a30c3e1eb40db88e9117a19f4466886a942f01140a084970596035669c8d2b1afa04440028a1701aa0c5a54ac41f02b22b2a368c96b16c625744618a950d821b4458fc62514091b4626a80450282125c16585dd0952310c3128843119a2d740ac86fd11c623a464882e7036e0384189847704121b4435146fd8cfa088c350856308ee18dc07086fc952b20c451ac625143d230e0228a0913ce299420f8d8b08d226922efc5dd0bbe230a4cfc297062125ae235804491a3067417f487b80be1302418c2cb01d60af417482eb0596362402280eb1a7e01b41c884ad1675200e199896a8dd3011416584970c0a15d434146d581aa0c42360c42108462712206c40d080e01b22cfc59f09e913be2718b1e89cb1764277417789ca05dc291433986720df233fc15d02d200521a9c5ef02fa138c1a985228cdb0be410382030a4101160228c23008a306a327c42d1381156e336855a89df088c13c855f159a13bc36b824309e217e20aac64f16ad01160aa804516ae0554022864f8c4e18c4527415588ca117c0aa456594d210ea0aacc17129233fc0aa85651b2a28d451b893b166e1354210864f0c4a26d44fa88cf070e1b52327c4d513ee20c446889b70bca05641118ac7133d159654a8155982e252467f82cb093a28dc49d84d502aa2cdc2108d57129a0a8c09c8311062e0b6c10485650c4a20bc4fa88cf02b21794254867d0c9e1a8437481d708ea155c310456593ee20c4468887b0bca0564111864f0aca076c329803b048e026408a41558596127449d8a37182e252407588031a7a10742db85c10b8a362415e867f1a5634e417581b7083605541c88b3b07e20fd429387670ab61b0434881390dfb1bf40874c1788ca117c60b4d97866a0ccc4b44c17929233fc6ab86310c4e253460b8a0713ca239411184d50bca107c566833308da268a1ddc32f1a6e365c1dd46d589521b52602cc05129d2b2e565899e9b3b15d430c4a95808a2a526cac5c9008a124c2ba8ac09b272b2421d4d8b8a722aba36ac67d0da921ee46889f71b1621ea024c049162d333e1998acc8ecf1d9c6678a3a9b17108c33ec2230bca19f26a4c0e1021d02f615080bc90bb129425389ea8ab713542ad480381d60b2c39b88030722217425f4d47878e0442685c43b180a29b2216c387066a2c4c216869301c2187c6858d2a952b08ac2e482cb0c0a0a6c126824f0aea19fc082861894730cd45898239980a13ea022cc27147224ec54a80eb01c211b44a4804516720a8c51b8d490d421a8c348861f0a962cdc17f85e71626351c11c4a9588da252459c8a390596152c54a85b90f41352659b8d491b1e18944da4d478c4a36b259bca110c4a283a3b1c2230842351a1dbc3fd076d011651c893b16720114613846d0c62189c4df8a21182e36744d145498bc213fe20f8acc819f017c25f4045984e0b2c0758493008a21743b180cf0a92171424483ed08be12fa067c4ff019d1d8e0228c2708be124c30282cb0d0603ac42e84bf00be04e43b148cd852a23320a6c16b087d033e07582cb184e124c022814d046217ac69c8d8b000a2cdc6c980cf05fd2dae15282fe952b2a5469c867f000a004c1a4843e916716e417f45499a5622cc15e44ff859603ac51c80450926309c2a4823116d613fc59b80d11b29222e06d888a9b5b283c4da8a2f070e1562667c5791461053624e856f0596333c19e8345109605326a4c9b71b1e284259bc2cb10ba181408887630066017402f8d490d7a2cdc0544dab87da0e925b5cd2b057a07fc5b54da9865e34da022c0eb092601142434da789b210fa6cac2cb1b29368614f8a869b3f1b642fc4d9d88420cbc1fd8387086e0edc6cbc61d0d25365654a867f1a720fdc00286131b27043c089807100a5363e210840e96d72dac0e28d8d800a004c1a44d21870e34826c5ca950cfe141211cc9b7065e261a0a6c2cb152a15bc24585050676053411c4d5f86760fda450c27d11412a562e184df1a7121760308d5e909700cc01c805900ca2a520dfc86b10ba09ec425415582aa06fc0364d89806a002c69c48db8ba617642ea88da9aff148c28e817b0b1506661888199062535f61658d39021e044c002813d00a535e608c810e99f712942bf838719f508de15e82bf006e08da11cc2cb046e00540738d38846f08dc11c801498ff31fc1ef4d7787be01d420c4a3d83ea071251cca3908ca28f251cc6250c4e188c2328a389ae7150425c4d718bde05f426c85430a3d333e2458ccf089d359e291851f07e60d726afc067024e352259cc5cb0ade220205ec545097101162498b39017a15bc022498b86360ea239fc73f0a6e14f44c5473f948e14ec4cd459f8b3e1cfa6aac5a3048d354e2f784e50b8d3516039804e82ff17042db817e8207040c1be4d399a56) (q (ReplayFast.packedGroup 6 0x1e543be8a8d00ca018401c800d000200d43ba8761015212f42488a4b0ea20d3c3ac833517bd1d8601a8b9f00722fac6e284a70ed61d8421582e09b6714a417f8063001617ac3bcc18317791d0e3c1877908da1d0c29c87808fef15bc3fb44e38b6a16e42714b098ade122a1a1c49906862c2440a4737802210bc39b8db3090537ce1c884ad090537c601b8039013937be03980509bdb18b431588ce9bd704ec31a4de9828a11ba6f3c5270aa137962d182429b7f18944e943c3878601d46df4ac7958e13ca6f1c62513cd1f563ea87d69273172461348bd927218ac49b488389a633aa0dfc883037e22f413b893896b7026c3e64b598b9617345ac8a9316b6007418f4de18b96173418f4ddf8c4a29426eec28904d5376e3198952856308940dc82b08f5f0a843d746db8b9a0b5c36d4dd98a8e06c26ebc01f00ad37560b385710a09374e1cc8b3a9a97184c30a811080df123424b80ee802f005c0374c9b9a6e107c6a542ab85c6089c1554a9f88462a7a64bc3f511bd305664d8c1501fa325a142c2850d99102e2058634993703fc60a4c6581fe03e46094c5d8a0e071448f880d02e5315e10081ca989f0f941b14c2582fa06ba610c2890629306660c80fd01f2309260ccc1901fe326a604cc4f1811300e6108c028d4b162c352858c98ab315407d8c62989f319407d8c569843313c07d8c5c982b308407c8c149ba31df438181590e1519662b386589b9f188c6e6c62b0fd5372e16881109b9328640e14dc7823e0ae428c4dc597d611cc5f34dc383a208326e0c501112536fe1f184149b7b016c0348414855b089c1564db3824203b212fc26504be0c52597c013002208ec13847bb8c4a1fb21b2c7bb0a721f7a190c3eb06420d92591c56916452ab626c8db293db0a7c44fc2cf0f5d216e1cc873690930b1435d8b2f155a0c3a2cfc59f113e09f4424459f84f609e442d40ad815a094a2cdc59b0b3d1b26144826b04de06cc176821d0d91032601480c902e50d661ac89ff13d9224e014817285370a6c0b588b3049a18544494dbb942e0054050824e9b730b1c1284db782d61364271c24d0c2a14121acc4e306b2148a194c5c1090a12241948daa9b6b18042b586829127224c17f48af859a22ba6d9c5430a09353e166816b115d2dfe1d084828fab18943ea48b1817a0a842a58af31a0206ba141c2831ab122be14186cc880b180c20248ad80522c2a452c3c3114922ae6a784768fbb22ac45788ad16fe22c20a9c1c70386054c1804309861218622a6c5690a9a1f72591c4db0a05123e2478b228d0304043404db18a9e0a42445c5470a410b2e24980eb0596222a3d1c0e30f4536be20f84429b5b126c69d4c0f8b8616d41374b6d844a157a4ddc2cf16d91c76026871c85ab0b544dd43538a8e0d4a0b8c57302e120562b788148c7f049c31f496b892625aa48fc2c7181d0f6e302891e87b30f6c30983d89b3b138c1ae4d9585a6058c1264d89813603d26c1c027069108560f981f1042a072a454c5030992149a431c03300720f7a428c851115209e44314d7d816209ba4b1c8e712c609dc448406f80de014a6aec0d9022912ce24984b29aaf113c28284dd0691214613d827d10a1220e44181be9a8f042c48680de9a7f170c2da826c8c9f174c3274d3d85a205043924d39895a133a259c9ab091212cc090806c9a4717bc2914cff805e06ca661c119021517564cc85d483af06e40eb4cb7996e30fc0e98cca9557135c11284fe95032aac5404caf8ca61b7c2fc4c23806a00dc6954c1b998632bc0ea8c2c961700e4585496b81d225aa0fac1f50385305e0dc82aa981f08ac1274c05823e3582466c22b11992d5e0888115006a247c0438aa7004e0064585c31b00292b361d484dd06360fda565c1ff0395247e009800f0c0635846c18069123e006243dc05b10f5193e4cc864e954b135c5854a35840e163a4e5ca35108d1b063608d23139503960728484952b0c6450b409184de02442e34a3594c606e44964a1b844a2b3250bc22d045e00524ffc23313fd280e21589aa93ff08d400a49e9883e27a24fec4230952356a4f6c5f11ab927ae05a82689377029c1294837906e11ba045c49301ca1222044c0890116171a4d7c56d0c0218622efc5d30bbd1c7624e871c9357124c241496b886212122eac5d513fd23a6311892a9187172c2b682d70c02125c30c46bb85d21aea450c56d0c02125c6944883914217d413c81be90e30f0430c48318bda147a413c7b1165d19863308242901f135444148038ba6175c50347ad8ba6176447246e9921a043a368c62b181d1a8e31588868abb06dc2ae464f8bb627f22aec3850ab9139618c836081ab03542318044886f14bc52c40d5886e03542fa8b62886f035431586230d4610dc32788e4886f03542fa8c430c56188c02286a30282125c16586050da217142d8822b0c32223c2ba84e5086e108451046d181aa17d4621862b0c461a8c3d686e9111e1b4451047ad919a1a8a37ec421083e27aa327c04502820b2c32746e981d620c450b46d18842139626a84e48d47255c06a467f8cfe093233ec62f0c56203a2b1c3351005035606a896b0b62011424b82cb0c0a3674022845b046216c411085c5008a125c165860512ba050430c8c43086e2d8c0228141092e0b2c26a88c30bbe28d4360855f0ac61a3432884390132) (ReplayFast.packedGroup 6 0x9644c5c21d062d1c9e2fa8c2685ef081c093894313120bdc0758b2707ea1c9a4c4c1111b962bda4a1c493092e2c9a35ec127040e0fd43588943006a1af46e58aa109263662330c2250cc122ce166899e911703b407981210905214e5f183b117c120f601d81d1183520de191835c9023003c0098d8d0fee0d32405c0270d511fbe1458a7c8fa3304c65181d3193d1e46088801f021d18ee31d8c7281df021c077478b8fa22842143c2871ab11e2619183608a5b26343eb44378a5a265c21b853b0a6a290221bc997086e29323c3c4af01c91e16018854703691e0e2b58af8886f13b44cb843685ab0a6416a426d8fc610fa046c2e719220234144826c8eff0b4c50b82508ef30b3441e477582fa222a154ccd919960aa4653476b8c2a0c3a3a7c4a3140d1d1e507885d14411cf6162831088eb026c23a45598b962bc2288c55909ae144239dc2d110151ce627084db0aa11cd65798cfd03220c3a398c5730829112622483f1097d1c7e0408d188e3718146d282f68e3306e4155471581c21eca192c32502151ba637480de897f049c25f41bd8ada06f425d471387321b12388c075009d1c3e2e185b504d51c362b8816715591c1e1e2898a86270b441894531823e330a141c2cd050514b6298852d13122682382c5850b1a0fbc25d4703845636e237bc31906b90d7e036800d06bd1bae5b980cb17fd1b9e26d83f68dc30204370417f846605fc6a946e183f6366a33bc1a9031e1482336ca190395197e1de84148c8b048c05d463b831e0c52314c81101e117f660a8ac281cb124c07245e78c1e17242e685af099e20da2cbc027015d008e0118de088eb10843f784748b13024c076446788d6117c25b4459800a004c1a6438189ae038c33b434f88420cfe31d8246867b05f40d942f9865a2c22054cad501510bc604d8c0a85bb18b43b742c78c5e18ac39c40a981520b1c36540a980ca0034054846d08be0d72163c0a900ca0034161845908ce0d72160c2c518450afe0a28310841715cc68841ef846e1c4c209418d853e01940318039006600dc01a8aa105a204e46a583170432104c02286af06f5062655d8c4c826f307464980fd18b503760c681d6815303742948291015207bc1c08df10f121c0c160873b03120afc09b8783015237c43c481ef01ba019401b80351a6628d43ca857f197a082c3c7418985821cec05481ef07021c0c09b87831be21e240328063006600dc2c4878f0af2082c6638c35179a074c0c48cb4858302a40f783810e0637c43c480dd006a324415fc731037204dc3c180a91be21e240328063006e162415f878e83df04dc06e80a91be201940318037006a14a40f78af3192208643c487830e6216243c7870303720afe2bc8cd283df04dc06e80a90a520a443c18df10f1201940318059006600240008037006a162410f878f0e5615c46ea81ef02ce14cc2bc870b0e6207c422787470c2e0b5c19e833f06521bbc05787590ed6026c0718c5883df00dc01a82310581067e07e8c1e826f0374054852909b204da06ec0a90a5203740f784d91baa0b7415f84d91be201940318061006e00d40cf82c685bb136416e8dd508250b7626c8dd5057f018c02c821e83df02a406e81ef006600dc01a8529057e1cac2b889bb1baa06942e185b505820b7215fc1a500c6016429482bf043d0b7617f806300c20bc438c873b0e161cc413b82dd19ad0afe01b8035069e0c1c2098d2b11660b0a06ec06300c200dc01a852901ba0afc42f85b90f420b0e3c786250f290afe031806105f10a9657d8c08833f217c2dc8d7e81bb1bac05480dd033e07be031800b0ef1067e6f8806500c6162c5aa40dd81ba07bc0cf86290e360a941c08704854b0b746f8878b006600dc0dc8d03185e331433a81d50cbe32c45a6816b0e19067e1c081ef0a52067c379872f0416067c38786e105361c1c13b82a5190d07be294819f03de165c38f419f806e00d416182bf0b72170c30a82ff033e14122cbc1ef1be21cd438883810dee06e439c873d006e165c66241ef806600dc16384130ae20b3c0f740dd81ba2a8a1c0c033006e2afa06ec29f069d02a605486e701ba1df401887470a721e3a06ec06500c200e401a80dd0b6e17a41c0866d097e1234244438181ba00e42db803505c2018c00585e7030600dc03085b910be1c542fe834f08d6018c02c8001001614a43a783810c2a15cc10f8775035d0e060198001006e002c1c086170c8a066c0f7877582e6034c127464580c6016401980370c8a06ba3a7c5850e9d037629480dd05fd1b9e3ba86e68e9f1e143bf874d0a561d3a3bfc0390efe1e443b9878719f61da23bfc52b0c4a1dfa3c2c7810c4a1e121c0c03900660f741c0884a8dcf14a43be878f0a561e0c2f7817d0dcd1dd629482908ec301940318039006e2b123a1cbb90aae2f02373c06500c61b9a336c06500c2350425e464583e2087a1a7c2c7113e104a163c037006a0b1415f4237806e00d4163885281530d3c3a18035173e00cc5bd806300c214a43228615046e02a4336876105ed19b611b8035173e00cc5bd8061006e34ac118866d0ec32a8437780fb028a2ec211bc035173e00dc5e1800d00022f7411b82a90e6119161a787430c8a1e2401b8bc300722f9c2ab8bef00ca018c35747438a52179c5b5434f8e860d3c1528db2869f1df4295878e8153))) (q (ReplayFast.packedGroup 6 0x14c6e544b5885612d2097c12f062112260a9837a819f222c043848880b7016c06744258b9a180c21285c681b7036c063826e9987148428f83f11b3932f601681b0996b0f9441b4cb18c46296a655c727131b201c29d85f508d226324bbc2ed042e25da652c2890e7b087418a425985ce1cf20c0c2ed03020c542f781f903f6096211ac2351af9323e315862f12a1201e3158806957f12b42418abf112e0e6c1cf8c8e99470bbc036433f883e026c19f4c9f828e262a57ec29f15a11596210856501e925de0a28afc894b25d425284a912ed318616b804d093a0442629c62713092636311898c987726c4216498d932226344d14c37868e0caa2c1c5810b0601b256fc58115be0fac39443b398c21ca2139c22503720eca08ec11d04e52df62e68dac95fb0a7c18a43b3870e108c0718c5308f10ec60dd8378875f0ecc57e83b1075e30da57eccdb076a30e2429c85315fa0ebc1da8b7c876730ec67383b319b931665f78a1c986b35846e5466182b21982098c2d718690466030806700d2047c08c8c5902620f446a54c99823e35e2493c21d124d324e0398054991708ac14c8d94990f04fc4a180d498c309742934c5d8a32121a62dc8970dc22b4a62cc0691b7a04c2420c8411b3d31362b98c609593135c56448a989c222a2622c2d1093a36d2611c2cf0432308c57c4c2f85260b3410c8163185d30f60a284ce986b15cc02681f0985f2be40da8c29819a0c5a611c0d1062d015e02b875500421b9a4c7c98f0572216a4c7c56b07321c4c1bd84e10d4d25c64028dd30b8225c246cc15911b125c624883990e26371c243456392e2158c4c74b7f88622dfc00a4b2b8376171a0ffc0e7165506860ff814b03423172429c85316f1307e14a82cd057d30762b78c12982b15ac609c49510492b4e1688ad298232eb45eb84c517a9156e0dc855a98170ccc2698a1889ff134c27f41db807a076a604c4710745295e349852b09a6295a279c4d30a5613ca5ffc523086d2fbe14f821d02860c5a4cec301097608046e4491783fe16c239fc06b05f5062648b862b122904de2da843e81f303e40c440ff8e7e29244ce8a5e81f304dc07f80f918210856180821497bb184418b4bcd807a1baa5e0c10b008a3582498c1cf185124be2b785248cdb229c04d866c8c6718cc497862b126118ce317863313412ee66228cf5076633ca551caa30c4a2ec656a878e95472b543ca4953995630f407d8ca4858f0b1c55145d392a618cc52644298bae174a1bec42906f92946528862514992dee311862b137d10c6218842f00292dce30984ce96d7136c5abc65913752d56012859707ed1cb62a5829087a70f4c39649f9945227e42538a4e969b340428144c7898e1042135c4c91af609aa59ac0371669162608f82b70b1125e602d80690831128e25284a312f12cae04f810a964f1fb431287e8963b281458cc6251411074624684ad090d00fe07e81d1007d2c36085811509263012049c09309220e5450b4aff97aa2bee0658c8a95f30b4c0b1825295ef020420c4a1192c62842578c5b90b86147a340c3dd16320f5a1b5cd370d020daa573c02f0359192621184a30c9118d6167845f08b618d232ac6331229083e57f8655041d22ae0088007015d19662c18728855b038c21088ab055905960ad8165002908361068659025929a669a8596926b14e43f448b795ce3542433c0e11b4507a60c8814f03d1167e2cf8867126a09dc45b466d94d2091a2d8c5b90b6216fc2e2866c811f023c322488b91161222567c6130601024e04980f2958b1194462c463184d174e2ec85d3118921d62ef85e511cd1cde4a18874811b08d40464395872a1cda3d7c2cf0f5d2b0e2a18db692f718144bd40d589da0352440c5ad1101283e0408a0e8d8f0204363433989320ce255fc48d1be522961f188a48bab17d42ea4abb892a2b3a361c5690d850a6e2a5829a951b18042d985bb0b0a148c1f986031a5e237c00c44b3885612ca048c23501210856167821492f7182c5ab45d58ba617524bac97512fa129c4bd4a7d84ba2c741ee407180e21cb232fc3e30cbd29561838618910f16dc59548818b6a170c2dd8788820f041c5864875808a15cc44046a38d4621d43188886827b0b4410e813d062d1fbe16887ee92ab136457289550a39286650c8b66948302646a4481589b22052444c17d18e504fe2b9813e8d471a8c235888884db057c1364a1994ae1a4a4afc571059e086464c48a7813610f2430ca2101c61faa427cccd1882074466a427b914e2184446827b109d229e4af88a704fa238a4afc27704f2257a4b1c96314b215fc52f49638af615f452a485190a2258a508ca5d14ca15e45314a0f87d2106225ac4b501c926ee25d830104021632338c4d90ce1269e1128246933f152c5794997835a26261018182928715ac44046e78ad21b9a43dc42b10091af60ac86ad0cba355427a448182b21ab432e84479bca13d217bc7130b82216a12cc70f0a3d07b60f6860d0d7a250c17b82d1040e049c4c483f5088e116c24086af04b21d92223c2d1024e081c43d80eb05f60966144898a83db1af410381271286262417b82d1022a2a9c1fa825905f603ac15b84c10d4e17b40f68446931b14e429b89a492df365c4b78331134d096635e8207024e250c4c482f705a2045455382e708fe1a9c2f781ed0b8e) (q (ReplayFast.packedGroup 6 0x1f2c113885d894e1faa228c0bd08a121264c289d3081e28a23a3c9f5147612a43a347678c621ed23a7c85d0e9e1d1a228c295059a1614228876711a221244ed86d5061e14241298c770d3e19f462080fd1951234614a82cd05fe16e4127887581a62f6a424c4510b0a0a5416688490a120b7c427c0d11ae9212614a87670e7e0d8c67248198c4a261a228c295059a1144284822b05be034406986d5062e07743b2819d0c62156e3da829b0b0a156c12e8bd08ab7290c2ad8b0f13f214bc40bc62714b5156e4858bd088a30a5416684510ab61cfc16682950b0a22640f78bef0cfe10640088aff0c8a10044c98c8c88a30a5416684510b72093c06986d50e7e0d8c5e84451852a0bfc14d8585052a0b3444c81ef184619fc00981c908a21b5457a4451852a308c3da8899059a2fbc02786fd0f6e1cfc20c845115fd1ed631389a288a30a546118529059a212418684510f462abc313841f140d1e8e3138a4e88a320644f28451109d1cfe0358d808dfb0a5416684bf0ab71b54187824f04a616e446844bf824e1cfc25f42278f561f2c3ef87b50f8a089c5524381849e094c2e282210b86055c170832b065a156c2078381121d103e557840f13d1156e40b89cd0ab623f2355ca6d0d561a743d186fd155d1e8e4e189010f462722424c31712a606a42628bac907b1f6c3e58d270f89204648f82530f6e1a7c2fe47fb8ff614e42998a3e90171cfc20c45e5852a02f4235852908be0b340688317033a1bc436682210ff623745008a53148e277c2f284d30666107c56347fb8c6227cc4e88a2d1816289a11cc33304722d9a3c2c9830c62266a3bfca330c4e2982395c90b06551b8e63384f286d714cc1fe832f06d50b4e30187fa82e30b4c0b8872b02de161c12680ab0f09094601b803303e105c60b7857304a205c42e18d5e82e305bc39582510efe170c0b8467d8dc619f23fdc5710b962baa3fcc60315d50a6614c816b05bd1fde23489b08f0b0cec50b47358ff235443fd41f783ee060a257c48d095d1c7624e8c868aff175c43a421f8016087a213c4270fed15763008c14872b12441ca45118c1225ea213c4dd12ed0ad615a8916811f098c0474339884e0ce2271c28d0e690cde2bf8510846f08dc4244285841220f210fc0051021084e098855d0e39072e2a18da6823715bc28240cd8532365457c8c8b02c6086408d814f122e06b40668314815b02b40bdc95710b21c9a0a6c1f303e2084c0e540ad8bea202c2a184d902d6053429286150ade0a1414c80ad05be138c129821f1b060c646008ae502f60cdc3e782fb183e309a19bc54315ca05ec600894b1ad203444aa421f85322b0c2a1816b0a4a18541428785066e016403181ef043d202e562862b0e4e116c12b85f508d2188c4d88b631886281c6938a4e8e072b8c00a46a98456173c354880b02d21c0a33fc299142e19fa0ffc13903fd24ce0a084971a7a021c6e548f18dd2127447846e985a20a7c09c86e891e304e41688d4717de014a33fcdbb001e19fa477c12711c10cde2e1822d045e0cdc0a641e583ca23ba44cc16901561de212bc2570e4d218669b87ca90b30b3c10c8afc8fa7088c44c43818fa620a45138a0b070228920cfcc0318ca067c64a425788d2095a3fac12706211ede2c4811f0cfb231c1274535943a0452257c135095d13e62d084f8848b088c13c809b0489095e4d885350a7a095c65846338c4623922fbc8611255095e393846304ad0b5635187f510b21c64447425796661c3466b82570bea18cc3158c59166605ac12b8c5916660d643168a951309095e62c8b3302d6095c2948b3318b214f46d385250ade363431785f70cfa0b5449989590eaa1edc01e829905be072447881b91859095e62c8b3302d62ccc62c862d04ae0d6454ac2931529095e29e8359119e05ac1498256952b14a46d382cd09b202a416f824d04a6138c0138a95183e2b4428e82170ccf1f3c17d42578a52369c19685d9059a09341298221013210f434686670daa0b6c12b4c5992ae26c462c8157166613641ac85f50a5214f45ae8623184e17dc4728ce90cc618dc66e8d3719cf116c5034cdd865a0cbc58489be98b326c459985291b4e14942b7853d19ba14a4292856f0c2a369c19683590bea2d743118c270bee239411182450132316469e4cdd8a7a29a43aa85f516ba188c42289bf0fd600f404d86ea99b7088c19f482780ce0bac4134cd9844a0cfa655c48d111529d66c4809b14e92cce3118b33132214f45274b338a6e14ec4d148d591aa21fa36ac0d10da92b7e2fa846e92ef0cec584491b89b22b9418c8d668c7718ec06f473381c20ac21acc62b0e4e246c1ac8cab0a52136c6ea8b2d0bea2574147856909b605144bb8259141a2cca1acccab0a521b0c2b483590bde05f456f873315c9335e2fa8c4299ab125c69d491b92361c9c3118a5b0a6a11a44d1491b995602a429485ef02fa35c4572891b0f9e0fcc03688df03f614a40be828f04d2032c19e428582d60a12669cb5d1a9e25721acc62b06b127ae10c8ad288af15c469443598e4e32ac1ac8cb10a6a188c22b89a28be305b40af801486b314a42f8817d15ca0d6c6b880a9051e27ac1ac88df02da2cb2599c7051645255629286131b4e2cb42678b3312a912be25784ce999b0a2c17780b304d1332e2468618998f000c0294cc58f22) (ReplayFast.packedGroup 6 0x9d4166820715a2066c16682fd015609d40a28c1f01860304261823d050219943238282845309741134207804e11ba0eec1330a4507661f28af682c30b3401381610156076401381dd028a309a0eec1a905fa08f414086650c8e09d4378846f0986307c047828283b3009c0ce81a1859a058657e846e82670c8c6928836821322b418d8161069903f6103866681df12944ba84a3130d036e4b9899112da28e44be40c78c4a18c44c340c3849e023c06f403f845217ac06d4027815609d4166802705fe16e4126824f007e066c61440438e862efa020c1b313120c3a01fc2cd015609d40138c2f05fe16e41268169049e04240ae85b50b6e2bcc0f7829b008602f42358bef01a219fc06086d5062e26246988217007e313c208897911a20e3c42f832b01de0f2c202403f85fa08f405582810cd21a141668275049a34c418b824f0b0a00fc0ee8827046e03bc238839b044e010427283d910a625a44b3852b12c901061958347075a08aa01fc2fd047a0a0433286470b0a09d416687b716ea2e3c14187b50252264c07d8ba8804f02ac13a80cd015609d4013846b0265009e01380bd0086161417e80ab04ea0b3411e82810cca191c0d086650cae22641668bef04ea308c02780bd05fa08f40ce8317061e03440638d310a120a1c3db873f16ea0d8c01f80c300820ed45ef40418cde169c334863d008203f45d48ab7172d009e16682fd015609d405e80430b0a08f4140866f0cca169c32380270343094c06880c10ece0a0a013c2cd04ea009c611829b069a0c6c1a383ad033a0c5c18780d10342100c0ec404388d6010a141c12d171d09c64cb830e84432a041874027804e00a412940c39706370c5c2403f97962e8c5e2803f1715010e061829b017a0bf40558275059a08f444c8bef050219a433286850c7a191c021829105fe30bc0f785850b6e16cc2dc85b5009e19fc696824f01a2034c36a831703f234c41108979189e1fc4195422184420974583422187b20884341849f08e2089c42981d907120da45f0404384ea010c066c2cd0346024e069825280870b345f78899053609d417e8c23009e04cc0498575019a067410b81910de20b7c12985b101a2030436a858916ea2e3c021812d02520fec07d8ba2819b22641668bef04ea308c02780bd0b9e08f418b830f01a2031c54083090a12093c143849f082635ec3db85c50b86285c5ba827104ba0332138c72b05c104ce1668bef12f204cc0ce86cd05be094c47086d4826725e41668317061e034428482871015024e1d68899059a2fbc13a8c23009e0f6401c825d0cfe004c1c78133033a085c0c886f105be094c0e2809301a20304021cb75171e010c02080fb0fa104ce01c8275059a08f418b830f0266034406387710d7619f45ba80cd97922e7c5e1803f1711030e05e84e505360d1c17e80ab04ea08f444c8281069a19a4332801306361a1432380c3019907665fc8bf10aae2f12066c0cd059a0a6c05e829105fe16142dc824f01a2034c36a831703f226240e283ad044e0764238822b87122efa0ecc4b7045607645f5422b8a6614e451286271489089e5fa8bc70aae2ff2061c275059a030c0d480d9062d030e14d8347044e18242488529053622641a6800d068e03341668bef009e09d42e785fb04e21aa404980c2844f0a6c44c834d06360b345f78347075a089c1e58d190d062a5c5a18a6f128a2a42113c29b11320d3418d82cd17de0d1c066804f07ba181c294831d0022003413a85cf0bf609c435480931116030e113825301a2030417e8b8f018620f40ec84b7174a03ec5c04227853622641a6800d068e024c294831b019a0b3405e84e5065a09d40ab824b096e089c41e88490d561e8a113c2270af218c41c042278c62273c2078a24844315d46a283d8843718944e0421597aa2f641b48bce8413281450f84a914c90426084898b009d07c63da898483b718c44fb41d98e9e1d1a0ebc9f502e3189c503416f8c6227c2092c62511cd02ae113846b1876089c0eb846b042a086c26c87bb08d6307c166829515a208240a28811013202ac0698a85183a378c0b78125163105be6f78295059a161c2b8816f02e2363416f8c5703e1049620f84390d2604940ec82df02ae18944e081db108d076621c8693024a18944e08847139600f40ec421b9886086c6c58dde8437107c58c4215852a28442c2821510ea20ca10ac4370aa233c20ebc46b183e0b6c166829515a205144d087e90f1e28144f18811083e026405080ab01a610e454286930d1a17fc09286e51b2229942ee8283044229340eb85770f9e1b8464b8621099e12a42468a1e83af1e3c27782cd052a2b445328209028a05c44218215115e09640ab81d71251085642188e30e320a644944171852a0b342c3857102de05c410d855906920c6c1e98d8d05be0852110c3330456253c11081571a590a0e508858517b5089e113846e845713546674227852a0b3411388af0506213c1484227852a114411384b90a8214a42ad86310455156e41e87bc844f114411387d4845718943eb42278b0a114414a82cd04561b54187850904a6061411387e1198108ae2c28451052a0b3437e850904560b7c06880d3062e07743b2819d0ab61f845ed46fd852a0b3437e873f044e23443f08cef19da10043dc84a70f811f862bc87e091a32bdc5b78316844f))))) (q (q (q (ReplayFast.packedGroup 6 0x642888d6f14390e0604d88eb173617e2122c72708d20d5c0e1862b0c4627944df87eb11ca223c4d1832f04890d5e2fa88c4865712846ad43238c4617e44728279111d0c6e4c383fd136d0c26316862b1bda09e443b41bd87321e0c24881bd13760fd40348c5c82d734d46c68349086205aa170c3990f0626ec11682c987d21a0208ec11d05910b7e2948b2d04ad0ad63008b2a849b2ae4126429d89c20eca0f2c02103c90a6e0ee8cde85330e1404e42378bc208da14bc34507ed033e06783a51b5601a4463848483bb07742b140c3834201ac061417982ea05e40d0416182c226f2149cc1918aa1baa143c3f5099d0a06573806c838b0fd44dd406780ce071414042838f0e01b2140c2bb023e34aa049c881012509c6035818284a70fd4260424f89c2196450684ba81ff03fc27d424d8c2e18541f083df12f201ec3f8424b99020f7a11bc4d30a1e16ac27a422f9ad20e0a116c05d00be1632115c0171ab9080e235894883e3278c2bd89e6815702ac0da41dd83e2080c4ec40ff929e03fa0e1c1c303ba0856235895c83ef06d40fb81b0840315ac36282010601080e1978333137107c619883331351064e300819283df180c66541dd9292070e0138469038506ce51e841b0365070e013846d184d06860e1822882d70e8465541698c0216140f1819d03362a6a0b1cc270a9e2bca0b0c33513c504961f68378804f049422d802682bb155c6204125984e117c013411988e62fd2061cadd1375029e008834c804f029c14980c3004e0b34129819b055d029e05380268213049c08c40c3804e04e405380c2819b0fc42674027958a009a056cdbd01dd02ae28981ac81270974084403f824a238a013c2cd0526009c01f80928143086418b403f804e066c14982cd015a02aa013c03f115e34b41168293059a009c0d080bd04e1009e44c803f115e07bc6968a17045a08bc2e1829305be1de4013821d0432085c0fa8163014203340d88161030630ec068846f0aba307c0b48dbd024e2c1c267825d0a36184c39440cd804e00fc696829305be03342e185b90b8a1de445780d1018211bc0ae8c1e82c71b9c585809c82bb08642ae86010b9e23846de8127099e184c4ce825d1721033601f877901a2064414982df115e02f406688b281430d1c58586c4807f057414982cd007e0284568816308dd05a62738203131201b42c18357073a14741cb85b7186d058e57980bd008103be20a83e90fe201941d840a182d603bc10b8185043a00fc0ae8899004e0b342e7846f1bd2157460f80c3068e028412580c102c607bc33f8c3b037605a40ee8b0704ba23e450a8acf099d07766278bbc82d306ec30081dd0b6e05a4583825d0a2e0d5c1bc86bb142505a620a8dbd0f4e0fa42904163842e061410e816302ba226414982cd04b2333413788871992141c2da87610cfe01b41ce832b021328541bc40ef843a00fc0b1815d02d6226414980270aa60b3417e823d0bea2bcc05e846b05fe07bc2db85b90b6a19fc12780990daa03040848169042a0d1c1d6856b072e101435880ef03e1085619588f9142a0c041bc861311e612140778b9482d30b6c0b44109804e11ac1668899007e2bcc0f7867f04560a4c17f85b9049e030436a80d1002216d405e85f50d3e08740b1815d02d6154c17e823d042a0d1c08484e5075a0e5c5e886b1050219a433286850c8e0e2c5c7828317e613145f842158aa62c1c10a825d142a0a041bc86690cca23cc3428647171e214c5ba838b025203ec5d0422b8822283c1cb403f85260b340ce8ad1007e11ba0f8cbf317ae0e2c14085930d0d05a61c283a1073a03bc3ee86bb03e2189447b87c112e60ab44be403f859a06740b4818b007e0a4c18780bd01a21424066c0cd177908a63828502840308040e14227840e345438284e71a49081e281837b007206ea0b4c2cd052e0c5a0b0c29705fe16e437840db8a362852061c295059a030c18840cd8e7e0d8a056c295059a033417f80d30b720a72013c02708d6036a013c46f02c20a4c01384b9053602b20b0c02702c211ac5b14161859a05841498253004e11bc14d85e50f09058601382cd033a0a4c5688a3681b7009c5b140ad8f0a1fec3bf40438e7e25e46b58418804f009c0218295059a024c14a85f5059a066c0554043852a009c16680db0de21b341168043015a06d40d88217030502ae568846e8087009c0558295059a036c37885bf05be1b3456f8ad1183e30740fc82b50322058417d80fd0e7e12bc1d3804282c307e46de82fa81b705ac06d412d828a1c9a06dc0270bea37a40b1815d02d2009c12b80ab1536055c14a85f5059a11bc5688c1f0d3e030c698824b0142036c1a38109182612541e584cf192e089a06dc2cd052a17d42378c1f018602845688217193e02b412b80ab0b9e036c09689b08267132c2068574825b2a6c2f9858502662c1c26585750782089a06dc2cd052a17d42378c1f04ae02ac54d82ef0b0a04b40b08575104a123406d8229160d058634783d91b760e3c036412d8fe2089a06dc2570c46036a055c5f5015a1542013c0ab04ea0b34103825301a60b340558275040e094c06882cd05fa02ac13a82070d9a009c16f86f1045a058411e81b503620a0410b8219083619940c1864708de170c2dc82fd0986307c39f80fd1afe09740968bb51756155c5d942078156) (q (ReplayFast.packedGroup 6 0x23422d84690e762b4c0fc8aa10272327c374822b013e029408f89270eca100c06a80ef0376225c358812481cb0394231830881cb0c241d88275060e1cec5508141093a0b44024845b01ca035420282eb03de06ec1cb82530639039618483b104ea0c1c22d842908d226c4569873b0282127416884031932042404c80e50c560c8c36c810104f20e9a202c0e7013e043a072c8e11a1e049c072430986120ec2201cd85062109e608082790d7a1cd21eac35d0d160fc444b4103893a0f5408143dd8b6625821cbc3971246070400a4049814a01221d8c5f5184e21645af83b10db2120417a43b18c4617e42ec83b110010ed610c82af85a20a7c15743b381ea290407840678456019c6b043078386079c1d941ef8ad60b140a281ef062216bc18343b3876a0ecc29b86230c5a28ea1e9c15919b50ed61d9853b0fed0ece0e185f5184e118c06743b182b2166a1d3c86f15b621a21d2c2250fa50e6e6578ce885b318d416c438f866a10ea124c95704921c9a12fc17d074909260158469100e0924231838f04be21641cd425f90b2324c12f439b80560d1c311862b16f60bd43f5896f07350e960188dd8874322ac1b0439b82b200f4615425f90b2375c391825e828f051c652438f849222bc5af424980562634231824886b700c41ad424983860924015838f04920e2413c88590c5622ec45a87ab0ffe0cd404d81590d6a2bba1c7c62b11a90e260e18b5e849300ac1c782490c560e22124c02b071e2164315862313ca26fc3f58845066a09221c7c1c30ffa18ac3d68869108221921c4c9d707021f6a1adc07b08290d260e180ce84db001413642d58ad20b5219bc4410afd025e300871b00d21814179817d146a025c0c781911536095c2d9881f05fe0b6c508890886530a7c478431d9542316a187c539181503f607e8b7e860f263c4b8426d801609b216ac06b16d507a60c581e8852b176c19b4087822a021c60242839542125c55f828285170a2c12c4273852a2b42137c28b028a0962124c09b049104b619a84fa81fb00d401c84868187005c08540b788462db2015c02b12ad01c6168828b055d01be234872680571c9c23485f5184e118c0154067998e01ba015c0670432019c06180fd005617bc2a1817d039601c448d402b8bea00ac061806701fa087410b8c2705120504550873b04b20bbc036822b025a12c444b83e307ca12cc05b8c04825b0a240a08259025908ae0a0849705a23312096c5d50bea188c3158cd316c6310c61d8b7b14b6281c495832f155502260448b54805717d40158c2680e317bc2a1817d1ae2085c572835b0b1500ae038802a819f188c2fa822a80e3030c07e85ef00ce05142a18d71042e35a44aa402b86ae019c10c872701fa019c1398071028a0c1c17780c3025a09bc246802b031e064421f82d5118e0ca2015c0c3025a070c137848d00ce09cc03880fd061e00ac45580c1110e033a187c1a90196303c21f426f8bea18ac3118b63188630ec5bd8a210bee3482015c067025a09cc03880fd028a0c1c22d8c930b96037c01587210162098c133830f0c0e1e24137430f87ee2b543f14307862218541fb844f03221c3a139c727028a019c03881c314d204b407e830f060e18ec39080670386116c6498272861f03f403881c308b634d4033812d19260c4417780ed04e50b560d8892101bd09ce2728a6904df188c1528dcc845718ac5ae8c4307021faa096c0fd051204b412c42218c16088208ec5431849019e1ab8066811b034c115406780ce1c9a038c28901f9019e07e807100cd01be0a08497126630d2033c0fd05aa01bc06180fd0b96113c1fb85c30b6a137c033808d059e07ac0a78acb1bb902362e580fd018601bc22783f70b8616d426f8067011a116c2fa862b0c46334c5b182f516f61fac4958a2104e6281a046c0fd051201bc22785cb01860fdc2e185b509be019c26e85c1091a0ca4067872104de065c12f4067858a0b9c046806703de04740ca830e80df03f4037807185a203ca037c0fd00de15c4038406f81fa01bc16ac61501e70a2c568406f838603f406182d50b96363469a80670c4603cc3aa8a69028a097c00e8d571b9a065c0cf406784620b145608c9100ce01ba16ac1c314d203f42e581ef058a0b5400e825f828a097a16acd351b1a0d24585831d1955097e14481ad04be037a165c145184109160bc81ac8187030c393416b85a21fe2061c463018504d6017806c818715a430085cb19aa1b9c07e80c3043201c614482cf03e601c418b40c38ad218042e58cd509b61b9c6f880fd0a9a2ab41448d35026a36341448179018606840b58217003a06b209acac11922096409a806e81fb070c07e81e783ce09e45af40fd81fa079e315863281fb17d46138245092e172c0f3857105960b544ab8acd1a522b0400c80fd070708640f142d583ce230c12242cb8596079e2318245071e255c0a082df0bb217e436c81170202125c0f3862b12ae0b442fa8cd70c462d8c5bd83891441079e16f81c30bb217e41c7824512ae0b440a0838303ce125c36c862b0ce60b54339865d157a026408780e111d2368c3d98a61037221121c7c569048a172c3008cd512ad0b4e5108b1313c90b2e12282d705a5079e0228141092e0b440758d4b0f22079c1658ad28713363c5208d508707050416885cb19aa07bc2dd8acd07ee) (ReplayFast.packedGroup 6 0xcc01b8cd1188e074c65d42538462309a11fc07d00920b743be423180fa019402c8039006600340048001001601242f5846b133e2cc4232876f0e822b841a6877b083210041ec8bb90e9901f60e1807c82d30b6c00c410d8b960432097c625063501f6097846b00fa21644ae412f984e1cb403e804903a211ac42c80b98172323c6ed40f382fa149a05cc231149902461f684ce80fb01f44ab812e80fb02e422d80b908d2094c05c8275028a09640978359012203cc569873b027a03e410b807d0056019c0b6815f08620a0a03ec927042e0b442e5856f021a10346868169112e14141f68191035201f2079c0b9025e09d412980f30056055c0a2825908c617d4669862306a503ce05c825304ea0244079812f08c6051412c85d50bea334c311862b18860c8c5b187eb14b6281c20f8b69047e2b22129c049100e04ba11cc2a5164d08de02780030042109a0d0c4db03421b9a097c12f046e1cb44ae4237809204bc2e9846b017104be05c845b025d086e10d89bc825f04bc23480b8825f02e417e827504aa11ac0a2827f051619a434282370b9602442318239025e092e300856919a908e62358463012205141458239049626844218a05111a1fa45328a59137a278c49485dd065e36a41128c9b0a921a4c25484d70c3a0e341dc424b8c4a26945048a5d13ce0dac4e0423988d6051414580f3025f28440978a1114ca26944488a0914ba279c4968a63133214cc20f822509ae1ae2097c64f0c4a210c502888d14b2297c4f1892909ae06e420f82250eda1582079c56f092a051414584db025e0b840bc8ccd01e508de05c846b00922942118c87f04fa25420aac4db045104760bc88868173055461340918bde150c26c8d7102fa348c1f98091042e249c2c580b912361b0a048c17d09b217bc2e585431ae22a340488d2307e604742f883190d86122c46f876a821b127408641a19b1a0682117ca2907fa25fa10ac33b068a27fa0aac0490e5a05520e8c04902a90606125841081730bbc05c826882ff24b4312892882ef189c41640a1859e028202fc05f07260b24244416584620b9c16284e282c7185418b4135861a34e4493412f8ad6017c1c984070d0103e616882ef025d035e19984f28093012401980090002002c01a81c304f213b409a80d708d62a8442c81450dde37440b98b0301f1035e0248035026a32440e1816302ca11b422f80d70c6218943bb416584f201243c7804904f21d2a0b1c049026a09e405e86ca826b252423582c70091048623582c681af1c243b987810ebe1d1439784d3044a19243b48a4b0eae0ccc2a4404982c6116c13a8279158a058c0b2804910b211ac23482790386035c276843716ba30ec10a8159083608e458f40d789da10dc4f389dd13c615f4117404988b617bc0be8235199a13b40908145051611ac62180490a52060406b805f026a101c24a84cf07ea330a09ac529028a21640e184ed068e077409980ed02ee01541498025197a02ba06bc92719fe01b2024c46b09da05f466681210bde051411b80490d82035c2168aaf16c503ce24a8145124e130416584cf05da103206bc56b061e0a742608abb0b0501260a2828b02fa33342f782350242012407688590386180c1ca81d106ba249c09a80f305962f74159861505da0bdc129858b02fe2d02024c14515a61cec1688049042e249c277840d061e225c64b80d6846f17bc0be8235199a13b4090846b028a0a2c42c81c303ba04cc0768237026a0744360830f16ba30ec5b18d2716b6342a187c4e10b02149c14e83f107ca2dca0e8c48d095a32740e84135999a249c16581ad05da04d211bc4ed03ba0d1c0ab8025167e0a4c61d82390f9904ce42c813d0266019a117c9dd10d6206c11b89c4842b204c4108c0b107505de49a87be82cb08540b1c94902c60c3a090c031038617bc0be8165067a097c2a38ccd043a085c493812106aa05dc3ba8893045d106e4d28a0914ba14bc11c430f861e117c61343b185a204e4024430f883610a41d88631061e10163128a30876310a44a483b10836309c3d782e70386101451789f510ee261448a84d3083e17841998a1a880b10a44a4841b184e2bcc2948405102d10a6562893a87ab189c4f243b192922b140e1841b127611bc579852908520ec41ea830f90320c3c31289f6876320bc4fa887707622612214c631085210163da8333080910a641c89fb132a0ec4442423782b208da20dc949017a309a202c6310c4e1012207c0210e21101626989a31432281a1eac98110e627c441583b182b208e2195c41f06550c2612e8a7d07bd0486270830880b720143c1871310b6016c0908b34867b151c19e43a78ad620141cc8124872f05f46644279838609e21a9c62b0647310c3f58a0719b224aa184c5ef02fa151c2c1851e84f305ec1ac83570e4e11a422d86230bea2d7417a85f502b218ac6218c3b0472281a099c2d115a2085c64f806d08b6125c39d8603157e12b42d785b70b8210bc44b831d07aa101c1f18133011a0de426485070296379c0d8425388d2103468f8d1c82cb17bc0be823506a6059412f41ef800200341a68862803b00741a641c581fa255a0ddc469021104960e283008213252c07ec1c301c903be249896b01f90396072853b0fee1c9a072c307076209d407289eb061103961838309092e0b4407283b104ea))) (q (ReplayFast.packedGroup 6 0x2413d4085893a0b5c026808502610336009800702e5030e6df89d4817f13146d740b387a21cc445140b188e20eaa055c3fb07fe0a4a04bcbbb0196320a048c3990ad61e0c1d38125137616bc24383e9020e064a045c0dd10f9021608981b70e29020e2b885bd0c0a18042d985bb0b7e180c305870d02ce37542c280590106006438381f303d206a453c40838b7e16cc302838303c61c6c1798097034e1932038c5cb0495019e0db829908f1018652e862514b101662e583f70c0e171a018c585040a3404114402f801206fa008c217053e04e403880310352063c02c806100220fd405580b30d4a249c2f6873b0b6e022c25b4011853e04e401882d10622085c017821d053e04e41b3802d03520164030819b043201c433b806700d2020c0088085084e358c16880d3162e12740488aed08ce10dc0588b610c3102c61b384370c1a15ac38e8cf9100e2842048c0691ac6087410b8d6108fe0a0c259873f052211bc0818b7c810b0b4409c821704320a7c038802f06ce00b40d4819b00b219dc0338069043a020c00880e701d202142b783110e7e119c004843719c50216168821704320a7c038802f06ce00b40d4819b00b219dc0338069043a04e40c780830022039c188849d05a20f7411a88e08023034c09c82d1011a005c30986090c1e126c24b847b1aae0c4411f8085001e00440738095091213ac2e3844b096d02165868bc105720dea041c13905a2034c1924067853e04e4042806181a61c5a02cc02f06ce063c0d48217043a0a7c09c82d104320fc4543812701660162018cda10062019c5508448806300c414f8bd08063368409382190012020c5c8402f82720a7c168821d042e00c418881270d6e2a84017403182720a7c048803117a20fc40338035006601845508dcb092612f2018c09102720a7c018829301622a1c059c63f03d902c6018818f035204e414f82d10432087410b80b107e22a1c093805986be249c5788035031a01641cb40b199c2338c2c88ce481571a9c543406782720a7c16883f100cd02460638009031a08640488069006200240558083889a020a055c3f11721024609c829f010b0b44033408381760214001832880e304e414f82d100720fb4033c7f5124d016605f86d3017e030a017c03500ca1d2420b4025924e0a02010c0b305da0a240e182b708d621640a280210016000401c8aa11be205cc012802f091215ac12482c2805f37c40328059007200cc0068001006e002468a86af04be15ac1a5841504920ebc3a8402580ca00e401b81630d5e1222010c14510b202cc17782ed05120adc010802502c629c42448067099e0fd4358802f0d5e163450680aa80cf12241f4806d005e08b412780aa804b008423580b305de0bb414481c3056e00244938463004a1b841f2840d0812203409980670bde13840794067868e10dc2a880cf0535009614480b308c60bbc493821d0042051442c846b05da070c15b8009004a12242c183f5050e0c742348495091a01546c38067086e05542a88147194e03ec61f406784b20682012c2890166118c1778927043a051442c846b03860adc00486130ad215ac267813508d20fc403382a901962f42010c14501660bbc17682890042184c30a8163193e02444934021828a02cc17782ed051205e45388bdd023a098c1338265016202d401284cf01960fb4260847d035a01b415a80210105009608e80b50166099c177817908d205141448a7117ba180413180cd15b202c41328071056e1c840e1885908d60bb400483e3081a2ca41ad86c9074606b42948739084a00940678238823b02cc177817908d205141448a7100e2216417681c3056e0b1c1f1840d0fe200bc06f8463098e231c45583a3090a1704682811c858f133c22d83ed098201b41cc802f0106375c06f4179828a216423580b305de0bb414481c3056e087449387f108c60e7c1f583ed07260e741f788971b0e116c23480550bce05e415484db1ae20d040ce81a0855300241a382a903ba0d6406742a9801232220bcc0090c02099c05880c1115210cc2fe864309b6051e21b80cf164d02ce14482b7028e227c15f81450596185430b8217055205e40598927050e1224048c7f101210a1e37082868553070c0048035001600dc0008033007202a46f884bb02e61c3c0c882a9196e1bca0bcc289056e31cc69f888902f10ade16282e705120afc0b28c2682971b0c0a542b38dea344a063cc3b052611ac06342a583720a7660380f4852730ec4d1846b18a509fe2a587a084fb088c336427989b2150c08d802a838f01140e3426997a62f5c2398b988297052c0e18172837b12442b581bd05c1096604e82d51419094e12e8c4f09ca0f5a0e8c5cb03a108fe15b891c84630efc43840cd906e32d406640a78006029a0e8c56f1a0d05562a88437195904861f4858c80fb15a40aa40639b9e2c9a024c00f000605ca004c1c300120124090807c8093002403e81d10e5a0b1a004c06308b60124004817d0bde150c572807d00c60194006846906b9012603e8009017a0124554877c80c708c4004807d1be235c403280630b1508c600480bd047d002603e82591be2094c55081450462118c56a8009000202bc03280630b1e00cc01a870b0f2a1d644b182f10ddd0966129885900fa08c400680090002002c02481730dfe11a457085510152) (q (ReplayFast.packedGroup 6 0x299c014820f14e502a60be850d0b9602a40dd880681530d9c0068a930b32172c2e4853f149a238c335865701522a0c0c380b906ee2a2a054c5c90b9e2d4411185cd13c600042e580cf04ee11741578211140a073413240318b5a18341ac825700622d32006c0a90a52003400081b501b70a7c08940b994e613c454440a981520dfc54c40a98b96172454c855114ee00e628a8a8a805f07c44f0400d801a061c53b400d801a2a240148a8b0b9617341ba831e801b172c2e485cd0b9e00e4541802f001900e6000861115a224e2017c0b9005e0ccc20580c6801b172c2e485cd0b9e02e401783350269000600080db14ed0006099800d04da00e41f9825d03f6183c30680a900020d6c18481df0d5d02a60d2826d033600e4099800d07e61bdc12e81d3018e183c2e585c90b9a18342e783d703de2d645828b4509e202a40ee41ef84da04cc006803907e61bdc06d81d3018e0da4588403981b6074c294803881b70034136813301b6063c54541d383a606440e9818f1531074e0fa8b1a801b00340c8818f03a62a2a006c1ef04da04cc2e585ad0b92183453b81a9034a094412e8301086e099c0068b4884a307bc13685cb0b9210dc53b81a916c107be0f7819103eb06a453b41ef8b5a16a428f8d1703a718342d6813304da0974180860f0b9617242e6818f030a2a7454c8a7304ae074c184834703ba2a220e9c257026609b412e8a8f0b9617240118ad7151229ec27885571491044e2e4895c815314f40894001834a063c0d48081000209b409985ad0b521844306868b04ba0f9462780130a3e07ec3638a0f057e1abc35d81f4807309b42e585ad0b5217245ff403786d22a4a006c0090b96002e0e28806800309b42e585cd0b9e002c01b8001001a00cc1a6825102e600e40e980a91561074e13685cd0b96183430781ef018e17240ee86230eb60cbc3a940a99602074c592403984a2173413685cb0c1a00dc2d68039097602a406381330dfe1c0437d8d270df1094630680a90c2209440ce819b153109c649689290af62492136c4691271099e2e4858514222dc2099c5c908b6309a06ec5c90b9e002406e80fd0afa04ca0b4c16d02d1099652687e90c3e0cfa131ca571a6d044660d8111126230ca0d5c1ab03520c52043c2d1010e372a12fc011055d05be0b7825f00c105be235816f13f5097e31589fa84b317c413c40a3917a028c49b4169852e00aa072c65d01ea026424e867305a2074469e8141078a05a41d94083892a020c072424f8c46240a116c5f5184e116c31583590012200c2fc40898b960222090c22d0b0a04841f4865f16ad019e6c8869d01c6019c3d9424b81360d3a121c543068108fe32280de8473189c0a542098c4a052a0aac1c308d625320a5c7a5144611ac3c5411198360a140e98cb281d7052c3d840a388d6055201dc1111252225c0a082d1092e118c466845b08d2278c5a880eb140a0a4c0518a1f0d820264392810f0076038456085cb0412293423b8d4d16cd044623184690222009c5a84111912e0504168849713c6028c04c8725021e038422d8469140a0a4c1e1841f0076044407886750cf21a443288da9137a343c4d5824282230b6c3f788e305c6299201dc03b07f20f441dd89bc8147278c44b814105a208e439d8275047e24a405180f5116e238c32d8a1f1b2204444338a64847f278c11c845b140a225c0a082d101d6287c6a88691047e1a844718c91041203846a1423f8e7609d43b140eb81d6044211cc45b140a107c44b8aa1047e24a417582e9081a10244de82931b521a3434b869d0ca608e413a8ad3010227ac3f8822b16760384121ca1f041211da11cc2e7047108fe11f8b5108d2009a11fc23f08c6278a11fc0a3047a0b6c11f8a1f1aa222dc346869704ea3644329869b134e27ac30f8843149a06e40388a5e847f0a9c16d889702820b4408880e1023e18a413a84028223125c088848708d20f0a11ccabd11c5028e44b8141092e1e3c00480a308a6278c45b8a1f140612d446483e301c218a416d89270625028e00480f50cc618dc32d8d910d3a08e411f814108c2281444b82d1092e1e3c16d82ef05da03c434d840d01c206dc4de810f02221e4424780a300ea02b450f8209153e297a11fc2890e7508e650288d313c5085e3f487e50af61fb20f9c04d1a79021604c808483db095c2fc41e99ada0c520f1c2ed194506fe2b686010db506f6121894c80a3177c19b8a08809f013c0288635018904be318812e834f18c451541a1879610420c6c36106c6004c13841898c4e27d20bcc6a304ae2aca0b3c009051a2a120aac6310185051e11188d8826b00242cf413380122142098c2cd04e50476007826c81ff13b407f411380122352083c3810185035e10c895f02ce22c202dc18900b61954476405b88be2414236846500b623d406185fb0a8a041c48886930bfe152c48780d71229016e4828465018611b4013885511ea0a8c57984b905fe225448885b70b6a016c3468b671b5234dc48782f911f5016e48c89050186107c34c8ceb13fa134c26b8907121e244c02d8dd5165a15a41a08258820f11b447a80c316ce09fc487410382060d943ec41038a5e14cc3ed4091812206f207dc495027d03ce0078a3c81d3172c33840e78bba107c6c940b382221e4403a80b281cb172c22b40dd8bea0024072827a819f) (ReplayFast.packedGroup 6 0x13c10c821d0132026c10b82d10272016c0b6819b030a20c4194405b8a8614940e586130ade14d2027c00b1122036c5a8402b921a023c322812301e6217a00dc1cf0d9d002e1ab817b0e4e188c005825700560e2400d85f50c56257413780e511ca1eb40ab839a801700ac66b800b0712006c2fa85690c562574027819504de026c24688e50ec60032027c5f50c56257403887ea805718ac01580e502ae0e2400d87ad11ca2cf432986df03da002c4958cd70712006c4ab80710fd629d4673402b99ae002c1c4801b045a1b6436b865d02021a64315892b044a362443e87eb02ae09e41478a5b009e1b9c196845b05a6281c195802a809f211433985f514c2305c16d873b12b9002e0058806805725ac37684970ad2136c0b480ef0026057c12c80910055013624a8194809721843e2404790f6003200dc0090211002e00580090389002e00580fd0096092402383b50035011e05680468037011c005804b0492126c07e82d7045a1b6435681df0036011c3688727101e02a2025c157009603f402381bf02ae006c023830706b208b436c86ad09f60cc40638461060e0d6411686d90d5a13d42d1865d038606f2025c1c304ae071411686d90d5a197405c4047838a335c11686d90d5a0d6400580fd12ae006c0968157076a092200dcb7b001717d44ae800b0c0a064a005c00b0922180c07e857303d6011c00d81f10c562802023c01b001612443018389047a071411686d90d7e1ab41ac80fd0ae613545368ab3065a055c109862f030e0b3c16c81e08037188c00580fd003612443018573039a18bc316805b030e069468d401b838a08b436c810100de031c5b385d70016124430183890cba1ab436b835901fa15cc11280f50132006c26a8a6d0c5e157c196841d162a061c16780a28037071411686d900de031c0808b67001612440f880fd0ae6180c2fa862f030e0b3c0518463128d002e0f88389038a08b436c81170ce6197436b8255075a03f40068047010a002c05b842309aa188c31787e701c603c423c82e507161a1433d400b8712071411686d90cba011c33980fd010a003400584550c561f2c0e28389045a1b6433980e301e20b6c07e845513da18bc0f0400b838a08b436c865d0712011c07a80990036040403780c7001a2b6c2768623138e0a3c05a800b01bd011e023862d08c6016a00dc0d30035011e0e2822d0db2040403780c7001a2b6c127401b80de031c0e2822d0dba186c1ac801b065a0dba00dc1c5045a1b64080806f018e003456d81f107121974356835901fa15cc02381570036056c559887d03e623fa023c10701fa071411686d9071201bc06381f1009a0a3c0fa804b0202003456d85730bea011c0a781af009e08cc14784ed01960e5c2a8404f836e003411e822d0db219cc0f9814a808f0714037828f01fa011c026804b06b215cc062804f0c2e05f40fdc197012d05f614781af02fa094c67141f5831e025a083c389047a07141ac81f5093a125424c810683eb03f403781f10ae630340e2822d0db20404063800d15b617d463f833903f907ce24c886306f9052e311814a83e317d44ae8601032703f40d2872682f30b4424e819281fb03f417a413b8906003207ec95701fa0d64004822d0db212041c440b78bae02da05cc44702f1002e22d800b06b2002405c84550386041a05cc5f5027237aa059c32f018d023613a808d13d62572046c08d05a22572046c0b300122944234895d01720232059c27500122574043c13b08d2100c39d849700d2049c08f80870166225a0f7c5bf0c0200241358b20834b15cc24a81a483d718d40c341e7973a11cc5f041038206031a0a3c7c90f52051c3cb41e1927e079c23581e083cf18c449e408590fa03d40ab808483c324fc31589408003000411841df800226ba0c9c001032507760008cd483a700044a1413f800204fa0e7c00114a906ee0008b2e836b00046e441a5800234a20cac0011581061e000861882d700042e3414d80021cda09ac32f076d03964ab800b026a04240e182d1005612742b782df0bea188c3158b5d184e2ce408683dd1a1a343c3d6892b0b7e01642fc80e50db1052e43687c718a2240a09ac00b00560b7c08481c30bea04d41a188150132236c2fc86d90cba188c3158b5d157a239209ac00b05be04241a441078bea18b443c8107169d04ce248800c810f00045608cd515a60b4439d814102d6021c20188ef109a003464c84cf01a60aca089c2c1082504260e181e6815b118c084405f80d6017a046c00105a20a7c569873b08b6125c64f825f011a07e461e822b0dd221343b280a5013e33540568574805300040a088a1059e15cc01481f30416013463083db154e06640a640fb83c208a206ec2d1021a16cc13f40db8af61a8a067c533018d02e6000871c815311840634039866614e4330403787fa031a018c333018d00a600080fa801b08240064023866a13e41c7400d8046003450f402388d608e459b400d8c46052a000c0db001a03640008bdd0225003653b802300522a6401885c9000229fc0068a930b321e32014c00d1526000453f80230b5a1844306819503162a0c53980091a0229ec0f581cf00522a7410287048053172c2e48595108620d406e88388047008c01c8a988047000453f800d0b96173454985990152031c01b8a8915160d1c011831f075a)))) (q (q (ReplayFast.packedGroup 6 0x25e408f8c991b96034c01f8013033a05cc066845900c1004e005825f05a20c4402d811f093a372c01f8c9901a611ac4bc8069004a02f46228317158a006c0c889890026087c030c0b1004d00fe24e8107007e0f1c0af401b893a0b44188805b1932034c08f8dcb027a0ed418b8061078e29e400d406180161274168831100b63264069811f017a117c034836304be016602c8bea80b7002c235814d004a0b44201405997ce11cc5cf40258016097c1688311062e07e41da8c4508d6071c0a683b1093a00242f58af301f206740c881a9046a2a14341802500b205846a583c704d10166032815b027604b4381402580160b4418b8af30322067407c831103f21d2401a802480af01240698c79048232e202ac0bd0015013e005827f0a9616d4584404d88d6002a024c1550015011e2538c9a807718943cf4039801e01240fb402f9aee1042014cbed02fe2f7a013c119004e00a40378ba2805305fc0f3402797ee05fc5f2402386c22f42010c62711ad002e462800b0c4a0312006c5290309002e613802118862574008849503862d4400580830ade02b40268091001a01c4168810d028234346878b6307ba16fc08381b90046159414e832d05b6066402c402385a209d40048086801b25742b7804d0122020c05681c316a2004462180b5001a002423480230052215a011c95d028a021405a80ad1886028c22d8026801b15bc0268091010602b424a801101ea196c6c88023017200a40238109026a2d8c399800c8053364421080e300ce016a011c01115d1002e01081c316a212544ae8c4301fa116c00580b500460244026813f0ad603940174023801602e45a8822510b203ca005c0fd16a2004401482d1009e002c0a08179015a03940488b630372022c55a829c8043070c4ae8c2710b2257461380770b4616845a880230022310c05b802102ae091c3318637034a10ea010cb5112ba008403084d716c601c4373854d00ae0152010c95d053e2d445d88aad0396185464f803900422874234803b00ab29a402a407796a22574613814500ee257405180b71886116c00880b908d202cc0734077844a088c048828b0109008e4ae8c270022310c05b80fd01aa01dc0e18b5101ca008c35a835080ef257442c8c26808f136c300814f008e0274100812502a201da027c1d3009d02360678184807f0b4401f4077821203a2011c335048e1ad43318637004501be5f8847317ed018e13581510391016e1588b6280ab02dc05a80db179a02b2028c16d1b56048c0064015801e004c27480150382081c25d83ef181100fe091818680431ac40938145007e0f9c1f681c304be015457e830b00a20084201405580d6185430b82c5060a054c1bd86810e7e2d8c02a8077001230b40ae8c38807f049c0f186bb11c20abc16d84a100b604d401f806301de0ab4087405b89420b6c09388e10262031401f8d650022118c0378c4280a311ac30282c504de2a8c35886bb02960fb4258846b0386118c5ae8051044600fa028c46b04be128404680a900b630c4125847502b2014407e408d838611ac12f84a10c4a018c62180b901e611d4028c1d1101a03c41c38b62804300240108b5c804f03bc17180270022014408b806f0942133c5ae808d020210d420f833f087203bc31281570d1a03cc6c8855f1b460aac38c84d101c206dc5b1815f0ad21b9c0ca8b2304860482037c05100de18945ae841f074a024421c80f30d1a1b946c8862105561c642bb81b701fd01de03b8062821f114c62141018c4a02e2010c2db002209bc0108b631aca0a9407740779aca00f4078401982fe31c46278c6e802311ac0e18b5d0022006404d80628033118c6214011813234f41da84970282097c26782d1021e006422d80108033038430085b300ee1bd400c811f109a0bb42858009020235a43f98b4a8023026469e84970282097c26783b508c607741e88017035e002414480f900422b4c18e846b00222f6a0d7c0991a7a125c0a0825f099e0ed40ee83d1002e1ba208ccbfb02322e9a0d2c46901650656099814f02bd031e1b680c683270dc4063418586e6031a0bfc369018d05f620080c682f711c4219416d88e20ea20b4c4711b0d05862388d60801b1214006415f890e00320adc3910019053e1cc800c829712b4006413589560032096c42f0019048e249800c822f1234006410988560032083c6030019017e2b5805e820318140f74033806608dc02a40ff96462d8a047c23b09d605aa046c2250446023a005c00b011903f60058a50807f002c01f40f38016099201dc00b00750146005805080c3002c03040f18016086a077c00b02fd0396005861e81b7002c5b240d580160582062c00b0f2502e60058a04816f002c4de40b580161fa2056c00b108502a600588468147002c5324091801624a2047c00b1135021600588e280b7002c3f6404f8016035459c8a5080730a7c15f402f96c634241998469018d004600581c3009e0864042805b14a20564613802f08d2031c19980ff0d6618dc45382170022023406a803b007209c202dc00b0f1a18940058c27005e016c50885771ae2150c0e1804f14c6002c2bd88e70446116c23480511412031c20f88d30d261a3434b861d0abe194c2aa8247026a055c49789c0810b002c421883f0af6211a037c00b1639016e0058a110aee35c426c85430386) (q (ReplayFast.packedGroup 6 0x1422f800900aa004c0e1801b000222ac007836103ee055c00e832d0166013c20889b3136a033c67b401d802601343ea8ac5018600140048055009210f433686930446186c465808d119d000e005804d158a030c22f80550039000606f8a6b1716002c00480a105fe16e4089845f121a013402a81c3000625e420882c5057a0ba405d800117de0c5c015825b101a00e200dc00b08be002c0268ac50186028402a801b0a96007600e80248037028401186930036186c0128027065a031a011c04d158a030c002843d08720cb4018841f004e27ba00dc04d00aa1a4c30d8405019e064a008c00b08be034c065801100aa006c011802709ca312a016c2230ade3284336402780160bfc2da80530916066c0b1402380160bfc2e880a1158a01340118027004a0cb40b8802d13ae27e464d402d8012004c0248ac50c4e211447289e50fd6056413e40278142008c01281710f46002c17f85d1158a0f5446980310d1a318c34c80be804b0024026801300922b1406187d5119e28a44fa83d3105d008e562804d00aa05f4061801d8c4a28c451589f70062098a00dc00b07f2004c0508ab90196002402685fb0a9606a40d58197062e29c40b1864b058a006c1f0812f0016004c0508ab907f206a40b18a71001217ec2a581ab0196065c3258317058a006c1f0804d08be12fc02a873f06c6034c00c801118f6068c56289f912de015a00dc1c3158a06ec00e401980360064008c01100090066005801b07f2004c0508ab901a6117c004804d00aa0bf462f86eb003231d40d481ab03460c5c6358c69058a075425f8b530419006600c8c6d09ca31ba00dc00b08be015457d8003189e0b1418b818f197d0026005800902ca36c40018aff0016006c0028db1002305f4008401b803600245c380cb1891006e004800b08da117c02a801303862b1445580d30045004631380078026012456289e501361faa002c0110026012456280c301361f52001c0050006133400980490852026c5a387d4800b000c03f84cd08320f9406880d91711000e026800b002610444bc800303420f241e683bd000a100c021860b059e0c5438f81d915ee1464035805f017a057c00382ff0b6a006c282814903362ef200dc00b05fe17a400981c3158a029c22c85970176060c009819f02063212003c00b017a070c56285fb0a9606ec0538459004a023a002c00b0822000c0d083c910960ef41e68979002600242f58af3000a059c626802715ee0c5400d8d7309fa08544dd816b1af6001c04a80ec80370c540098ac5014e116407685070035009e00580130822000c1e4800502ce313457985eb00120ef41e681a112f201ac1f383e902a614640038191012d001e00981c3158a006c28084fd022202242fe80068037004c0e18ac5014e11642cb8dc10bfa0444003400580162bcc00481fa8007002c4bc84110026000c03d841900d6001418b840303522bca002c2cf0499000e00580bd0016000c4bc801b000a17ac2018615030202040f44005800a006e4bc84110026185c1df813314e2100c0b4871f001209a2002c9790822004c002861502c60f04201871f00121464134815e800b002c0508411009e0bfc294800312f20f7c0c0838507c60174040873d04420bec0048005029e018c00d81ad022209840ba892112b605ac08480df013200b40138176805b01245628809103a2ba441140278c4a0a5441c400780761e72002c2fb00120c5c11080a1000a06d4003800b00120bfc00dc18b012d001e00580a105fe004c0d681111242037c04c80070c4e006c414400780922b1440488b7103900162e08327016203ec1224003801625e4208801303862b141e783d1114a01d40178d1900d614640af8d1304d23134004840f0e22017c0028003000e060c11d804f036213ac2fd816b004b117c0bd400f83862b14002800f015d007e0ac883911061ffa00dc00b158a030c0248799105e026c05e854f105600c437140138272004a00bc5db0bba05ba00ac22504462272009c01300360134208800b05a20c5c00d80150336004c0f2804d002e009422f81c300120c440fc8ac5017a04f410c819d04be0ca417f809f0b6e16d400f875d06061d94022807d012603240148be8803f070c3098123020a007c075848b004e1c1428180cd00a1007e5628d8d115a1a2402c401780160b4418b8013002a079400d819b062207e456280bd0432067457982ff0b6a17a401280170d122f4200bcbd101d609741b18a1506f2011439f401585a20c5c10c800b00260b44188831703f2007c00b807901a61c9408a810b0a6202f40d48613024600d40368af3005a1cfc3b281ff008a00541134053801604dc17f401f8016006c56280bd003e152c4cf803f83ee087c08e401f8016097c22f803f0036004c0268411017a0b441888317003e03dc562834700a62f4419083af175a30440958b7680a7002c12f845f009a03dc00483290182014c5c982fd00b61a545ba405b8c82159c0948b8e80a7012417e8be316f22edc5f28baf098a18e40958159045d00fe00d801305a20c4418b801f004b002c00182d10622117c05280df161a0594322401f801601cc0298003000e007c05e802500122f4422f8360804b002c22f823e803711b40054013801611b400583b5188a127416883170622070c562846b0762097c06e805b00d2) (ReplayFast.packedGroup 4 0x3405980310022189c0078a4e802318c4001400f8016002400980490a96013c02987c3135a22e40ab8cda801b2b14026893a80032b14026893b0016000c22f80130002003417f85d1001e18c43e580470fd5003e00580030002003417f85d108be0024024866d044618c44728047118100360058009009214a42a5800d013619b435a85a3044613dc010400d8016152c294845f158a015400986310fbe003c02540018016000c050845f00122b1402a80130092070c00680010a52152c3cd800f087a34dc0258241028d003e349868d0bfe186c34c800f083e17840c2844302fa2172007c7cb09e61f22000c1570092005c120843d00021a4c007861b0022031a00bc00b08be002402a8019036206345e8400d8016012445386930c361a3400180a108be002402a801b0b3a174400b82ff04fe00340be801f149d003e00480550026037c00781f68037002c02488a70d1a1a64001845f003618c40b8401b883e1112000c00b0182032c22f800900aa2b140d881f70002063410f80288007002c050845f00122b1402680550026012400280c30faa000c2a5827f0ba2006c0088023087a1a3434c80250cda055c01f40258012013402485a50446111445f402380aa004c0e18ac5065a05fc01483a11719006e00580a10006152c0268ac50186))) (q (ReplayFast.packedGroup 3 0x76a006cd37001a1a4a007c04d00aa18c4518400d8c3617fc279808d02fa28aa003c00b0006117c00480550092239452d8a4f140e088c2f1803109fd000e0058009002601242a5827f0b6a000c1968007001a1fac472802d137d0036005845f00aa000c272854b000203440268631000a28c40678c7c800f002c02a8003065a152c00080d900122b141d68d8d03ee055c00380370c620072003c04d075a104400080d101b228ec00380ab1715000e005827f0b6a16e406b854b0002036422f8009009a01540098049023a014c00786c30916055c05981b30c2a010418682bb002a19b429640018016117c0018001065a) (q (ReplayFast.packedGroup 2 0x152c06b80010286004c019800301a2117c004804d0092003431380050faa233c41786eb044600f419f89b502ae046a006c04d0311001e005845f009a001c0eb80070006107c3138009009a015402480051452233c517843911061a32003c6250007002c22f804d0006001c0078011001a00c40d34011809a) (ReplayFast.packedGroup 1 0x2080c005400180160a84005846d009a2b1449d80030c4a002c003827f0b6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22274 : (runProg 6 (evenMask 217) (s22274,get4 s22274 0) p22274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h8 h15 h23 h64 h76 h84 h108 h120 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u39 := (R u7 (R u3 Z313 3) 7)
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
  have u128 := (R u64 Z3264 64)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s22274 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5221 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1171 71),(R Z5811 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,Z6887,Z2047,Z2047⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z370 71),(R Z5407 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5988 u4 4),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2336,(R Z7185 u11 11),Z2336,Z2336⟩,Z3653⟩,⟨⟨Z680,(R Z5548 u120 120),Z680,Z680⟩,⟨Z1614,Z6370,Z1614,Z1614⟩,Z2602,Z4240⟩,⟨⟨Z961,Z5688,Z961,Z961⟩,⟨(R u108 Z1862 108),(R Z6728 u4 4),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2863,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5283,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1235,(R (R Z5836 u120 120) u127 127),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6936,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u76 Z469 76),Z5433,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1438 84),Z6032,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,Z7318,Z2401,Z2401⟩,Z3737⟩,⟨⟨(R u71 Z746 71),(R Z5580 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z6456,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2662,(R u3 Z4377 3)⟩,⟨⟨(R u84 Z1011 84),(R Z5705 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1914,(R Z6773 u4 4),Z1914,Z1914⟩,(R u57 Z2945 57),Z4947⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),(R Z5309 u127 127),(R (R (R Z269 u2 2) u5 5) u8 8),(R (R (R Z269 u2 2) u5 5) u8 8)⟩,⟨Z1302,(R Z5854 u120 120),Z1302,Z1302⟩,⟨Z2189,Z7000,Z2189,Z2189⟩,Z3376⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5478 u120 120),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1498,(R (R Z6184 u11 11) u19 19),Z1498,Z1498⟩,⟨(R Z2453 u127 127),(R Z7596 u19 19),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3805⟩,⟨⟨Z800,Z5623,Z800,Z800⟩,⟨Z1754,(R Z6544 u35 35),Z1754,Z1754⟩,Z2694,Z4492⟩,⟨⟨Z1067,(R Z5752 u127 127),Z1067,Z1067⟩,⟨Z1953,(R (R Z6817 u4 4) u19 19),Z1953,Z1953⟩,(R u121 Z2961 121),(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5349 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1378,(R (R Z5870 u120 120) u127 127),Z1378,Z1378⟩,⟨(R u108 Z2279 108),Z7073,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3568⟩,⟨⟨Z599,(R Z5505 u127 127),Z599,Z599⟩,⟨Z1560,Z6256,Z1560,Z1560⟩,⟨(R u121 Z2544 121),(R Z7749 u35 35),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3868⟩,⟨⟨Z899,(R (R Z5651 u120 120) u127 127),Z899,Z899⟩,⟨(R Z1815 u67 67),(R Z6646 u35 35),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2767,Z4616⟩,⟨⟨Z1107,Z5784,Z1107,Z1107⟩,⟨Z1976,(R Z6857 u4 4),Z1976,Z1976⟩,(R u57 Z3032 57),(R Z5050 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5234 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,(R Z5816 u127 127),Z1182,Z1182⟩,⟨Z2061,(R Z6894 u35 35),Z2061,Z2061⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z421 65),Z5413,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1425 84),(R Z5998 u4 4),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2346,(R Z7249 u11 11),Z2346,Z2346⟩,Z3675⟩,⟨⟨Z689,Z5562,Z689,Z689⟩,⟨Z1635,Z6400,Z1635,Z1635⟩,Z2611,(R Z4304 u120 120)⟩,⟨⟨(R u84 Z999 84),Z5693,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u39 39),(R (R Z6741 u4 4) u35 35),(R (R (R Z1893 u5 5) u33 33) u39 39),(R (R (R Z1893 u5 5) u33 33) u39 39)⟩,(R Z2874 u120 120),Z4716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5292,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1265 121),(R Z5840 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2119 121),Z6949,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u76 Z479 76),(R Z5442 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1461,Z6048,Z1461,Z1461⟩,⟨Z2413,Z7361,Z2413,Z2413⟩,Z3763⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5584 u120 120),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R u65 Z1704 65),Z6472,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2666,(R u3 Z4393 3)⟩,⟨⟨(R u84 Z1015 84),Z5715,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1922,(R Z6778 u4 4),Z1922,Z1922⟩,(R u121 Z2949 121),Z4957⟩⟩,⟨⟨⟨Z291,Z5316,Z291,Z291⟩,⟨(R (R Z1314 u30 30) u58 58),Z5858,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2220 108),(R Z7043 u11 11),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3472⟩,⟨⟨(R u76 Z580 76),(R Z5487 u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1535 126),(R Z6200 u11 11),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2489,Z7649,Z2489,Z2489⟩,Z3833⟩,⟨⟨(R u65 Z840 65),(R Z5635 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,Z6562,Z1760,Z1760⟩,Z2706,Z4524⟩,⟨⟨Z1074,(R Z5765 u120 120),Z1074,Z1074⟩,⟨Z1961,(R (R Z6832 u4 4) u35 35),Z1961,Z1961⟩,(R u126 (R u121 Z2992 121) 126),Z5023⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5379 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1388,(R Z5956 u4 4),Z1388,Z1388⟩,⟨(R u108 (R u76 Z2286 76) 108),Z7085,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3582⟩,⟨⟨Z632,Z5512,Z632,Z632⟩,⟨Z1581,Z6284,Z1581,Z1581⟩,⟨(R u121 Z2551 121),Z7756,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3883⟩,⟨⟨(R u84 Z904 84),(R Z5660 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1830,Z6672,Z1830,Z1830⟩,(R u126 Z2803 126),(R Z4640 u120 120)⟩,⟨⟨Z1123,Z5789,Z1123,Z1123⟩,⟨(R u71 Z2013 71),(R (R Z6864 u4 4) u35 35),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3047 121),(R Z5054 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5246 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5822 u127 127),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R Z2077 u120 120),Z6918,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z428 65),(R Z5417 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1429 84),(R Z6008 u4 4),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2382 126),(R Z7267 u11 11),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3710⟩,⟨⟨Z702,Z5567,Z702,Z702⟩,⟨(R Z1655 u128 128),(R Z6418 u19 19),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R Z2635 u19 19),Z4320⟩,⟨⟨(R u84 Z1003 84),(R Z5697 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1899,(R (R (R Z6757 u4 4) u11 11) u35 35),Z1899,Z1899⟩,Z2884,(R (R Z4728 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z5297 u127 127),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u121 Z1274 121),(R Z5846 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z6974,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u76 Z522 76),Z5447,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6070,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2432,Z7503,Z2432,Z2432⟩,Z3780⟩,⟨⟨Z788,Z5596,Z788,Z788⟩,⟨Z1724,Z6492,Z1724,Z1724⟩,Z2671,Z4416⟩,⟨⟨(R u84 Z1020 84),(R Z5731 u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1928,(R (R Z6786 u4 4) u35 35),Z1928,Z1928⟩,(R u121 Z2953 121),Z4971⟩⟩,⟨⟨⟨Z295,(R Z5326 u127 127),Z295,Z295⟩,⟨Z1339,(R Z5862 u127 127),Z1339,Z1339⟩,⟨Z2241,Z7058,Z2241,Z2241⟩,Z3531⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5493 u127 127),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u126 Z1542 126),(R Z6224 u11 11),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2507,(R Z7671 u35 35),Z2507,Z2507⟩,Z3840⟩,⟨⟨(R u65 Z854 65),(R Z5640 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,Z6584,Z1764,Z1764⟩,(R Z2713 u120 120),Z4548⟩,⟨⟨Z1079,Z5770,Z1079,Z1079⟩,⟨Z1966,(R (R Z6841 u4 4) u35 35),Z1966,Z1966⟩,Z3018,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5395,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1392,(R Z5972 u4 4),Z1392,Z1392⟩,⟨Z2295,Z7132,Z2295,Z2295⟩,Z3589⟩,⟨⟨Z649,(R Z5518 u120 120),Z649,Z649⟩,⟨Z1600,Z6304,Z1600,Z1600⟩,⟨Z2576,Z7768,Z2576,Z2576⟩,(R Z4120 u127 127)⟩,⟨⟨Z909,Z5670,Z909,Z909⟩,⟨(R (R (R Z1843 u4 4) u35 35) u44 44),Z6710,(R (R (R Z1843 u4 4) u35 35) u44 44),(R (R (R Z1843 u4 4) u35 35) u44 44)⟩,(R u126 Z2816 126),Z4660⟩,⟨⟨Z1127,Z5797,Z1127,Z1127⟩,⟨(R u71 Z2021 71),(R Z6869 u4 4),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3060 121),Z5203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z5274 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1219 84),(R Z5832 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2081 u120 120),Z6924,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z440,(R Z5428 u120 120),Z440,Z440⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6022 u4 4),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u126 Z2391 126),Z7298,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3716⟩,⟨⟨(R u71 Z739 71),(R Z5571 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),(R Z6440 u19 19),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2656,Z4364⟩,⟨⟨(R u84 Z1007 84),(R Z5701 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1905,(R Z6769 u4 4),Z1905,Z1905⟩,Z2897,Z4930⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5304 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5850 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6995,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3320⟩,⟨⟨Z538,(R Z5463 u127 127),Z538,Z538⟩,⟨Z1487,Z6112,Z1487,Z1487⟩,⟨Z2449,(R Z7539 u35 35),Z2449,Z2449⟩,Z3786⟩,⟨⟨(R u76 Z796 76),Z5615,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1743,Z6512,Z1743,Z1743⟩,Z2678,(R Z4460 u120 120)⟩,⟨⟨Z1032,Z5741,Z1032,Z1032⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6806 u4 4) u19 19),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2957 121),Z4993⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5337 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1368,(R Z5866 u120 120),Z1368,Z1368⟩,⟨(R u108 Z2274 108),Z7067,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3548⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5499,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1547,Z6240,Z1547,Z1547⟩,⟨(R u121 Z2535 121),Z7739,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3859⟩,⟨⟨Z882,(R Z5647 u120 120),Z882,Z882⟩,⟨Z1805,Z6610,Z1805,Z1805⟩,(R (R Z2740 u54 54) u61 61),Z4584⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5777,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1972,(R Z6846 u4 4),Z1972,Z1972⟩,(R u57 Z3022 57),Z5042⟩⟩,⟨⟨⟨(R u71 Z366 71),Z5401,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1398,(R (R Z5980 u4 4) u19 19),Z1398,Z1398⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7145 u35 35),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3595⟩,⟨⟨Z653,Z5534,Z653,Z653⟩,⟨(R Z1604 u127 127),Z6348,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7832 u35 35),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4216⟩,⟨⟨(R u84 Z948 84),(R Z5679 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1848,(R Z6723 u4 4),Z1848,Z1848⟩,Z2826,Z4676⟩,⟨⟨(R u71 Z1163 71),(R Z5804 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R Z6877 u4 4),Z2030,Z2030⟩,(R (R Z3095 u44 44) u58 58),Z5212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5222,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1172 71),Z5812,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6888 u19 19),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z386,Z5408,Z386,Z386⟩,⟨Z1421,(R Z5990 u4 4),Z1421,Z1421⟩,⟨Z2342,(R (R Z7217 u11 11) u19 19),Z2342,Z2342⟩,Z3656⟩,⟨⟨Z683,(R Z5550 u127 127),Z683,Z683⟩,⟨Z1623,Z6380,Z1623,Z1623⟩,Z2607,Z4248⟩,⟨⟨(R Z969 u67 67),Z5689,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1867,(R Z6736 u4 4),Z1867,Z1867⟩,Z2864,Z4704⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5284 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1239 57),(R Z5837 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z6937,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z473,Z5435,Z473,Z473⟩,⟨(R u76 Z1439 76),(R Z6036 u11 11),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2402,(R Z7320 u19 19),Z2402,Z2402⟩,Z3738⟩,⟨⟨(R u71 Z748 71),(R Z5581 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z6460,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2663,Z4380⟩,⟨⟨(R u84 Z1012 84),(R (R Z5706 u120 120) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1919,(R Z6774 u4 4),Z1919,Z1919⟩,(R u57 Z2946 57),Z4948⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),(R Z5310 u120 120),(R (R (R Z270 u2 2) u5 5) u8 8),(R (R (R Z270 u2 2) u5 5) u8 8)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5855,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2210 u35 35) u44 44),Z7001,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3415⟩,⟨⟨(R u76 Z577 76),Z5479,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1499,(R Z6188 u11 11),Z1499,Z1499⟩,⟨Z2454,Z7633,Z2454,Z2454⟩,Z3806⟩,⟨⟨(R u76 Z801 76),Z5625,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1755,Z6548,Z1755,Z1755⟩,(R u84 Z2696 84),Z4496⟩,⟨⟨Z1070,(R Z5758 u120 120),Z1070,Z1070⟩,⟨Z1954,(R (R Z6822 u4 4) u35 35),Z1954,Z1954⟩,(R u121 Z2962 121),(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5351 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1379,(R Z5871 u127 127),Z1379,Z1379⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7074,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3569⟩,⟨⟨Z609,(R Z5506 u120 120),Z609,Z609⟩,⟨Z1566,Z6260,Z1566,Z1566⟩,⟨(R u121 Z2547 121),(R Z7752 u35 35),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3875⟩,⟨⟨(R u84 Z901 84),(R Z5652 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1816 u67 67),(R Z6652 u35 35),(R Z1816 u67 67),(R Z1816 u67 67)⟩,Z2769,Z4624⟩,⟨⟨Z1108,(R Z5786 u120 120),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z6858 u4 4),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3033 57),(R Z5051 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5239,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1197,Z5817,Z1197,Z1197⟩,⟨Z2067,Z6900,Z2067,Z2067⟩,(R u126 Z3199 126)⟩,⟨⟨(R u65 Z422 65),(R Z5414 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1426 76),(R (R Z6002 u4 4) u35 35),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2347,(R Z7252 u11 11),Z2347,Z2347⟩,Z3696⟩,⟨⟨Z699,Z5564,Z699,Z699⟩,⟨Z1637,(R Z6404 u19 19),Z1637,Z1637⟩,Z2612,Z4308⟩,⟨⟨(R u84 Z1000 84),Z5694,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u39 39),(R Z6743 u4 4),(R (R (R Z1894 u5 5) u33 33) u39 39),(R (R (R Z1894 u5 5) u33 33) u39 39)⟩,(R (R Z2875 u120 120) u127 127),(R Z4720 u127 127)⟩⟩,⟨⟨⟨Z87,Z5293,Z87,Z87⟩,⟨(R u121 Z1268 121),(R Z5842 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),Z6951,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u76 Z480 76),Z5444,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6056,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2428,Z7450,Z2428,Z2428⟩,Z3775⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R (R Z5585 u120 120) u127 127),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1706,Z6476,Z1706,Z1706⟩,Z2667,Z4396⟩,⟨⟨(R u84 Z1016 84),Z5723,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1923,(R Z6781 u4 4),Z1923,Z1923⟩,(R u121 Z2950 121),(R Z4963 u120 120)⟩⟩,⟨⟨⟨Z292,Z5317,Z292,Z292⟩,⟨Z1322,(R Z5859 u127 127),Z1322,Z1322⟩,⟨(R u108 Z2221 108),(R (R Z7046 u11 11) u35 35),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3517⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5489,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u126 Z1536 126),(R (R Z6208 u11 11) u35 35),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 Z2491 108),Z7650,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3835⟩,⟨⟨(R u65 Z843 65),Z5636,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,Z6568,Z1761,Z1761⟩,(R u84 Z2707 84),Z4528⟩,⟨⟨Z1075,Z5766,Z1075,Z1075⟩,⟨Z1962,(R Z6834 u4 4),Z1962,Z1962⟩,(R u126 (R u121 Z2996 121) 126),(R Z5026 u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5380,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,(R Z5960 u4 4),Z1389,Z1389⟩,⟨(R u108 (R u76 Z2287 76) 108),Z7118,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3583⟩,⟨⟨Z635,Z5513,Z635,Z635⟩,⟨Z1582,Z6288,Z1582,Z1582⟩,⟨Z2556,Z7757,Z2556,Z2556⟩,(R u3 Z3966 3)⟩,⟨⟨(R u84 Z905 84),Z5661,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1839 u35 35) u44 44),Z6688,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,(R u126 Z2806 126),Z4644⟩,⟨⟨Z1124,(R Z5793 u120 120),Z1124,Z1124⟩,⟨(R u71 Z2016 71),(R (R Z6866 u4 4) u35 35),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3048 121),(R (R Z5055 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5256,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1209 84),Z5828,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2078,(R Z6919 u19 19),Z2078,Z2078⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z430 65),Z5423,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1431 84),(R Z6010 u4 4),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2384 126),Z7293,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3712⟩,⟨⟨Z703,Z5568,Z703,Z703⟩,⟨(R Z1656 u128 128),(R (R Z6424 u19 19) u35 35),(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2646,Z4340⟩,⟨⟨(R u84 Z1004 84),Z5698,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1900,(R (R Z6759 u4 4) u11 11),Z1900,Z1900⟩,Z2885,(R (R u3 Z4729 3) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5299,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5847 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2131,Z6982,Z2131,Z2131⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u76 Z525 76),Z5456,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1475,Z6100,Z1475,Z1475⟩,⟨Z2438,Z7512,Z2438,Z2438⟩,Z3782⟩,⟨⟨(R u76 Z790 76),(R Z5605 u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1726,Z6496,Z1726,Z1726⟩,Z2672,(R u3 Z4453 3)⟩,⟨⟨(R u84 Z1021 84),Z5733,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1931,(R Z6787 u4 4),Z1931,Z1931⟩,(R u121 Z2954 121),Z4975⟩⟩,⟨⟨⟨Z296,Z5332,Z296,Z296⟩,⟨Z1340,(R Z5863 u120 120),Z1340,Z1340⟩,⟨(R u108 Z2269 108),Z7059,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3545⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z5495,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u126 Z1544 126),(R Z6228 u11 11),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2509 57),(R Z7672 u35 35),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3841⟩,⟨⟨(R u65 Z856 65),Z5641,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,Z6592,Z1794,Z1794⟩,Z2719,(R Z4552 u127 127)⟩,⟨⟨Z1082,(R Z5771 u120 120),Z1082,Z1082⟩,⟨Z1968,(R Z6842 u4 4),Z1968,Z1968⟩,(R u57 Z3019 57),Z5036⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5398,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R Z5974 u4 4),Z1393,Z1393⟩,⟨Z2310,Z7134,Z2310,Z2310⟩,Z3591⟩,⟨⟨Z650,(R Z5520 u127 127),Z650,Z650⟩,⟨(R Z1601 u127 127),Z6316,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7798 u35 35),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z4200⟩,⟨⟨Z915,(R Z5671 u127 127),Z915,Z915⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z6713 u4 4),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,(R u126 Z2818 126),(R Z4664 u120 120)⟩,⟨⟨Z1128,Z5798,Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R Z6871 u4 4),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3069 u127 127),Z5204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5275,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1222,Z5833,Z1222,Z1222⟩,⟨(R Z2082 u120 120),(R Z6925 u35 35),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u64 Z3220 64)⟩,⟨⟨Z459,Z5429,Z459,Z459⟩,⟨(R u84 Z1435 84),(R Z6024 u4 4),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2393 126),Z7299,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3722⟩,⟨⟨(R u71 Z740 71),Z5573,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R Z6442 u19 19),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658,(R Z4368 u127 127)⟩,⟨⟨(R u84 Z1008 84),(R Z5702 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1908,(R Z6770 u4 4),Z1908,Z1908⟩,(R u57 Z2939 57),Z4932⟩⟩,⟨⟨⟨Z247,Z5305,Z247,Z247⟩,⟨Z1282,(R (R Z5851 u120 120) u127 127),Z1282,Z1282⟩,⟨(R (R Z2161 u46 46) u58 58),Z6996,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3337⟩,⟨⟨(R Z545 u67 67),(R Z5470 u120 120),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1495,(R Z6172 u11 11),Z1495,Z1495⟩,⟨(R Z2450 u127 127),(R Z7550 u35 35),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3787⟩,⟨⟨(R u76 Z797 76),(R Z5616 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1744,Z6524,Z1744,Z1744⟩,Z2680,Z4464⟩,⟨⟨(R (R (R Z1046 u5 5) u17 17) u23 23),Z5748,(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6808 u4 4) u19 19),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2958 121),Z4997⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5341,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,(R (R Z5867 u120 120) u127 127),Z1372,Z1372⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7068,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3563⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5502 u127 127),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1553,(R Z6244 u19 19),Z1553,Z1553⟩,⟨(R u121 Z2538 121),Z7742,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3861⟩,⟨⟨(R u84 Z891 84),Z5648,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1808,(R Z6634 u35 35),Z1808,Z1808⟩,(R (R Z2741 u54 54) u61 61),(R Z4588 u127 127)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5780 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1973,(R Z6847 u4 4),Z1973,Z1973⟩,(R u57 Z3029 57),(R Z5044 u120 120)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z5402 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1401,(R Z5982 u4 4),Z1401,Z1401⟩,⟨Z2325,(R Z7155 u35 35),Z2325,Z2325⟩,Z3608⟩,⟨⟨Z654,Z5535,Z654,Z654⟩,⟨(R Z1605 u127 127),Z6356,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7841,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4220⟩,⟨⟨(R u84 Z950 84),Z5680,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1851,(R (R Z6724 u4 4) u35 35),Z1851,Z1851⟩,Z2827,(R Z4684 u120 120)⟩,⟨⟨(R u71 Z1165 71),(R Z5808 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R Z6881 u4 4),Z2041,Z2041⟩,(R u108 Z3105 108),Z5214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5227,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1174 71),(R Z5814 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6891,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u65 Z415 65),(R Z5409 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1422 84),(R Z5992 u4 4),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2344,(R (R Z7225 u11 11) u19 19),Z2344,Z2344⟩,Z3663⟩,⟨⟨Z685,Z5552,Z685,Z685⟩,⟨Z1633,Z6382,Z1633,Z1633⟩,Z2608,(R Z4252 u127 127)⟩,⟨⟨(R u84 Z997 84),(R Z5690 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1871,(R Z6737 u4 4),Z1871,Z1871⟩,(R (R Z2872 u120 120) u127 127),(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5288,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1242 57),Z5838,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),Z6938,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u76 Z477 76),Z5439,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6040,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2404,Z7359,Z2404,Z2404⟩,Z3739⟩,⟨⟨(R u71 Z749 71),Z5582,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z6462,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2664,(R u3 Z4389 3)⟩,⟨⟨(R u84 Z1013 84),(R Z5707 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1920,(R Z6776 u4 4),Z1920,Z1920⟩,(R u57 Z2947 57),Z4952⟩⟩,⟨⟨⟨Z288,(R (R Z5311 u120 120) u127 127),Z288,Z288⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5856 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R (R Z2213 u11 11) u35 35) u44 44),(R Z7017 u35 35),(R (R (R Z2213 u11 11) u35 35) u44 44),(R (R (R Z2213 u11 11) u35 35) u44 44)⟩,Z3470⟩,⟨⟨(R u76 Z578 76),(R Z5480 u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1530 126),(R Z6192 u11 11),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2463,Z7634,Z2463,Z2463⟩,Z3823⟩,⟨⟨(R u76 Z803 76),(R Z5631 u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1757,Z6550,Z1757,Z1757⟩,(R u84 Z2701 84),(R Z4504 u120 120)⟩,⟨⟨Z1072,Z5759,Z1072,Z1072⟩,⟨Z1957,(R Z6824 u4 4),Z1957,Z1957⟩,(R u121 Z2963 121),(R Z5018 u120 120)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5370 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,(R (R Z5872 u120 120) u127 127),Z1384,Z1384⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7075 u35 35),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3570⟩,⟨⟨Z629,(R (R Z5507 u120 120) u127 127),Z629,Z629⟩,⟨(R (R Z1578 u15 15) u23 23),Z6272,(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R u121 Z2548 121),(R Z7753 u35 35),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3880⟩,⟨⟨(R u84 Z902 84),Z5657,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1817 u67 67),Z6656,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2770,(R u3 Z4633 3)⟩,⟨⟨Z1114,(R (R Z5787 u120 120) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R Z6860 u4 4),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3034 57),Z5052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5243,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5819,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2071,(R Z6901 u11 11),Z2071,Z2071⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z424 65),(R Z5415 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,(R (R Z6004 u4 4) u35 35),Z1427,Z1427⟩,⟨(R u126 Z2377 126),(R Z7256 u11 11),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3707⟩,⟨⟨Z700,(R Z5565 u127 127),Z700,Z700⟩,⟨Z1640,(R Z6408 u19 19),Z1640,Z1640⟩,Z2613,(R Z4312 u127 127)⟩,⟨⟨(R u84 Z1001 84),(R Z5695 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u39 39),(R Z6746 u4 4),(R (R (R Z1897 u5 5) u33 33) u39 39),(R (R (R Z1897 u5 5) u33 33) u39 39)⟩,(R (R Z2876 u120 120) u127 127),(R (R u3 Z4721 3) u120 120)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5294,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u121 Z1270 121),Z5843,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6972,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u76 Z482 76),Z5445,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6060,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2429,Z7451,Z2429,Z2429⟩,Z3776⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z5586 u127 127),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1712,Z6484,Z1712,Z1712⟩,Z2668,(R u3 Z4405 3)⟩,⟨⟨(R u84 Z1017 84),(R Z5724 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,(R Z6783 u4 4),Z1924,Z1924⟩,(R u121 Z2951 121),(R Z4965 u127 127)⟩⟩,⟨⟨⟨Z293,Z5323,Z293,Z293⟩,⟨Z1336,(R Z5860 u120 120),Z1336,Z1336⟩,⟨(R u108 Z2222 108),Z7054,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3527⟩,⟨⟨(R u76 Z583 76),Z5490,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1539 126),(R Z6212 u11 11),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2498 108),Z7651,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3837⟩,⟨⟨(R u65 Z845 65),(R Z5637 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R Z6576 u35 35),Z1762,Z1762⟩,(R u84 Z2708 84),Z4532⟩,⟨⟨Z1076,Z5768,Z1076,Z1076⟩,⟨Z1963,(R Z6838 u4 4),Z1963,Z1963⟩,(R u126 (R u121 Z2997 121) 126),Z5027⟩⟩,⟨⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5381 u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1390,(R (R Z5964 u4 4) u11 11),Z1390,Z1390⟩,⟨(R u108 (R u76 Z2288 76) 108),Z7129,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3586⟩,⟨⟨Z646,Z5514,Z646,Z646⟩,⟨Z1584,Z6292,Z1584,Z1584⟩,⟨Z2560,Z7762,Z2560,Z2560⟩,Z4096⟩,⟨⟨(R u84 Z906 84),(R Z5662 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1840 u4 4) u35 35) u44 44),Z6704,(R (R (R Z1840 u4 4) u35 35) u44 44),(R (R (R Z1840 u4 4) u35 35) u44 44)⟩,(R u126 Z2807 126),(R Z4648 u127 127)⟩,⟨⟨Z1125,Z5794,Z1125,Z1125⟩,⟨(R u71 Z2018 71),(R (R Z6867 u4 4) u35 35),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3058 121),(R Z5056 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5261,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1210,(R Z5829 u120 120),Z1210,Z1210⟩,⟨(R Z2079 u120 120),Z6922,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z431 65),Z5424,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1432 76),(R Z6012 u4 4),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u126 Z2388 126),(R Z7294 u19 19),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3713⟩,⟨⟨Z704,(R Z5569 u120 120),Z704,Z704⟩,⟨(R Z1657 u128 128),(R Z6428 u19 19),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2649,Z4344⟩,⟨⟨(R u84 Z1005 84),(R Z5699 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1902,(R (R Z6761 u4 4) u11 11),Z1902,Z1902⟩,Z2888,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5300 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),Z5848,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z6991,Z2136,Z2136⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u76 Z529 76),(R Z5461 u120 120),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1484,(R Z6104 u11 11),Z1484,Z1484⟩,⟨Z2440,Z7521,Z2440,Z2440⟩,Z3783⟩,⟨⟨Z794,Z5606,Z794,Z794⟩,⟨Z1729,Z6500,Z1729,Z1729⟩,Z2674,Z4456⟩,⟨⟨(R u84 Z1022 84),(R Z5735 u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1937,(R Z6792 u4 4),Z1937,Z1937⟩,(R u121 Z2955 121),(R Z4976 u120 120)⟩⟩,⟨⟨⟨Z297,Z5333,Z297,Z297⟩,⟨Z1341,Z5864,Z1341,Z1341⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7060,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3546⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5496 u120 120),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u126 Z1545 126),(R Z6232 u11 11),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2512 57),Z7696,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3854⟩,⟨⟨Z859,Z5643,Z859,Z859⟩,⟨Z1797,Z6596,Z1797,Z1797⟩,Z2731,Z4564⟩,⟨⟨Z1088,(R Z5773 u127 127),Z1088,Z1088⟩,⟨Z1969,(R Z6843 u4 4),Z1969,Z1969⟩,(R u57 Z3020 57),(R Z5039 u120 120)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z5399,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1394,(R Z5976 u4 4),Z1394,Z1394⟩,⟨(R (R Z2316 u46 46) u61 61),Z7135,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3593⟩,⟨⟨Z651,Z5525,Z651,Z651⟩,⟨(R Z1602 u127 127),(R Z6324 u35 35),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7818 u35 35),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,(R u3 Z4201 3)⟩,⟨⟨(R u84 Z945 84),Z5672,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1845,(R (R Z6714 u4 4) u11 11),Z1845,Z1845⟩,(R Z2821 u120 120),Z4668⟩,⟨⟨(R u71 Z1158 71),(R Z5799 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z6872 u4 4),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3071,(R Z5205 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5276 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1225 84),(R Z5834 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2083,Z6932,Z2083,Z2083⟩,(R u64 Z3221 64)⟩,⟨⟨(R (R (R Z461 u2 2) u9 9) u12 12),(R Z5430 u127 127),(R (R (R Z461 u2 2) u9 9) u12 12),(R (R (R Z461 u2 2) u9 9) u12 12)⟩,⟨(R u76 Z1436 76),(R Z6026 u4 4),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2394 126),(R Z7300 u35 35),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3733⟩,⟨⟨(R u71 Z742 71),Z5577,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z6448 u19 19),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2660,(R u3 Z4369 3)⟩,⟨⟨(R u84 Z1009 84),Z5703,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1909,(R Z6771 u4 4),Z1909,Z1909⟩,(R u57 Z2940 57),(R Z4934 u120 120)⟩⟩,⟨⟨⟨Z267,(R Z5307 u120 120),Z267,Z267⟩,⟨Z1288,(R Z5852 u127 127),Z1288,Z1288⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6998,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u76 Z573 76),Z5471,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1496,(R Z6176 u11 11),Z1496,Z1496⟩,⟨(R Z2451 u127 127),(R Z7587 u19 19),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3795⟩,⟨⟨Z798,Z5618,Z798,Z798⟩,⟨Z1750,Z6532,Z1750,Z1750⟩,Z2683,(R Z4468 u127 127)⟩,⟨⟨Z1058,(R Z5750 u120 120),Z1058,Z1058⟩,⟨Z1951,(R (R (R Z6811 u4 4) u19 19) u35 35),Z1951,Z1951⟩,(R u121 Z2959 121),(R Z4999 u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5342,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1373,(R Z5868 u127 127),Z1373,Z1373⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z7069 u19 19),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3564⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5503 u120 120),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1554,Z6248,Z1554,Z1554⟩,⟨(R u121 Z2541 121),Z7743,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3862⟩,⟨⟨(R u84 Z892 84),(R Z5649 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1813 u67 67),(R Z6636 u35 35),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R (R Z2744 u54 54) u61 61),Z4596⟩,⟨⟨Z1103,Z5781,Z1103,Z1103⟩,⟨Z1974,(R (R Z6849 u4 4) u35 35),Z1974,Z1974⟩,(R u57 Z3030 57),Z5047⟩⟩,⟨⟨⟨(R u71 Z368 71),Z5404,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1407,(R Z5984 u4 4),Z1407,Z1407⟩,⟨Z2332,(R Z7156 u35 35),Z2332,Z2332⟩,Z3613⟩,⟨⟨Z657,Z5544,Z657,Z657⟩,⟨Z1606,Z6364,Z1606,Z1606⟩,⟨Z2589,Z7852,Z2589,Z2589⟩,Z4228⟩,⟨⟨(R u84 Z952 84),(R Z5686 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z1853 108),(R Z6725 u4 4),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2830,Z4688⟩,⟨⟨(R u71 Z1167 71),Z5809,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,(R Z6883 u4 4),Z2042,Z2042⟩,(R u108 Z3107 108),Z5218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5231,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1175 71),(R (R Z5815 u120 120) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,Z6892,Z2058,Z2058⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z418 65),(R Z5412 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1424,(R Z5996 u4 4),Z1424,Z1424⟩,⟨Z2345,(R Z7238 u11 11),Z2345,Z2345⟩,Z3668⟩,⟨⟨Z686,Z5559,Z686,Z686⟩,⟨Z1634,Z6392,Z1634,Z1634⟩,Z2610,Z4260⟩,⟨⟨(R u84 Z998 84),(R Z5692 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,(R Z6738 u4 4),Z1879,Z1879⟩,(R (R Z2873 u120 120) u127 127),(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5290,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),Z5839,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),(R Z6939 u35 35),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u76 Z478 76),(R Z5440 u120 120),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1447,Z6044,Z1447,Z1447⟩,⟨Z2407,Z7360,Z2407,Z2407⟩,Z3756⟩,⟨⟨(R u71 Z751 71),(R Z5583 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z6468 u35 35),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2665,Z4392⟩,⟨⟨(R u84 Z1014 84),(R Z5714 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1921,(R Z6777 u4 4),Z1921,Z1921⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4953⟩⟩,⟨⟨⟨Z289,(R Z5312 u127 127),Z289,Z289⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5857 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2216 108),(R Z7020 u35 35),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3471⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5484,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u126 Z1533 126),(R Z6196 u11 11),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 Z2485 108),Z7642,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3830⟩,⟨⟨Z804,Z5634,Z804,Z804⟩,⟨Z1759,Z6560,Z1759,Z1759⟩,(R u84 Z2702 84),Z4508⟩,⟨⟨Z1073,(R Z5760 u127 127),Z1073,Z1073⟩,⟨Z1960,(R Z6827 u4 4),Z1960,Z1960⟩,(R u121 Z2964 121),(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5371,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1386,(R Z5954 u4 4),Z1386,Z1386⟩,⟨(R u108 Z2285 108),Z7081,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3572⟩,⟨⟨Z631,(R Z5508 u127 127),Z631,Z631⟩,⟨Z1580,Z6276,Z1580,Z1580⟩,⟨(R u121 Z2550 121),Z7754,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3881⟩,⟨⟨(R u84 Z903 84),Z5658,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1818,Z6664,Z1818,Z1818⟩,Z2771,Z4636⟩,⟨⟨Z1118,(R Z5788 u127 127),Z1118,Z1118⟩,⟨(R u71 Z2012 71),(R (R Z6863 u4 4) u35 35),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3046 121),(R Z5053 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5244 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5820 u120 120),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2074,(R Z6905 u11 11),Z2074,Z2074⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z5416 u120 120) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6006 u4 4),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u126 Z2380 126),(R Z7262 u11 11),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3708⟩,⟨⟨Z701,Z5566,Z701,Z701⟩,⟨(R Z1654 u128 128),(R Z6416 u19 19),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2634 u35 35),Z4316⟩,⟨⟨(R u84 Z1002 84),Z5696,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1898,(R (R Z6749 u4 4) u11 11),Z1898,Z1898⟩,(R Z2877 u127 127),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5295 u120 120),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u121 Z1271 121),(R Z5844 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z6973,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z491,Z5446,Z491,Z491⟩,⟨(R (R Z1471 u30 30) u61 61),Z6068,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2431,Z7502,Z2431,Z2431⟩,Z3778⟩,⟨⟨Z787,(R Z5595 u120 120),Z787,Z787⟩,⟨Z1723,Z6488,Z1723,Z1723⟩,Z2669,(R Z4412 u120 120)⟩,⟨⟨(R u84 Z1018 84),Z5730,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1925,(R Z6785 u4 4),Z1925,Z1925⟩,(R u121 Z2952 121),Z4968⟩⟩,⟨⟨⟨Z294,(R Z5324 u120 120),Z294,Z294⟩,⟨Z1337,(R (R Z5861 u120 120) u127 127),Z1337,Z1337⟩,⟨Z2233,(R Z7055 u19 19),Z2233,Z2233⟩,Z3530⟩,⟨⟨(R u76 Z584 76),(R Z5491 u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1541 126),(R Z6216 u11 11),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2504 u128 128),Z7659,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3839⟩,⟨⟨(R u65 Z849 65),Z5639,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z6580,Z1763,Z1763⟩,(R u84 Z2712 84),(R Z4544 u120 120)⟩,⟨⟨Z1077,Z5769,Z1077,Z1077⟩,⟨Z1965,(R Z6840 u4 4),Z1965,Z1965⟩,(R u126 (R u121 Z2998 121) 126),Z5032⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5394 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R Z5968 u4 4),Z1391,Z1391⟩,⟨(R u108 Z2289 108),(R Z7130 u35 35),(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3587⟩,⟨⟨Z647,Z5517,Z647,Z647⟩,⟨Z1585,(R Z6300 u19 19),Z1585,Z1585⟩,⟨Z2563,Z7767,Z2563,Z2563⟩,Z4116⟩,⟨⟨Z908,(R Z5669 u120 120),Z908,Z908⟩,⟨(R (R (R Z1842 u4 4) u35 35) u44 44),Z6708,(R (R (R Z1842 u4 4) u35 35) u44 44),(R (R (R Z1842 u4 4) u35 35) u44 44)⟩,(R u126 Z2815 126),Z4652⟩,⟨⟨Z1126,Z5796,Z1126,Z1126⟩,⟨(R u71 Z2019 71),(R (R Z6868 u4 4) u35 35),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3059 121),Z5200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5270,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1213 84),(R Z5831 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2080 u120 120),Z6923,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3209 126)⟩,⟨⟨Z436,Z5427,Z436,Z436⟩,⟨Z1433,(R Z6020 u4 4),Z1433,Z1433⟩,⟨(R u126 Z2390 126),Z7297,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3715⟩,⟨⟨(R u71 Z733 71),Z5570,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1658 u128 128),(R Z6432 u19 19),(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2651,(R Z4360 u120 120)⟩,⟨⟨(R u84 Z1006 84),Z5700,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1903,(R Z6768 u4 4),Z1903,Z1903⟩,(R u64 Z2896 64),Z4928⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5303,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5849 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6993,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3318⟩,⟨⟨Z535,Z5462,Z535,Z535⟩,⟨Z1485,Z6108,Z1485,Z1485⟩,⟨(R Z2448 u127 127),Z7529,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3784⟩,⟨⟨(R u76 Z795 76),(R Z5614 u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1741,(R Z6508 u35 35),Z1741,Z1741⟩,Z2677,(R (R u3 Z4457 3) u120 120)⟩,⟨⟨Z1023,(R Z5737 u127 127),Z1023,Z1023⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6798 u4 4),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2956 121),(R Z4988 u120 120)⟩⟩,⟨⟨⟨Z298,Z5336,Z298,Z298⟩,⟨(R (R Z1367 u11 11) u19 19),(R Z5865 u127 127),(R (R Z1367 u11 11) u19 19),(R (R Z1367 u11 11) u19 19)⟩,⟨(R u108 Z2273 108),(R Z7061 u35 35),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3547⟩,⟨⟨(R u76 Z589 76),(R Z5498 u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1546 126),Z6236,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),(R Z7734 u35 35),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3858⟩,⟨⟨Z864,(R Z5644 u120 120),Z864,Z864⟩,⟨Z1803,Z6600,Z1803,Z1803⟩,Z2735,(R Z4580 u120 120)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5776 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1971,(R Z6845 u4 4),Z1971,Z1971⟩,(R u57 Z3021 57),(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z5400 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1395,(R (R Z5978 u4 4) u19 19),Z1395,Z1395⟩,⟨(R (R Z2318 u46 46) u61 61),Z7136,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3594⟩,⟨⟨Z652,(R Z5531 u127 127),Z652,Z652⟩,⟨(R Z1603 u127 127),Z6328,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2584 u58 58),(R Z7825 u35 35),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z4204⟩,⟨⟨(R u84 Z947 84),Z5673,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u108 Z1846 108),(R Z6721 u4 4),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2825,(R Z4672 u127 127)⟩,⟨⟨(R u71 Z1161 71),(R Z5801 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2024,(R Z6875 u4 4),Z2024,Z2024⟩,(R u64 Z3089 64),(R Z5207 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5281,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1232 u120 120),(R Z5835 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2086 57),(R Z6933 u19 19),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3231⟩,⟨⟨(R u76 Z467 76),Z5432,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6028 u4 4),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2396,(R Z7307 u19 19),Z2396,Z2396⟩,Z3735⟩,⟨⟨(R u71 Z745 71),(R Z5578 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z6452,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2661,Z4372⟩,⟨⟨(R u84 Z1010 84),(R Z5704 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1911,(R (R Z6772 u4 4) u35 35),Z1911,Z1911⟩,(R u57 Z2941 57),(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),Z5308,(R (R (R Z268 u2 2) u5 5) u8 8),(R (R (R Z268 u2 2) u5 5) u8 8)⟩,⟨Z1290,Z5853,Z1290,Z1290⟩,⟨Z2187,Z6999,Z2187,Z2187⟩,Z3375⟩,⟨⟨(R u76 Z574 76),Z5474,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1497,(R Z6180 u11 11),Z1497,Z1497⟩,⟨(R Z2452 u127 127),(R (R Z7590 u19 19) u35 35),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3803⟩,⟨⟨Z799,(R Z5622 u120 120),Z799,Z799⟩,⟨Z1752,Z6536,Z1752,Z1752⟩,(R Z2691 u20 20),Z4488⟩,⟨⟨Z1060,(R (R Z5751 u120 120) u127 127),Z1060,Z1060⟩,⟨Z1952,(R (R Z6812 u4 4) u19 19),Z1952,Z1952⟩,(R u121 Z2960 121),Z5000⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5348,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1375,(R Z5869 u120 120),Z1375,Z1375⟩,⟨(R u108 (R u76 Z2278 76) 108),Z7072,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3566⟩,⟨⟨(R u76 Z593 76),Z5504,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1557,Z6252,Z1557,Z1557⟩,⟨(R u121 Z2542 121),Z7746,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3864⟩,⟨⟨(R u84 Z894 84),(R Z5650 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1814 u67 67),(R Z6644 u35 35),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2766,(R Z4612 u120 120)⟩,⟨⟨Z1105,(R Z5783 u120 120),Z1105,Z1105⟩,⟨Z1975,(R (R Z6856 u4 4) u35 35),Z1975,Z1975⟩,(R u57 Z3031 57),(R Z5048 u120 120)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z5405 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5986 u4 4),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2334,(R Z7176 u11 11),Z2334,Z2334⟩,Z3620⟩,⟨⟨Z663,Z5547,Z663,Z663⟩,⟨Z1611,Z6368,Z1611,Z1611⟩,Z2598,Z4232⟩,⟨⟨Z958,Z5687,Z958,Z958⟩,⟨(R u108 Z1861 108),(R Z6726 u4 4),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2836,(R Z4692 u127 127)⟩,⟨⟨(R u71 Z1169 71),(R Z5810 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R Z6884 u11 11),Z2044,Z2044⟩,(R Z3119 u128 128),(R Z5219 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22274 ok22274)
