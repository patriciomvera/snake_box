import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s27189 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85767947239452) (lf 90117) (lf 90117)) (node (lf 1026919682161262724) (lf 117654858448982) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 182524098199620) (lf 3391797)) (node (node (lf 900799099506311300) (lf 8456454184) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 90169885884436) (lf 4228243495) (lf 4228243495)) (lf 122060287959190) (lf 3441003)) (node (node (lf 1319057) (lf 9150593965840568942644) (lf 1319057) (lf 1319057)) (node (lf 136902151184567) (lf 122056931524646) (lf 136902151184567) (lf 136902151184567)) (lf 195719848542276) (lf 12080021544)) (node (node (lf 87971467526284) (lf 126450951569466) (lf 87971467526284) (lf 87971467526284)) (node (lf 125908377182403) (lf 765686706665242632) (lf 125908377182403) (lf 125908377182403)) (lf 3162371) (lf 12885639232))) (node (node (node (lf 1138823) (lf 9150593952646429409308) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 136347495776346) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1827023) (lf 3350935)) (node (node (lf 81000834017446539126980612) (lf 7084369473998944649260) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 107762206408726) (lf 3959857203) (lf 3959857203)) (lf 119311441764553) (lf 3416479)) (node (node (lf 99516339626117) (lf 7379562420672666271798) (lf 99516339626117) (lf 99516339626117)) (node (lf 69823350956087) (lf 14496235568) (lf 69823350956087) (lf 69823350956087)) (lf 2040039) (lf 105564659515436)) (node (node (lf 10671579287) (lf 105560230543424) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768226848774) (lf 7231817312605183361044) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3326217) (lf 123158993305676))) (node (node (node (lf 2483134469) (lf 1008905279020367912) (lf 2483134469) (lf 2483134469)) (node (lf 58827026571307) (lf 84671522357256) (lf 58827026571307) (lf 58827026571307)) (lf 1646737) (lf 3490125)) (node (node (lf 253959) (lf 94565114265644) (lf 253959) (lf 253959)) (node (lf 34638441930791) (lf 122056126218266) (lf 34638441930791) (lf 34638441930791)) (lf 1558297154224275482) (lf 94564040146951)) (node (node (lf 118209782145171) (lf 1008906378532306998) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356228145) (lf 111063828348996) (lf 35738356228145) (lf 35738356228145)) (lf 13503516619794991923246) (lf 123157382692916)) (node (node (lf 106113677893777) (lf 8265105225299742343240) (lf 106113677893777) (lf 106113677893777)) (node (lf 13490512069) (lf 7969822183543728963604) (lf 13490512069) (lf 13490512069)) (lf 3277079) (lf 14362165334))) (node (node (node (lf 319495) (lf 1008911876090232872) (lf 319495) (lf 319495)) (node (lf 1351106279510458404) (lf 84671790792716) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 118761551593620) (lf 3293535)) (node (node (lf 1433759) (lf 8265042163909842763828) (lf 1433759) (lf 1433759)) (node (lf 104465886920854) (lf 101166076067876) (lf 104465886920854) (lf 104465886920854)) (lf 123160269340830) (lf 9329164378)) (node (node (lf 711654513434574986) (lf 963880277192015930) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033746499) (lf 5903588682303826657288) (lf 5033746499) (lf 5033746499)) (lf 7986798679) (lf 12214845494)) (node (node (lf 1351717) (lf 9150548943038434689100) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 7969885243834116915238) (lf 50033081294923) (lf 50033081294923)) (lf 3227943) (lf 136354877866086)))) (node (node (node (node (lf 286727) (lf 864776898818342940) (lf 286727) (lf 286727)) (node (lf 30239321546787) (lf 1008923972731666518) (lf 30239321546787) (lf 30239321546787)) (lf 112713566560397) (lf 3359031)) (node (node (lf 106507) (lf 125352782102568) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 104463537258516) (lf 12819226795) (lf 12819226795)) (lf 1777753) (lf 3309935)) (node (node (lf 1812127763) (lf 1035926878798266420) (lf 1812127763) (lf 1812127763)) (node (lf 136351858475188) (lf 104465013653546) (lf 136351858475188) (lf 136351858475188)) (lf 195719848296484) (lf 13422362664)) (node (node (lf 4228128799) (lf 136347898544186) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 6124985642184786214924) (lf 117111747289221) (lf 117111747289221)) (lf 3227907) (lf 12885770304))) (node (node (node (lf 1204363) (lf 1116978477951549468) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 1035951068054077536) (lf 26940786663461) (lf 26940786663461)) (lf 15101190349) (lf 3162439)) (node (node (lf 95118293049477) (lf 94564040261676) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638464533) (lf 10067230742) (lf 31339638464533) (lf 31339638464533)) (lf 136903762043081) (lf 15033491552)) (node (node (lf 810733704834072708) (lf 8486367065097252634678) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 96111964126363120197550110) (lf 108863999754296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1876169) (lf 125355869110316)) (node (node (lf 14966579351) (lf 1008911876761583680) (lf 14966579351) (lf 14966579351)) (node (lf 127008023109831) (lf 7231844334202947633172) (lf 127008023109831) (lf 127008023109831)) (lf 3260685) (lf 117661971955796))) (node (node (node (lf 9463472261) (lf 100059450884136) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 93467615510536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6107603027) (lf 3473749)) (node (node (lf 81605370723245044590002182) (lf 1026915281496997932) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 93469226123296) (lf 34638307581975) (lf 34638307581975)) (lf 53332690034775) (lf 105557411708939)) (node (node (lf 963870385950048390) (lf 1035927978309894198) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953509409) (lf 111063962566726) (lf 35737953509409) (lf 35737953509409)) (lf 974899) (lf 136351522422836)) (node (node (lf 864779649745649808) (lf 963880279876485192) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1646791) (lf 6125039693076896153626) (lf 1646791) (lf 1646791)) (lf 3244315) (lf 15301640282))) (node (node (node (lf 1368199) (lf 109958276907048) (lf 1368199) (lf 1368199)) (node (lf 11611226276) (lf 93467883945996) (lf 11611226276) (lf 11611226276)) (lf 52232775721031) (lf 3375461)) (node (node (lf 1187857) (lf 918833288486420532) (lf 1187857) (lf 1187857)) (node (lf 66524279136309) (lf 111061680865316) (lf 66524279136309) (lf 66524279136309)) (lf 1843297) (lf 100066027552796)) (node (node (lf 1286173) (lf 112158642372666) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 6124985639985762959368) (lf 13624713411) (lf 13624713411)) (lf 16711884985) (lf 14362001466)) (node (node (lf 55528894341157) (lf 8265105231896812109908) (lf 55528894341157) (lf 55528894341157)) (lf 99739700883462732043010058) (lf 3195179) (lf 16644030584)))) (node (node (node (node (lf 286739) (lf 900805695837372444) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 1117010363385987158) (lf 56628540203047) (lf 56628540203047)) (lf 5302214727) (lf 3359035)) (node (node (lf 1155211) (lf 8456585256) (lf 1155211) (lf 1155211)) (node (lf 26941055115281) (lf 84672461881366) (lf 26941055115281) (lf 26941055115281)) (lf 53332287348809) (lf 3506547)) (node (node (lf 84672462880915) (lf 864791188308705334) (lf 84672462880915) (lf 84672462880915)) (node (lf 34638576050203) (lf 118758665027626) (lf 34638576050203) (lf 34638576050203)) (lf 61029808136231) (lf 737320)) (node (node (lf 6375596059) (lf 9150503900445091135552) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 7305604284502109274124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 3318163) (lf 117661166649416))) (node (node (node (lf 1597603) (lf 1008900880973791272) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 1117018059967381604) (lf 26940786663433) (lf 26940786663433)) (lf 1843407) (lf 3293511)) (node (node (lf 7527046280383705464964) (lf 864785693569187884) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387139475112755220) (lf 93468823470106) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 136904298930377) (lf 864776894657298439)) (node (node (lf 7822230220957683957892) (lf 7896107283534492270646) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115691372719) (lf 12348932152) (lf 106115691372719) (lf 106115691372719)) (lf 61030076604459) (lf 100067638165556)) (node (node (lf 53330676293661) (lf 1035933475868033088) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486466157489772093574) (lf 6789140490831622602772) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 3260687) (lf 126458065109076))) (node (node (node (lf 10000375941) (lf 100062672109608) (lf 10000375941) (lf 10000375941)) (node (lf 95669055742090) (lf 107761266884616) (lf 95669055742090) (lf 95669055742090)) (lf 48933972254741) (lf 3424599)) (node (node (lf 1433745) (lf 9150404814656219037748) (lf 1433745) (lf 1433745)) (node (lf 105015777091751) (lf 107762877497376) (lf 105015777091751) (lf 105015777091751)) (lf 69825364451415) (lf 9329164346)) (node (node (lf 32437539397651) (lf 918839882200645690) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953567416) (lf 118760812511306) (lf 12953567416) (lf 12953567416)) (lf 1666396739890462770) (lf 109963377180726)) (node (node (lf 1008911880453062800) (lf 9150593976835685220424) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490495625) (lf 747687701318516772) (lf 13490495625) (lf 13490495625)) (lf 3178785) (lf 125359358771296))) (node (node (node (lf 40134926016521) (lf 1117009263874179112) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 107761535320076) (lf 1433647) (lf 1433647)) (lf 65427317907527) (lf 3506533)) (node (node (lf 2214731785) (lf 963869282344288308) (lf 2214731785) (lf 2214731785)) (node (lf 35737953542185) (lf 93469628776486) (lf 35737953542185) (lf 35737953542185)) (lf 15101321377) (lf 117658213859356)) (node (node (lf 18143888187405) (lf 116556688949306) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 6125057697579801018376) (lf 46734412161093) (lf 46734412161093)) (lf 8523604031) (lf 15435874362)) (node (node (lf 125906229436579) (lf 9150593983432754987092) (lf 125906229436579) (lf 125906229436579)) (lf 113813212455107) (lf 3457325) (lf 774704901707366428)))) (node (node (node (node (lf 1138821) (lf 954848891365916700) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1117018059967332442) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7449731143) (lf 3211583)) (node (node (lf 1155085) (lf 810742496966901804) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 93468555034646) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 66526963769429) (lf 3449251)) (node (node (lf 10182981046450943836164) (lf 100061598400566) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 12751192112) (lf 1564735) (lf 1564735)) (lf 15503769766) (lf 868392)) (node (node (lf 10805829787) (lf 954868682575216704) (lf 10805829787) (lf 10805829787)) (node (lf 56629748359235) (lf 7305631306099873546252) (lf 56629748359235) (lf 56629748359235)) (lf 3211529) (lf 136352864600136))) (node (node (node (lf 1409359877) (lf 94566456066088) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 136347898544234) (lf 31338833158153) (lf 31338833158153)) (lf 15101173905) (lf 3260747)) (node (node (lf 253969) (lf 954857687458938924) (lf 253969) (lf 253969)) (node (lf 101167217803412) (lf 107762474844186) (lf 101167217803412) (lf 101167217803412)) (lf 1117015867454570696) (lf 126450682626059)) (node (node (lf 10256777031044682629126) (lf 9150539923744552026166) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105565935550622) (lf 118760007204926) (lf 105565935550622) (lf 105565935550622)) (lf 69826438324327) (lf 112162266251316)) (node (node (lf 10625756967207516225552) (lf 9150503904843137646664) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 40136939708425) (lf 909808493555744788) (lf 40136939708425) (lf 40136939708425)) (lf 3227925) (lf 14362034262))) (node (node (node (lf 13221666949) (lf 126450682773544) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 122054918258696) (lf 26941055131685) (lf 26941055131685)) (lf 1531272257522401300) (lf 3440987)) (node (node (lf 1695883) (lf 864790091615698996) (lf 1695883) (lf 1695883)) (node (lf 855785096552431766) (lf 10738319392) (lf 855785096552431766) (lf 855785096552431766)) (lf 105785658223678075989245982) (lf 1035945568885194763)) (node (node (lf 85231410240267290920763402) (lf 1035933474257109050) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953518240) (lf 14496415832) (lf 12953518240) (lf 12953518240)) (lf 8121147447) (lf 125356540198966)) (node (node (lf 2886000675) (lf 109959619362888) (lf 2886000675) (lf 2886000675)) (node (lf 14564270217) (lf 828753594659766310) (lf 14564270217) (lf 14564270217)) (lf 3293473) (lf 15033417824))) (node (node (node (lf 9740205152082650513412) (lf 117656200593448) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449485359) (lf 9396142092) (lf 7449485359) (lf 7449485359)) (lf 122610110881943) (lf 3424615)) (node (node (lf 10805715085) (lf 1008905279020679220) (lf 10805715085) (lf 10805715085)) (node (lf 11511056563710617616424) (lf 107763280150566) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 7181475939) (lf 10469851164)) (node (node (lf 88521223348365) (lf 126450683035706) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 6789149491433807593480) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1040449) (lf 109964048269376)) (node (node (lf 125906229436549) (lf 1035944470984310868) (lf 125906229436549) (lf 125906229436549)) (lf 112163810721930) (lf 3244337) (lf 774704903854850076))))) (node (node (node (node (node (lf 155653) (lf 85769020981276) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 1117010363385856086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1495237412451287052) (lf 3473717)) (node (node (lf 109960357789828) (lf 1026943867054456872) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449468967) (lf 91269397528596) (lf 7449468967) (lf 7449468967)) (lf 118761685827734) (lf 3457387)) (node (node (lf 1204243) (lf 1008905281033994292) (lf 1204243) (lf 1204243)) (node (lf 136902151184565) (lf 11140972582) (lf 136902151184565) (lf 136902151184565)) (lf 195719848542244) (lf 12214255656)) (node (node (lf 1302559) (lf 126452293746746) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 828737101985349640) (lf 117111747322053) (lf 117111747322053)) (lf 3187075) (lf 123158187999296))) (node (node (node (lf 1204359) (lf 1008892086894460956) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 8456585306) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 13893198023) (lf 3408193)) (node (node (lf 81000834017453136398098442) (lf 819749696221659180) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959873587) (lf 108861718052886) (lf 3959873587) (lf 3959873587)) (lf 136903762043093) (lf 3383707)) (node (node (lf 117108525670533) (lf 7527136373262611120182) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576148527) (lf 14898937904) (lf 34638576148527) (lf 34638576148527)) (lf 1892553) (lf 109962706092076)) (node (node (lf 12819095707) (lf 1116998268757950528) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 7305604288900155785236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3178765) (lf 13691076684))) (node (node (node (lf 4630618117) (lf 98963160465448) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 87970057289736) (lf 58827831877675) (lf 58827831877675)) (lf 1843345) (lf 3375445)) (node (node (lf 385055) (lf 8412724198492798189612) (lf 385055) (lf 385055)) (node (lf 34638441930775) (lf 10335666202) (lf 34638441930775) (lf 34638441930775)) (lf 1558297154224209946) (lf 94567328858156)) (node (node (lf 118209782210711) (lf 1116992771199811638) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356162593) (lf 118760409858116) (lf 35738356162593) (lf 35738356162593)) (lf 13503584176538181550126) (lf 125356405981236)) (node (node (lf 123705863938193) (lf 8412679177889687191624) (lf 123705863938193) (lf 123705863938193)) (node (lf 119310502125765) (lf 8191183112428646236180) (lf 119310502125765) (lf 119310502125765)) (lf 3293463) (lf 136353804124246))) (node (node (node (lf 581639) (lf 1026926274868150312) (lf 581639) (lf 581639)) (node (lf 1351104630041640972) (lf 87970325725196) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14295793812) (lf 3318163)) (node (node (lf 1695903) (lf 9150485879449511854132) (lf 1695903) (lf 1695903)) (node (lf 1515577) (lf 104464611000356) (lf 1515577) (lf 1515577)) (lf 123160269275294) (lf 123154631475296)) (node (node (lf 86871888846986) (lf 1117002666804314170) (lf 86871888846986) (lf 86871888846986)) (node (lf 5570650179) (lf 5682263782215928414216) (lf 5570650179) (lf 5570650179)) (lf 7986798647) (lf 12885426234)) (node (node (lf 29140078370853) (lf 1117004865827717196) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979623499) (lf 8191327237512327004198) (lf 58829979623499) (lf 58829979623499)) (lf 3260711) (lf 15436071014)))) (node (node (node (node (lf 548871) (lf 900805693421453340) (lf 548871) (lf 548871)) (node (lf 30239724216359) (lf 8486529212276024311894) (lf 30239724216359) (lf 30239724216359)) (lf 13758931085) (lf 3408183)) (node (node (lf 221195) (lf 126450951569448) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 111060607123476) (lf 12819226791) (lf 12819226791)) (lf 53332287348821) (lf 3482023)) (node (node (lf 10134659219) (lf 1116991671688314932) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 107763548586026) (lf 136352328261814) (lf 136352328261814)) (lf 15369543845) (lf 13690830888)) (node (node (lf 6375612447) (lf 7896107289032050409536) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 7305577262904345001996) (lf 125908377182341) (lf 125908377182341)) (lf 3252619) (lf 136352327729216))) (node (node (node (lf 1335435) (lf 810742494416699432) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 123153758896224) (lf 31338833174565) (lf 31338833174565)) (lf 1695949) (lf 3211591)) (node (node (lf 112711552966797) (lf 94565114003500) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387139475112869924) (lf 87971265249306) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 123709622493385) (lf 15435874315)) (node (node (lf 954848892909928580) (lf 864791191127326774) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96114251527134608856825886) (lf 111063023042616) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 2040009) (lf 11543593004)) (node (node (lf 14966841503) (lf 9150593972437638709312) (lf 14966841503) (lf 14966841503)) (node (lf 7896134315035445444742) (lf 7305631310497920057364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 3162383) (lf 14227816532))) (node (node (node (lf 10000343173) (lf 864791188308672552) (lf 10000343173) (lf 10000343173)) (node (lf 96218878664867) (lf 9127198728) (lf 96218878664867) (lf 96218878664867)) (lf 6107619411) (lf 3490133)) (node (node (lf 1187979) (lf 1116987273641803820) (lf 1187979) (lf 1187979)) (node (lf 65424633159703) (lf 10737811488) (lf 65424633159703) (lf 65424633159703)) (lf 69825498701915) (lf 9060433978)) (node (node (lf 963870386419851398) (lf 100064014712886) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362543153) (lf 118760544075846) (lf 4362543153) (lf 4362543153)) (lf 811091) (lf 12080627764)) (node (node (lf 1008894837821505680) (lf 109958277054536) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13490512009) (lf 7231844337501482516506) (lf 13490512009) (lf 13490512009)) (lf 3277083) (lf 868442))) (node (node (node (lf 1630343) (lf 1117002666804314152) (lf 1630343) (lf 1630343)) (node (lf 11611226252) (lf 9395634188) (lf 11611226252) (lf 11611226252)) (lf 52232775720983) (lf 3391845)) (node (node (lf 1140957193) (lf 8265096207105371308084) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558569) (lf 118758262374436) (lf 35737953558569) (lf 35737953558569)) (lf 53332690018337) (lf 10469457948)) (node (node (lf 18143888236565) (lf 116554273030202) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 666607514862911496) (lf 13624729795) (lf 13624729795)) (lf 16711876792) (lf 737338)) (node (node (lf 88253503491431971867082756) (lf 9150548947436481200212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 99740291179273090748661770) (lf 3244331) (lf 774704900767809564)))) (node (node (node (node (lf 548883) (lf 9150503880653881835548) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 117656200757334) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6375989323) (lf 3391803)) (node (node (lf 1269899) (lf 136347898544168) (lf 1269899) (lf 1269899)) (node (lf 35737416605713) (lf 87970996813846) (lf 35737416605713) (lf 35737416605713)) (lf 66526963769431) (lf 3252619)) (node (node (lf 1220629) (lf 900819985864540214) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629418) (lf 122057199960106) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 13208400242012121219110) (lf 15033172008)) (node (node (lf 4228112407) (lf 918839885556187200) (lf 4228112407) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 6125039685380314759180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 3416479) (lf 123158724870216))) (node (node (node (lf 7158066364012550996100) (lf 1035922479140667432) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 1117019159479009382) (lf 31338833174537) (lf 31338833174537)) (lf 15101173961) (lf 3342663)) (node (node (lf 7527046286980976582794) (lf 864785694911365164) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973625493) (lf 10335158298) (lf 101716973625493) (lf 101716973625493)) (lf 1008925627905638600) (lf 85769020735495)) (node (node (lf 954862087519248516) (lf 9150485880549023481910) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115691372703) (lf 107764890763326) (lf 106115691372703) (lf 106115691372703)) (lf 1630363545429098570) (lf 12080070708)) (node (node (lf 10625612834976808796176) (lf 1116998268758081600) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8486466157489704943750) (lf 7453223277486374420500) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3293455) (lf 14227947604))) (node (node (node (lf 11074117765) (lf 100064014286888) (lf 11074117765) (lf 11074117765)) (node (lf 94569476931722) (lf 108860778528776) (lf 94569476931722) (lf 94569476931722)) (lf 1531272257522516036) (lf 3490135)) (node (node (lf 1695889) (lf 819754096684089396) (lf 1695889) (lf 1695889)) (node (lf 105015777091735) (lf 108862389141536) (lf 105015777091735) (lf 105015777091735)) (lf 69825364451359) (lf 105560230330375)) (node (node (lf 50031738724379) (lf 963875879145439290) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624272032) (lf 122059347443786) (lf 106115624272032) (lf 106115624272032)) (lf 8523817079) (lf 116560447045686)) (node (node (lf 1335331) (lf 1008916276150272072) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 6789149506826970382372) (lf 14564270277) (lf 14564270277)) (lf 3211553) (lf 126458870415456))) (node (node (node (lf 9740061023700435124228) (lf 116556688949288) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719403) (lf 108861046964236) (lf 3288719403) (lf 3288719403)) (lf 52232641372183) (lf 3539301)) (node (node (lf 3288473609) (lf 8265105214304626065460) (lf 3288473609) (lf 3288473609)) (node (lf 66524816023605) (lf 11140464678) (lf 66524816023605) (lf 66524816023605)) (lf 15101272225) (lf 10469720092)) (node (node (lf 88521223397525) (lf 117653784674362) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505183301) (lf 738665108900970504) (lf 55530505183301) (lf 55530505183301)) (lf 69826438225983) (lf 868410)) (node (node (lf 99517413499013) (lf 1008922873220038740) (lf 99517413499013) (lf 99517413499013)) (lf 927853687049044106) (lf 3522861) (lf 7084324429206577840156)))) (node (node (node (node (lf 1204357) (lf 85769021243420) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 126450951569498) (lf 127005875298467) (lf 127005875298467)) (lf 7449862223) (lf 3244351)) (node (node (lf 42334217805837) (lf 8264952087519248678956) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 10066722838) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 66526426865737) (lf 3473785)) (node (node (lf 99516339626131) (lf 1035927976698921014) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738356244535) (lf 13153894448) (lf 35738356244535) (lf 35738356244535)) (lf 1892581) (lf 16643981352)) (node (node (lf 10805829783) (lf 963875879414054976) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 7453223273088327909388) (lf 56630687899719) (lf 56630687899719)) (lf 3227913) (lf 13422805064))) (node (node (node (lf 2483101701) (lf 864790088797028392) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061833) (lf 76974940848136) (lf 31339370061833) (lf 31339370061833)) (lf 1679505) (lf 3293515)) (node (node (lf 647185) (lf 963864884297777196) (lf 647185) (lf 647185)) (node (lf 12148048020) (lf 108861986488346) (lf 12148048020) (lf 12148048020)) (lf 1117015867454554312) (lf 810742499986800684)) (node (node (lf 10256777044238822162438) (lf 954863185017077814) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105565935485086) (lf 122058542137406) (lf 105565935485086) (lf 105565935485086)) (lf 61030076833871) (lf 116560312827956)) (node (node (lf 106113677910173) (lf 8265096218100487585864) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933166964745) (lf 7010591491709087449108) (lf 48933166964745) (lf 48933166964745)) (lf 3162391) (lf 123159664394326))) (node (node (node (lf 13221798021) (lf 7114014760) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 9127706632) (lf 26941055131661) (lf 26941055131661)) (lf 119311307415701) (lf 3473755)) (node (node (lf 1302663) (lf 864790092957876276) (lf 1302663) (lf 1302663)) (node (lf 104465954168998) (lf 91270471270436) (lf 104465954168998) (lf 104465954168998)) (lf 123710025162959) (lf 9329000538)) (node (node (lf 85232590831888008332066826) (lf 105560230330426) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 14899069022) (lf 1597507) (lf 1597507)) (lf 8523800679) (lf 126456051843126)) (node (node (lf 11208532131) (lf 1117002667207360584) (lf 11208532131) (lf 11208532131)) (node (lf 1646729) (lf 7010591501604692099110) (lf 1646729) (lf 1646729)) (lf 3178789) (lf 136354743648356))) (node (node (node (lf 9740205152083120300038) (lf 126450683035688) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3154468903) (lf 82473304375316) (lf 3154468903) (lf 3154468903)) (lf 119311441649815) (lf 3457383)) (node (node (lf 1187981) (lf 1116991671688183860) (lf 1187981) (lf 1187981)) (node (lf 11511308769138242404392) (lf 108862791794726) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 6778806339) (lf 136349911810076)) (node (node (lf 87971467575444) (lf 7114276922) (lf 87971467575444) (lf 87971467575444)) (node (lf 97926681079912863791333380) (lf 7231871349203642138632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 991329) (lf 112163071557696)) (node (node (lf 810742502000967812) (lf 1117009263874359380) (lf 810742502000967812) (lf 810742502000967812)) (lf 113263322349706) (lf 3260721) (lf 774704904928591900))))) (node (node (node (node (node (lf 286725) (lf 864776896402423836) (lf 286725) (lf 286725)) (node (lf 1026919682631049348) (lf 117656200626262) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 13758980293) (lf 3506485)) (node (node (lf 109960827576454) (lf 123153758814248) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449600047) (lf 93468420816916) (lf 7449600047) (lf 7449600047)) (lf 999917878962077846) (lf 3506539)) (node (node (lf 1543675923) (lf 1026919679543509044) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897460) (lf 11408900138) (lf 105565532897460) (lf 105565532897460)) (lf 1603336999258325028) (lf 475176)) (node (node (lf 2214846491) (lf 136347495776314) (lf 2214846491) (lf 2214846491)) (node (lf 125908377215173) (lf 7010591485112017682440) (lf 125908377215173) (lf 125908377215173)) (lf 3195139) (lf 125357211287616))) (node (node (node (lf 1335431) (lf 1116978477548781596) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 136347898544218) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14966972619) (lf 3547567)) (node (node (lf 95118293082253) (lf 819749698637578284) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 111060741341206) (lf 1482805) (lf 1482805)) (lf 123709622509769) (lf 327691)) (node (node (lf 117110136348821) (lf 7896071254737473241142) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823216705591) (lf 901168) (lf 69823216705591) (lf 69823216705591)) (lf 16711999689) (lf 116559775957036)) (node (node (lf 14966579355) (lf 105561572720704) (lf 14966579355) (lf 14966579355)) (node (lf 127008023060679) (lf 6125039689778361270292) (lf 127008023060679) (lf 127008023060679)) (lf 3195149) (lf 136353133035596))) (node (node (node (lf 4630683653) (lf 1116991671687872552) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 90169080578056) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1008919579920498832) (lf 3391829)) (node (node (lf 647199) (lf 1008900882987483180) (lf 647199) (lf 647199)) (node (lf 31339772698647) (lf 90170691190816) (lf 31339772698647) (lf 31339772698647)) (lf 1558295504352788506) (lf 94567328989228)) (node (node (lf 819742003734659206) (lf 100064014581814) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592305) (lf 122058944790596) (lf 4362592305) (lf 4362592305)) (lf 974947) (lf 126455917625396)) (node (node (lf 123708011454621) (lf 8486466154184659615816) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490512069) (lf 7969903248337021779988) (lf 13490512069) (lf 13490512069)) (lf 3162395) (lf 14362329174))) (node (node (node (lf 1122439) (lf 105561572507688) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 90169349013516) (lf 95119232770189) (lf 95119232770189)) (lf 118761551593620) (lf 3342687)) (node (node (lf 1695919) (lf 900818889976905780) (lf 1695919) (lf 1695919)) (node (lf 35737953558581) (lf 107763145932836) (lf 35737953558581) (lf 35737953558581)) (lf 1008928926440472734) (lf 10469310492)) (node (node (lf 85772310036618) (lf 109959619084346) (lf 85772310036618) (lf 85772310036618)) (node (lf 6644392003) (lf 5903624711100845686792) (lf 6644392003) (lf 6644392003)) (lf 2039929) (lf 13422362682)) (node (node (lf 55528357437477) (lf 9150611993433217990732) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979639883) (lf 7969822195638356869162) (lf 58829979639883) (lf 58829979639883)) (lf 3309863) (lf 16643981418)))) (node (node (node (node (lf 155659) (lf 8486403079600620503068) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 9150621006130030886998) (lf 56628540153895) (lf 56628540153895)) (lf 112713499443340) (lf 3424567)) (node (node (lf 352267) (lf 126452293746728) (lf 352267) (lf 352267)) (node (lf 104465350082726) (lf 122055723565076) (lf 104465350082726) (lf 104465350082726)) (lf 48934106603593) (lf 3359091)) (node (node (lf 10403094675) (lf 98964503085108) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261812) (lf 108863060230186) (lf 136352328261812) (lf 136352328261812)) (lf 15369535652) (lf 14227767336)) (node (node (lf 2080595991) (lf 9150485886046581620800) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 6125012663782550487052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 3285391) (lf 12885934144))) (node (node (node (lf 1335443) (lf 864785690750451752) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 1117015861346893920) (lf 22542605918217) (lf 22542605918217)) (lf 15101190345) (lf 3227975)) (node (node (lf 6346382602072256233604) (lf 94566456180780) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387139475112869908) (lf 90170288537626) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 136904298930389) (lf 16644137080)) (node (node (lf 954862087519248530) (lf 9150449851752004452406) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 96114251527134608588390430) (lf 118759604551736) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 136354878750920) (lf 136350985551916)) (node (node (lf 8191210140627843104918) (lf 1008911878103760960) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 6125057704176870785044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3211535) (lf 123159530176596))) (node (node (node (lf 11074084997) (lf 918834384642424872) (lf 11074084997) (lf 11074084997)) (node (lf 783720904639398026) (lf 101164197019656) (lf 783720904639398026) (lf 783720904639398026)) (lf 1744981) (lf 3539285)) (node (node (lf 1187975) (lf 94566456573996) (lf 1187975) (lf 1187975)) (node (lf 93696104730989123407855654) (lf 101165807632416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 69825498701911) (lf 9328869434)) (node (node (lf 1269787) (lf 1116992771602710582) (lf 1269787) (lf 1269787)) (node (lf 11806208975238511067168) (lf 122059079008326) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 811059) (lf 12214288438)) (node (node (lf 1008911880453079196) (lf 1117002666804461640) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14564270279) (lf 7305631313796454940698) (lf 14564270279) (lf 14564270279)) (lf 3293467) (lf 16643981402))) (node (node (node (lf 1122313) (lf 109959619084328) (lf 1122313) (lf 1122313)) (node (lf 95119165653132) (lf 101164465455116) (lf 95119165653132) (lf 95119165653132)) (lf 48934106488855) (lf 3424613)) (node (node (lf 2214731789) (lf 9150539922645040398388) (lf 2214731789) (lf 2214731789)) (node (lf 66524816023607) (lf 122056797306916) (lf 66524816023607) (lf 66524816023607)) (lf 15101321433) (lf 105563585773596)) (node (node (lf 18143888236557) (lf 116555346772026) (lf 18143888236557) (lf 18143888236557)) (node (lf 111063963566275) (lf 6789068426640514777096) (lf 111063963566275) (lf 111063963566275)) (lf 8523735135) (lf 15033172026)) (node (node (lf 99517413499043) (lf 963886876946251860) (lf 99517413499043) (lf 99517413499043)) (lf 99740291233317385855918090) (lf 3309867) (lf 85769020833820)))) (node (node (node (node (lf 548899) (lf 918820094346887196) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1117010363788755030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7449731147) (lf 3440955)) (node (node (lf 1400971) (lf 810742494819418156) (lf 1400971) (lf 1400971)) (node (lf 35737416572945) (lf 90170020102166) (lf 35737416572945) (lf 35737416572945)) (lf 66526426882121) (lf 3375481)) (node (node (lf 46732801187861) (lf 918834384642457654) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 11409408042) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 13208400238163494748198) (lf 15301640232)) (node (node (lf 6375596055) (lf 8265096213702441074752) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167501956) (lf 6789122472035066576908) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 3449251) (lf 125357748158536))) (node (node (node (lf 1089541) (lf 94565113888808) (lf 1089541) (lf 1089541)) (node (lf 31339370061861) (lf 126452293779558) (lf 31339370061861) (lf 31339370061861)) (lf 1679561) (lf 3490121)) (node (node (lf 7527046286980775231620) (lf 900814491930394668) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12349513892) (lf 101165404979226) (lf 12349513892) (lf 12349513892)) (lf 1117015867454570708) (lf 94560953106439)) (node (node (lf 1237015) (lf 900819989488533558) (lf 1237015) (lf 1237015)) (node (lf 864796144030826654) (lf 108864402407486) (lf 864796144030826654) (lf 864796144030826654)) (lf 1630363545429098538) (lf 105565196386356)) (node (node (lf 10625756950164884652048) (lf 105561572851776) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1646665) (lf 747678905225494548) (lf 1646665) (lf 1646665)) (lf 3178773) (lf 136353669906516))) (node (node (node (lf 13221601413) (lf 105557411708968) (lf 13221601413) (lf 13221601413)) (node (lf 95668988559498) (lf 111059801817096) (lf 95668988559498) (lf 95668988559498)) (lf 1531272257522515988) (lf 3359067)) (node (node (lf 1302667) (lf 8412580087702768582708) (lf 1302667) (lf 1302667)) (node (lf 101717107859607) (lf 111061412429856) (lf 101717107859607) (lf 101717107859607)) (lf 105784551419033653416149022) (lf 105561572507659)) (node (node (lf 50031738740763) (lf 105559156588602) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953567392) (lf 13556891722) (lf 12953567392) (lf 12953567392)) (lf 8121147495) (lf 117659958689846)) (node (node (lf 2617548835) (lf 9150611991234194735176) (lf 2617548835) (lf 2617548835)) (node (lf 119310502109321) (lf 828752495148138532) (lf 119310502109321) (lf 119310502109321)) (lf 3244321) (lf 15033253984))) (node (node (node (lf 9740205138888510980100) (lf 117653784674344) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 111060070252556) (lf 3288719399) (lf 3288719399)) (lf 103367511432038939215151174) (lf 3359079)) (node (node (lf 3288604689) (lf 8486466143189543338036) (lf 3288604689) (lf 3288604689)) (node (lf 66524279119913) (lf 101166210285606) (lf 66524279119913) (lf 66524279119913)) (lf 123709958062240) (lf 125354795368476)) (node (node (lf 88521223397517) (lf 117656200593466) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042054213) (lf 6789140484234552836104) (lf 55531042054213) (lf 55531042054213)) (lf 1040505) (lf 16643981370)) (node (node (lf 125906229502117) (lf 9150611997831264501844) (lf 125906229502117) (lf 125906229502117)) (lf 927853687049044106) (lf 3178801) (lf 7527046286976412385308)))) (node (node (node (node (lf 1335429) (lf 1116978477548650524) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 1117019159478976602) (lf 127005875364007) (lf 127005875364007)) (lf 1695947) (lf 3277119)) (node (node (lf 80999653353768227677749252) (lf 810742499382820908) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681310224) (lf 101165136543766) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 66526963769417) (lf 3187075)) (node (node (lf 117108525670547) (lf 100062672142390) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244527) (lf 13288128560) (lf 35738356244527) (lf 35738356244527)) (lf 16711999717) (lf 1032232)) (node (node (lf 12819112095) (lf 9150548936441364922432) (lf 12819112095) (lf 12819112095)) (node (lf 98530627489893313900199942) (lf 6789077440436839301140) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3260681) (lf 116561923440716))) (node (node (node (lf 4630585349) (lf 918833285130780712) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 81372987424776) (lf 1400875) (lf 1400875)) (lf 1843401) (lf 3342667)) (node (node (lf 253963) (lf 963864886713696300) (lf 253963) (lf 253963)) (node (lf 101167217803412) (lf 111061009776666) (lf 101167217803412) (lf 101167217803412)) (lf 52232909840411) (lf 94561892663303)) (node (node (lf 10256777044239291965446) (lf 8486466144289054965814) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015575691422) (lf 12751585342) (lf 105015575691422) (lf 105015575691422)) (lf 69826438324303) (lf 117659824472116)) (node (node (lf 123705863954589) (lf 9150539933640156676168) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166948361) (lf 7231952420594004721684) (lf 48933166948361) (lf 48933166948361)) (lf 3211543) (lf 125358687682646))) (node (node (node (lf 73735) (lf 8456192040) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 81373255860236) (lf 24741897609229) (lf 24741897609229)) (lf 14497259716) (lf 3244383)) (node (node (lf 1433735) (lf 7822320306140008218676) (lf 1433735) (lf 1433735)) (node (lf 104465954168982) (lf 93469494558756) (lf 104465954168982) (lf 104465954168982)) (lf 123710025162911) (lf 8456454151)) (node (node (lf 85232590957989897477251082) (lf 1116998268757737530) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 5460866824533992112136) (lf 4765294659) (lf 4765294659)) (lf 8523800663) (lf 12214681654)) (node (node (lf 11476967587) (lf 9150539935839179931724) (lf 11476967587) (lf 11476967587)) (node (lf 14564270217) (lf 7305793449980110340134) (lf 14564270217) (lf 14564270217)) (lf 3162407) (lf 15301853284))) (node (node (node (lf 79174032212100) (lf 7114276904) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 84672327663636) (lf 4228243499) (lf 4228243499)) (lf 122609976533143) (lf 3359083)) (node (node (lf 10805715081) (lf 98964502954036) (lf 10805715081) (lf 10805715081)) (node (lf 106115288719541) (lf 111061815083046) (lf 106115288719541) (lf 106115288719541)) (lf 7181492323) (lf 10470015004)) (node (node (lf 87971467575436) (lf 8456454202) (lf 87971467575436) (lf 87971467575436)) (node (lf 117111478853827) (lf 7305658325498614562824) (lf 117111478853827) (lf 117111478853827)) (lf 991297) (lf 116561118134336)) (node (node (lf 1026919682631049378) (lf 116556689129556) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1679437) (lf 3309873) (lf 7527082315773431414812))))) (node (node (node (node (node (lf 548869) (lf 864776897476165660) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 9150593984532266614870) (lf 1368103) (lf 1368103)) (lf 13758980237) (lf 3522869)) (node (node (lf 1138699) (lf 125351439925288) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 9932505108) (lf 11745452199) (lf 11745452199)) (lf 122060220711062) (lf 3285391)) (node (node (lf 1812111379) (lf 1035926877456089140) (lf 1812111379) (lf 1812111379)) (node (lf 1116998273120780468) (lf 101166478721066) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1603336999258325028) (lf 12885426216)) (node (node (lf 2214846487) (lf 8456585274) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 8191327221019652587528) (lf 125908377247941) (lf 125908377247941)) (lf 3219847) (lf 126456722931776))) (node (node (node (lf 1597575) (lf 85770363551772) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1026943868799320160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14966972615) (lf 3178821)) (node (node (lf 112711552868493) (lf 864785690750566444) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638579237) (lf 122055857782806) (lf 31339638579237) (lf 31339638579237)) (lf 136904298930391) (lf 1138728)) (node (node (lf 117110136283269) (lf 864791190053584950) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705567) (lf 104465953177656) (lf 69823216705567) (lf 69823216705567)) (lf 2040037) (lf 11543461932)) (node (node (lf 12819095703) (lf 8412724209487914467392) (lf 12819095703) (lf 12819095703)) (node (lf 127008023044291) (lf 6789122476433113088020) (lf 127008023044291) (lf 127008023044291)) (lf 3244301) (lf 13691240524))) (node (node (node (lf 4630814725) (lf 98964502642728) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 91268592222216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 5839167571) (lf 3424597)) (node (node (lf 647215) (lf 9150611975841031946284) (lf 647215) (lf 647215)) (node (lf 30239992635415) (lf 91270202834976) (lf 30239992635415) (lf 30239992635415)) (lf 1826911) (lf 864791188308672523)) (node (node (lf 963857191810515078) (lf 1008906380545622070) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592289) (lf 13154238532) (lf 4362592289) (lf 4362592289)) (lf 974931) (lf 12080463924)) (node (node (lf 123708011454609) (lf 9150548940839411433544) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564270279) (lf 8191327228716233981974) (lf 14564270279) (lf 14564270279)) (lf 3195163) (lf 15033172058))) (node (node (node (lf 1237127) (lf 963880277192015912) (lf 1237127) (lf 1237127)) (node (lf 95119165653132) (lf 91268860657676) (lf 95119165653132) (lf 95119165653132)) (lf 1761367) (lf 3514795)) (node (node (lf 7600842271574581133446) (lf 7896125296833490157620) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 31339772813353) (lf 108862657576996) (lf 31339772813353) (lf 31339772813353)) (lf 122609909481630) (lf 94568469331996)) (node (node (lf 86871821664394) (lf 112157300195386) (lf 86871821664394) (lf 86871821664394)) (node (lf 13356277955) (lf 6051198663690790535176) (lf 13356277955) (lf 13356277955)) (lf 1693419988264353848) (lf 14227767354)) (node (node (lf 55528894308389) (lf 112158642618444) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979607107) (lf 855785088431358000) (lf 58829979607107) (lf 58829979607107)) (lf 3162411) (lf 1032298)))) (node (node (node (node (lf 286731) (lf 9150485866255372320796) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 1035945570495938646) (lf 56628540137507) (lf 56628540137507)) (lf 1695823) (lf 3178809)) (node (node (lf 614411) (lf 136347495776296) (lf 614411) (lf 614411)) (node (lf 35737416622121) (lf 9933013012) (lf 35737416622121) (lf 35737416622121)) (lf 66526426882133) (lf 3391859)) (node (node (lf 10403111059) (lf 1116991672091082804) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 111062083518506) (lf 34638576115739) (lf 34638576115739)) (lf 1892455) (lf 14362001448)) (node (node (lf 4228112411) (lf 900825487046672448) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 7231817308207136849932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 3293443) (lf 116561655005256))) (node (node (node (lf 1597587) (lf 94564040146984) (lf 1597587) (lf 1597587)) (node (lf 31339370061863) (lf 1035953265735155812) (lf 31339370061863) (lf 31339370061863)) (lf 1695945) (lf 3260743)) (node (node (lf 7526974222789667537028) (lf 8412580083304722071596) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387137825643986964) (lf 91269800181786) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 136903762026697) (lf 1106046)) (node (node (lf 954862087049461892) (lf 864791192469504054) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 96114251522628260181950494) (lf 122058139484216) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 61030076801099) (lf 11543756844)) (node (node (lf 1318945) (lf 1026926276613275712) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 738671705970737172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 3244303) (lf 125358553464916))) (node (node (node (lf 13221568645) (lf 100061598367784) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 104462731952136) (lf 783720904639398026) (lf 783720904639398026)) (lf 48933972369429) (lf 3359063)) (node (node (lf 1302673) (lf 7527091336166825705524) (lf 1302673) (lf 1302673)) (node (lf 93696104703966975552176150) (lf 104464342564896) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 52232909938767) (lf 9060728890)) (node (node (lf 32437673631771) (lf 900825483422728250) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691389089) (lf 13288456262) (lf 106115691389089) (lf 106115691389089)) (lf 679987) (lf 105565330604086)) (node (node (lf 1008911880453079184) (lf 109959619231816) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1646789) (lf 8191327230915257237530) (lf 1646789) (lf 1646789)) (lf 3326235) (lf 1032282))) (node (node (node (lf 40134925950981) (lf 1117004865827602472) (lf 40134925950981) (lf 40134925950981)) (node (lf 11611177100) (lf 104463000387596) (lf 11611177100) (lf 11611177100)) (lf 52232641470535) (lf 3457381)) (node (node (lf 3288473613) (lf 954862085505450036) (lf 3288473613) (lf 3288473613)) (node (lf 66524279136297) (lf 11006754852) (lf 66524279136297) (lf 66524279136297)) (lf 123710025179297) (lf 109961632350236)) (node (node (lf 15944730714125) (lf 1117009263874179130) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 5903651732698609958920) (lf 1613893) (lf 1613893)) (lf 8523735103) (lf 15301640250)) (node (node (lf 125905692565667) (lf 1117009263874228308) (lf 125905692565667) (lf 125905692565667)) (lf 99740291233317385788735498) (lf 3326251) (lf 85770363011100)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150539909450900865052) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 1117015860944044122) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 6375989319) (lf 3473723)) (node (node (lf 1663115) (lf 7084360466799689891884) (lf 1663115) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 91269531746326) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 53332287332425) (lf 3408249)) (node (node (lf 10182836931262867980292) (lf 963870381587251254) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414162721943142426) (lf 12348489776) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15503777959) (lf 15435874344)) (node (node (lf 6375858207) (lf 9150539929242110165056) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 7231844329804901122060) (lf 1630279) (lf 1630279)) (lf 3178761) (lf 13422641224))) (node (node (node (lf 872488965) (lf 1116987273641295912) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 1117019159881777254) (lf 26940786647049) (lf 26940786647049)) (lf 1843405) (lf 3195211)) (node (node (lf 139271) (lf 9150503889449974857772) (lf 139271) (lf 139271)) (node (lf 12349513876) (lf 104463939911706) (lf 12349513876) (lf 12349513876)) (lf 1117012018962530504) (lf 94567328481320)) (node (node (lf 10256632915856606773254) (lf 918834387998048310) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935550638) (lf 111063425695806) (lf 105565935550638) (lf 105565935550638)) (lf 1630361895557480490) (lf 109963242962996)) (node (node (lf 87046201075363972919820304) (lf 1116998269160849472) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166964805) (lf 7453250299084138692628) (lf 48933166964805) (lf 48933166964805)) (lf 3195157) (lf 14228111444))) (node (node (node (lf 11074183301) (lf 6040272936) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 118756383326216) (lf 1417261) (lf 1417261)) (lf 1531270608053633044) (lf 3391835)) (node (node (lf 1433739) (lf 8486367063997741006900) (lf 1433739) (lf 1433739)) (node (lf 105015642742935) (lf 122056528871456) (lf 105015642742935) (lf 105015642742935)) (lf 105785658228184424664121374) (lf 117656804606038)) (node (node (lf 50031738707987) (lf 1008911876090232890) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115624272032) (lf 122060286967896) (lf 106115624272032) (lf 106115624272032)) (lf 8121147479) (lf 123157516910646)) (node (node (lf 2885984291) (lf 1117002666804592712) (lf 2885984291) (lf 2885984291)) (node (lf 1777865) (lf 7010591500505180471332) (lf 1777865) (lf 1777865)) (lf 3277089) (lf 136354475212896))) (node (node (node (lf 79791760605864921497911300) (lf 1035945568885194792) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 122055186694156) (lf 4228259887) (lf 4228259887)) (lf 122610110881991) (lf 3408231)) (node (node (lf 9731940489) (lf 963869284760207412) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023593) (lf 104464745218086) (lf 66524816023593) (lf 66524816023593)) (lf 6913040483) (lf 126454307012636)) (node (node (lf 86322065875085) (lf 123151745499194) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 747672308155727880) (lf 55531042086981) (lf 55531042086981)) (lf 1040481) (lf 1032250)) (node (node (lf 125905692565637) (lf 1026937271729553492) (lf 125905692565637) (lf 125905692565637)) (lf 113263389532298) (lf 3211569) (lf 7895981168451274506268)))) (node (node (node (node (lf 1597573) (lf 85770363420700) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 126452293746778) (lf 819750800901554310) (lf 819750800901554310)) (lf 1695943) (lf 3309887)) (node (node (lf 81000833945388945089052676) (lf 819749694074175532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 104463671476246) (lf 3691421747) (lf 3691421747)) (lf 123709622509781) (lf 3219847)) (node (node (lf 117110136283283) (lf 1116992771199549494) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956091) (lf 13556596784) (lf 69823350956091) (lf 69823350956091)) (lf 15504023753) (lf 98967589650476)) (node (node (lf 14966595743) (lf 963875881829974080) (lf 14966595743) (lf 14966595743)) (node (lf 98531217785703672605851654) (lf 6125012668180596998164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3293449) (lf 117661435084876))) (node (node (node (lf 1409392645) (lf 963869282075574312) (lf 1409392645) (lf 1409392645)) (node (lf 32438747504683) (lf 82472499068936) (lf 32438747504683) (lf 32438747504683)) (lf 15101141137) (lf 3457357)) (node (node (lf 647179) (lf 1035922479141044268) (lf 647179) (lf 647179)) (node (lf 1499191) (lf 118757591285786) (lf 1499191) (lf 1499191)) (lf 1558297154224275530) (lf 864785690750451719)) (node (node (lf 84023517546408279781031942) (lf 963870384271835190) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 108864805060676) (lf 1581121) (lf 1581121)) (lf 69826438291535) (lf 12080332852)) (node (node (lf 123708011454623) (lf 954873080621727816) (lf 123708011454623) (lf 123708011454623)) (node (lf 1477229061188665412) (lf 7305739396888977145876) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 3227927) (lf 126458199326806))) (node (node (node (lf 188423) (lf 105559156588584) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 82472767504396) (lf 26941055082509) (lf 26941055082509)) (lf 14497259668) (lf 3277151)) (node (node (lf 1695879) (lf 7896107282434980642868) (lf 1695879) (lf 1695879)) (node (lf 101167352037526) (lf 11006246948) (lf 101167352037526) (lf 101167352037526)) (lf 123160269340878) (lf 9060728922)) (node (node (lf 85232590957989897410068490) (lf 105561572507706) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 5682227753418909384712) (lf 5033730115) (lf 5033730115)) (lf 8523800631) (lf 136351656640566)) (node (node (lf 11476983971) (lf 8486466156383682871372) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 7969876236634862157862) (lf 1663051) (lf 1663051)) (lf 3211559) (lf 15435907174))) (node (node (node (lf 900799099506311300) (lf 136347495645224) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 87970862596116) (lf 7449468971) (lf 7449468971)) (lf 122060287959238) (lf 3391851)) (node (node (lf 1187977) (lf 8412724202890844700724) (lf 1187977) (lf 1187977)) (node (lf 136901614297269) (lf 118758396592166) (lf 136901614297269) (lf 136901614297269)) (lf 1876069) (lf 11543085096)) (node (node (lf 86321998758028) (lf 123153758814266) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289283) (lf 7969741112153366380552) (lf 117111747289283) (lf 117111747289283)) (lf 794689) (lf 117660629778496)) (node (node (lf 1026915284114751620) (lf 1117009264277127252) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 42336231399437) (lf 3375413) (lf 918820090991296540))))))
set_option maxRecDepth 524288 in
private def p27189 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16342d686390192002c1f4423f87fa2fbc2058b5b168e31440c885c4804303041028b15011a2b646318021019e03540d581a703462d6c5548ac318a222f4084823f01da03c453c8a5b009202c41fe840708162d545a384bd0b8b0d7c0ad83e90483172c3438638847f042402f808d18ee032411f8241130e05644bd85c50996160c2e881b498ef042402f8c7698fb0234139834901ea320a010cad9004231f40b48c5506b22b0c19d80d1117931f61028b1500421aec63e82d7160609ec0ec82bf15b2318c5988c7f164a01841178349042606cc2ee869d0ba1320e0d98c81819231642e84c7f95b203d45924c7d80421aec16f828b187131560498162917b31540b6809114f11aee1ac8336819b019c03482df189900861028b150d7600840118065019a036c06e8c2b14b631ec5618ad918aa31d459246bb8d7631ec45e8b2498f706741a7833a917b081458a80c104b22bbc12d8a7900a6024413986bb15b2318c6398a5b18ea05a405680cf1892058c15f82d305a22b0c5548b030212076445e4c7580ba03d46318273011a31d40d581a703462d6c5548ac318a231e608480c918ef16ac2d685af0b06161c2c585d10b8e16fc0da815b099204e263ac273067a0cec168833f18d62c0a639c05318e303dc03e4c6f834630aa35dc0c1040a2c5406880d704e20a2c5818b2504b2096c5778a7900a602b40b486bb066e0cfc1a78ad918d630f2636c10b028931ae11880f518c606cc2eb858d0bf60a7262bc061042617742c1859701e6318c45e800300e530f603e8a5a917b018411881370426170434385e2917703cc3fbc13700e616ec34e85968d770b4458180c1040a2c540688b2504b2096c5778a7900a601f452d82310e0a090c38c40c181821fdc45e86bb05fa313445d833c8d7722f459280c10dfe30f439481fd15de079c11486bb160622ec168833c917b1bfc61e8b31117a07f45778235164922f659886ff187a0ad415b805703fe076c581822f164922ee37f80d111751fde0608c570675030606087f71179315e37f80d101ba22ee1458b03164a08c41148a5b15de1b0e026807c81831b0c06080cf0356069c0d1819d16b62aa4561810918ae2d5460a88ba98cb052c03f83cb08fd22ee5a7848708e622ea45ec1ab034e068c5ad8aa9158612f45aa8c15169e121c23988bc840b02541024c61880e0fda601c09718051fde06780d501c606ac0d381a3033a2d6c5618ad909a212f462a8b55182a0fdc24387f7080e05f260bcc15090d2266024807c8cff1a8433f489585a605122dcc5e5019216442d942058512094209dcbef16b5030606080c3030616e4561818d1552081409d8c65067a17d415f82d70b062c0c2ee821318c2074c58a86b7182d08166318ad90b722b0c0c68aa918d22cc40338183187a1ca444c8205028a0b5c581822b04662bbc52d80571859081644a82b703fb07f400e820498d30b4c633c34f066d22660c68aa9003600b408581ff112b2bbc15d81e71132055444a45b998c62b640c180bd017230f4394809302c6059c0b9816902ea006c0168103151e29e401f809d0b4a169c2c3858b0bee16e463281ff15de079c08b4c658306030c05c813b06760cfc14b8b2498c7060c0c2818715862aa462fc09318bd318606180c10e4f0764109413b8306030c06080bd01ae0394145828918c22c0c5928b1516b6076427384e308ce318c19b82bf0426177c2f185870b1a17a42e082450e4e2b0c0b38103021e04ec554472782aa1c9a631c183018602f405c833f18c60a5c56185f5030a160c56c85e7038a09140aa814f0ff1318e0b18167038a043c56c8187155131860ca819115522b0c62fc10f02cd317614b8c5b819217d462cc69d0b55315e5618ad918aa314404584bd0ff2056c0be817b0b960144058858d07fa18e41f4835f08162d1a62ac16902d605b45478a7918a701440564c51882e104c627cb4f182a2d52626c0db01ba0cf2625cc4515dd31260678c4781a20cf2622c1db043d310e0d38144810701940414c4188b604ba61ec527187930fe034828b03b6088261ecc370e5930ee0688c3986b20cea61bc5750e5d30d60358367067130ce00f803103f530c602783d0985f03dc0404c2d81fa01f2615c09302cd0ce61d683af084e120219bc33901c20cda614c38308b9309e251856a984b1a5c300c6a10c0111d62b0839b08e9308e180856a8c131a8c30446478d32191a610c42101ce04041ac4655856e015c0ff46518c861a8c32a459588ea0f8c32884bf0b2a1962327c6a30c9d307e22584c0983b157c19082cc9837123422384529833006c017838e982f0a2412743dd80ca0f740414c15812e108c1b583fa9827042c0944c11825200b41004c0f853230362ee869d0be9302e03280fd00fd302634385c0980f036406f8032980b025c52c8c03884a0fea600c2b302512ffe2b484ba97fb01940808bfb87b201fa5fcc0fd033607225fbc0fd17e10f5607e806507aa01fa5fac2b302652fce5f784e083a3042c09541cd83a2033c0e64bf180ca0f6c04044e194aa12f452c43f3812e0da41f943c1883e01ac1e083670759137e27080e309bd2fbe0cf84f117db108427143d180ca03fc1e8807e87e7101420e83f2849b077c126466b8d4219aa5f5c3e3098910b6216843f01cd2fa60ef8287044d0efe248839b077d) (q (ReplayFast.packedGroup 6 0xcdc15f8592816f024405b80f5191e318456a459384fe02342c98aab15262b5c084805f0836323c0648ad50b5e30542c58ad30b7e1afe239813e8b2709fc04685930bea160c2d585e7048e21a41a486bf116614f40644869953a2cbc02f841b0191164e13f8298829f06740d181a70356060c5828ab115322c4c56482790116042402f841b01ea03242d7858b0b7e09041ac814f066d09061458069019b0b4410f400b85160244643826900420074016803118de164c61c80cf01c6060c0d5819d016202b41fd83fd02d2002c0d380cc801700b463781d3003a0a2c643826900d2023413f886900be002c6498ab316462c7c084841b097a14c41f6824102b5324e11b8259191e324603e8a54991f09fc04684150a62230412385e90b0e16b406480f5155612f456b400b95be2ab45628aed15d2042407a800a98730a2c034833d05a2221c03e8ae795ca2b7c570823b14892b965728a4b04722c5a572c237046a2932434c28b190e09a4421833d05a20b5c54e8a9b046a2a52421c02d18de00c407181ab034e0fec54d8a9515222a9455382590a6212f446040cd819a2a622c9c01d05160244643826900d200842c982d105ae086c15a86c11086323456e8a99160e221c05880ad07fa21a4071833b06b205e454282a90e01221e06780f9187121a6048803107f600b4637828b190e2ac40c6801d00d202b407381690356067406648438d8200c400e8091108603ec05884350856102c04083ad10d2143457281e9110d2b965728a4507722b9a646c24310ba14e442c46c1906a20e429c88328b2700b46378031003a0a2c0488c8704d2081c18c833718920cf419f80b1015a038c0c181ab034e06741fe816907f60d64171859315362a645498aa7152a2a445528279011a03d420d84bd04b21b0462e459384d2017c0668c770a62164c4284c7784fe023458f8ae915aa2d4c12c80f5083631722c9c531106a216c43e88910546157c166860b0b26184c18a84bd15da096459140cd95922c145588b13161e03d413c808b0212002e20d84bd001500860108c770122033431c828b04d2321e0ef825498ff143c1d14c578092020261ec2d1066d18e60668aef18ee18e45818c3d045a315a61ec0cd15de2c0c0ea80610042095c61e80b90186060c592826905120cf419d8c75857e0cfc6414c0d981a0a5a61ecc3d1649315e52d804917e130f60668aef1606075463b80910c72008412b82690512095400e8025005a31bc561808b187a054407a80f315b2296c0ce8c7b17de2ff419e80e705be107c23f8146987b0a2463b809104aa009431c840f18a2039c0d58b5a82a309d403080c918ba16bc19f858b066e178415f8212819b31dc31c802104ae09940298b15164a023413980cd01b6060c0d581a7033a2d6c5548ad918a2017c07a80c90b5e162c2f08151160630f462e8727067e0afc19b4c3d846230f20a8c0cd030631dc0108265162a0234592827303562d6c62881a71552017c0ce8ad901ea03242d7858b0b7e068c561810901c2036c0ed821f029f0afc09b40cd98ee00845928265162a09cc0468257019a05a462a8ac318fe053c145833d06760b4416b833f06b22aa463a805f031a296c079813a829f03340b48639029e054456c834f0391054663b8021164a31d452d80f304ca2c5458181d900c231fc066816918aa2b0c0298639012202bc139808d04ae315c19b833f052e17d42c1840b080e16042f38b4716aa091401e835f02a2005a0a7cc7514b62c0c0a78ad918ae1aea0a7cb3118ee00845928c7514b6099458a8b0303b2018463f80cd0c72095c079816918aa2b0c139808d0392321c19f85830bce09140a7813b8276317263fcc77164a014c31c8c8d160608c463f4c8d964a01a414581db043e0b44598823b18ea296a644c18d026d31ae14582de819b322415f8c7700422c9463a8a5b01e601746358ad904ca2c541398639019a0cec0e4828b02f22c0c54782310e4e00e42ee85830b2e01ca066cc7718d62b646458ac319120afc0108b2518ea296c079805d04ca2c54139808d012218e412b833f06620d3c59880cd0476321c0738583081e177462e8727031a2c0c16b8aa8991705d462a4c87847603cc02e85970bea0a5c19f81c902f2321a644cc7700422c9463a8a5b01e601746358ad904ca2c541398257066e313419e833f069e0a2c5988b030476076414b85f50bf2160c2c585dd0b36084c1628aa9028a042c643ca8f190b00e40394c7598ee014c0328c8498d731d406e8c6b190e296a635cc770042099458a8c7505162c0c592827318ae0cdc19f8c6a98af31dc0108b250462099458a81d900c203d41398257057e084c62b85dd1552160c16985f516620d2414b4c8798ee014c642c63900f9320e14b8c0d042531d60d78c7700422c941328b1500a618e419d835918ea31fe5f88a5a98ef0084631c26b04de025414480c08c73008406580d101f609ac11fc26f0183077412a4021840a2c540608021164a096c53c80f9040a2c540108b250182096c53c809104b22bbc02980ad02ea2b0c0b4823e8277314409d423f8182081458a8021164a096c53c809104b22bbc02980ad016208fc2038b55097a04ea2e5c69d0c5108fe592825b14f208fc2038b548b8b1a7c2d6423f964a096c53c8179151e041c046823e8017056c2e385cb0b0e) (ReplayFast.packedGroup 6 0x22ea020c0b7004209fc046800b00f2318c102828b00d2067419d833d057e0b5c0208a6d14be1adc12c8a6517de040453b841b032a1b1435a8a3a8d8b017c079823b019216ac2d785830b16165c2df86c380e6000c09b46b782021adc11d86c314751ade35b883501ce14c420e8a748d8708d453286b5809a2fc2020c33f04fe0234034825b01de010436186b7105e20e435a84d318422a9a361ca9d00d220ac11a80fd0d862a5235ac83510721ad429e8c5c808303bc12d827f011a01a4020814d031a302c603823b020203bc12d827f011a31e40738019012e1b142988c9098f304240c6805f081e22ea540c07d009601345404c0780be03bc12d833f04fe0234603810101ce103c61c4c07812e1b142988b2a80830cfc0348c07156a30ac62a8173003600b40b481c1056e01f40fd804115c1301e0778069162e302c11d8c9b14822ab407e804d180d302e19f86b7106a20e429e80091842183a58bc33f185631540b9801b005a05a40e082b700fa07ec0208a4504761bfa020c0ef00822b9404e8297108716941a5c69f0bed02de010827f011a002c03c8c63051601a4535834b033a0cec19e82bf05ae2a6c5f78b23162e106c12e884315be2acc0ed8c2b18aa05cc00d80b6962f2a6c58b827f011a2c8c20d8843156630ac62a8173003600b40e082b700fa07ec5258adf04721bfa421c19500be042460585bf1086162c0b785af150e032407480eb149631de025807c9817065402f8136959b012c60548438b7a16fc2c3858b0b8e16bc0ad80c9097a03a458f80970ff31074073434b84fe0234145835915960cdc19d80ed05ae060c0d581a315362c8c55980cd883605b463c407998c60814145806905a231ec19b8c49067a087c19f80d501c6060c0d581a3003a00c40e981db02fa0fec03c80cd15962acc5358adf160a2c8c58f816d097a09743fc40cd80be03341a58c8f04b2096c532434b80be2ba46498c76819b05f45348add15622b245878b1304be05b425e87f880f3069c06a820510862a62005c28b00d2002c0ed80cd00160a2c010888700f2060c0d581a7034606741ac8337057e0d2a4cdcc97019122ee45d80c88b1b1a4c2df434b93360244643814f03b6014c03482210b1a09e456685170a3607fc12b8c9900be21a41a58ad7169a106464f434b8836017c13c814f193e290c079834b18b9327e07a834918b932665498a9d154e03d41a4841b00112ca656983491651325656b8349165d2b360298c9490d309e454e8acd156a017c08480f5026e21a464bc5bf18fb1a4c2d7499b86b2024464381db00a601a4110858d0a2e01f4243814f1056017c64b8a431482294c5268a4914b20d2420c847312a6266c0a98c7c992f017c13c80f304762ad44348109117716c460481368b1b053c5658ab3160a2a6c591827f00be042420d81370b7e162c2d780c901e204465f88a4a80f30a2c443800b03b6014c0488c8700d2008419d833d01ce0cfc1ac82bf05ae103c645811104ae053c03c82210a1e22ec6038c97160a2a6c13f805f0212145c03e8b1d149604dc2df85c10b1616342d7862f019201c41cf841d06c22c7a64bc279081e01a428b807d1056017c64b80f31871325e5298a49083a10845f98a55090e29642988473140130e606485b3053617f62c885fc980f2ad4559823b00fa290245dcca700fa20ac0c68ab504762902415ca9d047628fa03cc07917de183e2f38ac1032a2a422f3c18d03222a9a03cc2bf0bce2acc5828a9b021201e460a8427163e325c59142f9800e0e7a03ccb1d00be2c5c0ed806900fa292c09b85bb0b06165c30782f9054a08042858b1b007a0ee403c45e7829e103c00480f30bce2fc452445e781e601a403e8a41083a2fcc52a853110f9002613c829718ba17d4004805f00c6160c54c8aa30bce305412385311549053e045808d156104460ed8053193a02de15b81fa80170a2c0488c8700d20084134800b016e0cec19e833f057e0b4416b82b5110e0d640738c8b029e327408888bb187220ac64c82a9160e2a7458b8ab504fe301a64cc111150e29ec53e8279180f0634045840f0122017c0848c5d01e6327c64c8c071499327e0488a3d180f012420e841f0162301c205836c98732ab46518c38917709a41ac8c9d067e02446548ca1085602c464f8a95155a042445d4c9f84b22ac454c8b07193e2a12654cca3194a0964653cab3031a2a6a652cab1031a2a62651ca95031a2ab261cc08b187132865598adf15362c5c5438c9f8212326264ec09102f2314a64cc05f05520be409b8ae795ce183a61cc40f04d2024456f8a95155a2b7402f8109117602c405683fd02f20444603835b07e204dc57485bd0a62161c31b83ea9177017c01a804911762912573c69d0b75053e145833d05a230e40248ae6816f002c1458091190e09a40348021019e060c0d581a7034606740a7808d04fe326405b821f05a222645724c9b956a08d45594c9995be2a545568ac515da03d420d8c7918b302440b4816b015a014454040b780420a2c0488c870016053c13f808d033a069c0d58183019e02dc5658a9b1646106c62c8a4b0092325264bc531097a21f263cc05f18f13256034807c98b3017c01d80f10b2701cc0648c590b2d02de010828b0122321c005814f03ae06740d181a70356060c071826900d2096406680b706b2))) (q (q (ReplayFast.packedGroup 6 0xfdc66883fd19d700dc04f4291869e0cdc15f8c7b0512039406b806104f20a441ef8c1507f6335c0178c6f029e03242d7858b0bc233241188a491036076428882189993018439382170a222c32148c34f066e0afc63d828900c209e41488a55161e03cc118808d019231f4393429182d20d3c19b82bf18f60a24072819d0fda018413c808f19d6322c66485310522337666e8231147e29040848cca852303cc5208bf310fa0a444604ccb80c2032466e8ce10b5a08c423385871482139c2e384e102b5332654c80cd1992332a675c08f00c209e466f80c90b5a16bc2c3858b0bd216fc2f08ceb153203346714ceb811e018413c81d90e4e14c4118824704b628ea671c1371531337e07980ef147533760a78061019216bc2c585e10e4e2a640668ccb161d335629086c0990b08a41188a44980f097c12d8adc8fd701943f5819d069e03f40e4807d1952006c61547eb80ca1fac44cc0ff00f91fae00d8049009a012c6378c6314c605f45628a7f155605bc12f82290fd51fb603381a705a631a419b8c49067a0cfc06b80e505121fb407a80ef199e226453147ed98be053c03387ed15622b240a2801b021601f4542817b149205ac11886e491771a4c2cd47ed8fda317c0338145003600bc03e83fb14822af411885310e311fb662f8067028a006c017810b00fa0fec0bd853f0b06165c2e888bb147a2a2c118853110b621f40a987ec91771acc521816b036514fe03082790b56177406484150832206c1188c8f0a7614fc448481b94aa305452946b380c208c46424087804209e40058cd5010e22ec03381a705a631a419b833d067e035c072828915e2051462f8aaf158e0614673802f02160fec541817b15fa05ac29886b31036032425e85ab1602160c27185d109d206da45dc00b010e335454b88bb030e06546718ac6810f021c045808d155e2bc40d18c0699ab03a40798a4700ca337245dc8bb00162a5c66a805f0042339c13c80c90b5616bc2c1858b0ba216fc66f8af119d62b1c0ce8c7b069e03440728337057e338423384e7039e2c0423584f315fd33ae66a805f026e04e415f8467066e0cfc0dc84e909be2c0423984c9099a2bec5118c150a622bf266fc0950512094412a8c63003a00940ee8adb046e31c452348bb80162a5c02f802119ce09e445d8af1012a0a2412882551982095c0168ac718de03d40c38aaf0116316a45dc00b152e335402f802119ce09e40468cdf158e03d40c380c90b56160c2fa88bb19d30afc19b833f053922ee02f808d030e22ec673c4150832339657e8c1515f5337e046800b19aa008413c819d18f60d3c06880dd01ca0cdc15f8cdd19be3394670841b19c533960ca8ce397de2c02670c05f0192325c09f4cdf88ce336c2738afb1602305457e853110fa13444484cdd81e603bc523889914cd3356081810919a9336e233847309ce2c0266cc6a30c21335e07980ef18c228ea66acc6f155d334e071833c99a3025c60a83f7080e29ca667c0f501e6290a666c9b30aea26d2665c08f194a2ac406485ad0b5e161c2c585c70b7e056c09f84bd08ce139c5894cc9840a03a407a80f301de2b245248a69033a0d3c032804900fe02440588cc78866073a1a5c205034630ac0868a8518aa05a413c8c8b14d200fc04e834b0b4933160c3818d15550d2e1a58298998709645324cc1833a31ec16f833c997f2bf42888b489087210c0504cbd8d3e169262dcc5b053132ee5578abd0a22305455d4cb994e61fcc53b4bf397e6290a2b6c56d144532d602980ac9957023c65a8061034e1fcc58981911956032462e85af067e162c19b85e1057e085a65ac06701d203cc0778a49196a29a2655c1a70fe62c4c25e8191011e018462f8257196e032407480f301de29245348cad079632aa65bc257011e01842d685af0b0e162c2e386370bc2085c10a82bf00220054624833d02b60fa406b816907fa026c0598a68996b01241e5807e98fb31f42f04cb3838a0d623f9c4270fe5303e57e8a55191e03cc6074cb1830a05b4064809f195f16ac34e85a2995b024402480ac9957019c03f8ca98092012c0bf4c61883a3182653c41508322d2217cc5dd0bca160c2c885970c620be2651c58b194316bc0644c9f819216ac2d785830b16165c31682f985f201da64dc6930c5932661328250992b138c23f4c9380c2018c57d4c9183a60952647c1d90429321e58e8c798a220d841d14c6181223182610c17903911aee16f86ba98170d8423983a2980f30ac1448b17805a0952536c28904a921a66458aca9057071427147f388fa139a05bc415083201e658f8c151639010660a8b4c8017002c6318205051601a4010807900822c145348b0704f2022407780b7033a0cec19e82bf05ae2a6406686c50fe632946158c5502e62c5c00d802d056e097c0fd8adc8fe7017c45d46c588362fbc58940cd820604246378ab0816f2c14077808904f20a2c1ac8ac9066e0cec16b81830356068c54c8b13019a2ac2020c021001601e4631828b011a09fc05b804106b20cdc19d82bf05ae060c0d581a302fa1b1412d8a6d083621a4077825b10562a4c54883490fe529b656b8ac1192a1fce0b687f29057017c13f808d019216bc2c585bf026e20ac0848ac09057017c09b813d002204242398c8f1576305455e46c594c6297c53b8a6101ea017c20d86b78212) (ReplayFast.packedGroup 6 0x15c1188aaf03b608ec55a82b30402142c18a8cc5156e2afc22e8bf50f6633f43e081c509161f52662c2d11989313662687898fce15e43c44cfd8fce1dcc18f878899f3077c1438254989b0c546268cdd8602241a662caaf190308c455946f98e8e1ecc08a86f8989b0c540898c050e322ad43a382f505521f945568c2307ba290411d8ab2980b0bf415b4a33954e28c62b98aa8945f006c024818102c91f7e64081b68ebb1a1c2d843158ee60c543ae83250fcd184606780db18ed17ae11b8aac862b1dcc3ae8cff0f120c5438c85eb0fbe2adc5938353012606643088167021a0ada3efc359033a0cf414587df180a2aca3efc19d112a31bc64582b7005a006c63181fa8bd70c5438c8a2f146228cc19e828b0cae08342f58c6f005a006c10083090a3a1f7a2f5cab3046229042f58586946728c451781a3034e06ac5608cfd061128c651783150e322adc58c809306aa06640b38163191600b4011801b038207ec03e826b149e0954118828715ed28be181890799ba1f9a32bc08715e50c563f38cff062a0ad415d81130cae241c1a78895189a33e466285871565241e15d871919f62adc5718135012604340b28c2b0242036c07080cf034a01f459d8a4f0f96134411687c115ee121c28b82248caf0c2c1818788862b0c54308c71905ce1d1a306c6a10cad0c563f3855f05461c642ba8907062a184430a86a30d3217fc30682ab059a079c1068a2f1462146c5194a2f8a42149c51749078fce15d4485855f05461c6418a86150d321834166820d0a42241a67ec4c70fce1f2c26584d10faa33f43e04cff8af21f9a67ec4a7090133ee55b81a1153d33e667c81a703420b4c0a2810b14f933e6548889514f51916350864499ef0a841564cf585420c52678c255161124ae19f892b19e2261a679c8ab119a0c7c45849b59256256a4a5c0610e4e084c6488ab0925724ac18d8325136924ae4a5831f125533c6190891c99df07141aa4ce985420aaa672cb37082a2cf2665c093199533762ba87e499ab068c19e4ccb84a6094401680e11855330e11e8c8b0b1629ac12e8ade993b06646454a398afa28e262fc83706b106860d08c5e98a7024c6294c7b812600dc01c8a6f1512314e086817702c920de07c8c9c8b6f16dc34f8598817b008405e883919aa20da61dcab10a622af205ec00b017a314c117823504762b6c61d8a4698a7002c05e8af5045208c45708a4d18771ad4617c0cf01fa30ea602caaf045e2ad2270c4e114812cbe597822f1601134e0aa84d3158120de2ba88368d7f09cc13a8af0819b017c5898b0d019a065435f40bd817a021a530c417082633924d0c1a705a60cf2460c23715b522560868c6e906b033c06a8c528fd71fac41a8a5d02d6298241ac17102da29f23f5ca7f155605bc531434b80ce069c44a40bd8b0e060c05e80650bd630ac00d8c2d0b0e02f42f581831856043400d809302c601941a546c195aa061c55245eb80ca060c2f5801b19521b0444a8c068d830d3c07e81c88bd701945fb8c0705a6312403e434b98e2060205ec587017a060c13a8061040a0d2c4608835115623341188c8502aa134c5248a4103b230ac123802d003600bc081810d0bd607fc6028a3d0d26142c52a858914a20d7c02280168697161c0c1802104ea081c030820506962fcc29886c1180e024c61587eb005a006c072833d06760bf40fd8c851341301e6628a91030a2a4a360c021040a161c1a58bf30a62060c10382d318be0cf40728c070322061456b8a4309ce11f411886c0980f081c5208abd04623054360c5190d812fce0c18ac9030a061c5588c5f15310d2e2c380bd017200841028c6918f6035c07287eb194a2924118834a8fd709d410380610a621fac11889a18d82143c445c519182a303a3f5c183147e29540c683fb148200bc61546a5826e04240828a7c8b8b091c2c8c0c90b8a17a22c5cc07198629a22c3c541017d0f7602683dc8a83019407f853f87b602120a8c419082a103c0328cd1194e29d41e58049185d02fe05f8021010e14fc0a884150832206a0a8c021010e02fc29f80f500c209e40a88a49011a032414885ad0b66161c2c885e90c6e1a24352858b04b628ec04885408b1701840108279011a03242d7858b0bc216b42c385e903b2091c298881b0a22086415f8c39067e0cda2a0cc85011a09e40298c6114aa14c42a0850f0a22294c03580fb083e0f2405883ad07fa0d6c1f546a583b2023413c825718c6091c2988c6114a9054604a828904a2095412b8c6304ca00b40e98c8518de05440458a408a7f08c4352853f0e3a14f438c4583961e3054586453f846203d40308279019216ac2d785830b16165c2f080730e3a1c64002853904290a460308279019216bc2c585e10b56160c2fa8290817f021c030802104f2002c3f580bf199e290c118853f15aa305428c8ad30832144435c888b0d8a2b246468c5a8a7f018413c808f082a03242d585af0b06162c2fa85e10a7e2b24362c0950512094412a825703a6054229fc06104f20a466748726817f1fac3f68279033a31ec1a780d101ae0394144833703920afc0b480bf0522318c0558c8b07ee14fc36280f3149229045f9853113420a5443e46c5829e337229fc14f157a2a9452a810901e6332a05fc0bb017e105420d84190d8a206c29f85830b4633b45f78b5299db)) (q (ReplayFast.packedGroup 6 0x29fc364857f036929fe5318c5314fd348e07581a30306017404e85a50d3e16b4690c0c91a3309f468c4d1f9196302c3638199034a068c0c1805d16762b5c58980f1011a09f468f80c90b5616bc34e86930ba216fc36483431645347e0d28d1f16a630545a6841916b5347e20a8b5a9817302c0d282bf0b322c044658b13029a058c07180e101b6035410f803107f62d6c2988b52981716640cc81a30306038c07080d500ba302c55a8af7158e298467e8af11996095412b803103ba0fec56d8afd011e2bcc1a18277046e317267ec59914c2068c57b8ab5029a058c0c1805d011a09f406485af0d2618b467e8d1d95fa14c45814d01806e00e45338c53150533f62cc8a610d8e038c06a805d182a0fec57d835b06d211cc1ce83b915f1302e68788cb0d8e068c60586290c5a18bc34e86930d0e168c2d785c119fa2c246808d1984fe2cf267ecc0b0c5a1a4c2d788cb0332060c02e8d19159203c467e808f0192346e1428b149a33302c31686930b5e06640c1805d00da023413e87f70191345e58482c3160d34461a1829c9a172cdc1618b2a98ff232c6228adc9817302c67e422781c6038406d80d5166e30541fd8b3500620d6c2398c7f044d33f646582bf0d8e06640d281a30342060c07180e101b6035402e821f044a00b4018816507f605a456a8b37161e03c4046827d019216ac34e85d10a2e06cc5a4848706420c6c23989749817232c15f86c7029a058c07080db00ba33f429882250a1e145c6058b0c988b038406d8c4499fb0afc67e86c698970afc07080db189533f607080db00ba08942878c0b0a2e2d3a363c599029a058c0cc81a5034606840c1805d152e2a4c54f8aa7119603c46838a99011a09f406485af0d2618b436382bf19fa2a942988aa899fb038c07080db01aa017460a83fb154600c41ad8369044e2a842878c9187720e7a518c50f04411b1e0d081a5154e341c0d18a9f0b322a5c4658a9904fa066454980f10306017404680c90b621a1c30e8a9b068628c4196459d81c20354393821319222a622ccc1a10346167454f828103322a4c0788599040e0b8402e8355153608c41a186c71a1516760cc806d0b3a1fde0788ccf159516762cc81a10346081c170814d02c606640d2818301c201742ce8231045a2c645918acb018233f434385c10bae344468a86c88b3b16640c1859d0502167a361c0e101aa1c9c1098c911591167e02e859f0cc617941098011000a1fda2cfc05d0b3e170c3614d0f8836314263ecc7d042d16762cc81a10346081c1708199034a060c06a805d18f62b3c59d80f100e6165c2cd859d0d3a1a4c34385bb0baa344409b813d128a040c2668d0e9a2b251418f89189a272b5460a8ad29a23175c2e0818301aa017409b813d02061324687c16502d206d2681c0c9065a16c4343861c8d93060c06a805d026e06cc0818d028b33068c36482c90b3234361188b188d9306640d181a100ba2a4c54f80f105020d5467f82310686342c36483250da9342e0d081991526068c54f8343034a2a9c68381831a1303242d5869d0bea0a72683c413082e2a9460a8aa28b3306640d1805d059231ec56780f100e6165c2cc869d0d3e16ac2dd85a51a02341613a8b189a0705a40b24d018346066456780f1034a2cec0c1805d1a022a24082813908e62cd460a8b37011e104c0644d018346066456780f1034a2cec0c180e301aa0174629810d14de059404481690192104c20b8ced166d33fe58c82c9153533f613d81d9011a16c42f180c9043214ec6288b5a99bb24ac4ad4cc58b6609142f6c6630bd9030656f8b05012a0302661cac306222c52657c3fb163d187e0c7808b0c3d31360ee826a9887042c1a546338c4218ca30fc32902b2187c33185cc984b15d44084bf5984a33a255fccaf019116de029826503ba07ea08bc5b7022d2ad607880eb158e32745334a13820e041455781a1152d1a960c08a1300ba01d42cb869d0b761a945498a7b1532297c54f808d02e233f437582430f111a9635281370126040c0b24a1383063154603490d960a0c4458c48cb812a33e2120c1db048122c6085806718851e2602e80eb013a01d42d3c8bb0b4d1cae084813682c7058c18a882b0e561e223aec75d01911cae0d080930332322c63182e119f209aa0b1c8b102c61e24415819919962b74661872a82c71f9c4158093062a232c48681fb120e1e240cc816302e60adc60282ff142524360d0802d03b631bc17048cb8126006c02b805302ca059c0cc8180916320ac049871903c222c43c4819902c6322c0b982bb04de24340f188cc916315d438c81e11056024c18a806d0f1206640b18c8b02e60aec5728ab503c609bc46688cb0af20c044584ab5862a243448583010af22362509c5791365241e2ba87e68f130c543c48cdd120d184e35086128b1b01740788187036604dc2c685d4920f0d643c4482b862a1c64559882b120e290411d8231156a2abc1688ab706aa33f2483cc4d14fa019402588989057313453e882b148201940258c2c90572acc6268a7d062a1c6411d823704622ad45568aaf198a0acc02b81db05aa2adc100850b1426241c22e848109062fd40cf8427105633f2483c719156608ec55a8569120d284e559871904762ad455f856919fe28442ba8a1299ff1f9c3e584d117de2b0255fcab30e3208dc5568c4d14fa) (ReplayFast.packedGroup 6 0x21e49389a5064a255203dc001158e067c58080e1026a330457b8599155e0c4403d895f12aa12f42688afd182e254a03dc0e1026a00045638cc115ee09f40cf8b0114c206ec5798599155e022c0c180cf01aa01740798c3904ae096c12c8a67196a2b6a000c1b5051e00040d7813515e6021c35d4001835603c42cc818301c6035402e8a13156a16a42ea85d70d261a1c2c4859b0b7e17842d885fb000201cc118820b04122acc591808b0212032400b841306b632ba000c0f10306038c02e8001000600dc09c807b0462082c59180c908e6104c6688b1e80f7119c07880e301c2036c02e807b076a174c0608b2304f6323c239850f07622c722e9c0f119f916a650980f1030601740d981690b5216ec2e0869d0d0e165c2fa85b10ba601cc01a8037007a300467ec2750539300606780d514d6348c58d45d381e216640c1805d0462082c559808b19f916a60c180f1037206ac2cc805d0b5208c45598b23021204e426484cd0f9d16a60c180f1036605a40dc8ab514260afc19b81af06b206ac2cc80cf01aa0174600810902da174c09c85f90b521a4c53b8aed0b36014c0578073007a102c5a24c01955a2b042d481390206041453e805718012ad607885990306038406a805d045a16042cb859b0d3a1a4c2dd85d50bf206e40d985d3156609d414b825704b2094455845d382d206ac0c1810902d605b409c85a9164629dc5468275052e095c41a45a989921334440458180ba08b401d8072836b16040da8a128b0306d40d781350b3206b414780f1030601745578af702121cac2c0858d0b7e299c0b4816b0d262a0c30d88350b522bc413e832386220ca20dac1af026a16640d6828f01e206d45578af70b02299c191816902d62a0c41a85a90b322abc57b8af104fa095c045818300ba2bcc5818ce7187116a612b805d04ca2bcc56d8277046e00ec14b8073117617e2191c599155e0a3c078818301c2035402e81b3063a175c19183110d0e2bc42fd825504a2077412b8af315b608dc14b45818b322abc045828f01e2060c07080d500ba05b40d9831d0bae0c443438af10b52094412b803701390c76084808b0ba605620dac1af036a0d5455a41b5859206d2147c33f051e0afc19b831d05922ad40daccf119d6166455b8109011606bc09a81ad01e2060c07180d500ba347c03a85970d3a16042dd801702720d6c23383fb09be2cdc27481b49a3f033c06a8035006e00f45378d23166506d62cc8ab7011603c40c1805d00ea165c2cd869d0d2616042ea8017036a0d7c6928b3299e3038406a81d303b233c2675c1af026a16640d683b519d62ccc1dc83bd166a2ce423b84ed09bd33ae2cc8ab70212022c0d78135035a03c40c180e3019e017468f81390b761a742d185d11a4a06d4274844507fa102c6758a6e9a4b033c06a816b02da2a2453780511a47102c0574d1f81c6036c23384df09da2ce42368d2316692ad62cc82bf066e0b2455b8109035e04d40d680f10306038c06d805d02d2347c0da85d50d26166c2df8ab502720ed423384df09da2ce423683bd166a2ccc691c3670755347e0d7859902fa0afc19b82c9156e042409a81ad0306038c067805d09d2137c23381390b761a742cb8ab5076a348c59c8477166a0ee468f4d23876a13a407180cf077a347e222840b16652ad615f8337026a03c402e807b046233fa2e9c5c90b8e1a4c34f85bf0ba604e40da846709d2137a18ec33f051e0afc19b8af706360c843bb428f81e216640c1805d063a284c557808b0e5616ec2e0869d0d0e165c2d88ab501920a3c56d803b00e608dc579428f81e2033c06a805d051e01cc01a803714ce02b457982650d7d0a3e1478af2956b298458081ab156a2bda640c0f1046209d42cf4a1381e2060c02e8a1301161cac2dd85c10d3a1a1c2cb85b1190208c4116818301c2030413d8cfd81921b1e05b8b24863b0c74509808b00ba060c509872b0b761a742cb8c81045a08c42df86930b9204240b480e10d8e056c0ac84bd01822c8c11e81ab12193206078818301c201742cf807304ea09ec01d80c0942703c42cc81831426167c605c2751565284e2cc8c808d8f06bc2cc817d18c21b1c364c231163d1b1e07881830b3e0a041418639166d0c760d7859902fa05a4078813503060174557808b02121cac2e085bf0d0e1a4c2d885c902b2056c18e8c6115f90c760458183097a2c040d582e115ee24ac18e83e5019116660c180e301c203540d181a5033216643638c0b0d922bdc5808ac719fa2bc4665825504ae00b4018816507f605a457e808f14262ad61a18af29427340455a81b30b1a175c5098687150616a4629809d14cd1b264658d1f1a42343c3644d21811a02240478c7b94d229fe6308b0e8d93232c0cc81a30306017453f8b09159203c463d86c9019131ee4658d1a8d931b1c0cc88cb159203c40d18b09181616ac2d7869d0d2617442df86c906862c1253fcd2318161b1c0d1818300ba29fc0018c7b026e09f44cd4a7f9a46302c36381a30306035402e8a7f02ca040c09b85c10d0e16c46904d2383321fde03687f694ff066403687f7034634640b48d1f18161b1c0a681630332060c02e80c90b5616bc2d88a7f0d3a1a4c3438d230ba216fc30e825b048604f45658b19036a13341974a7f98161b1c0cc818300ba16ac2d7869d0d2617442df8137020a)))) (q (q (ReplayFast.packedGroup 6 0x105c59b8c151669000600081a700de01ee03d8283050a2bda03dcb0305022cf2037c28f0002066c0d3807b0b32060c07080d500ba01bc5818ac315b22cf45ad8c51011603242d5869d0b2e163c58a825503ba1604577458f8b322b0c045818300ba314406485ad0d3e17a42e380e3019e035418881d9048a095c45e815902ba000c25e8b5507ee0ff4658813b98c229e2037c28f0002069c03d859900de2c0459d8ac102762c4c188858f082a1064020c04116a5163e09d8b1303b21664560808b0306038c06a805d019216b42d7869f0d2617a431682490a622d4c60a83fb169a0d6c1b48511069b32445a2413b8b322b04045818301c6038406d80d500ba095401881d303ba0fec5768b53045a00ec20a844d0192143c28885ab169a1a74165406f851e00040cd81a70306017420d835500de163c04580c90b5e1a4c316813b069a2b1c57b8afd15e615cc2ce45c3868626921a6c0e10b860d34118822d0181170e0d3819b06aa038406a81d303aa33c412a80c10ae62b24587859d868612f44d2434d8836060c02e808b019216bc34985e10b561a742fa81a703360d5410982bf0b8615cc2ce834d15aa12f410445c381c203545848b1904a216e612b82988b3b15cc1a683430b3a08221a6c08b083626941a6859d897a2c7a2c7c001034e066c1aa841b0b32060c5578ab715562acc2b9823106861b541a6406f8002069c0cd841b0b32060c046806f155e2adc5558ab304620d0c1a642cb8b2e0b2a2b6cb09161e15cc25e8a1e8277038c07080d500ba0f7c1fd803106b60da412a8b0b15e20f342c1406f88360a3c0c1805d011603242d886870c3a16bc34985e10c5a16ac34e85a30002066c0d380e301aa04ec60a83f707f60ff41ad836918c215b42c7806f14e605b4676458f81162be4533803d02da027a037c08b00ba1444647839f00de0ee46588a708adb01745638ad315a20f362888c908277060c09d83cd06f22cda1e6c57306220d1c195413b82762b3a1d9c53112f50a3e000819b0fed04ee56a83110a6212f44bd400180f600042cc818301c2035402e8a91152e2a9c045813b1a0e0a3c54c82550062077454a822d15520a0c1d9844d01e62a6a1d9c0e301b6143c2888aa307660eb41e68480889b16e410a428f80022aa40008a9704f601ec5538d070b322a441478aa506f312f4163c5310ad90a3e09d85991522022c0c180e301aa017460a83f707f62a8c1fe802f003e0d6c1b48511154200f41dc839f0c5218ac316869d0d3e1a4c31385850b5e0de400b80c9089a041c07880eb14f62a4c52f8179025501ee00081a9152e01ec1188a9a80f700040d481ab153e067c549807b06862a6a03dc00103522a5c09d81ab153e0a040cf82e100ba01ec10a8a9b0b322a440458a9f03060d544da8aa90a760d3209dc0e101aa074c0ec8255153101ee02e8001035206ac54f859915222a5c0cf8a9301e201ec14085dd0d3a17d414e8cfe80f70a040c180e101aa16742ee85e10d3a1a4c2fa861b06520c4454c825104ae0a5c54d4001826a000403d828f058e0c6416482e10b1e174c09d85fb063204d42cc81ad16460424164828101c201743a683110b86084c0ea80c08b87060c2f285e10cc61a4c2e1861b027e0cb426684d1010e06fc4a04631882a1064689413b800201ec14782c7059204d418c82e10b1e174c02e80f3027617ec3188b5a8bf70b242c785fb0ba518c604582810c622c4c18888488c63060c07180e101aa0954128803104ae0fec62e841516a504ee02e82810592163c07985d3011616640c180e101aa1b0c3a6813b0ae6106c681413b8276330c311c25704a1174e14085990306038406a858912961784349861b065a15cc561458f8b3208c4559822d04620b24070874d06220302163c07b058e34342cc82c7156e000403d813501c20c1c55a828f18022cf42cc8ab7011604d40c1841b069a33fa1b2c53116110d36141805d01e63422163c0e1026a00041838ab500f633042e985991556022c0c18acb01e62b64565841b0d8a0a44564428f800204d42cc80e1051e0c1c1638ab719822aaa183c19f03562b3a163c28f00f6000409a80e1058e08c458c8cc115950b1e070813500020a3c55a833f00f6305c1708c01058e09d467f42cb875a0ed403b42c7959e30041628b2705960b1c6788109067e04d402e8307042a1794331863106ca2cdc20984bd06990d9607180d5182a0fec59a835b08e6105c1d1430781c6036c2878b3d0a222cd41e483c1076212042798569039a2ffc1838363824a118a1a6c08b030601742d9858f0b9a03240ad80f302d2347c1a680170c460d8c1b286a10d1e1542600ccf1030601746828c010425305e03d8001026a03846608337057e1b0c13a8aca8d8701740c186c31803179433185c30e552ad659d8cc115ad0a3e03d813506320b841474a6190a6284e18f8848924f08c459145fb85920a040c1805d033e1cac2e086870bc61b0c2e9c231159516a62df872a8b132b040cf8aaa851f0b243a6831f0ec101ee00081350b32038c07080d5155e2b1c660819f05c22bdc580807b041212f457e8c1507f62bec243803108e609545788311122e0c844ba42099a2a06d618d832112f901ee0008ac7033e2c0453080e1026a330457b8599155e022c0c180d500ba01ec578825104ae2bcc07982771871) (q (ReplayFast.packedGroup 6 0x17431685e1073e0ee457c8b1b03b208c410a4009897a0644045805d12822c142c18af1161603ac01b841704620ee400480c892e70ee403748bb846211323fbc0c90b561a742fa83450539060e04b83fb004e060a05dc09504aa009405d461b963e2c3c18c810101f62b541aa85c994ea09ac2ccc25b0b1d060e04b818307ed02ee04a825104aa039c0ee80ba88d70e740d6c467028d067e12c80bc830710ec07340bb81f609ba004c5af117601da000c599001203cc559800901d6038c3fb819d033e06b46688a010176000459d8b5316b60c441d940018176280400480eb01c606b466887f7033a28144bd897d000215cc30d4001940228144be87f703362aa4000897308d613345ac84f312ed00060c185990002232c0a78a010fee066c0ce80bb117a172434985bf1552042402e8a7188ce04e2502c7f7033a000400480f31196243205dc0e3000206b450087f7033e06740cd88cb01b62c245868a9916262c542b980bb140a11ac58883c70cbb145c1d840bb800200244658b150fee0674584819f162615cc0cd8a990212280405d818300ba119c26c865d0d2616fc09c4a01835a038c00480f301d6334458f87f7097a00240cf894b81e62c8a0d6c7f7033e06740cd800901d600044658397090e252c5198a01062225ec4b9897d14ca14c42b983ef035a2a9a532cb5b08e62aa2500c397090e2cec54f8b3d14de11cc630861b140128ce1cb848716122a645898b1508e615cc502494b8fee067c0cd8397090e067400480eb01e600044658941129617ec18881ad07de12f459141ad827606b4518cc6114ed0fbe5aa8b530ae60fba2fdcb3b14de12f42fd494b8daa318452f4941962629a425e8a7e8fef1fdc00442c7858e2cda45ecaa9167a0424188815e90932b4c2e9816d19a120d654f8aa50f13089c19442498622092236acaa7097a2a92361caa9082a2a92352c583082a2c5232acb351676305425e8b368c53160c25e8b128c3714c459b45f988e604e22f5c14f0bd625f40af8109146517ae661831115322c4c2b9847309b116a622d84ba8b370ff41fb458980ba04e21f7c4c7072e121c4be8975097a11cc55243e782c60de661d8ac2869b29d453c84bd065314c41f7431d8ae612f440f430784fa346a0d7c5af0d2618b41ad803100ba0ee4518839e8013000400481af00162c620d7c0090d8e00044658009160a16645598311035e2c7460a8b1f164a0926298856f130d089e13e8311002600540af83e7049106be2cc80011196053c0048b0504fa060c02e80c90b621a1c30e85af0d2616fc2cc8009156600044658b050622060c07180e101b6035402e8b25035e2b2c1138b2303522a6c0848137063a0afc0b4816b02da2a1c5358c4504d220d2113c8cb160a09f4188857312fa0cbc25e82bf163e0fec018821e835f0e5c0cd819f1536121c59181ad88e615cc4ba406f80ba327a004c1ad0b320004465814f00ba002c2ce8009060e2b3c55b8b3d16122cec0cd8a9f02120de40374009835e0004465800b0b3a06b42cc814f030601742d48227019200242d78aab15920d54349831112be256c31685310699089e20a82268013067c0d680010016232c2ce81af0b5216640a7818300ba03242d585b10d3a1a1c2fa861d001215cc2c48b1306220ca415f8c450b362bb2004c5990002232c0a7800b0b3a060c02e80c90b621a1c30e81af065a0afc19585ab0d3a165c0cd81ad0b52002463f803b046e01ca004c5990002232c0a781830622058c1218c450bd600222d4c5990002232c0a7818300ba2b6458a8cc3033e2d6c62880c90b5616c434e86870bea18741948c4b0b3708dc12c8296835f01742cc8001035a002c465859d068a06ba1a6c22701c6035402e85730a720d340cf8ad5182a0fec569835b06d20e7c1dc8ad0869b038c06a805d16a630541fd8b4d06b60da41a642278c62106c113434984b222b2113c419033e01020d7c8cb029e0c1c5678ab7167a2c2459d819b153e04240378531097a15e4511406f830601bc06485af0d2618b459b8227182a0afc59a847319c106b60d785990002232c0a7818301c2036c02e834900160d542ce81ad04ae09a413581db18c2088410f8517057e174c0648c390b5e0d0c3498ab70b52166a2e9cca7169e10445aa459b967606a454f41ad835e166400088cb029e060c02e859b035a174c0d48099006e05f42fc825b0c362adc54f8ceb02da1e2230dc3430b1e33cc61c88b30a7a2b0a2fcc1af0b3202640be81a90002232c0c1805d15622c2454c816d0686042418e858d064a20222cdc05d007608dc039859b0d2617e414c8d1104b22c222e9c1af0002232c2cc8183019e01740d681a90ba62a545718aad14ca316456e83110639174e00088cb01c2036c0ed8221043e145c28d82bf03fe00d402b805b00a629c453983b90d4906b607080db035a174c57645fb98c22cda2c7c3430622229a1a4cd0f098e06bc2cc80011196053c0c180e101b6017400581ad0b3a03242d886870c3a0d2411b823b0b1e0d0c61c82570ba62bbc5568add0ae60c4419545d383b6088410f851b05aa19540fe458f8ba62b8a1a4c0c90b561a742fa88cb0b1e344414e81db0692087c16a8b268ba72c9c16a8c448b3b346413b8b088b1f032462d85ab0d3a17d46888b0904b22b8a147c14f15620764226406f8826) (ReplayFast.packedGroup 6 0x33e4581837b0ba60f943f982e115522fbc495810905922b6448e81530b190dee58a809519f22c0c18c807b031e022c000805d019216ac2d7869d0d26165c3168b2504620dec5a787f3084e2aa4203c4e702120b241e6c46719c10dee000836106f60eec5ac839f884213b4271437b812a000402e839d00ee119c01b803b09ce29e457780e519310cbe11882c90b3d0b5e13b828115e5028e2768b1080df04241648ce0801300245ad80a3182a2d34037832f06562cec16b85e7030a055456b8c691646002c5978b010a32144442c42d796b609fc20c808b0002017406485af0d2616fc1bd8b0105160cf415f82d70e562a9a1bdc27f0832022c02e81d90a22249c226432b865e022c0c7832a865f03ac518432b96b609fc60a8b4d0832025c02e80c90b561a742d18b2318c210740d78a7680df00245ad80a3182a2d3420c809701162c4c67c8b010506144419580e91676063c037432b8012252a037c09719f22c041958c15169a249c037432b982a2d341dc83f31689028e004894b0145055e2888980814700245ad8b53082a022c0a6800100ba028c59d80e9162609fc298815716020a2c19e82bf05ae183c35b86d482af00245ad80e91626022c0a68b230462224414884d310b503a6000805d012a33e414482051602095419e833b04ae0a0c0e981dd057e0cfc576822d0426177434e85f5052e2c8a051c00916b6028c46582491625028e0048b0116b61054045818f00ba2c8c11882850fed00260ab800901d2028c19580eb001617ea195c00902ae03a4051802504fe025c68781910116017406485ab0d3a168c0058b1906f617ea0d7c25b035d028e0c8808b06220cac04b80a301ca0fec018827d1a1e0174064839f0b6216cc2b986870cc61874344832f0a860afc034850f04450e7e687827d00ba03242d5869d0b462c9404b813b06f7096c20e81af8b36101a0c1c03b00ed03a60ab832b02ae002407481af004a025c07283fb06d20d6c1388c151a1e0644045805d019216ac2d7869d0d26165c316837b03060e7c2888af30cae2be457a803d077208ec03b437b804a017432a8af7079a2cca0d7c23d06320a320c1c025166a2bec53f8b1c81d3055c051c001083a060a004c0a30012232c0058b088013028c0128157012e343c0c8808b001203a4072827105120fec32a8af716320da428880f3046225cc59940e98012055c04b86c8804b008459e40098146055c60a8d0f0322022c02e8b1515e22c241418009004a328c0664009962a2bc41418157012e03941fd8369001103362f085bf0506000419e82bf199203341198a9913422c1a051c157012e343c0c8808b00ba03a4072827107ee0fec1fe8031003e0d6c1b480a3119618a45858b05007a0ee40798941019202642d5826b0d3a168c31380a106f6162c27f81fe8147055c04b80e901ca0fec018827101ba06bc12980a3065731844bb40a384ae055c60a809707f60da401783f71a1e0644045800100ba03242d585b10d3a1a1c2cb861d059615cc63080a3065e0afc21b897f099225d40a284868147022c02e80c90b561a742d1809707ee0ff40a980a319da299c28883ee859701745818b4f164a2d1c118803d077201da0d7cb15065603ac4a040e982ae025c68781910116017401282cb00d2232c314830701920fcc20e8b0b035e0fea012c097000203a4075894104aa00943fc42cb863201ec0ab80971a1e0644045805d019216ac34e85a305960cac364c2550062186e20e83fa880f00dc050432b8ae6343c0458191063201ec02e80c90b66198c344862915e214442a142cb812e022c58a825104aa095c01881dd07f22bbc1fe84070076028453c4157897a343c0c8808b16aa0b2c0ab8b0f06562cdc1458ab515410cae25e8b550ae6055c58783110eed083e233814a82af0b2c13880d101ba035c25e8b551a1e0644045800100ba0a2467c8b3715fa2c7c2b980f3019216b42d8869f0d0e171c30e8157065e0cac15f82c9067e0d0c36a8ad5039205140b4810302b1055e687808b03220b2c138805d097a2c7c07980c90b5a1a7c2c285ab0d3a165c06b8cf915fa08c45aa8289166e15cc07280dd02ae0fbc2878cbf07822d041e4803d07620eb403b846706b60ef400b8b51041e11ec67086d487df03242d986630d12150a165c4bd16aa343c0c8808b000201741658b0f04fe0fbc30d8b37067a0afc55a80c90b5e16c434986870b7e178430e8a010d91186e58783110ae61b44367861b01cd0fbe25e8b5505962c3c13f8d0f0322022c02e83ef156a03221f7c4bd16aa0b2c587827f0322000402e85af0d2616fc2f083ef14e62cda1f7c5b10d0e187420f8b4901a6037c5aa827f03220c442b9832f06560fbc15f833f163e0d0c56a814b039e13cc23f42cb897a2d54687819101162ad450282ca956b03cc58f4aa195fa2c7c53fc23105211b2613f800115fa29fc59b833d057e1b2253fc27f03220c442b9832b068a2c7a165c05d012a33e412a8afd004a00c40e981dd05062ba4064822d007616ac226869d0a1e0b2c65f4a73867a0afc3648a0115f91b2602e86c90e4d281606f80d9097a2d5468781910116000402e8cf904aa2bf401681d303ba0a0c57480c9045a16bc34985e104260afc0a2833d0daa0b2459b4a0185ae1cac36a439f80ba105c651839e92ef03cc0758a6a873f))) (q (q (ReplayFast.packedGroup 6 0x1a4c31685ad0d3e18dc00480010cae232c58286390c4e0eec195839f1641195e5928655084207aa003c23b0462195c57a400588ce11ec0378aa88007022c02e80c90b5a1a7c31b85c7001200d40038003000a00dc1f4815b036a29e41fe816904ae02d20dac08b00ba03242d786930bc200241188c5d036a084a2cfc00109ce11f4233859e8cab0e5c28c8b1915e62c9459185730a22287a31cc08b00ba346406485af0d2618b42d6869f0b8e08f40048001121a1b2c0af8103002604241ce81ad153518a659184731535189e58c85dd16490a0e03d82830c7117ee07280d904aa09440e982571905166e35f827b15e5162621085890b36179c2ee83b28bcf107c59a45dd862215cc4be459b883e2d3a2c4c41f16190d76233805d161a11f41ae8a9887672d345898b5b182a0c441d98b52865700240458b5b16260cac5a984d986c20ca2234c18f03222cea074c0e916250fde63e80c886cb02541b286da87af103c00084e3001205342e9809707ee31841f98bef09da10cc0be8b3f10922d2c1de880a852305b418e41838ae6028c50f846907362bfc1eb89ce82ab1a7c31b40bf812e0fda05bc05d019216ac34e859700ee001422640a38ae61362004c0090b3602dc00580b7119605540518b35163230542ce8ce50bb902de0aa80090002060c27184e909ce119c0a685fb0bce0a0c5f784ed0c4e30543f98c070d76195c05f8631016e1b0c0848c810b120afc2dd83370d3a0cfc2e881b8817f022c02e80c90b5616bc34e86930b2e17442df80bf051218a4118829100e62a6400181388c532a6c0848588817f0004036833b067e02fc0dc82268c4f2bec5698b1d0906061411887ed16520d6438345e782aa028c59a85e7182a33922fdc0a30049179e03d85dd82aa0024000818309ce119c051808b00ba2cd43f98a9f0212063413cc0c9192e04e20aac0090002060c273846709c6028c045805d02aa00940058419163217741d082790776061406485ab0b5e1a7434985970c5a01d4003839c82ab0e5c0c180a30012022c02e80250a3210640f582830c5a1a4c2d780c9030a05541138bef158e144411888588bbb13b459c43a197de2b3a0f5c419072e0004273846709c601740f5835b06c2169c65f82170741169e04b83fa83d7106400084e708ce138c02e839d07460eec28881ea850709e41418af281470024051859b81e203cc113437b8a622472113cbef1595028e0518009084a00042718097084a10dc1fb413b87760ee45a140a3831e0024000805d0276103c27384e308ce13a411380a316921fcc5528109027216ec34e85d117de2b540dc8343163d028e051813b06220f943b943458686256a113c3970ba504ee051827d031e0024045800100ba03242d786930b7e04ec113824916921fcc21383451549089e09d80a304fa022c0c7805d019216bc34985bf0012000411384e708ce017414c835d821204e214ccb4f0fe62aa2037c18f011601ba113c427169d04ee051827d0116063c02e80c90b5e1a4c31683110012000409d82490306139c2718467042e0e741ae8b410ade0f3c4b24217877613b45a841838842002209dcb55014609f4045818f00ba03242d786930c5a16b434f85e90b8e0024113800100ba108427384e308ce0e741dd84ed16b1028e0c780090116060c1ef8097182a10941fb83fb07fa00c41b480a3042e33e412982570276313c57d8b1d167e08c401e8cd110860a6209dcc1508322d1c09d82cb007a169c050421787be160c20c8b148147000421284e708ce025c1fd836906b6009c60a831900ba028c67c807b019216ac2d7869d0d26165c31682cb042e166c57d421780ba0e741d183b90a222be2051c425012e0fec1ad83df00ba160c051862d0d2616bc18380c88307063c004800106f6060c20c85d3082a1a943f9809519f21b0c5f78ce705922b546408b1e83070dec142818f0012022c000805d019216bc349862d0b7e060c4658b0f042e2c343f98427068a2a6210bc8cb06c21084051c00100ba139c2718467073a0eec051418386f6002420382170012063c142808b00ba03242d786930b7e060c2edc00100ba2bec3f98427152e0d16273810914e1060e04a828500ba03242d786930b7e16ac34e85f5063200041a280dd01ca139c233859b0fe611dc2cf8231030616e62dc8252830716bc34985e10b561a742cb805d0062074c0ee82150426143c1648339152a0ed40c1459f80ba33fc09e8a9a8b3702542d786930bc216ac34e85f5050a000402e8b1d04620a6412b8253005a074c10982bf059205145514299850a0a621a2c0950002094412b8345084e02ea1a2c5ab0d3a17d41428b1d04620d1414b4217812a0a14045818f00ba03242d786930bc218b400083970b362bf465f8b1f0462085410b81d3002a0afc164825507462a9406e820e8b37022c02e80c90b5e1a4c316800106c2134c579803b01ca139c2718467073a0eec0f5c4ed15fd00ee04a85ad0d3e16142d5869d0bb6165c045805d04a2095412b801d005a074c0ee8adb007608dc00b81eb00ee041c15283bb07722a0c57f8c4115f1134e1b0805d019216bc349862d0002134a203c2850116063c02e80c90b5e1a4c3168001161e2bc42cd8b0d0fe6109c2038a988b37000402e836109a714441d184670842139a1bdc0090632000458a8b55012a) (ReplayFast.packedGroup 6 0x4da060cad9191629e2043cb150a222bc2038cb1515e22a642b982c9129100561ce85cb0b2d00260018001157a2c3c58b8166800f064c0cb8aa703422b02001c0010012000c079800712ee318455a802101822c7420f859f160a14c443e80710792272a003c0150012000c07580f1000e0e845378025167631841634007800e0056004800301e603c44bb822716322c945828091164633e42b98655163a2204001800900e20f244e74007862200243b5400380120004001840f018e001c010800b0d8e1064673859f0d4a08c400a4007800600240038d0f0d8e021c188897b12fa14f45ad8bef06aa2b6405dc34312a9021e0018d0f19ca009459d8c1508320f5a020c25b115100ee1048086800f000c00480011a1e1b1c0028419082a1a9404a8cf900822fbc1eb83550c6230543f982e1166e0d0c0434005804a2c545ad809519f22fbc581835515b208c41a1885e800700241cf80030042002c1418005000e005602e806d10ae220443e8539048614c4445887a800b000c005828300420e7c004808b029a000402e80050b3e2bc4118888110fa14e443d8519072e160c6558ca5019232dc62d40058006002c14180210116017421080050192064407440058002000c072833d057e0cec19f839f083e10840058283004216bc3498005002600ec57d401380ba08c42fd4005819a2bc2001c39f0012022c000805d0c4e000c465859d019216b434f85c70bd218dc00280bb026a009459a8c15166e0d94298832907da004c00a83fd02b6091c0b4825704b629bc07d80b2826b16242ce862701160c444bd86cd02be05740088107021205a4122825704b609646688135106a177429883b30fe62d2205dc0050c4e022c02e839f0006232c2ce80c90b5a1a7c31b85ab0d3a168c00480bb004a136459b809718c210740d78a6e81770014313808b00ba0e7c00188cb0b3a03242d786930c5a16b434f86370bd2171c0048001062225ec4be86cd02be05740098011020e05a4122825704b6096405d81350bba14e419583a308ce139a09aca8f14f22bbc02b86388177002418886cd12fa022c0698421083a0cac1a68573015a2a3c02b8aee800b189c045805d073e000c465859d019216c4343865f0b5e1a4c2df85ab0d3a17d40048b09017600142c48b0d026a01a41e4865c826b2c54004846706ba028c1d940bb96121674583834104760a72002c0050006232c5848b150c4e022c02e839f0b3a03242d886870cbe16b434f86370b8e01a4004814d000202ec104808706aa2fbc2f5832b041e028a05dc8cb01160afc16a8a331532139c08483cc800b000c4658b09162a189c045805d073e167406485b10d0e197c30e85ad0d3e18dc2e385ab0d3a17d41038009029a108420e85eb06562c3c09a80a30ae611c4237897d1446135c187852f0aa21a3c2bf86a1053a0cb4305823b059d000e313839f0012022c02e807b019216ac2d685af0d3a1a7c34985f50b8e17a431b85e10306000c0028b3515ee009460a8231166e323c194850f06be0f045994005801208f42c4807b0c4e022c188897b02be0044122825b19a23474313808b00120c440af81030d9625f4000805d04621c9c64782bf000a051445e40038306189c045805d00f603242d886870cbe16b434f86370b561a742cb839f001200040018b350bce2bdc584806b182a02ec1188b3701a206d41e08b33007a0d7c03b83e9076a0ef41fe83b116721114233847709d2135459d41b5812a143c0f540038306189c045805d00f603242d986630d1216c4343865f0b5e1a4c2df800900062c0c57d85db00d6107c2a18b008007060c313808b00ba01ec06485ab0d3a17d41cf800904620b2c04a81b5052e0374072850f00062204002c53912f60c7c14e4003873e08c4045805d019216ac34e8597189e2d3c00183c100ee2d1c1da83bd076200145ac42cb83060e7c0048001051a2c542c18b0d0b120f7c0358407076615cc37080e702020d542e18ac8852f025406485ab0d3a17d41fb844d057e074c104825304ae0a5a0dac095036a0e7a0c1c6270116017403d80c90b5e1a4c2f085ad0d3e17a42e385ab0d3a165c1cf839703060b2c1888af7004a08c42888c8e85971464004808b12f625f4366815f02ba25e4008810702d214e41228a8f0596095c12d805914f218e607d80ac830701ec313839f011601740c18af71612009411880950a2207ae22681d304a6095c62d418380120e5c28c86270116017403d80c90b621a1c32f85af0d2618b41cf863916062bc401d81eb03062c0201dc0e5083a00ec1b08afc8c7300241cb85190c4e022c02e807b019216bc34985e10b561a742fa839f046218e404a8c5b053a095c1048253057e074c1094639872e2c54664851112f20c9450f41b584aa06d41284627831e06141d08468836b074c12b81b4873f0024000839f164a030458e8079083e167c58285310f95167e14480ba8183002c5798b25072e144428c8a1b12f221ec11680c1047a14c41218b1f117e318413540c1960a0a24060439f8012022c02e8b19031e2c9414280c90b5a16bc2d885b30d3e1a4c34386630b8e17a431b85bf0cbe1a241cf8b1d00f2167c46587891609167e20f806b16322c94142818f00122bcc2cf8b230a87028c2b984670a860f2428783b0873f2c640c7808b00ba2c9414280c90b5e)) (q (ReplayFast.packedGroup 6 0x4003809302ce00b45368015000a000c0b1805d00da00840d78419082a339c29d853d0b0608c442e8243181d00560038005001e0a2400a808d011e2c3a00ac00302c60014003800f051206bc010805d019216ac34e8597032214c453f8afc801f024c0008167020600b462a81690342001402e833b067a330412a833f057e04d404680c90b5616bc34e86930ba216fc0d981371525001e002831900062acc55e8aaf000e105401240078462000c55e808f000a1b140ae4005800600040028ab70126059c01780070c362cda003c003000a058c0038af70013232c58485310049001e001800519f6001c0ca818707422cea003c0051632000c67d8ab7012600040b3810d151207ac35985970d3a16ec2d58275011e040c02e80c90272103c209846709ce2cea002c0030002001460a800900d2232c08c800f0312001c21284e3040e06842788aaa801f305404b8003000200540078aba802b025c0008015001e000c000805d15662a440a78ac301e6106406485af0d2618b420e85a706b60da455c83b9073a119c23984e715810056001800100ba0684559814f158603cc20c80c90b5e1a4c316841d0b4e00bc1ad836915720ee42354009800a3054001800100ba002405c80c5000e109427385a7040e119c1ad8369034211e455c8ab315762abc09d803d0462005403b400985ae001460a83df0006002403c8abb15f603cc0d0820e8013001404b80010012003e0b3802f0c35002616b83df000601745618ab3155e32ec20c80f3046210742d3836915720ee405b82f9001e0852002c00302c60014465815d034203a400288cb02ba024c0008167021a040c017802d03d606840018163035e0c1c038805d0012313c5a48aa515162c3c01c808d006a0324687853d16a62fbc1aa863106861e3201ac06900ba16ac2d7869d0d26165c2df8075027204dc1da8467057e00d2004c00511960574049800102ce0434081802f005a07ac0d0800302c606bc183807100ba023c00480c9082610541f28b5b17de0d5456c83430f010026001816311960334034805d0b5616bc34e86930b2e16fc0048531161a2a146718039057e01d409c83b508ce00d610f80e5075500262d786930b7e16ac34e859700d201745478b4f007201d409c83b508ce145c1d7400580e2000c03d8035034200140c98189000e2fbc549400580e201ec01a81eb034200141048078800b01ec0388035012606840f5800102ce00b408180090006058c060823d018e1b1c209841507ca0012063cccb04ae023c049800102ce040c62a816903d6068402e80c90b5616bc34e86930b46165c2df80c701b2340404e8a6700e6099446040d9811e0a5a063c05d1536031c57940c1812600040b3810d020600bc0118c5502d206840c180d9018100d60018001158605745598abd15762abc0478415006a064c00387f3152100d6079805d019216ac34e85970bea08c40798095006a00b42dc403580d60254001805d0b0201cc5568035007a07740198367157101c6001816300e2232c0ae81a103d603a40ae80930002059c0868307072e174c02e81b5044e2c3c545808d007203242d5869d0b2e01d410b8bec844f024c000816702060684183800302c6017404780cd019216bc34985bf084229c427341b582ba024c0008167020606841cb85d30006058c02e81b5011e03242d786930b7e0334113853114ca04e2113c05d0bf22c4a066c0cd155106d602e8b0f154a2d4c046847304f106be58f8b050a622c92038c397000601ec11381a100e2001c210820680e301ec11380930002059c081802d034207ac1cb800900e2139c27184ed090501c603d8227012606840f5800102ce00b40818009072e174c02e829d019216bc34985bf036a01ec11381a1053a024c000816702060b840f583970ba601c40d78ccb052f095c14b429d872e121c28c808f16aa2a945a98cbf08e61b6214bc23100ba316a0d7cb1f19fe2a6c314808f19c101c61138093034207ac0008167005a040c00483970ba601740d7807101822c7c04681d9197e22ea004c0e504aa0022113c3970a32174c0018ac3157a2abc1138189000e2fbc55542278a22023c0018ab3046203cc2698ac10ae6223210cc2c9027d083e1978aa284132bf41978aa4840f000c00081930312001c54984e709c613bc24141eb800203c4079886912ed06be1b08411011e0b5c049800102ce040c0d0805d019216ac2d685af0d3a1a7c34985970b0a16fc2f08191035e06d654b8cdb027106be049800102ce043408181a100ba076400b8039150e29ec11882c90e4d0646049800102ce04345828a850d662bc208ccd190b3a2c1206cc00109ce01745548a8f162a2c0c5a78193059200e40ec847701b22d642dd85c10d3a1a1c2da85e302320864228850f168e0f141d64183812600040b381030342000c0b1805d011e10542988af115320b2409b85c10d0e16c406480f101d62b246458a688183000c00380930002059c08181a100ba2c545ad80d9011a343c2e086870b62032407880eb0181057600183e6826b2a642c68ac880e30e5c28c8b13010e01c2004c40f0006058c02e8009011a03242d786930b7e03642988afd018e2a9206cc05d1552031c5814009881e039406c805d00122bc454c808f0592032464b8ce281d3064c5548aa5019b14c454c40c78592) (ReplayFast.packedGroup 6 0x2b54030834301ea01e404a807f16a6031404c842109c6055c2eb86870b62054406440c5963e2b5407a808b14ea05f409a816d01ca202440384e30a7a13a43ef407f800229540328ad516aa063c0458d0f0ae603244d2895f0b56054c34e88090ba232a40be81b701ee13ac5fd8b5080f32c7c56a8343000229540328355051a2c3c03883110122012407b807900fd01be1aa80c5027602dc079806f0002031c52141b5859206462b7892e80df025416b818f011600041a180f500de2c0c5238ce70842138c0ab85d70d0e16c4064805f19261fcc54b406f81ea0d0c04a818f011601840c88415019216ac34e85d100de10840ab84e280df063c04580f500c2105406485af0d2618b4000842109ce119c0378a3f0fe631e4529419180c203d41a18095031e022c0008a5b0842138c273846702ae17542eb86930d0e16fc2d880c908220a64084821882af13a407b804900ca06dc0b48157015d03ce26382d7031e022c0be813501ca138c27384e908ce03cc5638ad90c62298c03080ef019201bc2d78a930d261fcc3168c7915a503ce0c7808b068603d40c88a6702da1ac40794191831e022c03080f302da29e420a806f0192297c2d78cb90d260d84288862d074502de1aa80b7018e000452d8a4309c229641a1815f8ae6269205bc35502fa04d406e80d102be05f405b8ad915ae0c7463b87ea82bf0d0c0af801114ee060e0b6856f1011057e5ad8a79097a05b440240b78002296c52180b714b104ee16b8af315961b1c5928011164604ec030818f011629ac07680c90b5e1a4c316813501ca139c233806f15361fcc6434135812a08fc12840c586aa0a340af80bb02c60194062809101ee01e2062c35502be09ac0be8183018a02ec1aa82d70842138c274813483070b5c5788ac914d201841a1816d022e15dc40441638002296c5248a430a620c441a2415f960a092459240d986863172061c0c300820572061c26b05c200045248b0515e22c4c54c84bd0592030c45140c5958e166453340b98a46020203fc95512be000452a806516a61344265895312ae02e427a4071961e172458f400380920574188810117de0b5c0c7808b097a2c0403080030d3e16b42ef8619018a0324038807f05260a5439380c1064209a4456407f80ca0c44080895b07c62544663807e80e32ff4032810117de0b5c0c7833f06460afc6328070818b01245fe8bef16ae10441f283e1169a259c1e5840b159a2d142318a8d08a225b2001c08b0b8e17a406c800280830c4416b818f011609ac02080c504b603bc45486bd115612f41f28b01019207646624041800213840208a3a82bb0c440808bef0002292c5918065097a1b34060826915be22a412e8a6b009202c441b807f07a22ff46148a8716362c84228896a82af10cc040413b8002031c525413580c2063c045826b02fa045c18881d9027604d40ab8a6304b603bc455824507ca16420abc157062204d41a1858f12b6162c1f1804d12a205661e8840c82af00045218599147504ee1888061011600045258acb14d6019407f80ed02da1fc4401880104ba0f8c1f28cb1007e2a0208bc18f01162c145348ac902da03bc1a180f3836e201c40285d707ca1d7205dc3550176031c135817d01e60c4408b8135097a2b5c2cc8a76826b2554454834304b6298a08bcacb14d62c8c0b684bd100103ce5828a6915922c4c0b68343097a201205dc0011492292c52184e1062202ea074c04917ed036612b8cad106e05a4546810702b1031e024806518e103161358a6b14ee12f445480c38b1603060268bf68173129403f406d8002291c51f8a5b09c22964164806c816f0a4451d40a1923a24641f18914810f0c441bd400f801e2c4a03cc42101cd01de00e807c80eb2afc0504071897a1b541648b0080db15cc4a2403d952e0b0454e401380262fe201ac379105500560008a47149e295452d83110a6225ec27087f30a32055c5294013995230b2003cb0f162a105457880610b5e1a4c3168013000e2c4a009cb0f162a2ac458480118ae612f43e7400f962a2c3428c80870ad9001e3f984e7161a119c1b08087074500160248c708007091400881d902be2bf425e8b0080030004005800480030014000800f012e000c0d08167005e0fec072842506760cf4660833f057e0052001c00f012e001c05c80c3000a000c0008aaf156600d4558828906760cf412a833f057e00c400983fa806b000c5598aaf0462003c60a83df000a058c0108519197632344198c6118c5003e0028001001e024c0b3802d14da003c049800102ce006c01681a1000a000c0b18021035e00d46458c63017a162c0fd82a5007a14c412d8a74807b024c0008167020631540b48005112a001c05c8a85032200e408b4035800e000c0b18bf30a621b0200ac0930002059c0818c5502d2068400380150b1a065456b40159526062c553400f800e02e406180050006000402e8aaf156608c40ae8095040a0a2412a825706760cf40e98c74800f001400a800b000e025c000803502ce00bc1fd80e5081e0a0c0074035800e3054002800300ba2abc55d8ab3046209d401085190832144414786b90d89001e002800b000e00560f580f300062aca003c0050002001c138833b067a0cfc15f80150126068462a8167198205a4016810304aa166c09a40158006302c5574007800a))))) (q (q (q (ReplayFast.packedGroup 6 0x59c011801b185a29545278025811e066462a817302d2322c0d08001149628fc66f8a3b147a09dc02f8193007e009404e85a50d3e16b4064841317de2962012c00104ae096c6658a488023000c0008035000600040128011119604641aa8003002a00f2036c8cb019a1b4a01ec08f034200045258ccf147e290c02f8193068600f451e810500da069452c8413019216ac2d7869d0d2617442df81b9026e04e415f84c9007501b600081a1147e017c0478c5502d206cc2ea85d70d261a1c2df85b102720324233840f0826139c52c403d800229245258c53021a28ec1358c2b04b60694459857114b100460018001002200d600a8a4e8023000c0008011004b005452a40118006068417083550022005601a802500ca01f463880cf002900d608686111855004601d814d062a0f9404782d7034200440008a471496333c51f8a430592064c1a180c9109616bc64286930b7e00d451e82b3060900d60828136800b001401d4013802600f2012c04b012628ba00ac18118a900161f1800480270b0c1648af4800b0014491401180be018454b40038006232c01a80150006004458c8001149e03f44658b09166e01a4060807d15c609a402580491952013c12c8a8914de004c59940158022000c034801501fa14fa00ac0110006232c0008a5b17de01ba009c40d02de0ffc3fa40118006232c03480010022293c59b8b191612009429880ff00260204025804d009232a4134858b0fd61fea009c00107b6293a008c3550006232c03480010022295458f8ad5161e01c41a18311009203dc4af895b16aa14e405c89588023000c1aa8011002a0c440098069113101060ed81fe802b03fc1aa88cb023201a45828b1515920d0c00a83cb18ae2b240be818314d100564658b0515920d0c00a8b13084203d420a80ff031e053c0348b0d00c603242d5869d0ba20104048804902ae137c27181a917f6120a020c415029e063c5828ac901ea018c06485af0d2618b41b08343002a2c4c0be8a69022e05b427488071012137c29c84670745005625e815e8027012c0248ca9009e1fac206880110060f8c3ff4011919600040b18a4a801f0e9424140038006003c01a800100262902007c003155e018455e808f156e0b5c5598aab031203d45618415019216ac34e85f51a22000452080ff04521ad4556400380062cdc0078bef15ee2cec25e8b190002293c0608ae30452004c58c8ae3161209a412c882e801f000c59b808b159e06146728b19159e03d457b806104ea03242d6869f0bd200940008a4f00ca03fc1ed801101022c2400c800e802309d40008a4f00ca0764298824704b2096c5718c7314dd003e07f806507b61ad403f8080800f01940268080800b028418f8936800700445f780110002000c52a8b5516a615cc009800114aa03040364003800a0044000800f002a000c0038a59002703f40328095018201fc03e4007882a0b5c0c784bd0ae600ec36f82e10336004c0458001000e03e40e481cf02d205e42748a3d09ae041c332815b0c42173a003c6dd026a337c06880c9039e16c427486870cbe135a001c011002a0014007806f000e2c4c1888531008201e44bd892b00ee000a003c011000a003c25e85dd00762bc4003807783360b82037c001149213842ee8a58802b0054037400f85ae063c045800114b62c945818b5b00ca03f40308d0f097a00ec06082bf05c22bbc0cd8bf903aa08a40e78169042613a42f286630b9a19840ad84d5020606b2002c01105ae063c0458001067e003c52a8afd163e2d4c03280c100c2343c57482290146001453a406d95d22c7c587826906220d22007c33f00220004007808700ee291c5808065097a15cc36e800500d901de043833f00c201b4074800109c229642b987ce80db105400a809505ae063c045813501ba0344070806d018209bc03b82528147097c0778c5c80db00042708a5919be15cc06485b10d0e187432f832d01460afc233814b00d9021e00a833f05ae063c045800114b62d6c03280c11a1e021c0028a78810f2bbc077825f0175005604a8001149603f4060801500ff0074024826f04a500560008110801f0044000806f00fe003c0038a4715e22c0402080030bb9003e00880cf033606ec17080c300da03041348cac800f0044037807f082a001c00782e101d201b2007c011082a001c07c8091051a019c073800f002a0c44298800312f5003e20f800e800f0184008806f05ae063c04580c3008229a400780ef083e001c064407f8002296c58a8cc316b6030425e826915de0964454406f82ba2c12008c2d7031e022c1aa806f01aa03840088afd163e2d5456a8061068603d403f8b5303520b8455289b50592244449783110a7a2c3c3118c38802301bc07080d506aa00440d482e1010e094409a8265016e2b1c5658ad915262b14164822914c2064205bc25705c200ec16b818f011602dc1a180f5136a0f940628a9700be30e2062c061187102ee5818aef00c208a462e40b785c22bcc5928cff068e0642043c2e106aa0b5c05b80bb158e2b2456c8a930592021a05dc03b031e022c1a180f5136a0f94066805f019216c4343861d017614c40da8af08177063c5818b1505920c8a05bc1af121a3372008c0bb016e2c940088b2280f325544ad84bd0a622d6a037c35505ae063c045800100de295457e8b1f16aa) (q (ReplayFast.packedGroup 6 0x305455d808d1562232c55784e11585068e079802f18aa038c2d381a300050516143814489d70da423144e18a221464355426383d2098a26cc4a108b9135e22f839289ab076c0a844d381f602ca25ec1ab09c504c602b8130868f0ddc1a344858ac2155c2ae8a3684e303dc138447783ba07fa237c7610e960ba43f4419f81fa097a0bac19b01f23082087c42509c5037e087834a81b705d4057406b8892114a033c1fb0a19019604681d9002d008e011846e804f09d423b4023833e131c06f80db00d6019c0328027004601b42d38c2b090e11cc10986d688ef09ec5c044718a160aea107c1d5041d11be0358065013911ae001858700f9101e1d98508833f101c0cf80df01b601ac033848309cd101e20384ed033f019405b4139833e01e2006c62f19363024650800d027103b604580ec889b180415842c985922f340b78b98859305c40b58b90827b0b24140813c8867079c674442388462d945ae816d16c5108e2118b6102de2dba211c17102d62d7a208c4f7035909de27b8500813f09dc04f4307860e04ca203c6a90aee1aba1fdc37b19ed0fe6118822d17a906b62b081ad08e9012602483f8827f0634084813e87f303dc0404341894a0d0421643f782fa06040868c2a87eb062432d416382c617fa1f6c7430dea04543d743eb8096020a1f4c37507cf13e428043958a8e15241ca43e586e614021f0c1910ce10f6e055826a87b313e42818307860e19ca1ebc1e50a110f56254856a87a3129c2b5415f82be0f360c98452879712ac22e43c78a060ece0b286028763024404a826a875f0a7c15643a18122024c1d043ad893e117a19ec33d06a90eae3008ce8874707941b240d581ae035404b833d00050e860e2817c873f13e41218534873b128c22f439588aa0e36156837b836619321bcc1e502650d9627c850286c30a1c0ef814e86bb076c0a7434d8aea15f44d8434180ce0d021a4c49f052d0d1e27c8506868b191c34043438af21d3a1a0c06b0909074e25e81d28673015c09743358a62081a197c0950512039a191c423064504f60c3899b02790cae0d1828906690ca617f856a864f02ac0c0413389ee140a096c133003604b2191c36b026d0c761c6801f07290c5607d80b0861f01542048369071d0c1e0d982aa85f3196c0b38402859f153428042cb8c8a19ac280854b08a50b1e0fa82ba858b0e1c28641c38246118a0dec1c3037a039a161c12505750b060b3865a853b0a8418b429989f214da14bc12508bd0a5622484c485270a2466a4291812203e4073428f803607ea146c055015d09e61598057040109de65e862a84e301240574105821a06640b9810484bf0f640424255883e04da129c3c701b909460ce8c20849f00b4094424d835204d2124c0e10391091e0728444848b06740e4423f894230a2066c41f0199089e20f8444844b0344067833a844700c41c841ad835a057a110c50b03f9087e07d840b0161086608081ca80eb022403a40ed81da32c210bc06b0671085602b8c1084270004270407381a2221a02ec05d00e5083e0308212841302341234207811e0faa0f5c063074504fe02f813e8273017c09c413d80be04f20e9c08f07d1027e044809e839f019c63b41b98d3219e20dac6990cd906ce3128606835f18942f941ad8cce194a0c9c6670c9506463338640831f199c31a41898d161a0a0c1c68b0cf5059e345863e82cb1a2c337415d8d4605720b1c6a30cf905863518674802f1a7c00b415f8d2215420aec68d0aa1005e2c2801682b7042402f8c88816b024405a40b1812202c2034c069043d056604b83f482af025c1fc415180d2088a0a7c0690441052e03482248293025412a4147812a093a0a2c095049904ee04a8252826f01ac1d6413580ce051208cc067029502160328084815f024405740ad812202b2059c0910165045e03381488223019c0a3408180ca0202082c09302c103ce049816481d301ac1d740dd80d60ec2066c06b07550326000881a818b03fc35a40c3809e0f5205dc06917d102e60008a5a816f000452c40a38002295a050c00114a902760008a52810f0004528407f8002293203ec001149501e60008a4880ef0004523407180022912037c001148501b60008a3e807f000451e403d800228ea01dc001148100d60008a4e804b066c00ac06718d9004e30180118d1617c2004c06703360512002c6210c79000e0008003029a0684008835105ba0c540028a55166e2c7c5958aa51a1601941a089110012232c5878243002609ac1348c53009203dc0ed82b70446020428f82008013000c0d0801105ba0d440028aa5163e2cdc5958341006a2bf2002c003029a068400882dd062a0014004800515ee00440028b27163208bc001814d19f60b140008a4f012600540cc81670036322c0d082dd062a056442783e31099004e450889f063e2292002c003034200441a880150332322c62a8173029a0b7418a803b07ca0f8c00988cb023200f4012809302ce006c0ac80050586345c2988b30807b232c135808f153a2a6c53d8a5f15320d0401f80ef04b601b445988a7064e01d2009c003029a068400882dd062a0d4400a80250332322c00980051862103201ac2c5045e212a00ac003002200540d082dd06a2024c0008a4f149628fc526827706820b0c01e884b19f208bc52340118006024c00080110332) (ReplayFast.packedGroup 6 0x4e2022c1f9009201940e2850b00de01fc02281770076061403e82418b0e0d52083c5310411019628580490a36019425d8339014600bc08585610207085c241406583f20124022c5b700a60cfc043807f00f200fc022810703f6095c05585f100fa000c050827304820d3c1af807702f6333c637829b020601942fb4107807e0cfc0b481db00ee09ec365817b00760d3c1848035057e041a365c031005a30ac63780e30d8f169c001421f85be0b6c0d3811083f3087c2d686c703f20c52363c63f0d8d1a8e24286a28d8f0124361c30d00fd0c5621b83148d830a2c0a741078622041a35ec427026d187e4c4831b1299182e17b871c8b1f0384072813719290bce30f860b13dd087e055821f009214340fa826500f20c3403f82f30be2028405c85310aea163a10fc51b043d178635e85e08c6b0c7c48945cb90a6217418d8864893b172c509884a87f312745ba83f917a518c631a86308b1f163c48546b183c633a21c7c11b0065087e1c78055043d18fe17985750c7d192e3588646893b1274361438f8a160e3a31bc4210889172e190832510a90e3e055862900920e3c05c82c3061a01fc31f864b0d82172a2f0c95d064a24b21c7c05501560e3c018826902920a2400144cd899a280a2e5c5cb11b1127611b822916f111d622584d108e9125e24b86c709390bce3c682f30bc2243a179c2f30c6d1b2618f8321122d125e4ed89ff092e28b2363c49b0932274a32fc31b0eed132e26587c709a21eea2a8c5510cbd1b163e784c90f891b0e5ec83f9170518fe3a4863f0f151b0617b87008d7f1e2c3af82eb0e350bb617682f70e051af6190831f123d1aee31787008d730bc43c643f7814a05f20dec1bd01ce02941fb46b789ba1ad60a184868aab155450746b3814a09aa246c48d0f691ac6392849b0e451abe3d9849b0f2d1aae24d87a8891b1e6424687c28d53101c15546a58ebe0b9c38d424d8906093423f46a38ab62832350c5750afa1e3234fc3e313c1111e22388748d3b1a5c2b3469186ee1a4234cc9db0af22632349c2e305691a461ba89b88d1f0dcc1eb461f8892112c4f54429887210a40734107820e187a2d9c6630b651a362ba87d88d17123c504468980b60e4401881fe8bc317844db46878942117a341c5770fd11a0624787ba8cfb1f442bb87dc86f70dec22b45eb83d217aa1a3c59f068d19ee2bb857f0f19063e0c786708bd717ac44e44cb899613343dc462f8c5e0b9417887028cf30794380467581fa0602299c20d0a250a5614a83f587ea14ca337c37700d619b62cf85088ccf1204241842709c504be0bd817d00a204ba32fc65f0f1d198633087928ccb038c2224663884a02fa330c48d0f75197e24887a883f304840fc82ba8cbb01540bf465b87c6175a0acc42502b1195e0b386488cab05ec0bf80f90161194e2248bea8c9b305423f449d93e612744df451f8a3e238c480849711d9147e326851f093a2372326c8e1093623aa325c2f305ea1c1a323c7d70f32125c3da463f85e21c6a2b0c63f0ac218d43da463f8c96191c31f464b93d227c424a89ba8c8f123c24d89c08c831e6c2ba87988c7f27442468a068c7b12e422e46398c7223f426488f68c73133426588f08c6f236c17b88468c6b124c24e87908c631e4c24a87ba8c5f1d3c17387068b67305405f85b3090d18b63e083e30f3d13ae275840c88030f8c200462b89461172314c36902ad163e2c789b28bb707a42ed4625942e15dc5124623805e007c094462189a2132c503461d80b20e420dcc6810372144a30dc05b00ae118a308c16506f10f361ba83e9079a19c2305c4471405181e0f481e7105917ee2ba87488bf315ec51345f58892111c3dc45c18a7e1702165c377059517ce21b85f1883a02fa1c6c38d08b1171e2e386708bd7079c41c450186ee14022f4c60302ca04ca2f3c29f0ac605722f2c29f0555170e2a185c28bc715e43f445e185e2224a2e5c5cb11b50f8620183e10a0d177e20183e107cd177602980b480cf019c0ab45db83ce20c2033c031003e019a2ebc4fd0a7214ca29fc57b0a7d17562ba88268a8715ec2a145d38322100a033c36900cd17462868529071d173e02980ae8b9b014c2e445cb8a72235a2a7c54f08ad172607d80ae8b8f064c22c45818af616022e1c8290aee20822e0c90f0aee24022dfc1e702651046150844b082116ee17482f510a113ae20e85a68713025c019812909d5070e1c481c28b7306d41f345b5821a04a22b6c5b50af215b22dac9990afa27fa2d9c0e3026916c66668579147116b62d685af8af615f42ba89ac8b5b16b42bc857f145916b64db8577135516ae2bb878c8a2f15f428b45a5805a00bc0a480e50b4d167607080e30b39168e00f82008b3f064c338459d829200c42d344558d2e180432282ad0a9e11522cdc1150df9166622686968b2f05042434591822a1bb22c7c2f105e6223a2c6c58d0af215fc513458d935e15dc4d3458b8b1615e42bf89f28b1726542bb89988b130dd460d458585ca0eba2c1c1f70a1916062be89a88ae30ba417a87028adb15d44cb4561892e126424589c68aa3125c24587908a8f124c3d445438aea208a29fc575120514f63a4853b8aea1d2a297c5530ab2234a28fc4970932238a28bc57511b50fe611983f880cb0184032425181f20942270c19b0221022e045808f157a))) (q (q (ReplayFast.packedGroup 6 0x52a0c7c18f077d21d62518855184d0a8e2b182a290d321441374863895a117a3c8c4d1016d1aae1d2847e8a2713f429c85128cc314a4022448f891e1254355448f8f1e123c3c845518aa219843d645c5811a17122c1c0590b0504c6147813090bf120c085824c90b30c0c15a485789ee140242ac45f08ba01641c8802f06d20d9c24188538696000a3fac1e90cd618043fa850290a307f462682008d530a843544547884a151a19ac4150669213e3a882eb0ef11ec600e802d0255092606882488def1bdc3d881150e89212e20b847303d5212618d8325131d074e20981d2908b015c029817e8b9301442e4484381f2210602880ae90771b244924839899a28b21d9c1e707660ac2368c02d003607fa340c6d10d3d0ece1d985048a8f0da42d3448b8a8e1f5c3da848b0f85151e2a386810f59151e24c85468373175c27e81b8906f03840a742af854207a418b824304c605bc15743fb822a0fec22c4835870611922f0c14d053907ce0f98127057507de0fb85e106420c943b1433586be0cd21e4c04d010509fe01785a6819b0f24066410784fe041a07fc0ff010906a60d4811090670ad415b875d80ae04aa32fc75d13060c6c4a4431f8eba0c8418f891a8bc307dc32f878c83ef07dc3b045618bc21582418c57b118920be0678bf08b37166c3db472582861202373c7250dce045438f426188960982416c01f026d07de0fb874e8b37166c3a540ed808603b2383c7130e0e06c4372482b8aee1c72414c579110918d61908634904725d449f831b133d208641d860710c5206e2bc877890130b9c38448078e0e15e438e4805870a136204ac091012a09b225fc019005608021fac4ab08bd09861f183f5097d004e358801304c11bf60b78b9285930b2437e458388b60e4a1c5c38b0b05200e07e800690031cc4374c753022a1ba23ffc2f50e291fee2bd87128ff315d443947f7908223fc0f2889a8bb7176c46181e311051fd62a682aa8fe715d440c47f18af21e2a053c0a704dd0a36205828c8fdb06ac27a47eb8d061f5a3efc4db06811f463a481e90fb51b162bc8a148997132c36287d8862f0a8412183168a67158c299431983ce0b9c14f83d886270c641894223803a088a166c05101690a8e10682a305991f2e15d830c8f5f09a418a479f83b609e23c4c6c706d2000a3b9c45f08ba0164609476b875a127c0b8c05908b905ae0b8816b17191d764d88959064a24a2395c28b00d10c46188896e8e4f107c06e47238e4605bc0b58b968e472e3c0b88bca8dfb1bf45c546f58dea2e2237ecbab02da2e8a37acb9f02da2e92370c28f02511b7e2ba87dc8dbb0e4401781288db7068c01d46d981361cb236bc01b005e0e4212fc0ff04bd0a1e0d48bec83bf077c14380688dab03445f846d383fa0104368c2fd00ae0ada367c78d0fb206c437e415986d205620d3c1a702311b3608a83ae8407016c10146af824a0ada351c33106a10d5e19983568d3f0bf415a464d98061932349c05b048d0576150815c8ccb02ac2064251869e0942325c10b09c1191e60a8002827b018409e400d80be0032310c5570acd012e02580808c3f19ac28444c18896054c26040a5814a09ba2fec141020517de35e84808bb3154c3514451838a06020fcc44908ad07de18f874c83eb06ac19d4045808a11440fb81f504dd07de0fc863f03ed1746631800283ef07e41868451008a09bc0fb85b7810601fa2c7c1991855133631084cd142d158630f89b68aab2f6c1168b848a6b02fc0014485890a155228fc71d09cb15dc38944718e0e0bbc3a7426184860982228c471086e07e402285f108a2000c11280070179058e27e853904861ac40b18534817b01f405e803c88a31144286447183f216b2228cc310629091e04b8246862b01f4001813900e10c3e21084e484b7090c189404f809e020a102c0cf0cc907e602281f9038a05f40c0889506a902f610280bd04b601e2039c57500e507e60fc87d90af61fa2147c02d051d0aa6501869f14210a6e011817d0302024c365810d112a0164001824786d200ca0fcc5750aee1f5a039c0730e95019600e80310ba101160fc80450536091c032805303ea0c5214dc12508e2118a123c0450092091c0f881f5027601e425d80a30c8e192c35782430eda12643b34247808a07e4032c69300c901160fc8045048e0b142f88003009201c414d834f02f201fc572803f0552211c2ba8844853707e41ac81f90092000c038807d02720a0c365830e848f07e4022824705c60d640bc8338848f07e4022804900fe091c1a7807d00de0a6c0bb83398a16118a187c06f053700ec148c1850b0d091e630800283f715d4097c57b0fb101ce17a871c808b01cc02282e303f201240388cb305c6012425d80a30a3e0aa401f817906b101ce02282e303f232cc0fc804505c6012409785f1000601cc1ac824700fa05e428d850b097600fc1ae8087014601dc228822f0e1904be0fc8053009202ac0fd802d00621b2c25d80a30ac204bc0dd851b0046163c2158290808b07e40228064850709a41aa8273851205220dbc4970aea191a032c51b067e01240b4807f00e214341878003069e01f40378ccf00ca05ec01d8c43030a09cc27481b70bb217f409c825704d20a6c1b082828273081409c42738b52028c2b08c3509050196187800318de1b2c60c80ab0276) (ReplayFast.packedGroup 6 0x4ec15983390506122422f428381aa04ec18182fd0c6a0a0c05184b9086e173e314800318c631242e7428381aa0c0c09d863500b614b44538041050518d648580d50276109615984628507033428c413b8276035418186408277035418182fd02760a0c450842504d201f40ef84e1990a01da212c425062a10dc31442838276242c051845b057504ee485825d01aa04ec01882bb06060bf405184b9086e0a0c137815710823124001428381aa04ec01880a3060612e421b8157062904ee485813b04bb122422e413b81aa0c0c485813b04de117425c843705760a34141413b81aa0c0c09d84b9014504ee06a83031216143415d8127086e02d42708071010e00f409d807904ba22dc1b988c689c302d4038803d027601e412e8c3681ab0af406a4219812e0da443740d5856a086431a80d51216138442388f1086e1a22423c90b08ba00e427046359216301408f88470a36244c31a484784321b4c4234913987e0d42487c7c30f9a13443f444e1856a138425c84250145138610c85270da21484487835111fe138461f8cc08c6315dc3cd44258c621092478c1f1070221ba10cc21905692286450871a843307b41ac83510432071c1398437115908660ce82188c6318c4478433d96fa0edc5bd40fd8792021434f80d1019e03f419e490f86060d62485c90f12160fac15d485990b2082a488c8bb0e350e4e02c8392921f0f24485c90b0416242c486c3030ad5242e48584f30965242e1ac8303096e082e10580a281d703ac0788b9490db21b42ba886a920324045bf412b805e007c095490197be0ee45f048ff81a203840e5484785b60ccc423423b847608e41198bd0807313cc1ac4037807200dc52e48f9817a0d4230ac3590c2a0d42479c42109e923c63eb84910f850af61f583c9057923b61f583c9057521be35a82b68b8f21bc1f1887e87d30dd42e383e891d7039466941d1856a0adc02b81d08cdb0dd4336858891c70e1c2314439887202b22a5c54b08ad14ce27e85390a65238604a80a501cd2376024826e8a0f14a428348db866e2c9a2f2c1e70bc9226621a8044912f0aac2a485668ceb021402483eb0ce916462c8877c8c0f08c45f341e58c0e20840f288968f3b15d44c946fd893e2262006c417001906e629c81b88deb0dd41b9879c8d171a2c1e546ab89361eda2a3c003182a151c243468b86fa1ad41fa465f81820d6224cc4a10d55124e24984990d150c7e18f865e878712041e1848682d71bd40b586fd1791236609286868ae315c4380438f871e0ada20dc2ef0ec10efe20d83be8ebb0ad415b86d10eb9195e32b8402915b22b413448d7879201fa44cc3ad11320e9c42f48d3825a2972462c5ff0c123072461c579139123062ba857b128d22fe2bd8884917b014c02b8180917715d438e44dd893e1372459c0bd0005124e4f9849313d922b62e7826a915710ec21580e691530c3416f48a78062007c0ff48a38aea15ec514435383760d4a423c8a305bd1ffe204884688831ffc3a1442f885e110407348a580a209ba136c0c704d9228e169811102160ada450c4950e1d1ad609386b484c709a4131826a913f10c4073489d87d601fa44cc76b113105c60b8845e91371dac24f889987221172449c7c509261f6231ac2db0c6a0b7a448c24317c9212617e86ae8d6b047c01946358666044230bc33301cd0dee224837b19ed18560ce8c47039514de24f845c8a0f15d42be898e87ff02ac0be431b8636248418d8849129d0c6e35a831b0c6a24d2131c053040106d61788736835f13e40d7401189f2185430b81b500220624283826307fe14da0d7c1af0a0522362bd879291170a7c18348878336046243dc87b02fd1bbe63783548d3b0c2465946938d3a1bba011c0230d25091e01182468853008c21441bd804606f21c4c02307110cbe011832e81cf008c073442d804610b2019c0230065140627b85008d3b045439b41a785a6069a165c2cb0d39220e055826c90fb26f434889d490f7163c0c04199833205cc0e447f786fe11721c7c02302420e3a3b9c10b02211b561508306845b2ed45b5822d175d153e2588c22855b153c156450182ca140232ec0ab04dd18e61178b7287ef07041fb42af80b219720d7c6690ce633640d781b3055d17e62ba85f88bb7176c3fb41db8c721dcc47c409b81362972026c3c903b6013429186d4866b0ff419a45138aae144a425c4ab08c920562ba88148dab1b540a7484388b604b2104c1d904f6082240cc4f703ce14123b9c90309a223ca392cbf50acd17de20488470bd307940f3889c884b18c43cc427f86ee171c28041a5834a109413f8c2a89d702ac275443383ce17a421943e589ee0f920d6c491089613240d6443385e210ca2acc52b0a4e128c3158559184e1dcc42a837f0bed1ad631a89648c6704dc35a44dd89ba1c922f5c819093620422d0cc6b05b916563da86fb022a1d222c9c5790fb103be15083d880eb03bc03a43fb86ea0fea2a9c5530f0915663b984828aa71c5417887428a2715642a9893e891f112c2ca448d899a2892242c55b0a2502f663180bc84231594108428d82f2210a07dc0fb0519102615285ea8423154c242420b891e123206dc36708c5017607c80da801b11cc030800d109608341088592801b18cc00685a1041601721f7c05506d210241c843bf832e15cc1f7428b8516)) (q (ReplayFast.packedGroup 6 0xdcc0c783e4835f07a40d745c98d8a26720d6c2a10359168e40789cd0b43054c4b144d1886e106a260c1e90cf10c5e26884c082170b7c085821e83cb13fc0f240118486004418b40e38b420cec0fa80e30c65152605485fc871f01cc0fd85c70a910d2617181d105be002c16e4219856a07b415b8349093e14dc1c785c9043217421abc6a301cd06fe0df83568a5f09cc46582da89370c6c35044098b5e0c6e32a831a827304e403e43838062168a06fcc4301be05ea18dc1fb0aca1a7410a431983fa04ba104c5ed041106b627b81ac842b085435042e987060f2a10ac2e9001210d410a42e98aea241c174831b0af6230418c8884863714fc174c437042b13fc10a42cb833a23fc2174215842a07ea111c3750d91085635085c7042a0ba4111821508360784165829f0aea0f644f342cb8aea24da111c2150aea23a210ac575063615d4165841b081207f42e7821508c5080e11182028813106c0f08409127621cc18c89fc859715d42bd8903083607842f281fd05961d1c1b281650d36106c29785670912173c22e42cb8a5e23bc48482cb0a46126a2f2c43d0a1e17e224dc8e5093623ba2acc7f704dd098626882608a9315d4305445786ee115a270c1530db5106e20d86a085d3138417a82e91099144e29f82f50ff5106e20d812f0d3e01ca270c83b1079106e20d812e87af117c0b886dd08b90efe2908558872b0b9c2f2400d832a0032142c285077d00460f480108373156c0dc430982fa22540c0425d89360e52097c1fb025e0f5c1528308825f15d4097825d10ba1fbc13782710db6054c440425d84ba04ba204c2a506ee142433981b30c290f5e0fd85c70a750c260978565038a0d641aa830906620ccc21888e084bb09a413788cb04e2138403e412f8aea1e9c1eb88590aea102409788310af622fc12e8673036633a44bf425d8af61024099868f1452148c446412f80ce144c34f88590aea04bc1eb84090e5e1fd434b825d0ce606cc15582b10a92044c2b3843d075a10b212ec5090a060dbc2a2825d0acd0f5e2ba85130d3e1d2a097c7a7025e1d2c204872f0fea1a5c1eb867303660aac2a48567087a1aaa1ebc50907ae0ddc43946158b360ac21ebc3d7108e0ddc29186148bf31594296451383f622ec34488410aea17e442c80670e5e148c37e8513085a159c34b87f511d219ac3fa868f11c921662ba80670fb921062e388410aca1a72420c5f9099a15d40338565061204b43ee85e91081211e1bb8373137d21161d284a509051c8e1bb85088bf31c8c03385750d1217e42b2857b118217045148409111521062cd8bb08e471594033864b887a14b20d4c64b035213d224ac575085b1f1424a879a82bb112c0ae43a1874210b2033c52900cd17f600d812310f5019e391806704de03ec286445588be05c42fe40678c6a019c22a850c8bfb188c2fe812888ab013c18a4395822a0e5422a856690770bbc46745718ae20bbc17a873088df01ac40f431b8aca11ba0e5c1cb06360e6c18f483989060b4c001482380121a823fbc269108203440a447238aca1982355c6ab0f35182e305878c8d93126c03546898d4219562ba857b0b8e1f622aac55517ad106e2ba841b0e3918d624686a08c2b27e44fb887306f222e22e3c43d0011154638a82f70f090a5e2a8887b00a60a5a2d9c43d07d510fe21f83ea8ac7031c135448f8736123a238c7cd07c61e92176c2ed08e1157e4c889b307c6268a2a8c8450ca913362918008888f112422344c989aa0ad225dc2b503da21ba21fc43f17e112362948008836306c443e447d8066042c240444587021ad21c7c7f70d6a117a19cc9d713720f8c4e641a183421bea095c12b07250a5e43d80b1019e30aa0e5c82310760c943648952836306c44fa837106ea27920d8c37306ea27720d0c7d703621e2a07ec8b111d612f424340f9899a20e424684c91429002607e800901f20adc1ac817911f1062e15a81ed071d061e2af820d037103e600482b701f2061c1ac835118c6071c21b8840830f00240c540f9830e00240c5835906a2318c07c83330395062e15b8c5f11f1061e004861480ab142c2964015802a1202004c055086e002206ac185030e00ec0d0806c80130154004830301aa12ec092846306fe070c181804506720d3c21586c681ab0a5c06a405580120c0c17e8055088a0d2422284b3000601f41a7806f008a190418e808708fa13b405b818b0b0d11f603780a309ea0edc04e858708fa061c03644458966000c4758c49088912e660a824d005e1932259c5b3005e055a105c563041a082a212c5c7111d0b262bd871a852314e438e400985fa01540d1803b05220d3c001841d182a169c017800917de121a148c07d06aa0a4403742c384e622b2141c50b0849082e1f181b882db0b2421183b90e462974105816d1741082e5d483b91755070613987ae836f2d9c1148b68802b038c00a40d5836e028a02ac05501aa0fac04280490382060209dc7fb0e35015609d80d50416015418182c306061aba02ac0d5096e12e409281c508a2011402a8283067304940bd83270d9607fc15d4283824a07140bd80450dae1bba105c90d01aa0a5c105413b82760354141830306c60b0e65984b2850703541b184b68277035409d836319661544051413b82760c0c1598465041504ee06a82c310b1035647680d51216) (ReplayFast.packedGroup 6 0x27c066830d0a462272066c123024a006409781fd070608040ee85230436146435980cd1136089a04fc5650a1e13fc21a81c308760204215843707fa05a405c807d02be0f7c1f98c610b4e335c064863d010e00f41ad841908ce010c04f81ea82bf000c05e80ab08160c54231812503f9056e50e8943041a21fa0a1c38506c5046619b8002822f045c08c801b105d049e24e85ca824315fc43240f980120c2c290800911da0cdc00183df006a072c06440e383be099a06bc0c704dd032e3cd87e307361f1204bc2c500cd02463e8872c8073018409040198072025c00180cb012200645f880bc8073035c28d803881af00e4294803905c6035c07c82b7091a0ad402b804d0a4e07c407180451066111422e849f039a01bc38386cf024e01dc117807c824f30fc16e8035050e02e4085c573016d01365f8804d185e0b6a01cc0f901ae00e4171810b024e0f442c6410b8d3e00240ad811081f303e428d8039021603e429081268217035c60280090d3e0b8c0ad810a827300242d640f981f2035c17182b705b207c415a40f981ae0b8c07c41278aa21f6a07cc15f056e047c1ae82b481af035c17180f9037e18fa07cc52701ae00e4171855301f2308c1e887dd0f7a0d64277819f0f221f22087c36d021e121a090c1d904f6171207cc4410fb5039e3ef80e681671f843e687a5091e1f9204dc72d0f4a04b42ca80b301361bea06bc51301f2035c3eb40f981ae1a0a071c02f0282038c16e40d78072149c33e40b1827201c201cc0d709fe00e4015801905c606d201cc0f901ae00e41c784ff05c6076c09381a90d5e0ad415b811b0162062c0f683a70d6e32cc2978c2b0ac601e401d8121043a1462090c33b037a000c01a84db07e20da418883410d22021a058c2b702420ad402082df05b6050c058800906620e820d4c12703b603e406b8039071e13fc17181a9056e0ad410c81d105be0134422812b010e10dc0d841a9824e03e406b84ff05c61d741d6876b087e0ad402082db017a10e42ee412781f2035c01c838f05c6049c35782b5056e078408982f30fca10dc11a87b4824f076c06b8039071e0b8c11982b702160ad410e804d024e074416e81f5121e02da093c0d7024e0b8c15a81db056e042c026821b046600e41c780f90976047c34586db086e1e940d4808706e6168a0d4c45b06ce06a4051809d0b9211b4036412781ae13fc17181270eb908d61a387a4824f035c27f82e3056e0ad40858127008108ce0ed80f901ae0b8c0048c050216086c345834883b703e401c84ff0c9502c6112843717e202c207cc0390b5a035c171869f0012056c08880f882b7148c4894111846a002416d8331085d03e606b80090a460b8c06b869f0cbe301419f8039071e0afc48981db0d5e046c15384b50916044426f80f918562e1c5f18bc7179e08cc0ad41db80120d641658350816302c405e40d780720e3c35680d7007218fc17181bf86b20d440df81c70662227a06bc039071e1faa01cc03909fe0b8c06b8019005606d615a83b103fd035e0da84ff007212fc065801917e2035c0158521029e08aa0dac6a7007101ae2bc873480730b8c035856b095a12c41e884ff0a42057c01c823b03b60b8c13b81b50ef109de1ac8cb3033e04b4349803e83b717d424482e306ea0f3422986490c860594327827703b6164c178873d08ea1d12178c2f110321e1a13bc3591966067c09686f9007d08ee17184ff00d60f442b584ad0a42057c01c823b0f560d6465981bf038e067c2778c5506ae1074109415f88ae0adc16c81ed056900e6171806b07a2148413b84470ad612c4244803903b61c2438b85ab06ea13dc2ae845302be190c41f864f08e900e601c856a84ef0b8c2b584ad0e1908ee39d82f10ef9076e388873f05e21e020d6c1e70cd901ae17181ad00d608ec15b82b503da076a0d6c1ad05c601ac15b82770f5a044c2b584890f260fa43ea427785c608ec0d6806b056e0ad40f682770ad612242c581130aee1e6c1f487e684ef00240edc3d50a4a0b62035c52b098206b4171856b0a4212241a8851f04ee01ac3a081e70f5a1e8433787c680d7076c035873684ef0ccc19888aa80d715dc477890906ea09dc338819300d623f20edc1e70c6215dc3f187b702660dd4338819300d61f3a0d6c23b05c606b415b84bb0062309c29082d8835b0b8c28284c105c614842b58489184e0d640cf84cb035a104448141ad89be06b40ed80b6835b1e6c3f187c50eee06b43e744cb85c6309c2bb874108231f4c3b687930f76132c20887c68abb156c2ae88768b571c742c9c6b90e95115e2c9845705721b441aec21f187e0d7416e80e10221164e15a82b70242046c020821e8a0b12bc2b5423b847614142c987828a0b15fc11d85aa898319ec389878305e21d0222bc7b105b30b64360810a85b30b7416d88370ee508ee27f82e304761a7c00486d10da60f5410f423b85c60d64611819f09fe07f411d82d900e108ee0cf84ff03fa08ec03844498e261c3c38b8709031e1c2a11dc4ff04750b6627f85db0aee17a211dc5db0aee1ffa11ac33302860b62115c22b046908e638583770e1908d611d863916e108ae11a822b04722dda17dc4c10dfe079c38f415b85f62b9c0ad42af82460abc2314353895a308a153c33306a5057e224815f00d60a9c32481650a090d1e1a38456831f)))) (q (q (ReplayFast.packedGroup 6 0x7a467486030bfe062466c839f0ade096a0afc6750139056e1b981e7080e0e52098c2ff01e70064027807e819b15a403f406b895e01ac25587ea8167006418d8116815f212418d406b8af612ac34640658402019439d874b0e7214f40598743015e1d14035873d03a616242cf83e48167004c0f940658e96080439c80b30e6e1d2c1fe81d10e82004c3a180af0a761d143a4855b09ee0f9443a86690e7a01940b0839b06a61454398820d0e0102ce29585fa815f14ec290874880d707cc3a1853b0e9214ac39b83e50cd218241e884a705c61c042bc873518461cc40da873280cb01ac3a540138a4e004c2d885290166056c0b38013001202bc00c8064815f14a4059815b02ce004c00487470b7601962ea87470aea27f412e89d8802701940af843702b6019c0b385cd088602bc1cb80b30a361504294816f187e061c00981ef0585004e033850b0a4e0a3c09880f3084605ac0b680cd06b20b8c43685750462239445a801312c9061e31a815a82df01940ad83550d41059e293866082bf056c05985270cc21fcc2938661086e056c059851b0a52057c3248167031220540b785750802207a0b7c3711022202c32d880c82bf057c40a83711849057e2ba85eb08dd056e059851b0a4e14a421b87e102be19840ad88251026203c40b881d033a0dc42eb8685032210020adc527086e14a428d80b30fc2057c11982350fca056c4f78871041624e20adc15b03b20dc41f1886b030e24ca0adc23b02de056c4a18485037215e433b855f0c0200240f588fa82df14e427e83e302dd08ee29c84fd084a21fc0b7c5d7052a08ec342816f0ba508d629380b30f6a08cc29485270a3602cc3f0815f086e1fc411a853909fa090c4e683390b420a52121c5290a4e146c05987e102be08cc3f8823506e2002429386610b2a1f3411dc3e303f20d142eb42358012006451089d713f61d1c1b8811506f62612119c527086e1e920afc5270fd102be0af85290a360c8c2938541086e110c12a801f0cc202bc459415f8a820272059c51b0a8214a40af8065038e1c9c059809c845f045c004810c816710dc29485270a3601940af81c709ea122406585d90aea1e6448780b30f8508a63be85790f6d072638e870b0e22098438c41c7893e13d20cec825103a0f8c409419b88e21f9202bc0570dc1057e2948443086210dc3318527000601140af81ab017a134c29a832f1159019621b819b00ca14a440185f31165066e29380650cc217320bcc5570e49033629485070d3101962938065019a0d3c21b84310a6903362948065001204340e3808500fd01963308541088609240e4819d033608a421b80670a82146c066830b02f201940a782e082f313740bc40cd80ce0b740a580cc8453045c361421d8f4a1b6437d42198c0e2e1206dc0db0af2078e2fb88891192078c48240f585f603d2107c5770ec108262ca88d2821b00642b886a50e910146028810d02ee04a2100c43703a21d020f9c5770e81074e295873683a315dc3a541858a4e0fb20bcc179030a0aec2868385009e116c05141858506006429488d682f3122422f8527091214a41f5851b08ba1f84393862903a20274050839b0551008605580211105035e1e480d682eb14ac00440f58e521d0c0f18714818b13c431b407b853e23142c240758c5a1ee2021c05102f205d40048c1280730a840f4836504860f6433482e319b20c4c1a8402182fe08f42f0400b83e60ff412b800b119600840f7850b04ca09cc206807b07be305406280c91926021c36d807d007a02e420c80430c4e01d2010c50d081609ba005c26904d6142c0f983fd04ae00e463080c517de000c04386db00f2028405b800b06be074c01080770c7614c4104403983e6095c01c40d581aa01ba01ccc61018a000c36d807900fa01bc050818501ea02e40058531082a00e403b41f38a4e22620f8c59d185507ae17386cc83cb064c2a541df80321d7a0eec1c504de22f4434410780321d54387810705d600243bf41db8d261e3a0ecc9ef13c60dc44e641078e1e0b9c39e4069803a093a002c01f0062020c034807703b6000c0508337189209cc00480790f5e07641c18c3304ae01e405c81070a16149c2f78087008a001419a88ac83b701dc03083df182a0324630803d011201f405e80b90a32335c01a8511063e0a141aa8bef016d01a646581510e5601a403c850f006a000c03e841d01c202341ef85f119ae02e4064843700c6138c14280b683a3149c4e68045101e16840af86da8397202400c8750836306c446f80091186262a0dac325054506c64e481b1036a149c4e141bd8d2e07841d541b5836a079c43341b5836a25840de86d5138906d60da8866837b27242ba8521138d06d600c82e71261004e0f18012836315d44e341a9885a14dc35540cd819a1c6a0c5c0190c5d057e0628c310a19049613a8229041d045e00c82ed0d7d036e0f2882111aa078c45740cf822e12a40428083019e006c09a40cd84560fe204fc0cd013e13fc09282bb01b61b4414b40db819a049424d8c050d5e027c27f846303e618a42918003072230f406d8518824b027c24d801909fe057c092812f00b60e0c2918390824b0494066849b0032159418685ad00fe15241fa808282bf033423141258aca027c24d801909fe07f4097830d0afa079457040cd824a13fc24d80190aca) (q (ReplayFast.packedGroup 6 0xe2c40285b7100a0e2c05d80e90006002c04180e311660a3409ac0e100f903a600585f081c7006403f800300fa0b1c186834f01c303542c340df80fe30bc04040bb894618ac05d838707020e14613851d0c52000c41c82d3042d02ee1ce84a302e218ac05d8015184e037c1bf80ab0c9a174206fc8550c520f1441c4015802a04a205dc4a3065100b61e2847e80530aac3a040158282005401483c5090500a61e9801580320054014845b025a0acc46b4029802a00bc014801b005a11f40a08483084e037c05d828f01f6318a06fc02f0d8d02ee15980ad8792028200ac141005e006c014802d010600541c98583023e120c23e84270d8e169c13982630629028600c807e802b006c041801900fe006c0418141005e028409688430906005422a40a18036020c0a0802f005200b435a8c190142120c23e84270b4e002c18a40a185fe004c2d4405399d21db201fc00508ce15ac611803f034e221c1aa403f8a4214ac00284670e4e14ac00280ff007d00e601c816a807f028c036846d0139001609185210009005603483a9182a070436340058a5600142b583031846028400a8113007e02b41e480530176118437b81db1002083407481928177142c02d885080a702b4089856b0606014c05d850b0706135a05dc56b060602b41e4803f0226308c23080de815b044c1ce803f0ad602b41818c230dee200406380ba81bf1bdc03286e90177083403b40ad84de15ac18182e302d6044c22f86e700ca1ac430181650dee0de40c2403f822615ac18182e3184602ec0a884d502960074068803f01c60e742cd86f70dce1be4032816302d500560508c23002a05440a5802d006203840728135026e120a01fc269015900560508c23002a217c01f80830036093200ac0a1000a15ac1818c23002a037c0af40158c4604dc35e801482bf15ac181818f01d30954293838281bf021404180d3105902862b582e306060194611875501420ebc30181830f7e1f1429987c0814300142b586f102260c0c032811508be1ea203ac04f07d61192002c56b0606308c002852100ea23d449e80df13be14ac0d885270141037e290852b01d102860ad8a0a80eb14ac29080de800b14ac002850f01bd001628780e9184600140ab867500ea0282074cc2301fe00140d280df036203a40af83b7010e1014081c40b1165037e2b58c23000a12e4001834f01be040a0d2c6750145067610682e715e9064e480833d077a0eec5ee4191892a15d421e8892831f08b40db823704622eb20c4c3dd07d60ae20c3c019066d05be1b2874682d705bc0b587630af21dda0b5c1230a56061c3b785210ee21ddc2bb876d01de0024032816b03ce1d9c099866d0ce61da40d983d1072a0c043a6416b82d61dbc0c3c1870a4e1dd20c3c57b00261db20b5c16b02df1dd42ba877682d701943bb85770af21db43b183530a421d343b8812309ee0e540f383c682c306342c34107820e13fc15281fd05f61504038410789fe0a94077816105c6006429083d10246041c0b582e70eb6035c1cd822b070603a404e416189fe0a940b084ad086e117c22e861d009e048c1c181e700e105860b0843709fe03bc37a831d0cea021a0b0c0ef0246079c0b082a107b21ecc0f383750d5105863b386eb06ea04540f382b10766079430240ef81de1e5a09dc0bf042503be3cd881b0eca04ec3ca8123001201940f381cb01dd04ee2938640824724440b08123091215ac17181b902761c540b782390e1a1c2c0d2806509ee215c33486710ce6064c0d982ad089e179c3818c23100d05be488852b02761c54290871709ee06e40b781890e1d05be09d81b910e9048e09181130e3a05bc3878187075a13920c3c1b90e1604ec38a891102de1c3c295870906e61c7418e85770e26129c5a1416f922206e438581610276061c38a4123922206e409185210a5605ba091c1b902761c5409182390e1a11643248165034a0194167838c8247048c0c7870f075a1c4c2bd839d0e35063e0c882e303720694032818f0e360c342ab812f0ace07842cc418f824606e4385818f0e2612b4232871107e62f141f18718831f04ec38a852b0e12063c0b04191833a0644387419d82460eb43898c270591064609181b9036a0644233813b0e2a05bc296819d178106460d2806b178214ac0864123834a048c086852b034a048c08681b90a4205be0d2810d02de0b8c385813b0e2a1c5c27b827f0e1a309c2248cb30321048e45d871b03721c2c0d28123025a069409d871503220586290871682470694032813b0e2a048c37f871d0e0a058438c412391761c6c0dc81a500ca04ec38a81c902461c3411c838d05421c12091c123014a1c745f88577014612b438941c9834a019409d871503c20ac4301816506ca1c620dcc80711761c6c0dc81d103921bfa0e8c7050dca1c4429581a302a6035c01d41c9834a019409d87150e0a06e437281af0e3106e609d871503721c140d286ff0e3200e403241b982760694055882b03ba1c4a0dac521122106960d28009100d069629589108277004c293813a833b12b425784488323061c1df870e830f1c6427b83fd030d062638c81878522072203dc2e500f505be00c86ba81c71354071410b8032213a062c101018902e664e8c630b1e006c5fb8035000602e40d2810a82db09743d6416b89aa02ec13441618542) (ReplayFast.packedGroup 6 0xd0a023c073008e0192024c049009700643b040498aee012201cc2f50071012600c8756808f00e402182e70032083a021c18b05ce00643ab803f05ce006417183d1095a12c43aa87530ea2149c0d6875880730b9c0ef40338f9e12c4018c5770f8d0046256803e801f1fac01980470072003c0cd80110e5a08740188595025a026c10480d101a602d405f801d17722ecc0a38259176d00c600980330072003c0188011043a066c3d280470fca1f6c04884f907c22e6c1668048802300e43e6800f0df6011c008403182ae00c4017801f071100460d1816b02a600ec138826e801f004c01c87a50fb6003c1b9843d0f31003e3f287db0bc61e2c0e280390f4a066c007817d0132177a007c00f0fb6178c3c581c50fca053400885b90cb1004601c819b0f9a1e943f28beb0986112c26381c70f85003e00781130fb6178c3c581c500721e943f287b506ee004404c817d029a1f340fc86510ca5004600780390fb61e943da837702261e943e6819b0cae07e2007c7e50fb6178c3c581c500721e94228817b01320534008800f0f6a1f340cd8042801f178c3c581c502f60534228809900721e9400780490f861f943d287cd0336112c20182c117d5010e1bb82f90ca500462f1878b038a05ec0a687e50fb600e43d2803300ca1cb4008816a8073011c2f1878b0fca00cc03280430cba1cb400980390fb5010e0b580430e5a1bec02580130fb5012e3f28033035e0192021c0430066012c09686fb0f9a054c0d18a7c80971bec02382e90095010e37d80470fca00cc03281130b2a238c02187db02d606bc396804b8f9a2374270404783c200cc032804b0ce606cc023404b80261f6c0f083650fc901261b7837310961e62023c16b021a33a2010c1130041010e035883480671fa43f585790b8e1e2a016c02d0086023c044808d0116011c534803314e9011e04586cb0156348413981490006039405f4043811e0224046808b199631ea019c5a503e100b60d1808a805700ac3f0802d00120d32016c43d0056228c3f0402b80320ca4295818900fd009e01685650b861594059802b0aea009c2bd809f145100ae0138565005602bc2d6402b8a7e07a4183857b05421db2013c5650b5a15d4013849300560c6c00c85650af617043b68a0903d205e2015c31b0032009c12b84ff0aca1a7c17e868108ee15d4249857b0eda28ac25a8890804f095c27f84090b5e00cc34f868103fe00ac01340338aea102400c85650a7e07a43fa857b0d2e1db401282a1092e0c1c2918a28805b15ec2ba8169042a006412b84ff0aca221437185ad14560e8c0b2869b005a009c0c88621141100b62bd8575110a05a410a8a2b074619cc0d980190e821ac43b640278d3e0bf43698110804b00642b388970a8a0f1a00ac3310c2d003e00a802502fe02ac231817b000e18a40078c670005003e0078027045e0094007801508be0abc231803300fd00960138015001e001c016849f08b6009408b830b0d42158446d402587ee010c07e800309660ffc27581bb004a043a021cc150cca089a016c4b900063124458833711d6012c240806d007612f40c6807d0b0e32ca013c00708ce128c1ce800510be0cdc3234015804e047400a8177000e09ac19581f10005009e013802d005e0052019c0c3010203dc0c0402d801e118c1ce802d0a9201141c8402d838602ac049800707b6005c14980330b4a000a013c39d008d005e626826e802b163c377400f879e1362003c015000e08fc25084d906fa055c001800f002e0f04241401780b6006400b400f80b60064007801782820364169804c800f010c00a80e30032005c1e4807f004e1464003879f08c5009e00c801501c60f2403f80270f3e0b443c48462804f005c28c40078032034c003807f0a320b4416a8546802f000400a8019057e119c1cb83a70752305436380170a6e118c22e84bd112a11ec04583c90c1e01b4064807f016e00ec1688413021222cc03b826504a2009c03e8ccf19c1005e00a861b01c60e4460a83c9020500560248017002a236402f80bb003200b41b0830d04da01fa016c01709b212840168017002a236402f80bb1152005c11f801509b20564343811d00be128400c80d9000608940e74015802e1a1c02f84a1047e11740b88015056a156413486290496000c0fa82d30785017e34f8017094208fc00c809508be11740b88629002a000c08e80a506660cc40738667039e0362024c017094208fc00c800f074a12640a0845f0cc620e400180a1185e073a00bc01701c602ec231826f057e006402f80490f9601fa02fc257067e09a413788cb00920fbc03b807100fe01f4001812504ea0d3c6428ccf1819011e1d685ac8087038c05d852c802f229402188dd01d214dc15f846700e2021c036804700be052c1ad826f18a6022c01d813f021216f400b81d503ae01dc46580788297052c6018003084212f20a5c06d003201fc24380b7182a06542354137800604a6168851881d30254071845b090612041b3842707221b1c1348289097a06ac214404380320504021845b11ba036605083690c990286429807e80870504074845d08f611e446e80a106960b541b1825704de010c028808b013a02dc03b8c93000600d403e806f01aa105c1408cd7190a0362074c8a50282038c05d8129056a14b416a834b0006305428c40e38032))) (q (q (ReplayFast.packedGroup 6 0x3c2b5886307ae01a4205827904dd003e019800e804b1fb4016400f80fe005c0078019024e00d2003c02517790016005852b09460014003803d073a217c1918118807b18ac2518007073a217c1d48005066e1e22003c0070077149c0054007800e007c25083290015001e003800b094607f43158c31000a036c038402d89ea23cc273402596da00945df402b87e6084a014c5790fc5009e1cc80ee804b0ee40774023892203ba010c41f04a500162338004802f00e403f401580720862009c0390aa9003e0c3807e8017003c1c78045002a00840058053012e078400980250d2e180400b400b8d12004c02280250d2e180400a838f0016019c0f080168017002c010804b0029002e00580148043005431a801500260e3c0b385290045005e2bd80488027004c00ac6df002a006424d40158936005420d81e1002e009434b866b0a120dbc010837301de0f2c1b28581004a1a5c3358015025e00ac00a8021025e005c01286970cd60784284836f06e603bc1e585030a9a00a200bc57d002a009c01680170f3900b610a80150836009434b866b0afa1e74015802d0aea25a2016c031042a009434b860d0042009c0038015005a23a447383170ff900ae0f082fd099a04cc015402d802a085420d81bd0049008624d80210aca15b401286970cd600b40f080210e4615f400a879c805b005420d4021802a04bc01286970cd607841b280210aea27f2010c1e1002a009434b861f06ee19ac1b287a2802b005424d80250d2e183430986010d2a0afc1fe8027006200b4010803d0076112c27c84fb0aea15f44138153183e0a7467a84c5099e065c13e832d040e055430c403d807a15d424d8027000e1f1201ec49b004a1a5c3008015005a33a40f38645086a03bc01882230ff100b60168113093600540128697089a079c2ba885c805b126c0128697002a19ac02081e7007a118c01640418936009434b866b06ca15d44c3403d86de0f9c42d402d8936009434b8645086a03bc01882230079005600a84351045005624d80250d2e19fc33580270e8e05bc0f0802d0a2e09a4053823d05320f7c2158015000500b61d880278aea010446680410d420c6c01286970cd6009c411869f03c204cc2918a34804f009c350831b003213fc01640418d420c6c01286970cd613fc1b281e10d3e010201dc55702b9008e02780ee802f005c13780c7002e09a4465826f0152197412b807d00aa01dc0308275190a008c06a824080470cfc1a7805d000600ec05f866319ae11a42078022802f005c0608355018e0c2200bc01700ab01fc00c803100aa0d641a880bd11d602a4055805d097a04ea00bc00b00ae000c6308003002e09ac2d2827910f5015e1a7813480ab015406385b308a101566598cef038a04d2010cce919ee078401040538286208a027c5650af617040b68542808b011400981fa808b1a842ba831b0fb900c6022804f008e016401f80310cea0332027c52b00b100ce00f80f88063011402c80310066153c077803f095a122400c80570a4e01943e4816b0f560fec379403380a6015402d8033143200cc4a1805f10fe013c0ad843713c5017e019862480ab014c019805480b7015c019805311f500ce02b8065006200cc29381070f9100ce019803e806300c43e7405780b214ac02b405980a6003a02bc009008b01143e7405580261892029c5750f9d013e21e80ee809b33a40b540298c0215ec014404b91c6015c04b404980a61d02023c039024501162bc8780801714a4293804700160112023c50d02ce142c07d826e808b17c402280030b9a318a021c52b003d01062ba81e2807b15d44b840258d4207ec01283b1037e0ec4009801905fa10dc0978383088610c400a86c6804b07ec0098025003200f4252801f005900f600c857503f600f4596801305fa078c0fe8aea807b10dc009841b087a007c10181a8804b15ec2ba87d90322006401e85750ace155c10884cd11ee00940f38878807b004c36f402d886e0c62006c02d001900be016813c804700b462e401f81de008c00f88ed013a021c01783b7014500be020802f05fe008c00f808709da13cc037803d096e118c15984d1001d00f604e80b7082e018c00c86b70b2e121c61580a105a60b5401d8c610be200d401e83fd05ae03b2020c02f05fe04e2017c019057a01fa011c04f003201fc00f8023005e0b5428c402f801200bc2938013008a18d40d08040805f04c4296402381e60bfc011802e808300240e6804f00dd008e01180f3003e0104094851b04de0fbc00140418082008c023811b00b2013c0214047809e011c28d812a808f016408f8043808602c417040438436051412387ae80830aec011c0f305fe0154285801f008207b40218023080a1b5a020c05b00821462021c0f3003e04da017c52d0c6a003a00fc04306d6000c021801f0032020c06f802f05a601b4637803b02c201f2021c043083e03fc2d386c711660b4c03e806d008e058401d4047993a0382021c01901fe01fa01cc04700860024295803905de003a021c03905de003c023803905d60b8c29087870a56083415e8019099201da01cc03903be010c00c80131181010e01c81df05ee00643a780190072077c18d8758807314ac02380390012042a01cc04d009213a401c804300c900e6026804b003200e42ba88d0809b0ed402580090032) (ReplayFast.packedGroup 5 0x2ac19380b902fd001e032812303ce00342bc86030a020172002c065000604542bc80588007019409185bf00ca048c0f3867303660052000c03f002200c400080ff002e00e400280070032117422f80130036000c007874100161f62001c3f3000a0ffc001802d061e00aa001c005040a0094001401b800e11741f9800101fe00e4110831480330004003803908ba117c0b8810500a20a6c2da4017800e01d405184e9000a15dc0114001800a00040088032801700ec2bc857700b6002c02b4015808e0ac2009c03b00262b34080840517de01ac109803080272b34002803307ae05cc01880c50055002601c80088003013c000400d808e013403240078096000601e80070082003403080ad000e00ec0008041001a0064009801501ea097c5ba4015800e0104030801901ae01fa006c011000e006403f8007010a020c068801d0036053c10f40078082001c037801e800f00f40038073001a00542bb8054802b001c039857f001b005402b81230eae011c00687d2802b048c3ab801300ca1f8c0ce828b09aa01a4022400d841a0c8457a828b09aa0112003c03d008e01040218013002a001c2cd80650af201b2003c04104be004c0208043002a04b40108bbb1892005c5d3806700c623ac06e8bbf173a001c5b680f100ca032c27680fb178600dc239805f0f7e1d5403d80270019008602080670042004c0208043002a01c40968063008e019c5ce807316da2efc00384ed09e603ec5e18ba701d611cc20b80650196017c3aa802f00f501ce12f804080e3166c400832100da019200ac04100c6005200bc0170489002e083800a80df033c005406d802e1642035c017033101a600b81f680cf0f4400540638962002a030c4a90015017e00b877e80bb005c3bd405b802e1e1202cc0170dd9015e00b878280ab005c3c64053802e1e1a027c0170609012e2b4800a8093005c3904043895a002a019c0330025008e3e280230fb100fe00b82288073010c0054017801600fc2b48123001600fc1ac819f002d007e023807e802b011c33a807e8027002c0218013002a007c2bb80390241004e00a8039003e004c43080131051007e0ba800a802b002c00a852b0013002419b40158016007c00888ed0246005457a80450a42135200ac12311da005400fc00b02ea002c02181f68027004c2e3801f03ed004e2e3801f066e004c00fc00b065212c400f40138026048c00580390a42135457a80150a560f22009c00b0a56002c290801f001207dc00488ed003e0cdc26480130245011601c8b8517ae08dc5f340418ad6002a01ec52100150046295800a801f002c256845d0016149c00584ad0022)) (q (ReplayFast.packedGroup 1 0x6000800300761f72001c5790076016c000c001000601940918055086605aa001c00300ca048c0f3800d0af2180c3088048800700140018113000e) (ReplayFast.packedGroup 0 0x44000803900d2000400488ed0069000601e8003000200a2001c03d00a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27189 : (runProg 6 (evenMask 217) (s27189,get4 s27189 0) p27189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h104 h116 h120 h125 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u125 (R u121 Z2950 121) 125)
  have u123 := (R u125 (R u121 Z2954 121) 125)
  have u113 := (R u125 (R u121 Z2958 121) 125)
  have u105 := (R u125 (R u121 Z2959 121) 125)
  have u89 := (R u125 (R u121 Z2960 121) 125)
  have u61 := (R u125 Z3124 125)
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u110 := (R u126 (R u125 Z3198 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3155 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3156 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3157 121) 125) 126)
  have good : Claims4 f s27189 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4971 u93 93) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z914 u84 84),(R (R Z5792 u109 109) u117 117),(R Z914 u84 84),(R Z914 u84 84)⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3564⟩,⟨⟨(R Z190 u84 84),(R (R (R Z5171 u84 84) u109 109) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),(R u125 Z6116 125),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2238 u105 105) u123 123),Z3805⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5401,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1427,(R u125 Z6440 125),Z1427,Z1427⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z4752 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5577 u93 93) u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1746,(R Z6818 u88 88),Z1746,Z1746⟩,Z3317,(R (R (R Z4830 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z5040,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R (R Z5833 u109 109) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u104 (R u71 Z2012 71) 104),Z3613⟩,⟨⟨Z270,Z5209,Z270,Z270⟩,⟨(R u57 Z1242 57),(R u125 Z6204 125),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2270,Z3875⟩,⟨⟨Z483,Z5431,Z483,Z483⟩,⟨Z1560,(R u125 (R Z6520 u88 88) 125),Z1560,Z1560⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z5628 u109 109) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1790,Z7060,Z1790,Z1790⟩,Z3359,(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5081 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,(R u125 Z5968 125),Z1027,Z1027⟩,(R u120 (R u104 Z2075 104) 120),Z3677⟩,⟨⟨(R u7 Z311 7),(R (R Z5288 u109 109) u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1346,(R u125 Z6284 125),Z1346,Z1346⟩,(R (R Z2318 u46 46) u61 61),(R Z4221 u109 109)⟩,⟨⟨Z535,(R Z5481 u109 109),Z535,Z535⟩,⟨Z1611,(R u125 Z6608 125),Z1611,Z1611⟩,(R Z2848 u56 56),(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z798,Z5673,Z798,Z798⟩,⟨(R u104 Z1845 104),Z7133,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z3427,(R (R (R Z4872 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5120 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u125 Z6040 125),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2186 u105 105) u122 122),Z3755⟩,⟨⟨(R u71 Z330 71),Z5356,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u125 Z6364 125),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,(R (R Z2450 u109 109) u127 127),(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R Z646 u93 93),(R Z5523 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1672 1),Z6716,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3032 57),(R (R (R Z4812 u12 12) u76 76) u127 127)⟩,⟨⟨Z864,Z5723,Z864,Z864⟩,⟨Z1873,Z7614,Z1873,Z1873⟩,Z3501,(R (R Z4896 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4990 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z919,(R Z5801 u127 127),Z919,Z919⟩,Z1957,Z3572⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5182 u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R u125 Z6136 125),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2242,Z3824⟩,⟨⟨(R u1 Z398 1),(R Z5411 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1444 u76 76) u84 84),(R u125 Z6460 125),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z4756 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z713 7),(R (R Z5586 u93 93) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,Z6888,Z1756,Z1756⟩,Z3321,(R (R (R Z4834 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5056 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R Z5846 u127 127),Z971,Z971⟩,(R u104 Z2058 104),Z3642⟩,⟨⟨Z290,(R (R Z5227 u93 93) u109 109),Z290,Z290⟩,⟨Z1302,(R u125 (R Z6232 u119 119) 125),Z1302,Z1302⟩,Z2276,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),Z5438,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1574,(R u125 Z6544 125),Z1574,Z1574⟩,(R u120 (R u116 Z2704 116) 120),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),(R Z5634 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1808,Z7074,Z1808,Z1808⟩,Z3376,(R (R Z4859 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5088 u84 84) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,(R u125 Z5984 125),Z1049,Z1049⟩,(R u57 Z2089 57),Z3712⟩,⟨⟨(R u7 Z317 7),(R Z5302 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,(R u125 Z6304 125),Z1358,Z1358⟩,Z2402,(R Z4371 u93 93)⟩,⟨⟨(R Z543 u76 76),(R Z5502 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1623,(R u125 Z6632 125),Z1623,Z1623⟩,(R u57 Z2941 57),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z5679 u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z7294,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,Z3445,(R (R (R Z4877 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5134 u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R u125 Z6056 125),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,Z2194,Z3775⟩,⟨⟨Z334,(R Z5372 u127 127),Z334,Z334⟩,⟨Z1398,(R u125 Z6380 125),Z1398,Z1398⟩,Z2454,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z652,(R (R Z5541 u93 93) u127 127),Z652,Z652⟩,⟨(R u65 Z1692 65),Z6735,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z3117 116),(R (R (R Z4817 u12 12) u76 76) u93 93)⟩,⟨⟨Z882,Z5754,Z882,Z882⟩,Z1893,Z3519,(R (R (R Z4903 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5001 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R Z5812 u117 117),Z935,Z935⟩,(R u7 Z1990 7),Z3589⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1194,(R u125 Z6172 125),Z1194,Z1194⟩,Z2247,Z3840⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z5418 u93 93),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1461,(R u125 Z6480 125),Z1461,Z1461⟩,Z2632,(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109)⟩,⟨⟨(R u7 Z720 7),Z5606,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,Z6925,Z1761,Z1761⟩,Z3326,(R (R Z4840 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5066 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,(R Z5858 u117 117),Z976,Z976⟩,(R u120 (R u104 Z2064 104) 120),Z3649⟩,⟨⟨Z296,(R Z5243 u117 117),Z296,Z296⟩,⟨(R (R Z1314 u30 30) u58 58),(R u125 Z6248 125),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2285,Z4069⟩,⟨⟨Z491,Z5445,Z491,Z491⟩,⟨Z1584,(R u125 (R Z6568 u119 119) 125),Z1584,Z1584⟩,Z2735,(R (R Z4784 u12 12) u76 76)⟩,⟨⟨Z774,(R Z5646 u127 127),Z774,Z774⟩,⟨Z1816,Z7085,Z1816,Z1816⟩,Z3386,(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5098 u84 84) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R u125 Z6000 125),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2151,Z3719⟩,⟨⟨(R u71 Z321 71),Z5325,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1372,(R u125 Z6320 125),Z1372,Z1372⟩,Z2413,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z605,(R Z5510 u93 93),Z605,Z605⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R u125 Z6660 125),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),Z5691,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z1857 104),(R Z7490 u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3469,(R (R Z4883 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,(R Z5155 u84 84),Z160,Z160⟩,⟨Z1129,(R u125 Z6072 125),Z1129,Z1129⟩,Z2206,Z3782⟩,⟨⟨(R u7 Z339 7),(R Z5382 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1405,(R u125 Z6404 125),Z1405,Z1405⟩,(R u104 Z2489 104),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z663,(R (R Z5550 u93 93) u127 127),Z663,Z663⟩,⟨Z1723,Z6793,Z1723,Z1723⟩,(R u64 Z3221 64),(R (R (R Z4821 u12 12) u76 76) u93 93)⟩,⟨⟨Z899,Z5772,Z899,Z899⟩,Z1898,Z3531,(R Z4923 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5020 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R Z5826 u109 109),Z943,Z943⟩,(R u7 Z1996 7),Z3608⟩,⟨⟨Z247,(R Z5200 u109 109),Z247,Z247⟩,⟨(R Z1205 u56 56),(R u125 Z6188 125),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2254,Z3861⟩,⟨⟨(R Z462 u12 12),(R (R Z5423 u93 93) u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1553,(R u125 (R Z6500 u88 88) 125),Z1553,Z1553⟩,(R (R (R Z2665 u113 113) u119 119) u123 123),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117)⟩,⟨⟨(R u71 Z733 71),(R Z5616 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1768,Z6939,Z1768,Z1768⟩,Z3352,(R (R Z4847 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5072 u84 84) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z984,(R (R Z5871 u117 117) u127 127),Z984,Z984⟩,(R u104 Z2071 104),Z3666⟩,⟨⟨(R u7 Z304 7),(R Z5276 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1338 u89 89) u122 122),(R u125 Z6264 125),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,(R Z2293 u76 76),(R Z4171 u84 84)⟩,⟨⟨(R Z515 u12 12),Z5471,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R u125 Z6588 125),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2836,(R (R Z4788 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),Z5661,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1822,(R Z7122 u88 88),Z1822,Z1822⟩,Z3415,(R (R (R Z4868 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5110 u84 84) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R u125 Z6020 125),Z1077,Z1077⟩,(R (R Z2162 u46 46) u58 58),Z3737⟩,⟨⟨(R u71 Z326 71),(R Z5348 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1388 u89 89),(R u125 (R Z6348 u119 119) 125),(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z2427,Z4603⟩,⟨⟨Z620,(R Z5516 u93 93),Z620,Z620⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R u125 (R Z6700 u119 119) 125),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,(R u57 Z3022 57),(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z5704 u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1862 104),(R Z7578 u88 88),(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z3473,(R (R (R Z4888 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5164 u84 84) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1139 7),(R u125 (R Z6100 u119 119) 125),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2222,Z3787⟩,⟨⟨(R u71 Z362 71),(R Z5390 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1415 u12 12),(R u125 Z6420 125),(R Z1415 u12 12),(R Z1415 u12 12)⟩,(R u57 Z2512 57),(R (R (R Z4747 u12 12) u76 76) u117 117)⟩,⟨⟨Z689,(R (R Z5561 u93 93) u109 109),Z689,Z689⟩,⟨Z1734,Z6808,Z1734,Z1734⟩,(R u64 (R u62 Z3268 62) 64),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨Z910,(R Z5782 u127 127),Z910,Z910⟩,(R (R Z1922 u109 109) u117 117),Z3547,(R Z4929 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4975 u93 93) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,(R Z5794 u109 109),Z915,Z915⟩,(R (R Z1949 u46 46) u54 54),Z3568⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z5172 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R u125 Z6120 125),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2239 u105 105) u123 123),Z3806⟩,⟨⟨Z387,(R Z5402 u127 127),Z387,Z387⟩,⟨Z1433,(R u125 (R Z6448 u119 119) 125),Z1433,Z1433⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z4753 u12 12) u76 76) u84 84)⟩,⟨⟨Z705,(R (R Z5580 u93 93) u127 127),Z705,Z705⟩,⟨Z1749,(R Z6829 u88 88),Z1749,Z1749⟩,Z3318,(R (R Z4831 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5041 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5834 u109 109) u117 117) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u71 Z2016 71),Z3615⟩,⟨⟨Z271,(R Z5214 u109 109),Z271,Z271⟩,⟨(R u57 Z1248 57),(R u125 Z6208 125),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2271,Z3881⟩,⟨⟨Z484,Z5432,Z484,Z484⟩,⟨Z1564,(R u125 (R Z6524 u88 88) 125),Z1564,Z1564⟩,(R u120 (R u116 Z2698 116) 120),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5630 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,Z7061,Z1791,Z1791⟩,Z3372,(R (R (R Z4855 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5084 u84 84) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,(R u125 Z5972 125),Z1032,Z1032⟩,(R u120 (R u104 Z2076 104) 120),Z3707⟩,⟨⟨(R u7 Z314 7),Z5292,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1347,(R u125 (R Z6292 u119 119) 125),Z1347,Z1347⟩,(R (R Z2319 u46 46) u61 61),(R Z4224 u109 109)⟩,⟨⟨Z538,(R Z5486 u109 109),Z538,Z538⟩,⟨Z1614,(R u125 Z6616 125),Z1614,Z1614⟩,(R Z2850 u56 56),(R (R Z4793 u12 12) u76 76)⟩,⟨⟨Z799,Z5674,Z799,Z799⟩,⟨Z1846,Z7134,Z1846,Z1846⟩,Z3428,(R (R Z4874 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5121 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u125 Z6044 125),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R (R Z2187 u105 105) u110 110) u122 122),Z3756⟩,⟨⟨(R u71 Z331 71),Z5361,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1394,(R u125 Z6368 125),Z1394,Z1394⟩,(R (R Z2451 u109 109) u127 127),(R Z4672 u127 127)⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5530 u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1677 1),Z6732,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u57 Z3033 57),(R (R (R Z4813 u12 12) u76 76) u93 93)⟩,⟨⟨Z875,(R Z5730 u109 109),Z875,Z875⟩,⟨Z1879,Z7627,Z1879,Z1879⟩,Z3503,(R (R (R Z4897 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4994 u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z922,Z5802,Z922,Z922⟩,(R u104 Z1963 104),Z3574⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5183 u84 84) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R u125 Z6148 125),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2243,Z3830⟩,⟨⟨(R u65 Z415 65),(R Z5413 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R u125 Z6464 125),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u116 Z2602 116),(R (R (R Z4757 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z714 7),Z5589,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,Z6894,Z1758,Z1758⟩,Z3322,(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5057 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z972,(R (R Z5849 u117 117) u127 127),Z972,Z972⟩,(R u120 (R u104 Z2059 104) 120),Z3644⟩,⟨⟨Z293,(R (R Z5231 u93 93) u117 117),Z293,Z293⟩,⟨(R (R Z1310 u30 30) u58 58),(R u125 Z6236 125),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2279,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),(R Z5439 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1577,(R u125 Z6548 125),Z1577,Z1577⟩,(R u120 (R u116 Z2709 116) 120),(R (R (R Z4780 u12 12) u76 76) u117 117)⟩,⟨⟨(R u71 Z751 71),Z5636,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1813,Z7075,Z1813,Z1813⟩,Z3382,(R (R (R Z4860 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5089 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1050,(R u125 (R Z5988 u88 88) 125),Z1050,Z1050⟩,(R u57 Z2095 57),Z3713⟩,⟨⟨(R u71 Z318 71),(R Z5308 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1361,(R u125 (R Z6308 u88 88) 125),Z1361,Z1361⟩,Z2404,(R (R Z4390 u93 93) u109 109)⟩,⟨⟨(R Z544 u76 76),(R (R Z5505 u117 117) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u64 Z1624 64),(R u125 Z6640 125),(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u57 Z2945 57),(R (R (R Z4798 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z806 u76 76),(R (R Z5683 u109 109) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u104 Z1851 104),Z7299,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3446,(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5136 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R u125 (R Z6060 u88 88) 125),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,Z2196,Z3776⟩,⟨⟨(R u7 Z335 7),Z5375,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1399,(R u125 Z6388 125),Z1399,Z1399⟩,Z2461,(R (R (R Z4737 u12 12) u76 76) u93 93)⟩,⟨⟨Z653,(R (R Z5543 u93 93) u109 109),Z653,Z653⟩,⟨(R u65 Z1698 65),(R Z6737 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z3120 u122 122) u123 123) u128 128),(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109)⟩,⟨⟨Z885,Z5759,Z885,Z885⟩,Z1894,Z3521,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5010,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R (R Z5813 u117 117) u127 127),Z938,Z938⟩,(R u7 Z1992 7),Z3591⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5192 u84 84) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1196,(R u125 Z6176 125),Z1196,Z1196⟩,Z2248,Z3854⟩,⟨⟨Z440,(R Z5419 u93 93),Z440,Z440⟩,⟨(R (R Z1469 u30 30) u61 61),(R u125 Z6484 125),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2635 u52 52),(R (R (R Z4761 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z5607 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1762,Z6933,Z1762,Z1762⟩,Z3331,(R (R Z4842 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5068 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z978,(R Z5864 u117 117),Z978,Z978⟩,(R u104 Z2067 104),Z3651⟩,⟨⟨Z297,(R Z5246 u127 127),Z297,Z297⟩,⟨Z1328,(R u125 (R Z6252 u88 88) 125),Z1328,Z1328⟩,(R Z2290 u76 76),(R Z4105 u117 117)⟩,⟨⟨(R Z492 u76 76),Z5452,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1585,(R u125 Z6572 125),Z1585,Z1585⟩,(R (R Z2740 u54 54) u61 61),(R (R (R Z4785 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z779 u12 12),(R Z5648 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1817,Z7089,Z1817,Z1817⟩,Z3388,(R (R (R Z4864 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5101 u84 84) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R u125 Z6004 125),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R (R Z2157 u46 46) u58 58),Z3722⟩,⟨⟨(R u71 Z322 71),(R Z5326 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1373,(R u125 Z6324 125),Z1373,Z1373⟩,Z2417,(R Z4453 u117 117)⟩,⟨⟨Z609,(R Z5512 u93 93),Z609,Z609⟩,⟨(R (R Z1655 u94 94) u128 128),(R u125 Z6664 125),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u57 Z3019 57),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z811,(R Z5692 u127 127),Z811,Z811⟩,⟨(R u116 Z1858 116),Z7491,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z3470,(R (R Z4884 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5156 u84 84) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1132 7),(R u125 Z6076 125),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2207,Z3783⟩,⟨⟨(R u7 Z340 7),Z5383,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1407,(R u125 (R Z6408 u88 88) 125),Z1407,Z1407⟩,(R u104 Z2498 104),(R (R (R Z4743 u12 12) u76 76) u109 109)⟩,⟨⟨Z679,(R (R Z5551 u93 93) u109 109),Z679,Z679⟩,⟨Z1724,(R Z6795 u88 88),Z1724,Z1724⟩,Z3231,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117)⟩,⟨⟨Z907,(R Z5773 u127 127),Z907,Z907⟩,(R Z1919 u109 109),Z3534,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5032 u109 109) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R (R Z5828 u109 109) u117 117),Z958,Z958⟩,(R u7 Z1997 7),Z3609⟩,⟨⟨Z267,Z5201,Z267,Z267⟩,⟨(R Z1206 u56 56),(R u125 (R Z6192 u88 88) 125),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2256,Z3862⟩,⟨⟨Z472,(R Z5426 u93 93),Z472,Z472⟩,⟨Z1554,(R u125 (R Z6504 u88 88) 125),Z1554,Z1554⟩,(R u120 (R u116 Z2693 116) 120),(R (R (R Z4766 u12 12) u76 76) u84 84)⟩,⟨⟨(R u71 Z736 71),(R Z5617 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,Z6953,Z1773,Z1773⟩,Z3353,(R (R (R Z4848 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5075 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z987,(R u125 Z5956 125),Z987,Z987⟩,(R u120 (R u104 Z2072 104) 120),Z3668⟩,⟨⟨(R u7 Z306 7),(R Z5277 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R u125 Z6268 125),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,(R Z2294 u76 76),Z4190⟩,⟨⟨(R Z517 u12 12),(R Z5472 u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R u125 Z6592 125),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2837,(R (R Z4789 u12 12) u76 76)⟩,⟨⟨Z787,Z5665,Z787,Z787⟩,⟨Z1827,Z7128,Z1827,Z1827⟩,Z3422,(R (R Z4869 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R u125 (R Z6028 u119 119) 125),Z1079,Z1079⟩,Z2177,Z3738⟩,⟨⟨(R u71 Z327 71),(R Z5351 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1389 u89 89) u123 123),(R u125 Z6352 125),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,Z2432,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z621,(R (R Z5517 u93 93) u117 117),Z621,Z621⟩,⟨Z1659,(R u125 (R Z6708 u119 119) 125),Z1659,Z1659⟩,(R u57 Z3029 57),(R (R Z4808 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5707 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z7588,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,Z3488,(R (R Z4892 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5167 u84 84) u109 109),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1141 7),(R u125 Z6104 125),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2224,Z3789⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5395 u109 109),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1419 u12 12),(R u125 Z6424 125),(R Z1419 u12 12),(R Z1419 u12 12)⟩,(R u57 Z2515 57),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1735,Z6810,Z1735,Z1735⟩,(R u64 (R u62 Z3276 62) 64),(R (R Z4827 u12 12) u76 76)⟩,⟨⟨(R Z911 u84 84),(R Z5784 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,(R (R Z1923 u109 109) u117 117),Z3548,(R Z4933 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4983 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z916 u84 84),(R (R Z5795 u109 109) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,(R u104 Z1951 104),Z3569⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5177 u84 84) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R u125 Z6124 125),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2240 u123 123),Z3808⟩,⟨⟨(R u1 Z389 1),(R Z5407 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1441 u76 76) u84 84),(R u125 (R Z6452 u88 88) 125),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R (R Z2584 u52 52) u58 58),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93)⟩,⟨⟨(R u7 Z707 7),(R (R Z5582 u93 93) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1752,Z6839,Z1752,Z1752⟩,Z3319,(R (R Z4832 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5052 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R (R Z5837 u109 109) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u71 Z2018 71),Z3620⟩,⟨⟨Z287,(R Z5221 u127 127),Z287,Z287⟩,⟨Z1288,(R u125 Z6212 125),Z1288,Z1288⟩,Z2273,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨Z485,Z5434,Z485,Z485⟩,⟨Z1566,(R u125 (R (R Z6532 u88 88) u119 119) 125),Z1566,Z1566⟩,(R u116 Z2700 116),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R Z5631 u109 109) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1799,Z7069,Z1799,Z1799⟩,Z3373,(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5086 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R u125 Z5976 125),Z1044,Z1044⟩,(R u104 Z2078 104),Z3708⟩,⟨⟨(R u7 Z315 7),(R Z5297 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1349,(R u125 Z6296 125),Z1349,Z1349⟩,(R (R Z2320 u46 46) u61 61),(R Z4240 u117 117)⟩,⟨⟨(R Z540 u76 76),(R (R Z5487 u109 109) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u64 Z1615 64),(R u125 Z6620 125),(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u57 Z2939 57),(R (R Z4794 u12 12) u76 76)⟩,⟨⟨Z800,Z5675,Z800,Z800⟩,⟨(R u116 Z1847 116),Z7159,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3441,(R (R (R Z4875 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5126 u84 84) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R u125 Z6048 125),Z1108,Z1108⟩,(R (R Z2188 u110 110) u122 122),Z3757⟩,⟨⟨(R u71 Z332 71),(R Z5362 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1395,(R u125 Z6372 125),Z1395,Z1395⟩,(R Z2452 u127 127),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5531 u93 93) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1678 1),Z6733,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z3071,(R (R (R Z4814 u12 12) u76 76) u93 93)⟩,⟨⟨Z877,Z5741,Z877,Z877⟩,⟨Z1885,Z7648,Z1885,Z1885⟩,Z3505,(R (R (R Z4899 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4997,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,Z5809,Z926,Z926⟩,(R (R Z1975 u110 110) u118 118),Z3575⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5186 u84 84) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1177 u88 88) u119 119),(R u125 Z6160 125),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,Z2244,Z3833⟩,⟨⟨(R u65 Z418 65),(R (R Z5414 u117 117) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R u125 Z6468 125),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z4758 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z716 7),Z5596,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1759,Z6919,Z1759,Z1759⟩,Z3324,(R (R (R Z4837 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5060 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R Z5852 u127 127),Z973,Z973⟩,(R u104 Z2061 104),Z3645⟩,⟨⟨Z294,(R (R Z5234 u93 93) u127 127),Z294,Z294⟩,⟨(R (R Z1311 u30 30) u58 58),(R u125 Z6240 125),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2280,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R Z489 u76 76),Z5441,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1578,(R u125 Z6556 125),Z1578,Z1578⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z754,(R Z5637 u127 127),Z754,Z754⟩,⟨Z1814,Z7082,Z1814,Z1814⟩,Z3384,(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5091 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1070 u93 93),(R u125 Z5992 125),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2136,Z3715⟩,⟨⟨(R u71 Z319 71),(R (R Z5309 u117 117) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1363,(R u125 Z6312 125),Z1363,Z1363⟩,Z2407,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨Z599,(R Z5508 u127 127),Z599,Z599⟩,⟨(R Z1627 u30 30),(R u125 Z6644 125),(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R u57 Z2946 57),(R (R (R Z4799 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z807 u76 76),(R Z5685 u109 109),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u116 Z1852 116),Z7300,(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3447,(R (R (R Z4881 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨Z141,(R (R Z5137 u84 84) u127 127),Z141,Z141⟩,⟨(R (R Z1127 u94 94) u118 118),(R u125 Z6064 125),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2198,Z3778⟩,⟨⟨(R u7 Z336 7),Z5380,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1401,(R u125 Z6392 125),Z1401,Z1401⟩,(R u104 Z2485 104),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z654,(R (R Z5547 u93 93) u117 117),Z654,Z654⟩,⟨(R (R Z1706 u105 105) u113 113),Z6738,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u64 Z3219 64),(R (R (R Z4819 u12 12) u76 76) u93 93)⟩,⟨⟨Z895,(R Z5760 u127 127),Z895,Z895⟩,Z1895,Z3524,(R (R Z4917 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5011 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R Z5816 u127 127),Z940,Z940⟩,(R u7 Z1993 7),Z3593⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5194 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1199,(R u125 Z6180 125),Z1199,Z1199⟩,Z2250,Z3858⟩,⟨⟨Z459,(R Z5420 u93 93),Z459,Z459⟩,⟨(R (R Z1470 u30 30) u61 61),(R u125 (R Z6492 u119 119) 125),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2637 u52 52),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z723 7),Z5610,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1764,Z6936,Z1764,Z1764⟩,Z3333,(R (R Z4843 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z5069 u84 84) u117 117),Z35,Z35⟩,⟨Z981,(R (R Z5865 u117 117) u127 127),Z981,Z981⟩,(R u120 (R u104 Z2068 104) 120),Z3658⟩,⟨⟨Z298,(R Z5257 u127 127),Z298,Z298⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),(R u125 Z6256 125),(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z1336 u89 89) u94 94) u122 122)⟩,(R Z2291 u76 76),(R Z4121 u84 84)⟩,⟨⟨Z493,(R Z5453 u127 127),Z493,Z493⟩,⟨(R Z1600 u93 93),(R u125 Z6576 125),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),(R (R Z5649 u117 117) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1818,(R Z7096 u88 88),Z1818,Z1818⟩,Z3412,(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5102 u84 84) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R u125 Z6008 125),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R (R Z2159 u46 46) u58 58),Z3733⟩,⟨⟨(R u71 Z324 71),Z5346,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1375,(R u125 Z6328 125),Z1375,Z1375⟩,Z2423,(R Z4467 u127 127)⟩,⟨⟨Z615,(R (R Z5513 u93 93) u109 109),Z615,Z615⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R u125 (R Z6672 u119 119) 125),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,(R u57 Z3020 57),(R (R Z4804 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),Z5696,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1859,(R Z7512 u88 88),Z1859,Z1859⟩,Z3471,(R (R (R Z4885 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5157 u84 84) u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1135 7),(R u125 Z6080 125),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2210,Z3784⟩,⟨⟨(R u7 Z342 7),Z5385,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1409,(R u125 Z6412 125),Z1409,Z1409⟩,(R (R Z2503 u110 110) u128 128),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z680,(R (R Z5558 u93 93) u127 127),Z680,Z680⟩,⟨Z1726,Z6796,Z1726,Z1726⟩,(R u64 (R u62 Z3265 62) 64),(R (R (R Z4824 u12 12) u76 76) u93 93)⟩,⟨⟨Z908,Z5777,Z908,Z908⟩,(R Z1920 u117 117),Z3545,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5034 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,(R Z5830 u109 109),Z961,Z961⟩,(R u104 (R u71 Z2007 71) 104),Z3610⟩,⟨⟨Z268,(R Z5207 u127 127),Z268,Z268⟩,⟨(R Z1207 u56 56),(R u125 Z6196 125),(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2259,Z3866⟩,⟨⟨Z473,(R (R Z5427 u93 93) u117 117),Z473,Z473⟩,⟨Z1555,(R u125 (R Z6508 u88 88) 125),Z1555,Z1555⟩,(R u116 Z2694 116),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩,⟨⟨(R u71 Z739 71),Z5623,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1787,Z7043,Z1787,Z1787⟩,Z3355,(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5077 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R u125 Z5960 125),Z1023,Z1023⟩,(R u120 (R u104 Z2073 104) 120),Z3670⟩,⟨⟨(R u7 Z308 7),(R Z5284 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1340 u94 94) u122 122),(R u125 Z6272 125),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2310,(R Z4197 u93 93)⟩,⟨⟨(R Z518 u12 12),Z5476,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R u125 (R Z6600 u119 119) 125),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2839,(R (R Z4790 u12 12) u76 76)⟩,⟨⟨Z788,Z5670,Z788,Z788⟩,⟨Z1833,Z7129,Z1833,Z1833⟩,Z3424,(R (R Z4870 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R u125 Z6032 125),Z1082,Z1082⟩,(R (R (R Z2183 u105 105) u110 110) u122 122),Z3753⟩,⟨⟨(R u71 Z328 71),Z5353,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1390 u89 89) u123 123),(R u125 Z6356 125),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,Z2434,(R (R Z4645 u109 109) u127 127)⟩,⟨⟨Z623,(R Z5519 u93 93),Z623,Z623⟩,⟨(R u1 Z1663 1),Z6713,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3030 57),(R (R (R Z4809 u12 12) u76 76) u117 117)⟩,⟨⟨(R u65 Z843 65),Z5715,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1864 116),Z7605,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3498,(R (R (R Z4893 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R u125 Z6108 125),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2233,Z3801⟩,⟨⟨(R u71 Z365 71),(R (R Z5396 u109 109) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1421,(R u125 Z6428 125),Z1421,Z1421⟩,(R u57 Z2518 57),(R (R (R Z4750 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1740,Z6811,Z1740,Z1740⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R Z912 u84 84),(R (R Z5785 u117 117) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,Z1924,Z3550,Z4941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4987 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z5800,Z917,Z917⟩,(R u104 Z1954 104),Z3570⟩,⟨⟨Z194,(R (R Z5179 u84 84) u117 117),Z194,Z194⟩,⟨(R u71 Z1167 71),(R u125 (R Z6128 u88 88) 125),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2241 u105 105) u123 123),Z3823⟩,⟨⟨(R u1 Z392 1),(R Z5408 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1443 u76 76),(R u125 Z6456 125),(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R (R Z2585 u54 54) u58 58),(R (R (R Z4755 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,Z6878,Z1755,Z1755⟩,Z3320,(R (R Z4833 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5053 u117 117) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z5842 u127 127),Z969,Z969⟩,(R u71 Z2021 71),Z3632⟩,⟨⟨Z289,(R Z5222 u93 93),Z289,Z289⟩,⟨Z1290,(R u125 Z6224 125),Z1290,Z1290⟩,Z2274,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨Z486,(R Z5435 u109 109),Z486,Z486⟩,⟨Z1569,(R u125 Z6536 125),Z1569,Z1569⟩,(R u120 (R u116 Z2703 116) 120),(R (R (R Z4776 u12 12) u76 76) u109 109)⟩,⟨⟨(R u71 Z748 71),Z5632,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1805,Z7072,Z1805,Z1805⟩,Z3375,(R (R (R Z4858 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5087 u84 84) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R u125 Z5980 125),Z1046,Z1046⟩,(R u57 Z2086 57),Z3710⟩,⟨⟨(R u7 Z316 7),Z5301,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1355,(R u125 Z6300 125),Z1355,Z1355⟩,Z2401,Z4319⟩,⟨⟨(R Z541 u76 76),(R Z5493 u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u64 Z1616 64),(R u125 (R Z6628 u119 119) 125),(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u57 Z2940 57),(R (R (R Z4795 u12 12) u76 76) u117 117)⟩,⟨⟨Z804,Z5678,Z804,Z804⟩,⟨(R u104 Z1849 104),Z7287,(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z3443,(R (R (R Z4876 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5129 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R u125 Z6052 125),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,Z2189,Z3763⟩,⟨⟨(R u71 Z333 71),Z5364,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1396,(R u125 Z6376 125),Z1396,Z1396⟩,(R (R Z2453 u109 109) u127 127),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5538 u93 93) u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1689 65),Z6734,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z3095 u52 52) u58 58),(R (R (R Z4816 u12 12) u76 76) u93 93)⟩,⟨⟨Z879,(R (R Z5749 u117 117) u127 127),Z879,Z879⟩,⟨Z1888,(R Z7688 u88 88),Z1888,Z1888⟩,Z3517,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5000,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,(R Z5810 u127 127),Z932,Z932⟩,Z1977,Z3581⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5188 u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1187,(R u125 (R Z6168 u119 119) 125),Z1187,Z1187⟩,Z2245,Z3835⟩,⟨⟨(R u65 Z424 65),(R Z5417 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,(R u125 Z6472 125),Z1459,Z1459⟩,Z2613,(R (R (R Z4759 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z5597 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,Z6924,Z1760,Z1760⟩,Z3325,(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5065 u84 84) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z975,(R Z5853 u117 117),Z975,Z975⟩,(R u120 (R u104 Z2062 104) 120),Z3647⟩,⟨⟨Z295,Z5241,Z295,Z295⟩,⟨(R (R Z1313 u30 30) u58 58),(R u125 Z6244 125),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2282,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z490 u76 76),(R Z5442 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1579,(R u125 Z6560 125),Z1579,Z1579⟩,Z2731,(R (R (R Z4783 u12 12) u76 76) u127 127)⟩,⟨⟨Z758,(R Z5642 u127 127),Z758,Z758⟩,⟨Z1815,(R Z7084 u88 88),Z1815,Z1815⟩,Z3385,(R (R Z4862 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5094 u84 84) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u117 117),(R u125 Z5996 125),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2140,Z3716⟩,⟨⟨(R u71 Z320 71),Z5316,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1365,(R u125 Z6316 125),Z1365,Z1365⟩,Z2412,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨Z602,(R Z5509 u93 93),Z602,Z602⟩,⟨Z1638,(R u125 (R Z6652 u119 119) 125),Z1638,Z1638⟩,(R u57 Z2947 57),(R (R Z4800 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),(R (R Z5686 u109 109) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z7392,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,Z3449,(R (R (R (R Z4882 u12 12) u76 76) u109 109) u127 127)⟩⟩,⟨⟨⟨Z157,(R Z5146 u84 84),Z157,Z157⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R u125 Z6068 125),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,Z2200,Z3780⟩,⟨⟨(R u7 Z337 7),(R Z5381 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1403,(R u125 (R Z6400 u119 119) 125),Z1403,Z1403⟩,Z2487,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z657,(R Z5549 u93 93),Z657,Z657⟩,⟨Z1712,Z6764,Z1712,Z1712⟩,(R u64 Z3220 64),(R (R (R Z4820 u12 12) u76 76) u93 93)⟩,⟨⟨Z897,(R Z5766 u109 109),Z897,Z897⟩,Z1897,Z3525,(R (R Z4920 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5019,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R Z5821 u109 109),Z942,Z942⟩,(R u7 Z1995 7),Z3594⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5195,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,(R u125 Z6184 125),Z1203,Z1203⟩,Z2253,Z3859⟩,⟨⟨(R Z461 u12 12),(R Z5422 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R u125 (R Z6496 u88 88) 125),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u116 Z2649 116),(R (R (R Z4763 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z725 7),Z5615,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,Z6938,Z1765,Z1765⟩,Z3351,(R (R (R Z4845 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5071 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,(R Z5868 u127 127),Z982,Z982⟩,(R u120 (R u104 Z2070 104) 120),Z3663⟩,⟨⟨(R u7 Z303 7),Z5266,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),(R u125 Z6260 125),(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z1337 u89 89) u94 94) u122 122)⟩,(R Z2292 u76 76),(R Z4124 u84 84)⟩,⟨⟨(R Z514 u12 12),(R Z5463 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R u125 Z6580 125),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4787 u12 12) u76 76)⟩,⟨⟨Z782,(R Z5652 u127 127),Z782,Z782⟩,⟨Z1820,Z7112,Z1820,Z1820⟩,Z3413,(R (R (R Z4867 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R u125 Z6016 125),Z1076,Z1076⟩,(R (R Z2161 u46 46) u58 58),Z3735⟩,⟨⟨(R u71 Z325 71),Z5347,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1384,(R u125 Z6340 125),Z1384,Z1384⟩,Z2425,(R Z4590 u109 109)⟩,⟨⟨Z618,(R Z5514 u93 93),Z618,Z618⟩,⟨(R (R Z1657 u88 88) u128 128),(R u125 Z6692 125),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,(R u57 Z3021 57),(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5703 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u104 Z1861 104) 116),Z7522,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,Z3472,(R (R Z4887 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R Z5160 u84 84),Z164,Z164⟩,⟨(R u7 Z1137 7),(R u125 Z6092 125),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2220,Z3786⟩,⟨⟨(R u71 Z361 71),(R Z5389 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1412,(R u125 Z6416 125),Z1412,Z1412⟩,(R u57 Z2509 57),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z683,(R (R Z5559 u93 93) u109 109),Z683,Z683⟩,⟨Z1729,(R Z6807 u88 88),Z1729,Z1729⟩,(R u64 (R u62 Z3267 62) 64),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127)⟩,⟨⟨Z909,(R Z5778 u127 127),Z909,Z909⟩,(R (R Z1921 u109 109) u117 117),Z3546,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5035 u109 109) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R (R Z5831 u109 109) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u104 (R u71 Z2010 71) 104),Z3611⟩,⟨⟨Z269,(R Z5208 u93 93),Z269,Z269⟩,⟨(R u57 Z1239 57),(R u125 Z6200 125),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2269,Z3868⟩,⟨⟨Z476,(R Z5429 u93 93),Z476,Z476⟩,⟨Z1557,(R u125 (R Z6512 u88 88) 125),Z1557,Z1557⟩,(R u116 Z2695 116),(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R u71 Z740 71),(R Z5624 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1788,Z7055,Z1788,Z1788⟩,Z3357,(R (R Z4850 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5079 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,(R u125 Z5964 125),Z1025,Z1025⟩,(R u104 Z2074 104),Z3675⟩,⟨⟨(R u7 Z310 7),(R Z5287 u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1341,(R u125 Z6280 125),Z1341,Z1341⟩,(R (R Z2316 u46 46) u61 61),Z4201⟩,⟨⟨Z519,(R Z5480 u127 127),Z519,Z519⟩,⟨Z1606,(R u125 Z6604 125),Z1606,Z1606⟩,Z2842,(R (R (R Z4791 u12 12) u76 76) u109 109)⟩,⟨⟨Z794,(R Z5671 u127 127),Z794,Z794⟩,⟨(R (R Z1839 u40 40) u52 52),Z7130,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,Z3425,(R (R Z4871 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5119 u84 84) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R u125 Z6036 125),Z1088,Z1088⟩,(R (R (R Z2185 u105 105) u110 110) u122 122),Z3754⟩,⟨⟨(R u71 Z329 71),Z5354,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1391 u89 89) u123 123),(R u125 (R Z6360 u88 88) 125),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,(R (R Z2448 u109 109) u127 127),(R (R Z4646 u109 109) u127 127)⟩,⟨⟨Z625,(R (R Z5520 u93 93) u127 127),Z625,Z625⟩,⟨(R u1 Z1666 1),Z6715,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3031 57),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z5720,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z7608,Z1871,Z1871⟩,Z3500,(R (R (R Z4894 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5170 u84 84) u109 109),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1145 7),(R u125 Z6112 125),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2236 u105 105) u123 123),Z3803⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5397,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1424,(R u125 Z6436 125),Z1424,Z1424⟩,Z2560,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5571 u93 93) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1743,Z6814,Z1743,Z1743⟩,(R u64 (R u62 Z3280 62) 64),(R (R Z4829 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z5788 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,Z1931,Z3563,(R Z4968 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27189 ok27189)
