import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s16990 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1080992560946430016) (lf 548869) (lf 548869)) (lf 532525) (lf 1908841) (lf 126450682822680)) (node (node (lf 1261056275853262868) (lf 101166210547750) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 127557309087940) (lf 1657386792662138960) (lf 918834384642424860)) (node (lf 15503515811) (lf 5839151123) (lf 2105593) (lf 1117019159478976540)) (node (lf 12819226791) (lf 53332690001951) (lf 3244399) (lf 1026920777310011446))) (node (node (node (lf 614411) (lf 8855446078252865290324) (lf 614411) (lf 614411)) (lf 35738356162593) (lf 1974505) (lf 1035945568885194776)) (node (node (lf 6375596055) (lf 130854232637528) (lf 6375596055) (lf 6375596055)) (lf 1053962173398212802) (lf 2023669) (lf 1035930175722176540)) (node (lf 15637880997) (lf 121510330671253) (lf 3195173) (lf 1035922479140831276)) (node (lf 3959873587) (lf 1013431976714698912) (lf 3219847) (lf 1008908577555349562))) (node (node (node (lf 1543675923) (lf 9150621006130030886998) (lf 1543675923) (lf 1543675923)) (lf 8338874188302428700867) (lf 15906726117) (lf 1117019159478976536)) (node (lf 53330676293657) (lf 5436465223) (lf 8121147479) (lf 1035940071326973980)) (node (lf 837765199746654370) (lf 53332287348821) (lf 3350935) (lf 8486322028001467220020)) (node (lf 1098979476296204436) (lf 15504007331) (lf 117653515763736) (lf 1080976068271767616))) (node (node (node (lf 46732801155093) (lf 1044936278686892054) (lf 46732801155093) (lf 46732801155093)) (lf 1630279) (lf 132507192090799) (lf 1116987273641295900)) (node (lf 11611185315) (lf 12396716465226540220432) (lf 1153058410315284664) (lf 1117010363385823260)) (node (lf 1062946280693907620) (lf 122610245066907) (lf 3391835) (lf 7896161325630509187124)) (node (lf 16711622837) (lf 9003074085041038983332) (lf 963869282075574296) (lf 1026940568519524416)))) (node (node (node (node (lf 1597587) (lf 8486457149184428113996) (lf 1597587) (lf 1597587)) (lf 368669) (lf 66528037642341) (lf 954875276826345496)) (node (node (lf 85231410240267290920763402) (lf 1044936280029069354) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 120410416455883) (lf 132507057856721) (lf 1026920777309929500)) (node (lf 11879637157) (lf 14295916691) (lf 17248952545) (lf 810742495222071340)) (node (lf 62126769446957) (lf 15101321423) (lf 3482023) (lf 1116992771199598646))) (node (node (node (lf 13691617421) (lf 8855473099850629562452) (lf 13691617421) (lf 13691617421)) (lf 5033730115) (lf 1630363545429098570) (lf 1117012562409111576)) (node (node (lf 14966595743) (lf 1044943972181147718) (lf 14966595743) (lf 14966595743)) (lf 121510062301387) (lf 2023635) (lf 112155286831132)) (node (lf 1908913) (lf 9003002017000365523092) (lf 3227943) (lf 7896161321232462676012)) (node (lf 12148170899) (lf 1153045214430625952) (lf 119852807749639) (lf 1116994970222854202))) (node (node (node (lf 12013707411) (lf 738667310608580620) (lf 12013707411) (lf 12013707411)) (lf 55531042021381) (lf 16175177933) (lf 819749693805658140)) (node (lf 2885984291) (lf 14027448523) (lf 2023655) (lf 963886874261880860)) (node (lf 1417261) (lf 53332287348761) (lf 3211591) (lf 918833285130879028)) (node (lf 11437512784544503578646) (lf 1876069) (lf 128649974218776) (lf 1026937269984591936))) (node (node (node (lf 14228299922) (lf 8191093047033168429088) (lf 14228299922) (lf 14228299922)) (lf 12027736550504854511622) (lf 16175194319) (lf 918833285130780700)) (node (lf 125905692565667) (lf 15101206735) (lf 1941725) (lf 1117012562409111580)) (node (lf 3288719403) (lf 999920078253801626) (lf 3408225) (lf 8265105214304626065460)) (node (lf 105015911276715) (lf 108203214782563847118798918) (lf 100059853537304) (lf 1026943867054456896)))) (node (node (node (node (lf 2483200005) (lf 8265105231896812109908) (lf 2483200005) (lf 2483200005)) (lf 11732412989545260630046) (lf 16175145191) (lf 1008922871206674456)) (node (node (lf 120409073868947) (lf 104465953390654) (lf 120409073868947) (lf 120409073868947)) (lf 129207314784459) (lf 8892402629997261095088) (lf 1116992771199516700)) (node (lf 1450151) (lf 14698569923) (lf 3514795) (lf 819749694476828716)) (node (lf 11216124826914795126800) (lf 14967070879) (lf 3375481) (lf 8634040096878999814198))) (node (node (node (lf 81605370723245044590002182) (lf 8412724221582542372950) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 13624713411) (lf 131407411962027) (lf 1080987063388209176)) (node (lf 12819095703) (lf 121509793800333) (lf 1728691) (lf 123151745286172)) (node (lf 90067113590792198824411146) (lf 122609976631447) (lf 3309867) (lf 9150548925446248644652)) (node (lf 12550824099) (lf 7181492323) (lf 126450682822667) (lf 8486529196882861523002))) (node (node (node (lf 14161207443) (lf 1044912086343942156) (lf 14161207443) (lf 14161207443)) (lf 15369543875) (lf 15906480301) (lf 954857684640038940)) (node (lf 15235063971) (lf 14966972619) (lf 16577781943) (lf 1053958868151468060)) (node (lf 24741897609229) (lf 66526426865689) (lf 3244363) (lf 1008905279020466228)) (node (lf 7010591510958326464662) (lf 1603336999258325028) (lf 954857684640038936) (lf 1117009263874179136))) (node (node (node (lf 100615985488019) (lf 8560145022098342395936) (lf 100615985488019) (lf 100615985488019)) (lf 15503909063) (lf 16040943823) (lf 1008905279020367900)) (node (lf 15369412773) (lf 132506252353741) (lf 17248805055) (lf 1080987063388209180)) (node (lf 7449468967) (lf 14832853205) (lf 3391845) (lf 8486529193584326639668)) (node (lf 104466155389082) (lf 135805726941351) (lf 1035930175722176536) (lf 1117015860944044096)))) (node (node (node (node (lf 581639) (lf 8855401042256591503444) (lf 581639) (lf 581639)) (lf 12819325087) (lf 16175145189) (lf 1080980466318344216)) (node (node (lf 119859250946194) (lf 1044946176573243466) (lf 119859250946194) (lf 119859250946194)) (lf 981897982156300482) (lf 974947) (lf 963872580610506780)) (node (lf 12416589989) (lf 46734814781461) (lf 3293455) (lf 963864884029161516)) (node (lf 16174686381) (lf 1585320401457315920) (lf 3473785) (lf 918836583665762362))) (node (node (node (lf 13825851550) (lf 8486529212276024311894) (lf 13825851550) (lf 13825851550)) (lf 14161600707) (lf 1071986469458493610) (lf 1080989262411497496)) (node (lf 35736342749209) (lf 8707854109071898132620) (lf 2007253) (lf 131948912050204)) (node (lf 102815948431523) (lf 1108007568553951382) (lf 3244337) (lf 8855473077860397006892)) (node (lf 101716973740181) (lf 15369789635) (lf 102258473926680) (lf 9150620990736868098106))) (node (node (node (lf 1220629) (lf 720658409657204758) (lf 1220629) (lf 1220629)) (lf 15369609413) (lf 61030076833871) (lf 1026915279751708700)) (node (lf 8338730055520019054755) (lf 16040845519) (lf 206716307161192) (lf 1026938369496236060)) (node (lf 97318390292621) (lf 122610379350219) (lf 3473749) (lf 1080962874132135988)) (node (lf 9076653869361651826838) (lf 9003074085041039229124) (lf 819754091852234776) (lf 1035945568885194816))) (node (node (node (lf 117659959222418) (lf 765702102512386084) (lf 117659959222418) (lf 117659959222418)) (lf 1712327) (lf 8855513644349823500462) (lf 1080962874132037660)) (node (lf 56628540203047) (lf 5839167571) (lf 140753999085758) (lf 1080989262411497500)) (node (lf 16040468655) (lf 14832804045) (lf 3342697) (lf 918834384642506806)) (node (lf 483381) (lf 8781695141208057757862) (lf 117653516058648) (lf 1117018059967332416))))) (node (node (node (node (node (lf 548875) (lf 1117021358502264896) (lf 548875) (lf 548875)) (lf 532509) (lf 62129454243941) (lf 128649974513688)) (node (node (lf 1261056276323049494) (lf 1044926379995103270) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 1663051) (lf 1657386792662138928) (lf 954863182198259740)) (node (lf 12282355879) (lf 14430150867) (lf 2105585) (lf 1117021358502264860)) (node (lf 16040452263) (lf 123710025195727) (lf 3408241) (lf 1035927976698970166))) (node (node (node (lf 80999653353768227677749252) (lf 9150593983432754987092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1441187619047604256) (lf 2040041) (lf 1053959967663112216)) (node (node (lf 10805829787) (lf 1071984267011932264) (lf 10805829787) (lf 10805829787)) (lf 1679437) (lf 2007267) (lf 1053944574500093980)) (node (lf 1908901) (lf 1098999269653364932) (lf 3227941) (lf 1053936877918748716)) (node (lf 12282405043) (lf 1153045214564941984) (lf 3416479) (lf 1026922976333267002))) (node (node (node (lf 1812111379) (lf 8486529214475047567450) (lf 1812111379) (lf 1812111379)) (lf 1613893) (lf 15906726093) (lf 1117021358502264856)) (node (lf 1319070) (lf 6376005711) (lf 8121147447) (lf 1053954470104891420)) (node (lf 1053937981860438178) (lf 66526426882133) (lf 3522881) (lf 837768491032854580)) (node (lf 1499191) (lf 15772442819) (lf 123151744991256) (lf 1117004865827602496))) (node (node (node (lf 46732801187861) (lf 1044917583902081046) (lf 46732801187861) (lf 46732801187861)) (lf 56630687948871) (lf 16175194343) (lf 819754091852234780)) (node (lf 12148056227) (lf 12396716473473078771728) (lf 1121531563521933496) (lf 1026940568519524380)) (node (lf 1062946280693907596) (lf 122610245001371) (lf 3440987) (lf 8265096207105371308084)) (node (lf 136351858475188) (lf 1892455) (lf 1008905279020367896) (lf 1053962166686400576)))) (node (node (node (node (lf 1597603) (lf 8486466156383682871372) (lf 1597603) (lf 1597603)) (lf 1564735) (lf 1621361844068098150) (lf 1053954470104891416)) (node (node (lf 102815008776339) (lf 1044928579018358826) (lf 102815008776339) (lf 102815008776339)) (lf 129206509478091) (lf 141303419314385) (lf 1035927976698888220)) (node (lf 12416508069) (lf 14698602707) (lf 3195139) (lf 7896017206044386557996)) (node (lf 62126769446929) (lf 15101321375) (lf 3359091) (lf 8486457137089800208438))) (node (node (node (lf 13691617421) (lf 9150621005030519259220) (lf 13691617421) (lf 13691617421)) (lf 5033746499) (lf 1630363545429098538) (lf 1026943867054456856)) (node (node (lf 10671579287) (lf 1044946171204403274) (lf 10671579287) (lf 10671579287)) (lf 112713566560397) (lf 2023603) (lf 116553870213148)) (node (lf 1908921) (lf 1098999269653250196) (lf 3309863) (lf 8634031084182186917932)) (node (lf 12550856883) (lf 1859683) (lf 125351036977159) (lf 8634031091878768312378))) (node (node (node (lf 14161191059) (lf 765688908372852748) (lf 14161191059) (lf 14161191059)) (lf 11953868503918561476612) (lf 16175177901) (lf 837764092583575580)) (node (lf 2886000675) (lf 14966989007) (lf 2023639) (lf 1008922871206674460)) (node (lf 26941055131685) (lf 66526426882073) (lf 3293511) (lf 954862082686713908)) (node (lf 11437512780695877238806) (lf 57731139018789) (lf 131948911755288) (lf 1035944469373550656))) (node (node (node (lf 116560313360530) (lf 8560036935707285307424) (lf 116560313360530) (lf 116560313360530)) (lf 14430036163) (lf 16175194287) (lf 954862082686615580)) (node (lf 125906229436579) (lf 16174948559) (lf 140753864851676) (lf 1026943867054456860)) (node (lf 3288719399) (lf 990912328639266970) (lf 3440993) (lf 8855401024664405458996)) (node (lf 105015911276699) (lf 108203214782563847118798886) (lf 1053942375476805656) (lf 1035951066443415616)))) (node (node (node (node (lf 4630814725) (lf 8412679184486756958292) (lf 4630814725) (lf 4630814725)) (lf 105015911309471) (lf 16712016103) (lf 1026937269984591896)) (node (node (lf 102265185853586) (lf 107764488273988) (lf 102265185853586) (lf 102265185853586)) (lf 120410416439491) (lf 9445818464107209818288) (lf 102258876825628)) (node (lf 1515687) (lf 14698569875) (lf 3195149) (lf 837764092986343468)) (node (lf 11879702701) (lf 14967038159) (lf 3408249) (lf 8855401025763917086774))) (node (node (node (lf 1433759) (lf 8634085150467459645526) (lf 1433759) (lf 1433759)) (lf 14161584323) (lf 131407411765419) (lf 1117015860944044056)) (node (lf 14966579351) (lf 8707854109071898132676) (lf 1108019663920054450) (lf 125351036977180)) (node (lf 96218878664867) (lf 122609976533143) (lf 3326251) (lf 9150593961442522431532)) (node (lf 12550824083) (lf 7181459523) (lf 94560953008152) (lf 8634103149472806371386))) (node (node (node (lf 12013756563) (lf 101165002588180) (lf 12013756563) (lf 12013756563)) (lf 117111747289283) (lf 8855504637150434525356) (lf 963864884028997660)) (node (lf 11476983971) (lf 16040714443) (lf 16577650871) (lf 1080980466318344220)) (node (lf 3288703013) (lf 66526963769369) (lf 3244369) (lf 1026919677798383668)) (node (lf 9076653869361651925158) (lf 1603338648727093284) (lf 963864884028997656) (lf 981902372551442496))) (node (node (node (lf 118209782145171) (lf 882793493800976416) (lf 118209782145171) (lf 118209782145171)) (lf 1035945575865442498) (lf 16040943791) (lf 1026919677798285340)) (node (lf 125906229502117) (lf 16175079633) (lf 16577847487) (lf 1117015860944044060)) (node (lf 11879702699) (lf 14832853197) (lf 3457381) (lf 8855473082258443518004)) (node (lf 102816283967642) (lf 131407143297191) (lf 1053944574500093976) (lf 1035953265466703936)))) (node (node (node (node (lf 106507) (lf 9150548947436481200212) (lf 106507) (lf 106507)) (lf 12819292335) (lf 16712016101) (lf 1117009263874179096)) (node (node (lf 2214830093) (lf 114361558040656) (lf 2214830093) (lf 2214830093)) (lf 1053955576194228418) (lf 974931) (lf 981886979388424220)) (node (lf 1450149) (lf 1531272257522516036) (lf 3473689) (lf 981879282807078956)) (node (lf 1466419) (lf 1585320401457315872) (lf 3506553) (lf 954865381221597242))) (node (node (node (lf 3288473613) (lf 8634103164865969160278) (lf 3288473613) (lf 3288473613)) (lf 15235342531) (lf 1062978719843958954) (lf 1117018059967332376)) (node (lf 35736342732825) (lf 8707854107422429315212) (lf 2007221) (lf 136347495432220)) (node (lf 129204227498147) (lf 1108003719927611542) (lf 3309873) (lf 819754092523339828)) (node (lf 1098979476296319140) (lf 15369789603) (lf 4295196696) (lf 1026932871938015296))) (node (node (node (lf 15944596496403) (lf 8560009908611962896406) (lf 15944596496403) (lf 15944596496403)) (lf 15369674949) (lf 61030076833839) (lf 1035922479140667420)) (node (lf 1351717) (lf 1712209) (lf 206716307161176) (lf 1035945568885194780)) (node (lf 130303739125925) (lf 122610379350171) (lf 3490133) (lf 1116991671687970868)) (node (lf 9076653868811560468630) (lf 9003074085041039229092) (lf 837768490630152216) (lf 1053959967663112256))) (node (node (node (lf 117659959279767) (lf 792723700276658212) (lf 117659959279767) (lf 117659959279767)) (lf 1908935) (lf 1974385) (lf 1116991671687872540)) (node (lf 10846928735012479320070) (lf 6107603027) (lf 140753998954686) (lf 1117018059967332380)) (node (lf 11745452199) (lf 1008927827197329612) (lf 3391851) (lf 954863182198341686)) (node (lf 483373) (lf 9076843046387410583718) (lf 119852807749656) (lf 1053968763756265536))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117024657037197376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 434221) (lf 66527500755045) (lf 131948912050200)) (node (node (lf 1261056276323049492) (lf 792726998811541546) (lf 1261056276323049492) (lf 1261056276323049492)) (lf 58829979623499) (lf 1657386792259289136) (lf 963870381587218460)) (node (lf 15503646887) (lf 14698586323) (lf 2105569) (lf 1117024657037197340)) (node (lf 16040583343) (lf 15101321435) (lf 3441009) (lf 1053942375476887606))) (node (node (node (lf 1409165) (lf 8486529211176512684116) (lf 1409165) (lf 1409165)) (lf 1597507) (lf 1925227) (lf 1080981565829988376)) (node (node (lf 10805829783) (lf 1044939574134636606) (lf 10805829783) (lf 10805829783)) (lf 44535388921925) (lf 2007219) (lf 1080966172666970140)) (node (lf 1515697) (lf 1098999269653364884) (lf 3309861) (lf 1080958476085624876)) (node (lf 12550840499) (lf 9445746397716005126304) (lf 3383707) (lf 1053944574500143162))) (node (node (node (lf 10134659219) (lf 8855464095949909688410) (lf 10134659219) (lf 10134659219)) (lf 55531042086981) (lf 15906726061) (lf 1117024657037197336)) (node (lf 1835169) (lf 5302214727) (lf 7986667575) (lf 1080976068271767580)) (node (lf 1053944579064430763) (lf 48934106603545) (lf 3547567) (lf 7822257255745224917044)) (node (lf 30239992635415) (lf 15772442787) (lf 125351036682264) (lf 963886874261880896))) (node (node (node (lf 117110136283283) (lf 101165405241370) (lf 117110136283283) (lf 117110136283283)) (lf 12027664488512300269574) (lf 132507192058063) (lf 837768490630152220)) (node (lf 15369281699) (lf 14027448525) (lf 2105581) (lf 1035947767908483100)) (node (lf 1062944631225090188) (lf 999920078253867210) (lf 3473755) (lf 8486457135990288580660)) (node (lf 1531963) (lf 61029942616135) (lf 1035926877187244056) (lf 1080983764853276736)))) (node (node (node (node (lf 13020446866) (lf 8634040108973627719756) (lf 13020446866) (lf 13020446866)) (lf 35738356244535) (lf 15638257893) (lf 1117004865827602456)) (node (node (lf 120407194820755) (lf 101166881636400) (lf 120407194820755) (lf 120407194820755)) (lf 120410282221763) (lf 9445818464107210014928) (lf 1053942375476805660)) (node (lf 1368229) (lf 14430134467) (lf 3318163) (lf 8486313016404165951532)) (node (lf 11215908654132681342992) (lf 14967070935) (lf 3391859) (lf 8634031089679745056822))) (node (node (node (lf 253969) (lf 9150666041026793046100) (lf 253969) (lf 253969)) (lf 5570617411) (lf 1630361895557480490) (lf 1035951066443415576)) (node (node (lf 12819095707) (lf 1044949469739286608) (lf 12819095707) (lf 12819095707)) (lf 114912724033677) (lf 1859795) (lf 117653516058652)) (node (lf 1044936280432230564) (lf 1761367) (lf 3326247) (lf 8265105209906579554348)) (node (lf 12282388643) (lf 6913040483) (lf 125351036977163) (lf 8634040099078023069754))) (node (node (node (lf 10403111059) (lf 792710506137124876) (lf 10403111059) (lf 10403111059)) (lf 13758931139) (lf 15906676941) (lf 94562295316508)) (node (lf 11476967587) (lf 16040730831) (lf 2023607) (lf 1026937269984591900)) (node (lf 3288703019) (lf 66526963769429) (lf 3342663) (lf 963869282075672628)) (node (lf 105015777091763) (lf 1603338648727339076) (lf 136347495137304) (lf 1053958868151468096))) (node (node (node (lf 14228553877) (lf 101165807894560) (lf 14228553877) (lf 14228553877)) (lf 15503777987) (lf 16040943847) (lf 963869282075574300)) (node (lf 12148121765) (lf 15101206733) (lf 17248936159) (lf 1035951066443415580)) (node (lf 4228243499) (lf 999919527894007962) (lf 3490145) (lf 8486484157588052852788)) (node (lf 104466155454634) (lf 108203214755541699262988326) (lf 102258876825624) (lf 1053965465221333056)))) (node (node (node (node (lf 188423) (lf 8486466160781729382484) (lf 188423) (lf 188423)) (lf 12819325111) (lf 1908967) (lf 1035944469373550616)) (node (node (lf 119857371898002) (lf 108863999901766) (lf 119857371898002) (lf 119857371898002)) (lf 129206509461699) (lf 9445818464106941382832) (lf 918836583665713180)) (node (lf 15637880999) (lf 8043744303020015894674) (lf 3162383) (lf 918828887084367916)) (node (lf 132503030849709) (lf 14967038111) (lf 3424633) (lf 8486511180285328752694))) (node (node (node (lf 1695903) (lf 8855446079352376918102) (lf 1695903) (lf 1695903)) (lf 15235326147) (lf 1071986469458690250) (lf 1035953265466703896)) (node (lf 14966841503) (lf 8117504253868195217548) (lf 2040053) (lf 126450682822684)) (node (lf 102816082665643) (lf 1108007568553951430) (lf 3178801) (lf 8486529189186280128556)) (node (lf 1482805) (lf 15504023779) (lf 98959536390168) (lf 8855464078357723643962))) (node (node (node (lf 14161240211) (lf 1044936278552674324) (lf 14161240211) (lf 14161240211)) (lf 125908377182403) (lf 1957999) (lf 981879282806915100)) (node (lf 12013887651) (lf 14966972615) (lf 2039929) (lf 1117009263874179100)) (node (lf 26941055082509) (lf 1558297154224275530) (lf 3391829) (lf 1035926877187342388)) (node (lf 9076653869361651925142) (lf 128108474425541) (lf 1008900880973791256) (lf 1008923970718318656))) (node (node (node (lf 100066162565266) (lf 909815091565248544) (lf 100066162565266) (lf 100066162565266)) (lf 14027382981) (lf 16040911055) (lf 1035926877187244060)) (node (lf 1026919682631049378) (lf 1080987069898670284) (lf 16577716415) (lf 1035953265466703900)) (node (lf 11879702695) (lf 15101305045) (lf 3506533) (lf 837769590544482358)) (node (lf 855786745484361882) (lf 9076870068535266394310) (lf 112155286831128) (lf 1053967664244621376)))) (node (node (node (node (lf 221195) (lf 8412724220483030745172) (lf 221195) (lf 221195)) (lf 12819292319) (lf 1908965) (lf 1008923970718318616)) (node (node (lf 1302559) (lf 122058139484248) (lf 1302559) (lf 1302559)) (lf 1053962173398221003) (lf 811091) (lf 1008908577555300380)) (node (lf 15637815461) (lf 1531272257522515988) (lf 3490073) (lf 1008900880973955116)) (node (lf 3691421747) (lf 1585320401054597152) (lf 3539321) (lf 963872580610555962))) (node (node (node (lf 5435957261) (lf 8855464093750886432854) (lf 5435957261) (lf 5435957261)) (lf 14161633475) (lf 1071985919098699946) (lf 1053968763756265496)) (node (lf 53328528777241) (lf 8707854109071898083468) (lf 2023543) (lf 963882476215304220)) (node (lf 129205167038635) (lf 1108007568553853078) (lf 3359031) (lf 7822239241346715402292)) (node (lf 1098979476296319124) (lf 15772475619) (lf 112155286536216) (lf 1035940071326974016))) (node (node (node (lf 29139004497941) (lf 8560036930209727168534) (lf 29139004497941) (lf 29139004497941)) (lf 125908377247941) (lf 110620845065368920025317422) (lf 1053936877918584860)) (node (lf 10773132750418740527108) (lf 62128917192781) (lf 206716307046488) (lf 1053959967663112220)) (node (lf 97318390243469) (lf 121510733373595) (lf 3359063) (lf 8486421107193269551156)) (node (lf 12416639157) (lf 9003056068993060733092) (lf 98960341893144) (lf 1080981565829988416))) (node (node (node (lf 963870386419851410) (lf 101166076330020) (lf 963870386419851410) (lf 963870386419851410)) (lf 1908933) (lf 62129856913489) (lf 837769590141796380)) (node (lf 10847144907794593103878) (lf 6107619411) (lf 140753462083774) (lf 1053968763756265500)) (node (lf 12819226795) (lf 1826911) (lf 3441003) (lf 963870381587300406)) (node (lf 483357) (lf 9076870068535266164902) (lf 123151745286168) (lf 1080990361923141696))))) (node (node (node (node (node (lf 1335443) (lf 7896161338824648720460) (lf 1335443) (lf 1335443)) (lf 434205) (lf 66528037642343) (lf 136347495432216)) (node (node (lf 1269787) (lf 101166478983210) (lf 1269787) (lf 1269787)) (lf 99739700883462732043010058) (lf 141303419363537) (lf 1008906378532012060)) (node (lf 1035927981531652258) (lf 14295916739) (lf 17249018097) (lf 6862999537914772619308)) (node (lf 1450033) (lf 15101321431) (lf 3457393) (lf 1080963973643763766))) (node (node (node (lf 1671309) (lf 8855464092651374805076) (lf 1671309) (lf 1671309)) (lf 4765294659) (lf 61030076604459) (lf 1117010363385823256)) (node (node (lf 12819112095) (lf 1044942872669519940) (lf 12819112095) (lf 12819112095)) (lf 44535388921869) (lf 2023651) (lf 1116994970222805020)) (node (lf 15637881009) (lf 1098995421161226388) (lf 3211559) (lf 1116987273641459756)) (node (lf 12148170915) (lf 1153045214564843680) (lf 126450682527755) (lf 1080966172667019322))) (node (node (node (lf 10403094675) (lf 8855473103149164445786) (lf 10403094675) (lf 10403094675)) (lf 55530505150469) (lf 16175177957) (lf 810742494416699420)) (node (lf 2617548835) (lf 7449731143) (lf 2040055) (lf 1117004865827602460)) (node (lf 1053944579064422562) (lf 66526963769431) (lf 3227973) (lf 7896044232040197341236)) (node (lf 34638307581975) (lf 8634112179769926238370) (lf 126450682527768) (lf 1008922871206674496))) (node (node (node (lf 12080816274) (lf 738678305724858400) (lf 12080816274) (lf 12080816274)) (lf 12027736546106338197510) (lf 132507192058031) (lf 98960341893148)) (node (lf 99517413499043) (lf 132505178595533) (lf 2105565) (lf 1053962166686400540)) (node (lf 1062946280693858444) (lf 999920078253867162) (lf 3318163) (lf 8855392017465150701620)) (node (lf 34638576050203) (lf 61029808136231) (lf 1080962874132037656) (lf 1117012562409111616)))) (node (node (node (node (lf 2483134469) (lf 8855401037858544992332) (lf 2483134469) (lf 2483134469)) (lf 34638576148511) (lf 15638257893) (lf 963886874261880856)) (node (node (lf 120409073901723) (lf 1044931877553242160) (lf 120409073901723) (lf 120409073901723)) (lf 129206375243971) (lf 9445818464107210014896) (lf 1080963973643681820)) (node (lf 12416589991) (lf 14430134419) (lf 3482023) (lf 8855247897879028072492)) (node (lf 11216124835161333678124) (lf 14967070927) (lf 3252619) (lf 8486466144289054965814))) (node (node (node (lf 385055) (lf 9150566962934502342742) (lf 385055) (lf 385055)) (lf 6644359235) (lf 131407411962059) (lf 1053965465221333016)) (node (lf 14966579355) (lf 121510062301325) (lf 1859763) (lf 119852807749660)) (node (lf 1400875) (lf 103367511432038939215151126) (lf 3195179) (lf 8634040091381441675308)) (node (lf 12282388627) (lf 7181475939) (lf 126450682822663) (lf 8855401027962940342330))) (node (node (node (lf 12013723795) (lf 101164465717260) (lf 12013723795) (lf 12013723795)) (lf 14295802051) (lf 15906676909) (lf 918828887084204060)) (node (lf 12013838499) (lf 13893198023) (lf 16577781975) (lf 1035944469373550620)) (node (lf 26941055131661) (lf 53332287332377) (lf 3195211) (lf 981883680853590068)) (node (lf 105015777091735) (lf 1603338648727339044) (lf 94562295316504) (lf 1080980466318344256))) (node (node (node (lf 47832447000599) (lf 1044936279357980704) (lf 47832447000599) (lf 47832447000599)) (lf 15503843527) (lf 131407411994831) (lf 981883680853491740)) (node (lf 15369347237) (lf 16174948557) (lf 17248936127) (lf 1053965465221333020)) (node (lf 4228243495) (lf 15101305051) (lf 3514795) (lf 8855419039062914973748)) (node (lf 104466155454618) (lf 131407143526567) (lf 954865381221548056) (lf 1080987063388209216)))) (node (node (node (node (lf 319495) (lf 8634040113371674230868) (lf 319495) (lf 319495)) (lf 12819325103) (lf 16175145189) (lf 1053958868151468056)) (node (node (lf 119859250970779) (lf 111063023157322) (lf 119859250970779) (lf 119859250970779)) (lf 129207314768067) (lf 9445818463007429755056) (lf 954865381221548060)) (node (lf 1908903) (lf 1744981) (lf 3211535) (lf 954857684640202796)) (node (lf 16174686383) (lf 8265145767599913156766) (lf 3449251) (lf 8634103147273783115830))) (node (node (node (lf 1695919) (lf 9150593984532266614870) (lf 1695919) (lf 1695919)) (lf 13624729795) (lf 1071986469458690218) (lf 1053967664244621336)) (node (lf 1318945) (lf 8707800064226900869260) (lf 2007269) (lf 128649974513692)) (node (lf 129204361732267) (lf 999917328870719638) (lf 3211569) (lf 8855464070661142249516)) (node (lf 3557187621) (lf 15772459235) (lf 100059182235672) (lf 9150611983537613340730))) (node (node (node (lf 7748434236364146507923) (lf 1044916484390453268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 14295867589) (lf 62129856929895) (lf 1008900880973791260)) (node (lf 15235113123) (lf 16040714439) (lf 1693419988264484952) (lf 1008923970718318620)) (node (lf 3020201997) (lf 1558297154224275482) (lf 3424597) (lf 1053941275965259828)) (node (lf 9076626847213796245654) (lf 130307497435301) (lf 1116987273641295896) (lf 1026938369496236096))) (node (node (node (lf 117658348609682) (lf 1044923081460219936) (lf 117658348609682) (lf 117658348609682)) (lf 1630405) (lf 16040911023) (lf 1053941275965161500)) (node (lf 56628540137507) (lf 1728595) (lf 140753999085790) (lf 1053967664244621340)) (node (lf 12819243183) (lf 15101305037) (lf 3457383) (lf 7896044233139708969014)) (node (lf 532539) (lf 9076870068535266394278) (lf 116553870213144) (lf 1080989262411497536)))) (node (node (node (node (lf 352267) (lf 8486511196778003169364) (lf 352267) (lf 352267)) (lf 860289795624386718) (lf 16712081641) (lf 1026938369496236056)) (node (node (lf 4228112411) (lf 127555697705048) (lf 4228112411) (lf 4228112411)) (lf 1053962173263995074) (lf 1666396739890462770) (lf 1026922976333217820)) (node (lf 1515685) (lf 1531272257522401300) (lf 3293467) (lf 1026915279751872556)) (node (lf 3959857203) (lf 1153045214564942032) (lf 3187075) (lf 981886979388473402))) (node (node (node (lf 5436219409) (lf 8855473100950141190230) (lf 5436219409) (lf 5436219409)) (lf 15235375299) (lf 16175177963) (lf 1080990361923141656)) (node (lf 53330676293661) (lf 5436465227) (lf 8121147495) (lf 1026932871938015260)) (node (lf 129205167022243) (lf 9076798001593970114710) (lf 3309887) (lf 7896026217641687826484)) (node (lf 1098977826827436180) (lf 15504007363) (lf 116553869918232) (lf 1053954470104891456))) (node (node (node (lf 46731190542357) (lf 101165136805910) (lf 46731190542357) (lf 46731190542357)) (lf 1026937276964839618) (lf 16175194347) (lf 1080958476085461020)) (node (lf 10773348927599370608674) (lf 62127843418129) (lf 1153058410315284712) (lf 1080981565829988380)) (node (lf 792728653582860428) (lf 122610245066955) (lf 3424599) (lf 8855355988668131672116)) (node (lf 16711622839) (lf 9003074083391570215076) (lf 954862082686615576) (lf 1117010363385823296))) (node (node (node (lf 10330573015638421454868) (lf 1044925280483475492) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1908945) (lf 62129856716849) (lf 100059853537308)) (node (lf 12282290339) (lf 5839151171) (lf 135255903944894) (lf 1080990361923141660)) (node (lf 16040452267) (lf 53332690034775) (lf 3457387) (lf 1008906378532094006)) (node (lf 532533) (lf 9076870067985174806694) (lf 125351036977176) (lf 1117019159478976576))))))
set_option maxRecDepth 524288 in
private def p16990 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c414c4495899a13e2248c49109ca125223bc4770986245c3528215097b1a3c1018786885f0b4c217823f053509d61c38505073e0c0c13a833488ef130426187930fba11dc10a81f70f5d11de26084bd097e20fc28284fb09f20e2c1c48477007115962b9856493670a0c21449b18b2615c41e649af88c626b626484f6935712fc26b49a98606134c25949a7875e0f324d2c0a712f9268e0d48065037d268622b83b10851267e128800c933b061c24141c181da0702475c4c911d5266e2ad831a9333111c2754903899e240a4cbc3af079d265625781be898b0bec18e41c9898a07224c9c2f9068a0c7206ac0d501ae12ca4c8c0d703e515a62b085690735146600f81690a31263e14d82a1131b0dcc4b4498b82b200a24c4c0cd02810d5e17d8356930f22f426c43d1875e0f42395c7cd04021caa4c2c92f0855260e24189818a1e16624bfc5930aaa0c723cbc3ad07621e5a26fc5010846137a4bec17d007125ee221843692f3029c01c49778a0a13da4bac3bf09a212ca297c169031a14bc098407d8156013403e479b8d2e080c3cd4973875a0f3a4b8c2f906820c724b7c0ed037525b61ba84ea92d70dd4191496986160d9a4b3c0470125259618288e892c70c141914961887e13aa4afc447092d257625783de92b70dc41828324893b15542b883cd093a0c6a4acc3050651255e07981be882f105c1ec4955834a06fa19fc4d3067d254e26981d492a3096c4a7c303064d25361818324929709741ef4949897613aa4a3c13d03e5239e1a188e6928b0dcc14883649287164c26d494187760ee4006493f860a0d920cac195007124f623580389277061423c427584ea0c8a49cc13d086d24de1db83da8b6304f40f645a78b4e080c2d84935834a07b2499c0cd028524c6010801f125924be2ca857c925b0ebc216492b899613fa494c37306d508460f38210924f0ef421a445d86160d921f2c0ab009a024a1b0c36100a90e9e23e83e508b90e861d384e7074124960518092891711042454909878a2422491c3c7096508ee26684f6847308ec11c84b292430c0c191491f88d213da48ec1a30375246e16a8272923302c401c4917899614141c384fa922b02cc03a4913888610ea488c47109ed243e1db83d8921b10fc22f843891df02d410f42cb86f213aa00ec1e7013e00720bbc177016a0b2a32fc06900da01240dd45a5860623a2113c22704c9168605888ee89170edc21d4489891612242754597855e009a2c5c58b043d163e10f84cb0b17061427b4589844e00622bfc0b1008a01d22bcc3ad117d15de17984968adf0bbc24b4535888613aa295c007009e06f407a4235846a08cc25944e18a021382271c5051175076628284cb070e13da00dc03b001e055400d41d183a212ac0ec40238a56006200dc01b0045099e00b8534811312d4271401d803a022207dc01701f5006600c826684cb00641324269803209a2143c021050d157e392865e8a8b165c2af45238b1e148a2a1c5450a8515b62b7856c8ab715bc2ad45738b1215fa2b3c5890aed15062c48572893f169424f45258a8215e2290c5670a4900162d080048a171684290449f8b16127a002c50b00090f6e25b83da837f12ec0df44df896a137a192c4b906490f6625b83d887c312dc1f043dd896e0f721efc4b707bd0cae25c832a864f12e4193432389720c8a194c4b9065106f625d81bc838312ec0e041bb897606ea464c4bb1191242e28284ea91df061447749098786003229dc45102c114be29d852e920f117c28184fc920b0bbc159490384e20cea07ec01701f924060fd869285970b2c01c454f832e00e22a4c5490b42153a0bac1750071168e06e81ff0319167e0bf81468b1b079c38945358a6a03f228bc5a30b1a127a018c0050062145c28545318ace14c22a3c58f0a8d1536022859e8a7f15042a6451f8a7e159c28f48ff82f2123247ec2fd06fe0d5a098c01f026123ee0b3816502e6051a0aec15d004923e6069817b028d23de138833e91eb0bec1a888e68a2314442ad48f38ad60e6a2b0c5a30ac116562cb85948a33146401845558b461552478c405117d23be16680388b3f02c40e780748a53163c29445878b4214ba295c52b0ace152a289c17d028d008e011818d0a2614ee2d085368a1b143429d45178b42145a2bdc5a30af514d629580310a1a146228ac18d006214d42cf85148a1f143c2c348ed85da1232475c50308c613e2474c4b904ae0de419148e7863a23962ad84db0a2314442cd48e38976068c0de453d8b4a14f20e4c06f0391155e2cb85568a3b144428e455d8b4a1572470c4b311bf001c00483c691bb13141a4806f065d236e0be814091b305ec0a148d788860dcc14882b28ad716542cb856a91ab12dc1ec84e90645234e17c831a91a3033c06681f2919f07bc0f980cd119b05f40a1433d846e0cf2465c2cf046e0a82271c4c709c523260d281ba81a3033c06884b2862b012c18a48c7894e12b419c44e1896a131c270433d859e0a6219bc33d09520cda462c4bb01e20f82461c2c9053123060698140917f13641e788bd8b2615c62d1857091770ddc27548b985d200e245bc4c10696136a02ac055012922d626184da8d4b22d40fb82030d4922d635c81fd0f4d1c9610182090e49197e35c82010cbd22ce1838309001922c6069817b020d22be1bf82fd06a9) (ReplayFast.packedGroup 6 0xc4414d4acd869618623e2c7c5069617da565c7df068a181a564c2ed0741245648a834306a2174a48ac7290696174219ac33b122a0cd2563c7850c0601bc3ed4ac58842227a3b9c40508121dca561c3af08512b06037885e957f23044758389157b085c01c4abb955e06ea55cc24304952ade10b846b09f129ee10b8a7b03d920c6315834b10612ad61a383530c3d2ace26784b311b30efc46c49058892095c4824a9187822a4253bc24314ed2ac61298328955f038c0064aad89a204141df826d07f525d6186897492e3233c0df42bf80b225c2018c2bf00612aae28184631182123c0bb848c955309c44f84aa7872613da244c1690911250e2618942954b04bc22a842a917b135c45e89968c3b0d441a1861c9547164c537c5710aaa265c551831c946b06ac5378412915f0d0451a4569869215a4457439b81820d3c1cd4aa380b2036c0df4565875e10aa270c1e109c10e5e168839685cb0b9401c43578aca10a218dc31b06ad266e17c899a9543016418f4a9f86fe0e6a08dc11b092d1cbe3ed82010e5d2a761868a2a95370c341358240953301640df456385a20a722abc0f107b90b26164829c8637158c2ab831a91bb0bf41bf88dc831306242414a9785a20a6a54ac2db07330df41cc4a9388d20bac2464a9182020fea547c3b507b92a2e2688a8a951b111c1f04a8b84e20fea4c2c98509b12a2625f83b1138e286a543ca8103d9140616882d30a012a161d8845708551c2e38582010e991da654285e306961da2387c70f04021d62542c353068e1782398ca8103dd175e2eb83490e612a0e1818a2a950306c40d9800c94ff1e1c3c289a10f0529f626184c10ef929ee0bf84f894f300dc1cb4417888e105a53bc2f7064529d60d5821503dd29760d5821503d90a7e118829e8a03140452e47038e06080c4014a7388aa123a538c7f904061bea537c0d303d923360f988cd03dd29b645e84d694b70eec07283da94af06ac0fa4987930e269a4cdc9a70aeb266c2ba482f85f60be441747098e1207fc1038a568e131c2452d470d8eaa08043864a6b825e07ca4a1c19d0a2e250a534c2450939156e2ad857494cf023c10c8367095213ea478c3ad097e23c247fc8ff092d299620c849694c70ed42688a4e94c300cc0614a5f83fe19ca52ec4c709ed28ee25f8a3a94b7191c100866694b30bcc24645238a460372384c2030e11295e102864c94ab080c103870984121c22529c18702c12946164839e949f04141fd4a4d83fe19c2525c2070ea1156e2ad831e949308fc1e34a47804e059a522c1ff0d691d2633482030e91290e1b784ea9483267c1ec4a3f862602441b34a3d85920a6a51dc40509b128e6122824a946f085426684fa946b09144694a33899e0fd2518c1ab12e928be11b82cf053528b60f680ad012928ae26584b2945302fc05d862a944f030405f85c493e727cc3594a2584061d4a4f6c0bf0b9115ae1cd856b09ad24ae28089ec8417082c4954a23861a0032510c215144127461d884bf13a1288626684fe943f156c2ba43ff89920ffa50ec0d7019a0f6a4f2c4bf13ca26823adc67504061d5233dc75b0cf5286e20389aa943302ac02680948eb7081c0ff86ba8cf719ec101875a942f285450049e98b26137233bc9e90ced285610381ff0d71284e18a84b294230c3c259433f861e01cc19f4a0f893a164a506c06300c216ea505c2070cfd239e17c88e69413017c47a4a0791ca0c7a502c34d063d239e03188e69407103c1ed48e78982239a500c67913ff080c3ac49fd93fa081c0ff86b093fb19c4101875093f710641ed49f981de0f824fbc0ef07b527d62c984d68e871a4c3a149f3817a17fa3abc753040619ca3a5c74b040e07fc355474b8cd6080c3a546778cee080c3ab49f1882a0fe24f7c0c10b6927b626384fa8c1f0d1c30749eb884215ba349c1ff040e07e434949e983fe081c35b47438e8626c610181f70cc91d0e33381fd0e8514ae022852a88670b4c219424b880a26c2108c229049505b60b68210874f0b1c1d349d3888a274a4d4c4b9135115de28485768adf11242b74519815e146213ac4cb04e926be20189729183140c4d74361815e0d820bdc17b1181279e092812b0921144628888b6882706ac0e94089882602224f2c92f09b5278e25783fa93c30edc22083da93bf06940f749dd89960c2c1c6833492d30e344b448a38a0a13ea3cdc79b03ee07f4355489983ee07f435648899132228c213888887a309141e8432586ea0c924edc04500d127663278659048a19424ebc30506cd263e057896691b30f0400644338866263a069c0d311b108ee11d821e93ab110c1e1828f0869272628489c893a704f40b04823868a0d241a58822936312fc1d689b109b127464e384d88a8f0f9c2a3453186f20ca218dc2fb063514661b18094891304c42988518855f0abc24449cf895a0ca24e6c59909ad272e26084da8a6f142c29b49c9889613aa4e3c49f0b2127161da83da87fb12b4253833a87f30ff425383f8850f08ac14349c3824e124a4e0c37109d5077e0ef8088937f111c1ec49bd875a0f324ddc373129121c622784ea89bf131c26f41c7838e21c24dcc4490595257622780f312ba06ea4dbc4ad096203622a8c147035607ba2a3c17101f9092e15f82a5050e092c2a38550923f140c48f49b588de0ef41fa47938556)) (q (ReplayFast.packedGroup 6 0x11e24c1c98309b127e612c8979883a27e24b6c05f12fd21c625b8870859b0b344bc45a386962b02288c05f0a222caa01dc4b912d9003e06381550076003c2d144ed899e0cea21ec29109ce139421d8439095a13b41b2417b88da249c21e844502f5010e26680428b2f165c4a4441784b2105a494c29112520c4c0344b6986f20c8a5b3c1dd00d92d9619d804506692d8e09f80d896c308542c64b5f888e0f6a5a1c44116852d760d0851696b70e34185894496b30be4260897e937f12bc0d781ad133e26fa593c8df00cd141e2838b2696af10744624b0789920e2423a84f6923b096448e4901920219340fb864a92030804480471d8412080c38e409981260264057836491df001c0344181830223ba150c2bd06e60a8415a458b899213ea2a6c58b09f501d657d854d160e01d2511c04b14452b564a080f307bd028e0798ad4812b011c051809496ab14244b04b53818a21b23c9c45f0996140c27c416588760594169879296a3111409e816496330b7424048bb8892142445d496d8a1225b258ac45f09f1065e281819695cf250457349f195b206fa4cac99507b920de12283cc904704144f8481b89ba01fc28e859a9023066422585768f5f03b4420476b8ed61e7a34dc20303ee1a6a3b5c1fd0d5d187648b821d070e030c1d0434f90460d3c1a883531021184658a8b188ad30dfc2b4434f904620dc411834f1035183e3d781f90ed50d0630786330c360d043134397815e0e5a307c60f0c3a1842307c34d0c1d0f7e22783de95ff278457f4b4f875e250a5a6c445027a10ea5a5c29112252d2627384e5004a0aea5a3c4af094e074a501c44f01de280a4bcc18512f12d16023809486b70d6c04a4191829206422c4c2c10b112d0e1db83de968311140b344f385420a6c1b9836687e307bc0a343ef87de0fc2218c4f3086212ca59fc4f7094e10d216bc0d5028d060e0c182d708f12b6e0278ada967b08d40064b3b816601da51ac4cd0a06085427c845f14692ce62df85c3069a173240ec35106a6207259bc44b0332293a59ac5dd040e16ea599c2030cad254e56b89528b1b07fc10281f90e25053e0a7858c9663140c583486b8712247a047c08f13bd216e0f980ad03d9071e42d81c710d52cbe06d89d280a7014c0494b2d85ba0e72595c2f906860c72594c0f104b62a3a17dc2fb00be0c72531c25b124124561388a628f8b245410087c486af140c177844909190d56142835706a92c9e0cc848e93c712ac4f143f589920ef41fa49cf86160db21ecc44d07b109761bc825d139e252a536ca6d134d02460488139150d024600680910e612c9609e8b23804e0592527c0ed02c1128e12289a68943128c2508271149d2c86202863e963f0aac0134b1d884206642b742ad855a009a58dc393123d2c6640f83530c292c5e1ca8338962b0d341a8862c96270d341a88630832f065c235848e9053209c2028828962312ec33d461f86a2187a4c2c3b108ae101c4c24a53825e294a587c187079d263e024800c925324a44c78364893b12744fa43f588da0fd2586c4e906452c2e077844f07b52c261bc825d06452c1e265839509f52c160f1812c82a302bc0a84b03899211b41fb49c188121bd24c0c4b91381168e29385290a1614e42d1491d889a0f82420c1dd123920ae4208641068a20aa16cc47905b213ea242c9810909050606a81408a2b035446d4273816601ea0b4c0c9029614ba00fc01f02d2052c28a40ab8dda171c06086b4809b01340554237859e08dc1394b019602030405f85c0960317e405e86ac95ff08fc1b5836707ba08c454b4af388822bca501c3b514052bf61b7838506cd2bee022807894a302c403d4383870629441b24af9897e15e211fc4ad06ce0dac11f8a9695ef132c27b838d15eb0b4414c4ab7852e0d922a0c30f06750b0e01f82c30a290f3e1d785410ae62adc1e74265858a08ac1324145828a050406b8434926f110420e893693ef111420e83b713ed2bce1db843695e3117c2474aef88be10da4ebc37113ad2bb61de893895d701bc42c40f981f20faa011c2c7018e008a4c0c98109b1108e0cd849e83bf108c0ef497f92fe135a574c50309292ade2b280db025e058249cc4451271119e2088466955b140c55b49b1882a2ab2482c3791209252e226894a92c707fc4d840e9889e03a215bc37112c509d61ba8274856b0adc27482b480470f9c0118546942314141b78a1095cf0f6452d899e95cb06a40de4ae384061a3249ec4691279287634682030f0928461c283a487fb01cc1fe49fb83aa042c0ed4467832e119c2484885877209541ec487b895e129c0ea43f187e212ca43cc4d107f503a61dd80e907b5213650e81468e670c3412045d78bae1cca425c4cf1421212622389fa82a302d40f7414f829e2214426815110f5053e0a7814b02aa212a0a7c849029e21e20b9c17302f210da570c173028102ae055807695bf06940de451f8156013403a423d846200320b6c23d0531010e0eb81d3016201da00ec043003a147c0b6428d851a0aca56ec4d115ae12ca56dc0510965118621d846102812b660d381a900192b5e0d68ad68b1b219456888870b1a224256bc1af00192b564d181bf034e0032565c7c515952b4e269830f035e12ca568c891111a088443640498092012c2594acb95961f423e2c7c506861f141a885f8959f) (ReplayFast.packedGroup 6 0x208e41189b1020a134456b81d303ae086c48c482384de11d441148f3820a2a2a186c30d15652386023806891af0a3c5a448bb817a2cb23c9c35112d911be1218424859f11bc4da82cf124d176e0d580af03dd15a650c81da828b140c22f843f028a08ba001c45f087e1e4c11789070956129c00181ee887b0d1c21e44fd850a15a20a2c1450bb50b6616c84f88143028403f441f8a0a003c1c2841e84770c0c55941ed83da13da073c3290a320c2418380e7001904ce099815e814f13f4053823a9143132423684fe913b00d40614393872600e244dc101136d225647781be912723041c58abe911b112c1464881897622ea08ec11d092521f610a891690bb1144271457587862a7228aca75009a075221ec37f11e5106e09e843c812702b40498313083512761c28afd159e0da224dc1cf14a10d0620483408933091424e8499093615d41e6448394d227d2154c4ab095e069c11788db033d05f60a3859f02fa13e20bbc45f0892140c0bb82a9091905b62878b0f090505160be814502da14522edc90d0bb6067a0bbc43f08be140c2468525167e10d40bb84a7045d213e266849502ee13da1fac45503b10d0653489e882f70fd4115833d02f505b6254816d0682244240dc05912a91e8e078895485630ac455b800c8e9324242594745870a07b42f7469788da2bb22f7c38512ed000e00184348bb70f0c57a4525887e14922cac44509d516261c683388b0f142452c458595b601da2c1c455130516061a5881a81e703cc0b345198a3206fa2a4c549037d156e25c855386ea242a1a2c34511a5152625883248a8f0dc44ac418988ae0622277c40709dd146625883288a030d2c05d881a89df12fc22b8982898f0164595448188962522214c44704b62d5a1f9c45709010e7e1d684030799050621a843b02fe0502170c17d05c10d7e22b842909010d7602f8b2a86ab0874598434f889a27121a0c35f05a205b2169c37506550b361a78340812f025c02b42c189660ac61898311001902a61d480a9073d07c61d8845706a907b628288a307460b341cf414b89b2164c2bd8983029610aa0b4c4bf08ae28ec0b98af9130616640b4850f007e12020c2c2b1004d05ce25f898480ab1c242228185077a0154500845f058205ca0c2c7090cce258c09e8939033e11b402a8a0082e719d433d805514021c243338963027a111421c8af3127219cc25784a710b6101457c80db13a60654168891e80ab19d4384866712c604f4222847b02e6015425783b703da216c33981850cf607c422a8439042e2be406d803905162c920f8c67b0e12258c25f898315f2061c597418588f619d40b980550cce258c384813d095e07b442d818483d711c401c41858e1204f4222821700721404238843882e71c24203840306ba19ea02ac66712c61c245a6893905a6115433a813d088a28040c2867300aa120c2c185850ae216544d780db13a605cc01c821910b628ec0f881eb0cf501564b18709030e274c06d88f100aa19ea0c2c7090cce258c0778b51163e2d0a02ac70912c6015449c8b4d05a604f40f581f1030a086401c435d87e619ca0f5c963036607ac28c892a80ab12d449c8b4d027a11144a381ed10b613bc275835d098e015425943978e9207fc1cb42c3888a0f1409d843681430284161452d86862b32029c0ad03d6014a214c2a5085114a646b8a9512890b2e25c82ca86ef286c4978a84802b005400b885c85e30c2c19c4001914221f444d889500022202143c2870a92099215cc37705e20ae2292c50315e1141e122855b106d0ae601282b8894b04ec06c44a1961212b44a5447d88220a32156c2d305310aae0778199151a0aac156816688c3009c0af406181c2003202ec05d00c2176a02ec05d00be1d12212c30312d5107e06183a28837014c4708092881712bc0d78a4087e70edc20d8b0a80c7030405d869c80c3018c34b80610b71018e031805d0bdd0f9e185838d12d2132c1f28338874f02b42a64397840e1aa21c1c19300710e064f687ed0dde02ec3174363885e0d92171c7a304061a7a170c4ab094a12c416b409981320daa163c2c70e8e07f433642c7840e07e434c42c5897226e20bdc3bd02f50b0620f850680eb011403a42ab888e2992153c41509410a8e1b78382851b2aac4754287858a0a1a134c45113f1089e160822684cf11444dd422f8a062c520c1c3f3030508b61bc8ab084570ef4581419f887e2bba0c8c505160d05c61b8893e813f1104487403d89962c6a017c43f08c1007604f801c805b0dcc14640198a062a4a007c39114cd000e1b183968003031c2a385290a7214b4292853f0a4e142c2c383e702e20b1c2c488930006213c00c8269000208ac117822d112e0aac13e802f0052227c4c5814908fa102c44380dd026213044e5819f138d000e00180c70a8e14b429f852907ce05c4163803d04ce00b444f800f02522232017c88d007e11fc0c880288007000c011402d805a00bc2c0855308fa0e9c17082e3003209a421282a3054e0e041128897152e22721adc0af008e0d6a0c0c8c1030223aa4f6c9ed017a030435b49ed93da180a24ec245069a1272507ca0f09b927761c6837113ba28bc49f48af875a22bc2018a1f106d08361068b6a903701bc40d4999896e2662479c8f313952db61c7891e96d706840e44ae7883a2b9a560c103020a))) (q (q (ReplayFast.packedGroup 6 0x2bc02b80e501de00dc26a82cd099a12dc0358109009a00740198103168e161200ec86510a622440e18933110e295c00e81e700b90426266840103a20754081840b09ca0b62057c043088e060c057804300ae11ac28184cd080213ec084811912be26fc41a80b313f5042628184cd09f6010c2358401137e27ec0e980b3021220d44af406b80d60124022887a82230c6c19840578222015c10a8043089e0da2088c14f0086100402b821504362134591836880af015c18d84cd00860444272844f05b213e40bf8a5d06d1044601b84cd0086100452d83db095e04440a7811303b6013453a8369148e064c2a88b22829f010c200891c8223010c20083db14b600dc26a82cd099a21ec5a3804d020614542a880c5123a04440b08029029d08760bc812c80af010c223818300ae02be10e893c80af010c223818308d210045af84af095a11ac573806d00ae01c401c4057888e2b9c28184cd09f6015c057893c86ab141415c84cd08d621ac01c433f842a0cc62c680d28637010c173804304a3280c384423d809201a2119c40107ba0f8414083b909d2246c0f641838a061004246884f091d03fe33b823d080e1d74142876c806f010c173803706aa1ce450084070eb5034e386870e806f010c20080370606096c4a888d51282011c53a87530b1900de01b82150d2500de021861d006e094456b84cd01fe27ec06940ff899a12dc0398ae712821394515833109f5034e021873906aa08cc30e803704a22b5c266887503b6139457380d309fe060c19f40d380861ce41aa82330c3a00dc128895315ae13340ed810f01fe040c43a84e5048606d4199837d071a034c0b08551010e07fc103874b06361aba069c0d30e3500de021875306aa1ce45b08036866718442038508806f08cc266840107b201cc57384e5089a13ec16c8333006e0a021ecc233099a100448280e513f612bc2058ad707b2139413584fb0e660e342b1490587ba0f8425784e510e9187628289170572086c45c861c86ab0d5401e846b00711ce639c804290eb13340ed810305b11dbe077858c88d7086c2358ae88e3729742c6445d871a1172386c4070e1919ce12d83750ce518b6078862c8ce71004339871b06451d7e45983228e370c1c184871a8ea7113c4bc4509962620841a98618847b1d7c33b82850edd08ce26984b708020edc22089e1013e14245858a5b02831c6c11e8b3d046606ac0a047398802245238dc0e5001903ce22780f28ce70f741f084ad161918b6200862187ba26541ddc3b907761cd201bc03705e9028e39a80a28a1312dc1db8ad285cf03c442040bf8e36082435740ab815602ec05f862c82c7009c0b1409385ce00e2021c4010086024c28484cd10d60bcc15c854f127a124230fc4cd14ba034c48f45e191be012215cc4cd043a0e2c27d422f8bc2112411782b887cb196439c42d59222187c40942bd857a20541a58614857b0d441a18620847f0d5c482822f88aa26ca049c093008608bc35981ff12ee19ca117c2030086024c10389770ea5024e16a840501261bb416a82030fd5024e021822f080a0b54497898510ea08fc4da85c701561b6c45b859b0ada2a7c37281ff131607740d187af146a0af4049423f86a60d1c3104093897213341b888ed047e0f9404981d4857b0bbc224837904ae009415e422f887e08ba43ac0c5125e101416a804308020d5401e85a50a9e14944ee829d136a171c05586c10dca1bf41a98874936b080c4c2c40500860b544c24875850a21d2497c40500860b5430880c5130a07fc4c581dd136a02ac49749b5817e21b24c5c2030ce9261635a82070eaa25de0ee87af12db28d41b4422f899a140c200845f045e2404246496384061b3a32cc203040219624acc2030b8925260fe86b2928b1fa410186ea927f080c36c493984061b32315c62b069a184a497c0c50cea0774436492b84061b6a390c2090e410b464eb82d106d70c141b880998132011c1b54927916612ca480c21d043620d2479c2030d3123b625c83050965238e25c88b315b920d617580388e27090c46943699202080c10481fd0e250c461888313053624941b44761809a277a03bc1a3039e01dc02281bc8a2b06ac28a45e18a12112447642d585aa010a232c4650bbe0d2c3b0446586860d442f0426f88ca09bc1fc42d5820a100423188c111d6087410d83f905aa00e23b9c2030cd91ce635982090e3d14ae13780388087010c2958409080a1ff4204840503fe1dcc3d782010e711fbe127800c8ecf07fc3b343fd881228042048a14854f081c35c40438086100447984ad020a09c44f182a707fa2aca021c52b080a102402186ff0fde1dcc3d782090e711fbe2958409080a07fc3fe472584061fba021c0430a56102410389ff0f5e1c92021c52b0812041426886b903fe19e40d181dd11c6075c02280428c63249c41a834b0c61249e1a983470c491dc610187f68e6b0194006452b8a561fdc10186f88a57101c29586f5040e1dc43d787349047080c3f9452b8a56081c51281dd1045247e28281ab042a28dc0ed838b009a01dc0fa80070aa114ae35981ff0ce607743d7852b12011d161b7874492230d2c1a18612921f21e4359475783fe1d5a0f6c50503d9241e52f86b28e6b082439a48798406081c3a9452b91921ebc25d81ab0802134408281d70a562aec46c823910f1) (ReplayFast.packedGroup 6 0x39e2618043015a00741f280ed0396255402c82ab01a609bc16a84db0b2615540e9820301cd09be13884cf04dd0aae0768955034a0dd44d1806106462364127873503eb04040fa40ad815a0aac15cc019003a12f2155c0ad05470074204868904061e020e5c1cb05c502b605682a30556101400c86ff04061ff2155c019054602b43b881da854702b400c81db080e102441140ad815a010a146c26d13c5039e3eb8b2b0f9102b600c80e7098602b42af86a50a120a64076895500b2136c2cd851d051a172c35c829f81820212146c2030c0a05be05e8084815b130c20481cb128a02b426d859b0a3a05bc2e286b30d3e030432c80ed0393255402c808482df102410187c90bfe27cc02f808481cf006400e840102de0a341bc825703920a7c2618409128a136c2cd851d0546171435986d900de030407386588547130c20484db0b36147410182090bfe1f5c4f9871f00de039e03f805901cd0a3600c8401003a05bc0e484c309b6166c2b6829f08120a34150c6bf04061eea14fc4bb0abe1a9407681a504b3268c46c806104b10a6639286f0851b10244a28b2d144e27ca0e5c1f712910726318840901f905be13884cf060603fc5b281bf01da03941b4410386ea040a07ecab51061001629e806f0392072c063816f01fa149c00283b305fe127a137ca2316c9096626484b281d703ac0694183895e069c0d4899f0aad01ae1c381cf030601aa128c25b0c5908ee3fb84050ff908ce03c8afb06120c9210fc83d080a20fa04fc2b712ca0c14151809f049e0a6a10ecb210c71086e004829a83f7080c36941db83b6101c4e041f582720362030c0611165079e296881906a21892021c1e7080e02d4128804283cf006450080191429076e37f84050df1075602c854683070ba40c181ce83a71b3459586d883a312a40f641cf922e24ec0ec418384e2245c1c381d90b420cda0b1c2030d11041e101868e81c3096c3a940438032010a05ac75b040e2912045c92b0fb1018609c889a80870ff40ca40198032010c0838503058a053a021c4010032112c0cc8183020e006420084d5003a112c021819905de073c0c080e111660bac0b1859f016a022c030824f00ce0c9a0e7c401003206642258503091d0736225819901da059c59b88f904f20fe42438596816302c427d41838a06125a0c0cb0511620582021c0430031041e2008019089602bc1468503163a053c4088181020d053e0cc844b0365041e2008019015e112c1468503163a060c26d85930af615c40cc848f08aa065c00e84d5029e058c083812f160a036c3a583970cee0f44215887907621bd20d9c0ed148d065643c890682bb07fc3b2414f81c2291a045c21900122a1c3988135011600e205ac503089610040ca893d091d00660a78018811b132c01c8919162d006620080b5088e006404685770a9e2b9c28182f311fe296c0a183690366086404581f4811b100428180b5088e00640ae8ae7032e002414d899906f600e41898391011a0db20aec44705de247412c84170ade05741dc82a0838708645984183803a130c25f868b040e1d02059c4bf016506063088405015905fe5738a5b02820da20bcc7cb06a218020a7c0b504b618b438440b5816a046c20283e4828306cc07888cd008e255208dc11b0cb6080435a411b84061c82088c78304061a2a084c795069a1e2a056c81d0c55014e02980ad12ce06f2081c4cf04e20c0c5b2894c81ff12c40d48334816b1c2400e840101fe0da446088eb016a118c20084c9155a20d401c8491021e09ba07fc8c111d602d426480ff034a2ab44648adf0072233c5b68b4481ff230447580b508c6060410f83f904f2119a072c4cf04e22a44466851f09da0d8419b40d3834e2252059c4c109861e3a057c50308960aaa02ec36f094e017204fc36b12b5025e22882ca80e30e1402988a280af12e411d404d81e20d3a022c04503f607f40fc8646808b011438382070c95011610482050cc9010e200888c806f2abc4aa401d8802010c25b84cd003a00dc1db8441110a2b5c2598a5b116500de00e804304b61d4c021801d009a096c316805701ca025c19f8043003a015c0728097116619cc01b804d04b6133404f84af128227ec02280710652151c27382d914f213ea04fc043003a015c07280971166096c316804d099a12dc25981ab0661025e1da89b111c5015e021801d04b618b401b804d08022a3c1ee83e1095a13a4194833f07c2139454784cd120a13ec0228b3a809b096c2668401088e140c23589bf151a046c480883513f602cc27d401d899a010c25b8401003a0edc22089e1013e2c2c52d804d001206bc25982c100a227ec10a88db15e6122c23882590531013622083b7096e050200ec04305ce010c00e80ef0e11007600e8505057213340218401009a015c10a81cd039e02bc2278b0b15ce12b43a28b67012d02be18d801d06aa0cfc02b406b913a0e8202ec4ad070a0d8c2f74057808600741aa85050636133427c82d902fe05e4081805d00ae113c0b0405d899a228c1c281ab0ad2295a02bc01d06aa0442026c0430802247400e83550a0a0ae418d8037099a013410d821511721d14119829f00ae225c34980fe80af0af4203852d0c1d013628284cd114613e416c83891582087200ec01d042a010c02b80ef063602bc3b780d2803b015c08f831b0086)) (q (ReplayFast.packedGroup 6 0x18d441c820d0f6109764a583bb04b90fde03c807b000e00cc0a1432792860bdc1938afb040e07fc42f86ad00de16ea1f1c6ed0db6171c46e86e487c3268c56a40a3889e221407480a285930b2451489f30fd10f7600c86f70c6e1fd441d81f701761ecc1e8c81b0b01060e20e81828427084c2ed434f869a1262038c4ab00e10b86210881083d307a4170422d860e08b20b2c165086d0c961b989288637111459242bd857a20aa17fc4d503c6006444f42c98d66171406086ea856b039400c841509aa078c44f426f8d0e03042db425983ae199c2ee80bd0ea1075e10189ef0ce1073657d8ae500f1051e44c88f304b10396021802506d2069407282ff108101de2078a8e8087010c07680e7039a1e6c069835100ee1a942088146839b1ebc076802513460c6a073c3d1040607dc2dc407780861e6c19b8a030396009400c834106661144164832509ba16640b684551551010e0768955004a010c3d780d304dd013610185be808706944d18056804b010c1b480430032069403b833101d60094073804d07ca075c53e82c109ae164c2c880d9074d03ae07582c106960f6a012c025008601dc00c81cd05820d541ed834f00de0f9420782b487b716ec1bdc2090b9d0d5633f82090e210d3e02180250662006403b81cd14fa135c2c98571132e036c4d1895511b2016417982c10b2215740d288dd0b0202f435784c911d90bce38e86b085831c6410486ac839b069410082030c92195c2d98653098603042b5843d06fa1954264837105e5010e0218355039903661d780d8839b0f8c0128a0301da1ebc02181d500320d3c26b859303960cdc3cd80c505720b241928415039a06fc537805905f20dec12c41d580320d3c26b85910aba164c2bd857103960cdc4d3899712620ebc121801300c2096414e83d107b223741df81d505810f663ba81fd0cfd0f462dd81fd0bd90efe26b859b0a3a0ece0378080853b1ac40fe87a084b322643ce4061840607dc34e867d0d3216e446e80630d3607542c0404381da009426a81a512aa096416689a3082a018446c88e903ea010a12cc01901da13742c9855512aa01643d78025018a09641bd829d16561aac3e3877b0bee02f42c0429d818a17e435687d5017a0a721bdc55504060dec59586cb0d0616fc060858086f7080c2e086d701820a7620a887684b303b40d284bb04b1009614e802506d1036617c842314dd009614e80250f8a105406c8b2907c9036603b829d004a1f140758a7d06620dd400c898709b2090c2c983230ae215ec254841501b103ae10082030b660d2c329402581d6013414e802507c90136207804c804b0a74198802500ee069400c81d714fa22f406d895501a6238446641d78402080c32986490ca222d417c8aa2804b03ac14e802481d701dc14e837b01cf01dc00c833103ae0f9407880eb01ce25520ebc36303ae29f424183a78e2e082435541d787920804101865313b2266c3284077834a134408281dd0826075c109807686f70a741bd83e5081e2ca21bdc29d066200641bd8a7d09ae29b42c982430ae215ec20a896b095203621bdc29d0032080410186490b66194c037841505690d8e1b186a904121c521b1c2010406193a198c3310e46082435b43318402080c32e429d89760cc41aa885d05390d5619f835503fa22641a585ba86ab17b41a5879c867f080c0fb85b906961a6214ec7af0662280c14e81cb067e0d3e26084c314fa07dc3bb433f80320ae619984830f350a76198819109921ebc00c82b9053a0cdc199841511560a1434d876a86670ccc3cc81fd0d510cde19a87a503fa1ada19ac20303ee1a8a199c20303ee1a52198c1a50a0a132453d819104a3094401c432980321b0c24186d08077112c01d42d18f82080c36242c981da197c0e0429b896206e4164428d86d60a6c01a896705a107361468ad8828f2cdc0e68467028d01c6258807115f90c9607688f9021e14ea189c4c906250c6e267827106060cd20a0c14112d5088643b82211149009620a8024862723644934301877e2a7217fc1a309a2077408281d7097601cc4ba8aae85e723b451f88d8859308b456c42c189861f4c3cf85fb0b5206845ae830100090ae62828305070a2bf41d388a2856b06944318afb00fa25c2136c2191579039620a80e484a308640a8858a80871cd4127804281b3069425d8997075e036c4d188d9096622cc08080d9154a0fda012c2ed04ae259414088cb004a0ad20a0c24f0e6a22cc192404380ca0adc39a88b311b209b412082c90501006600c8042815b113c4854019858202b40788401030606fc02c825100320ae42af814109861d4c12182e905d601ac0f38a0685d70ba414c850911ca2812174c6d304061f3a160c407015a03c42008183037e016448e8251003200740a0811b0ea6090c08884c3058201ac04582bd1396164c2aa88d312c61f2a171c2030b8d0b06203833309b6164c2cd85550ada0c7c40f8615101222ec367414181e2034c501836901cf050403440ad81ce0064056823b0406076a155ca9913250a8e31c87f7104e20f445b820103ee164c39b87b50aaa03b440d8992815b0074056801901ce11dc02186a50abe03b415580d312aa016413781e709b6164c2aa82a3040618143e7835d0fb90a8e36986df1326172a0e9c2330b45039e151840708120064073882303b5) (ReplayFast.packedGroup 6 0x164406c85928037108417f4001856a29f400c84d70b32143c2b385930af6006c00087d90fba0ec407c817308ae268427783f307d2099401f854b0a1a05340c640018002006c53e801909ae164c2aa8005003e03c405787cb00a21802057c41d01e2247453e84d70b32143c2c9857b0aaa0ec405785f70c0a17d41af88d2815f107407883c9036a29f426b85990a1e159c2c98555015e041c43f40af81e21f3c028c1830555007e00c84d70b26155400f87cb0c020d7435a401f8032135c2cc850f0ace164c1d880af00a205cc22b84ef07e60fac01f80f7003e1f2417c8b5d00fb0534297401f89ae16642b383b108ae0fac00b850f07e613bc01f817304c6164429e88bd02d2007c1078b6a80a3006426b85930aaa1f3c1ae86b8809f01e403d807d14a209cc027800700120144019803507e213cc23c8888820f0ec407c817308ae13bc1f980c9029600fc0c6853701bd02be1d880190bee18142ff82f907b9000600d801909aa078c44f841d00021f643eb874d0fba07e40b44001803213540f1889f000a02bc2d1807b04fe045c091827b006600d423c8000815f17dc2ee860505f2067454486008037108453e801909ae164c2aa800509aa227c0f1801b088e23141218029015e218c160806f11a617da057c0f1109212bc57d81be80531084057401b89aa108400c8005113e078c53e84d70b2615542b880290036090c4d385ff0fae0d143e440298b22164c3e587f301b21f6200dc4d500321084453889f03c629f426b85990ace03e408382c10032108426a889f03c6229c53e84d70b32159c07c81070762164c2aa80050036098411b83ed07d222ac213888b07ee218c03781c50bee0be44e8401b88420a041778125023e00a4447887f10a2055400d871706ba173a083c1b508f605240768199166e21fc44788b10026063c441853901ee148a030c41915190016030800504662b8c119800502c60dec1198005056a0064083823f00320ad405984d70b2615c44d3824312d612c4002896f081609be10181f70cf9041e0888107047f080c1008648820f02cc26b85930ae2269c4cb8013075e166c2b6857b062e080c13786850d0e0e7421e8211047e2684083437b84660014193c1ff0406198a119c005056a02cc00c84d70b3615b42c985710bd21e0c3c2877d0f021e5c4cb89a701b6004c12181d50cfe08cc3bf81fd04121dd438882d388162322119c67f0f0a15ec18b80bd04120e7421e8711042208fc53f41d594161cea0c0c44b033210840c041d38ae2265c06d88c901cd00160028061883a096c3a9870901e21882002c2b50166006400281d303aa018416083e509ae166c28e85910aba164c2b88997134e036c121823305a60dec26b859b0a3a16442ae8417064d0b4e1dd85ba8467135c2c98571134e090c1d8859b0a3a25ac169823305ee01645ae816908020ecc1bd44018b761ae4037840080c307540e982b50032096403083e48803108443140618166135c2cd851d0b2215742c98571132e269c06d824308020efc03087088803135c2c98571134e090c2cd851d05a601641d983bf840608042d942598406080432941d58662074e00282b50166006426b859b0a3a16442ae85930ae207541d883bf0802269c12c8243081e074c59a83278776081c1d9875100b223742a3874e83a713540f181d3064e1772207c74d040e1ab2200c019056a00140ea83bf0329096626a8019056a00140ea83bf03c607fc1e88401018a0964436440183a6080c2da43d183fe1dca1dfc0b309ae166c28e80ed134601e41df8401082217fc037840f01da0f42208c0ed076202cc26b85930af615c44d382430822105c2dd81fd02d208fc302441789ae166c28e85910aba0eec1d9805912aa06fc2a3819b13a207f417e879e877701bc35888dd0d5e0eec2a344118ae2269c12183b1016600ec4b582f709622d744b7816908161e9a200c3b10166135c2c9857b0d5a1f5c0fe8169047e1f721eecb5d02d10efe07680b307ba0efc4ac89a300f2135c2cd851d00de1004207c0c505922162200c06f07a10efe05984d70b3203b42cd851d0b22157428785930af615c44d38243077e018410180ed076208fc2e5817309de0d7c097818707c714ec2de423f884208fc0a74061876601644aa806084c70ec422c826307d10efe26b85930ae2269c121896b05a612c402c896f08160efc07343dd81da02cc26b859307ba080c26b859b0a3a170436b8b0103ee072434c40f98762116c07c43dd8ae224fc4d3824312d612c44b7840b028d075633b80ed134601e40ea8603158e0f74062838110b10f7607682b50166006426b859b0a3a0f462a483bb80b202020eac0ed00b60f7400281d5070207dc10182e3803217241e886a283ab092c121896b096225bc205833480b71b7410187da800b0ad405a811b056a02cc00c84d70b2615c42c884010b4e166c28e80ed0116075435a86010b5e1fcc4cb89a700260ecc02c805b037e066c00241d580320ad405984d70b2615c42c8853d0802022c076855d0776269c12183e305c623244b784b112d607521f1c37106ea080c1f143bb8dea18d41dd80bb07a10b8e076857101660ebc4d382430a32016420780ab0b020b8a207c96b05ee102c5ae85f10a021a82205c0ed12d622cc0898139136d100637e82030ff50ff60ff85e48777)))) (q (q (q (ReplayFast.packedGroup 6 0x15c4076814901ca130c0008019117a29b4011804d0032130c45e88b50b3614742cc85670b2615ec19682030f361b3c4aa805900d6037206fc02b002e039426180190f921aac26b85930ae2265c4d387cb00461f3c0fe81688047164c2bd859901da066459b844b084204bc45883cf125a04b422a822913ce09e44418023115103760fb83af01f203742b28ac307d2032409882650a7e14ca06ec457053e208203ac199089610842818a73079d00ae00b80e50002006403a802b060612ec261865906d2046c12588bd015f069404dc24301b606ec49089551346013a015c07501ca130c000801909ae166428785930ae20f942d289a7132e090c21280c50056026c21082f30abe046c1b184571631026e43b885102ae026c3264075815e01d400c84c309ae164c2bd80e5000216940a7820305421be437a89a1050a277437140af80ea006400084c309ae164c2b889a7048610942cd856d01da268c18184bb0b4a24844a7814f03ee0094101896f009e039c031869d06662cb435240758032130c072800100ea09d406282c90fe6130c26b85990a1e159c07681b50b4a219c0a781070fed01d6000801909ae039403a408b8f7a05a416840758b2615c44d38243084a0ebc2cd856d0b32143c2bd80ed13460c0c25d85a51242253c012896f029e013c14e83330d4a0d7c59686b5017a039a027c4e7099628ac03a8b65067209ac1ad89910019009625580ff04d62b6200bc74b002e0004181801909aa078c3ab84c309ae164c2b889a7048607fc4b581d716a5005e26a81e3002e000200fc3950725005e00c84c309ae166428785930af6169444f8415084202d40ca8397076229b41af8005854e1d62000c01700021e44002878d0bd6144434640178002022c397808b002e007c00c80250166000426b85930aaa0014027872a8117000402d80050002005c01280190166135c2c8853d003e03c404585930aaa1c4c3a9408b8032185c3e68817041a022a00fc001003e0cc2045c7ab12aa1b4402c8500803f00140008017004a03b400c80b309ae007c2cd851d0b2612ec04580af0c4620ec534880d08a2138c0fb88330f5a02de06081c8815f00140008017004a03b400c80b309ae007c04585930aaa12ec17c80af0c7a18dc1d68a6916ba182c2f9845109c6255415f862e815f00140008017004a03b400c80b309ae007c04582f90b22157429e85930aaa08341ae806f065e0df437b832905c602dc56483808117006405984d70b3614742c8853d01da185c40b820d0f56255402c83b2803f164c2aa87cd0c061f6c1ae86b6802f19dc000c001002e08fc057808b0002006400f80250166135c2cc801701ba114406c820302221a3c05c868881bb02cc26b85990a1e164c2bd85550406044434285b70d1e1a041d8835f0689036620e80d8815f022c0008019003e009400b80af047d0366078891c815f108405981b5029203b40cc8b37116221fc441888f018e05ac07d85270a16037c06e824914d9022e0008017000a01ee1018682803f005c000801f03fe1cfa00fc0170002007c03d85d911ce16da03dc51103fe198a00fc001002e00140ff873c802f000400b801f0406170200fc017000222d42cc850f0b2615ec2b880050032007c012807b0102022c12c88b50b2615543a9818304862a844ab408b804a06d445a85990a1e159c2c984c3003202bc06c808b04061b7c0c4865281b3114410186df0db61b6405cc45702d902be00c893f0af622f41d78a6d14d20924407880b031205cc22b89a101920fa413280a581ba14842a54081903220541d8818902e613bc394812f030e03b429d8a4f100e113c1af89a7102501ee00f842100f600a4223817e80f70014000801700f622d42c98019010224fc210857b075e080c05282e1045d029636b80c5018221da040c2030db229a435e407b84061b2200fc01707a2000200dc41d113d005e00088b50b32143c2c9857b0aaa15c400280190036009400b801f009a014420e80f111a62cac12180591329014645a85990a1e164c26180190406172c2e385c5031205cc27788bd14d216cc097818701b60f8a027c0f10306131c0df404d8c2a18641d8818902e613bc2e8812f030e03b429d8a4f0c12113c1af89a70c25007e45a85930aaa0064210804d00a222d42c98591098603644ac40178036009400088b50b2214f400c820d00f6144400b86a1003e020437a80590f45005e027807b05f2006c45a85930aaa00644e88017033603c4155408180de22d42cd851d0101005e00080050032005c151801f8986007c45a40518e26014203dc001003600940028019009e07ec00b8962809f01bc00d800100321084027886300f629440528221024a223a041c20304021942027c1cd10c1006e00084d503c6020c17c801b015e0ad445a85990ace006405c80f7083a013c43083fd09860ec422b89d1038a0faa07bc20301ee17945a7863481ef0ec44a185b4817318fc2f3819d13a102be00d84d503c6000415a806f003202bc0278860815f168c03d8a51014a04a45684083856a000400280190036020c0ff85de81071d9c0ae801780de22d42c8853d041a166c28e85990a1e159c26183b104c606240b9845709de0fac0c5801701ee122405c808280a3111c4624001803200043be80050ef617a453e84d70b2615541ae867e803f) (ReplayFast.packedGroup 6 0xd2c030801900fa07dc01e84c30976080c4a286d70d3a0ebc4c388bf060602ba03ec00106a60d2c03084c300321f5401e87e9053a069418184bb075e261c04d88be80c3018459a8075840607fc2da406180020d443a5806100020d2c03a80e10986006426c85930ae20f442128243134e1d5a03ac06100020d2c03a837514c6103a03ac06100020d2c00c84c3081e005c487406180020d4c4fe405f8406293201aca4b0d6100ae2ef834d0bc5005e2378986800b13642c983af130e145c12182f712d500060028a1d000a013400c80050056005c07280ed0002113c01a811104061a3c1bb8a5309dd00d63c187871436115c1bb8599025e143c4ce816080030014015801701ca000400c81b502920cb401a87810f061e1c1d784bf1436115c53685930b3205b42bd850f08a20d7c3bc404d847e0d5201ac4dd0b2616642b885670a1e080c08886890d1e12fc1d8839f002626ba015c01701ca001400c8029005613740888203097e01d4344402b81ca00a400c87830f0212fc03a89aa802f001419381d4800b00141988035000a005c000802b01ca03b4035804c80a3080c37e404d866a255402c80190986135c2cd851d0406172414f86ee806b001419880050c06006426184d70b261adc33b80e5002e20042aa800101da00d401e87cd00be0c7c1218752807b107405140358ff612ec35b86030032135c2cd856d0b2615c43fa89bd048600d43e68a090fc607f418587a5034a255403488df145500d621287ed07022cb42d287be802f001400b833080372ae43fa4017800a000400d802b002e0b8401a403b8bc201a201ac0ed01a6066459b80190986135c2cd856d0b260e042aa8203066a1b442e486ef12aa0e6c1ce805900d20df416d84c514460024023842109221b9c219836c802f00ac076801b0032130c00284d70b36147401d83810406005c2e4402b800a19da00dc0190986001426b85930aaa180c35b867700521fd400d87cd09060bec3df87e30a06099a00dc0050c06006426184d70cee03b42cd851d00760e0400bc1c9066d00162618001065a0064002801701ca03c401e84d70b2616642aa85670a1e00d4026801b01060da42af811b034a25541d889e507e6115c0158059054a0fa42628286803700d400c84c3007a135c2cc850f0ace005c07284c306d2157c08d81e507e613bc22b803f0035013601a8019098600f426b85990a1e001400b80f101ca000412e804d0402080c2af811b06c60fcc13a82dd0cad013601e8005002e03c401a825d0032130c26b85990a1e159c07284c306d2157c08d836303ca0fcc277845705be006a01ac019098600f426b8005002e0004227807d0b2601442bd80e50406013401a8b0b118a12bc121895700b2281c4a082e90f360184367404d8406113c26184d70b3614742cc850f0b2615ec2b8841d16162314257824312ae0164503804d053e1b2a03ec051000a113c00b80010032130c01e84d70b2615ec072808b006a2c2c46284af0486255c02c8a07128201f41744035889e03c401a895d07be049c1d58a4f025e0fd4215403581ca113c07884b7039e242c48b83870a0a00d40c2858f01e6049c464408b889e107458588c5095e090c4ab8059140e0bac4a0807d8f961e6c030c04714d60dda028c005002e000407884b706060f84051825507aa2b64515403d8986005c00280f100c2090c42484af005200f4214802b8056020a01ec017000a03c40308243109212bc014842909860e9c015c1bf00b2281a011c735037d006e1d8837707d6032c03e401789aa078c00c801b000b00141f280190986005c26b85990a1e159c2c98571000a000419683af134e265c01181ff0406006438482010abe0394009865a8047006400b80050e1203941b4811b0abe07940b44017800a0f940028017000200642618483084200f4281836906c6070c2a7856e800b00ac04580ed01ca008c00280170002014403588b50b3614740fb82030d3e02dc375402b8056022e01187570009008e00288b50002005c2618019117a29b404580e50046014419684c3029222d42cc85670a1e0ebc24188bd14da080c0ff80a108a212ec2ce85430b3615b427180a50dfe02ac376816d073a0e6c22a847f06fa082c11140a581b622d42cd851d0b32143c2b384c300260a6405b86a481431b0436280138026115c0b983f307d203240528226811707fc45a82030986120c2cc84d503c619a42288ac50cf205b422a845703b219d406281d7082a21ba002c005002e17fc00c84c309ae164c2aa8001121e1acc17d87e1071a017c2cc856701ca1fcc07c80ed036a166c28e850f0b5616b40a4802b0fee01ac08384ef07e6031416480a110d100ae0cc850313d6053a002c0050002005c07680e509860064015831701a6130c00c84d70b26166c28e85550b32120c25d83170172022c228816d09c6115c30087eb0d6a017c0b7408b8572079404540b989761f0435c86050d4a0bec0d287e506e60c2c22e8a49145501d645e802314d900ae03a89cc800b005c261801909aa078c26b85930ae2269c002831700da105442a8a0d063217743c98666800b006426184d70b2615c44cb80db002e13540c084c309ae166424180b5072e114405c8004802f00ac00b80dd81060e9a00bc02b002e037c06e893881ef140c24040dd916a166428785930af6)) (q (ReplayFast.packedGroup 6 0x92c3298155048601bc4d188630ebe242408a8b628303242451540c3800212ec0618084828b140c22f814509ed05e6210835682a710842c340dd83ba00041b484bb010a030c0a9889301b9054e25d8085018605e208fc38506de047c15840f9899211b41de81d91425030e22184e2810b021422f8503087e000c10b8219018603e208ec0030432085c22f843f0a0603e646488350239030e04280030432085c21f84bb0a06258422f80c10186255407c89a313020c844848435067a108441a828081f310fc23e80dd82360d8c1f28a3901b9030e09081190a49030621f850308be05dc04989c281531cd422180f8810b069425d855f07ca013420484c3010a232456f80db01c601640a982010406195c45f80c30756132405480490182194a0a9cadf1192038c06d84c3034a12ec179805907ca157c20488bf01860eac26480a900920b04060c313068e2d6406e4085809a130c1f2855f0812136407d859b0a3a05544aa805902a60804101865701820d4c042415387ca157c204804d098605544aa805909b2166c2b680fb034a12ec179818100ca060c05e864d030a054c0618101062506160328909090a260c16e845506c627544bd813f0e69060e1a983e50abe10240268b2d0b020d8c2d282c083030d4c1f2855f081213642cd856d01ba045c507897f11ea090c17b8529017d055606d80c302170484085822a8177030405d86f281af001406b8143919a00cc5a241118c0e044435d40338066050c42d4149829208040aa417f81e2107448e844f01d2049e01388fa817302e410e812711ea211c2028844818713642c9855f07ca030c08d417981f603741a8811682df1edc0fb87f882d313940b34163824a11820b0c3c103e9057e0af81f703fa1aea07fc0ff0d49057e35382030f5105760fb82030d4d04061de810082af0b5420481e682ab1aec10487268297052c36a414d888a293a080c10116c503fe3cd80ff0395052e10187d082931984101872682830de429a40378e6a00da045c4b1011500be1e1802e82631ee40fb87fe824f20a44164123894e00ba08ec11d0919047e1b78a3e822f157c1f2836306820372088c0bd01761fc2083c4090439040e459814081ff0d0419940fb877e0f6a07cc25311ae0b2a017c43f005e10d2079c51f0afe07ba072c6270c66186c31d86410c1a22bc32240df852e0daa065c4cb08e22a9a041c4af01922b62012c4bb010600942ba40c9851e244a061c571135d02e620484070c6a209447a8842816f08dc118829505ea0a02057c15f02ce111416b40ad84720cea055c29b037d02a6425830d0019008e25883070045020e56c8082814b0de415d40a189361d8204dc00900d1022e257824081071cd40de408188060eb42834017802e0d4c1a887c680fb09bc1ec407b8616132c2c440718686120a035c74f040e1aba030c79b0686051a02dc4ab0b3e07a427c405180e212ca021c3af079a29dc24f403d88a20b94159401b836204e4002c1f310b62d12000c0050002180c10185c8802714141ba82ed0152030c1d44001800a00041a880130f9a080c3684013802600041a98005003600f4212824306ea040c53180510496080c37b403d84061bba00dc0050fda040c1ba84250ff6298c00d401380020d2c02d8005802600142f482030b6d004e002800106a2004c03d877a802700041a9834b000a004c01e827504061a1a01ec34b04061a12009c77d04ea1dfa002c00500260efc01e8013802600140008351010600041a88013000a0e9a01ec00507b5004e0098005077e00141ed8013800a00041a98013007a010c1ba8a6300c100f6009800106a60d2c00282f306ea298c1604013800a130c00c84d90b2615c401e801300c3000400280ea807b000401e8353000a010e1008b32807b00041a9834b000a130c00c84d90b2615c417982c10027109412189a707c900160008013000a010c01e806100d601f2030c00100260014021808b0079010e002801300c212ec0008019007a010c10184c309b2164c2b885c50b7e0ebc41b885d0b7901f600082030b7e0d0c2e04043803200040098005007a018426185f70bfe12ec4c3824510ba17d201ec4d51672080c00bc5f7069a17f2002c0610976005c1ba80ad007a080c00b801300c2130c00c85c5075e00144c388bf0336068412180db013616e201ec0130bfe004c00b80610986006426c8005130e164c0d0824303a6102c2f6401780c200f4009806100020064021807d04060c0c26184bb0b8a0ebc00b407d8406013e2e183470b81010e2fe85ff068e17e418183af0976130c00bc4d9130e22fc2c9824301b6039c0e9894f1242268c0d2804e80270184009801700fa00041a8834b0986006426c85930b3215c42bd850f0142010c014806b01010286000808b89aa2b2c035ca03005201aa009c0010116130c00b807d06a20d2c0308203003213642cc850f0ace06d40a486cd075e261c45f804305c21b3c00986d28117005c03e800106a201843e480010d5600640fe804305c205e40b487ce802f018401e8017040601f413a801700fa00041a580610986006436c808b067d026e20581ba802f018401e84c300020d2c03e80610032005c0fe827500321e743eb808b875e261c45f824301b60b4a00bc6ad002e1aca03ec00106a60d4403e86cb04061f1a03ec00106a6) (ReplayFast.packedGroup 6 0x694076895501e6003c265801b071a0bc200dc01f03ba00940d280ed12aa03cc031800f099604ac25d8005026a006c01d84cb161612b4030401b803e03b40128955034a077400d80f3001e132c25d830300ca02b401b402781ae2a0c00ac8ef0285003e09581e10022007c076814f00b60164018804d018a00fc029800f01360b34072801504be02ec439886710ee0f2c538400f81da0dc401384e5001e058c1828371026a04e401c8735071e0a4c1b2402781da009c092816680a703b4095844f1616028c25684a7077223840488b2315fe08644be84e7071e0db421784f6807f004400f814f03c2018c02d805902fe01e400881dd03c204ac00f814f00b62bec026806302fe00c4076828d0016058c06288b10a2605744028789022200fc0e3404d8062016c00f804d06de107a026c4bb0a0a290c222836f01da0134508809f01a6026c0348a3d09520262018c01f029e0784008806300a600c4322860d0c82189c31486330c860bf41bf81f080a7018c02d81b900b2007c0a780ed03c2004425d807b00fa034c04d8315078e12cc03c8005026a014c01381250a0a059c27488e103de086427a88b9074901f602d801f00fa006c081407d86ea1414031801f029e03b403e81030746009c1d4838b071222e41c1813280fb1414530889d08f2029c1c5803880f7141400f806300b606e4076812b01d22c2c05184a700d223840298a7b03de086445c803907120e82031c01f01da018a03cc15d0029018e09280271681016e00f80ed12aa06fc0d38063024a058c013816900b501a6282817d02c5018e00f80ed12aa06fc25584b10976032c09b8125004e02ba029c005113a02544d281ee809b0e141b7889d062212741b2821b1249005600a880480831c0420186fa807f05bc2018130806300c440187c30fbe04443f884fd0fcd00c605d870304061ba436386e109fa1bca012c1e1004700440af40218022052200fc01103c2052200ac7f915961ffc3e180810fa1004601187af01da0004008846d004206ec00a89d515b1005601180ed004206ec25887af0002111400884c908da1a5c00f822b059e05ec5238175072222844d680530029008601187af0002004423682c3077a132407684bb018627544c789f0803f1054008401589ce0d9a008c02301da00440dd81a7095e12ac0e080150f5e000422284bb003e263c041865f051e094c0ac80a4803f005401180ed002206ec25881c1004209f45b4865e8023005400880230f5e000422280ed097603dc22f8503033205dc24982af02cd004601187af000200540768011004a049401180ed0f5e132c00a80010976053409b804113b608f400f88c6804b02fc0554011824a12ec01187af0002111400a84e309aa02cc0958025059a03b402689d3029a22c409b801100b200c419280b88023000422281bf13e212bc0d48225051e02f412680790072022c04e8279007e0042012c0230f5e000400a80ed13460a6c4848063021e12940124063804600543d78001029a04ec0124061803e0ce2020c1bf13e212bc147824d153500c605984d90b2215740008059064a018a012c37904ae1d7a010c0230f5e0004076812d1162053200ac023010a066401187af01da000402680c3038202140c9801500420164464802500f603fc05880170d361e6c47a80e6804b008c07681bb034e1ebc0128000804306ec258808c802b005401187af0166000422280ed01860704042818700b206ec0d481a7095e12ac464804d097600c44c7806901be008431880fd016e04042c184348043008401fc1db04060372018c12901090086059807c802b12ec01187af000211142a980ed0186232402680608023220c00a887f10c6215c44788ad1156031c0b58011008200fc0108030817b0a54238843480fb136c2c8855d00c701f407381470b02018c14e80bd11ba1aba031c1f700c5032e2228b2280c3018407f40c3824a0212046c505122e032c046408580461ebc00084450365013601187af13ee0002011c02305ce008c078802f926e0002011c023005e25b4026402f809a000422f843f005e054c042402f809a000407c845f02f203ec07184bb028a030c253802f01d6067a07dc50308be12ec4b080fb033e2434253835909ed03ee21f89890842065a07cc04d0002008c46482a90375030e21f850308be030c0a28493094e2b840cf40c3828a230c091404d809a008c1b488c9099a08540868412809b008c1b488c901c6013408180c306d2069401188c901c60004026811f15be001406d84d50976026c470806901f207bc025843103b20b5415e8157016615e2061c36900462324071804d02060da40618116816312fc261810880f70e3426583e700f6139c058854c81bb08ec20484070fe5008e0ee800101ba008c07d84bb06ea2d52075c421087e140c22f8525091a2b8400588c28047037401180fb04ea03aa080c409020e0d2c10f40fb83ba01360268000817f0c0c25d81b900ca0602011c1dd0002008c026c08506d1008e06e836906ea107c0ee80dd00020da4011804d07c9008e0d284bb09920ef40858101004612ca026c1dd01ba09d41ba80b302aa136c2c98591009a03ec2af811b017e0b042b8855d073e0bf4037832f04860df40e8896a82ab077406e827501660dd41b480a1034a000402680fb0abe046c10082030812))) (q (q (ReplayFast.packedGroup 6 0x26a400a8303005e240a003c0090606006c0038322803700242d2801309a60c0c25c84e90642006c019401580062c9a004c5a501c200ac00984d3060612e44a68025129e26a4274800900ae0052003c003000d00ce0198126805f01cc01b4007800e019a00ac3c7002a00ca015c02b035e068c033894e805706b40d787ee8027000c00981af00ce00aa016c437055a10ea015c013035e06b40068025849e253a009c0130606253c26984b900121d22009c0030e8601044a3400980e6134c13b8540800f01cc2698007061e240c19c81af0012004c001806d09720c8412d80f513f6005427885948027000c03682570042077c33d400f819e033451688d0800b003c01680050026000c0ca40138ab614141ba8003004a21c41eb896b095212c4000804514f600ba002c00309aa03f43b48025040a03bc002400f806a000c007820303fe00fc1a5866c801f00b4009800f0a0a025c25c83751216000c000801900561304010815b14ba0b1a015c00306ea0ebc26c88bf0b2616442b88043036e00ac01f4013801e013423d83c9005a004c229855a809b0134007c00f040e000c3b4404d875e00b400c8375009a11dc26c88bf0b2616442b88043036e000c500404d805a0dd400084b9000611ac485844b005e0112016c00309aa00b2025c6770032265a024c01d09b100e601c832a804b1284012404781de09a4012402781de009a020c04700cd00fe03a85dc807301b4033804b064500de0018066806b000c33b4027889e0edc09e8b43004e2d2c18d403381aa2c8a018c1ab042a16c2015c34b0e99005e00b81ff00560d441a987628023000c00080330e121d0c221813d00622a04543885b04da004414584388067000c01981ff006600041018054806700cc10380010066008406d88f114aa1d0c34b87548067008406d800111e21ad438486970e8500860018021004a1d5c0018025121e00860108003072d00860018039003a1d0c01a81ff0406015433b80330cda1304026802100be0d1c53684d70486164c2b08a75010e23f401b4021803a01343a584b900aa0082019c03503fe080c02a80390e8606ac384801d004a010402f8033060626a453a8a5d0036277450c8139049e240c1e3403580721d0c384801d0092103c260804d0e960c6c33b83af007e00d41a38a6d09ae091c2c9859b0ac215ec2b68a7514ba021c09788fd085a01ac1418211073205c201fc01d009a1d2c25c80218e121d0c0d5837513921334282803f042a29d40f68a7b0042125416c836107dd013626080708093010401a87090e8600e400e834f0e960c6c0d589a90972134c012821514ba04e44ee801b004208d408283c680831d0c43e80388037085426681ab1242253c273801a807f12e4182805d00a100ee1de8adc8073000c000870906361d0a01bc66f056e19aa019c66b069e19a2018c3c3019100be43e861e804b00bc01284d1076a01dc206810504ee0fea016cacb03fe1192014c0030e95009601780030052009433b8743016a29740978173142d00a60148022804f04f40b2402580460c6c00187428047000c38440218ad207ba00fc2350029001600285d6803707bc1ad84fa802b0344491401188e607aa007c04f06a60d2c36b4005800a0d4c1a385d2800b17541a5872c8007004400180050f5e07740448148800b000c00780150976000c00d81a5000a0c041c6801f03e625a44e78433131a139c57b401f800a0c2c1c680030992147c47b40158976000c00d81a5000a0054079801f01da008425689028043058418084c9131d007e00d81a50976000c18084c9004e0ef42368049157609c41ff81151465001600280030042006c00f81a512de044c0128935026a008a012c217004700e423a8024803f08640474005802a016400184c90036069400884bb000a04bc00f809b11de0c5425983bd028625bc09a8023059a0ef41d584c90e06052c417831d0ab215cc21584550226009410c815109fd009620a852b07f1008e00d81a5002a001400f88ef000612ec264809b062a12cc1de8143026a06442828250803f004425d80030036069400a80650626038c0b08148802b006c4aa80ed0041003e0f080888007138400880030f5e0522001c01f001e140c58e800f004612ec00f8503089213ac1b982c5034a000c00a84490a06069456f895501c6048408c8033032e024c24b4003804612ec00f8503001e112427588810006047410c82170181007e01284cb003e008c0d2800f097600840768955005a169401d402d96b604f4002402580460694007801109760084228896f09c602840628025005a0b3401886070f121f7c0888aea805b008c00782570059009625d8023001e008422884e301da255401281a50022001409780310c0e1e243ff87df0fe220143f38803150a23742a2857c806300440128023004212ec007845109c6007c076895500b200c2016c097005a086410b84f100720a240b8402d88a224d4048808f026a0b9401640318e06080c38086910e0a173437986e10df6010422b80bb069201bc0b6851b00fd009601181a5004a0084076894711c22552012c4bb001e008c0d2814104ae00c4012813d08360012018c955045a14c41848aae804b12ec0a081a501522d2409f82910009007e06c800f89c2006c00781a512de008200dc4e10045003e0ee8025003e) (ReplayFast.packedGroup 3 0x3400780290792000400285930af615c400c80030cee128c0098396801f000c003c0070329003626a800d00061d0c00180270e110036001800f0019004e00187090cee06543a189a7075e085452e8135048604bc215892d08aa0a0c51084950426139c01e400f8e1200c43a14007808e008a002c01d09ba001c00280490982003c10281f903fe1c64018879c801f007402484dd000e001426080030e9a1c2c0fb80310e8d001e0078003000e1c22007c01d09ba000c30e8016801b19ec00881948017002c22283c5027600b2004c00f0019001e009802b01c2001c00484d3060612e4068801f120601cc59e4009929e)) (q (ReplayFast.packedGroup 2 0x2c45940098022007400285930ae2004c01080db132e0034000830506120c1c004833680170adc00540018026008406d80010006004400e80050b2615c44b980b50e86005400740018006000400285930ae2012a009c0130019003e007803a802b003c51840138006095c1bc8038801f12d458884b9001b) (ReplayFast.packedGroup 1 0x26f80030cf6000c0038023002600340008011003a00142c985710042036c1e982430012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16990 : (runProg 6 (evenMask 217) (s16990,get4 s16990 0) p16990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h64 h68 h69 h78 h84 h96 h100 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u66 := (R u100 (R u84 (R u68 Z183 68) 84) 100)
  have u72 := (R u100 (R u84 (R u68 Z186 68) 84) 100)
  have u76 := (R u100 (R u84 (R u68 Z187 68) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s16990 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5647 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u62 (R u30 Z1515 30) 62),Z2666,(R (R Z4833 u76 76) u96 96)⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z7593 u28 28) u108 108),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,(R (R u100 Z1865 100) u108 108),(R (R Z2899 u54 54) u64 64),(R Z4955 u78 78)⟩,⟨(R u84 Z947 84),(R u57 Z2099 57),(R u127 (R u126 Z3291 126) 127),(R Z5049 u78 78)⟩,⟨(R u71 Z1172 71),Z2408,Z3821,(R Z5437 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5771,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1614,(R u100 (R u84 Z2711 84) 100),(R Z4871 u76 76)⟩,⟨⟨(R u7 Z723 7),(R (R Z7765 u28 28) u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1923 u69 69),(R u121 Z2949 121),(R Z4974 u78 78)⟩,⟨(R u84 Z1011 84),Z2180,Z3489,(R Z5242 u96 96)⟩,⟨(R u57 Z1248 57),(R Z2502 u108 108),Z3868,(R Z5514 u96 96)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5809,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1706,(R u126 Z2803 126),(R Z4896 u76 76)⟩,⟨Z777,(R u7 Z1984 7),(R u57 Z3021 57),(R Z5007 u78 78)⟩,⟨(R Z1070 u69 69),Z2243,Z3613,Z5322⟩,⟨(R Z1340 u94 94),(R u121 Z2548 121),(R (R Z4742 u76 76) u78 78),(R Z5605 u96 96)⟩⟩,⟨⟨⟨Z456,(R Z7255 u28 28),Z456,Z456⟩,Z1765,Z2855,(R Z4935 u78 78)⟩,⟨(R u84 Z891 84),(R Z2053 u36 36),(R Z3120 u108 108),(R Z5027 u78 78)⟩,⟨(R Z1124 u94 94),Z2334,Z3735,Z5373⟩,⟨(R u84 Z1435 84),Z2612,(R Z4790 u76 76),(R Z5626 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5712,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u62 (R u30 Z1520 30) 62),Z2677,(R Z4849 u76 76)⟩,⟨⟨Z620,(R Z7650 u28 28),Z620,Z620⟩,Z1899,Z2916,(R Z4960 u78 78)⟩,⟨(R u84 Z997 84),(R u121 Z2119 121),(R u126 Z3304 126),(R Z5195 u96 96)⟩,⟨Z1197,(R u127 Z2435 127),Z3830,(R Z5441 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z5780,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,(R u1 Z1666 1),(R (R Z2740 u54 54) u61 61),(R Z4881 u76 76)⟩,⟨⟨(R u71 Z740 71),(R Z7828 u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1952,(R u121 Z2956 121),(R (R Z4980 u78 78) u96 96)⟩,⟨(R u84 (R u68 Z1015 68) 84),Z2187,Z3501,Z5268⟩,⟨(R u121 Z1271 121),(R Z2506 u108 108),(R Z4437 u96 96),(R Z5519 u96 96)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z6955 u108 108),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1732,(R u126 Z2812 126),(R Z4922 u78 78)⟩,⟨(R u1 Z817 1),(R u71 Z2007 71),(R u127 (R u121 Z3055 121) 127),(R Z5012 u78 78)⟩,⟨Z1076,Z2249,Z3644,(R Z5341 u96 96)⟩,⟨(R Z1364 u28 28),Z2560,(R (R Z4747 u76 76) u78 78),(R Z5611 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z488 u66 66) u76 76) u78 78),Z7408,(R (R (R Z488 u66 66) u76 76) u78 78),(R (R (R Z488 u66 66) u76 76) u78 78)⟩,(R Z1790 u36 36),(R u127 Z2859 127),(R Z4941 u78 78)⟩,⟨Z897,(R u100 Z2061 100),(R u126 Z3207 126),(R Z5034 u78 78)⟩,⟨(R u7 Z1132 7),(R Z2345 u125 125),Z3759,Z5383⟩,⟨Z1484,Z2634,(R (R Z4800 u76 76) u96 96),(R Z5632 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5754,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1579 u63 63),(R u84 Z2699 84),(R Z4861 u76 76)⟩,⟨⟨Z644,(R (R Z7737 u28 28) u108 108),Z644,Z644⟩,Z1905,Z2927,(R Z4964 u78 78)⟩,⟨(R u84 (R u68 Z1002 68) 84),(R u121 Z2126 121),Z3337,(R Z5209 u96 96)⟩,⟨(R Z1205 u20 20),(R u127 Z2443 127),Z3858,Z5477⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5796,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u65 Z1692 65),Z2758,(R Z4886 u76 76)⟩,⟨(R u71 Z748 71),Z1968,(R u121 Z2963 121),(R (R Z4984 u78 78) u96 96)⟩,⟨Z1044,Z2228,Z3524,Z5283⟩,⟨(R u121 Z1279 121),(R u57 Z2518 57),(R Z4451 u96 96),Z5572⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z7032 u108 108),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u100 Z1741 100),(R u126 Z2818 126),(R Z4927 u78 78)⟩,⟨(R u65 Z847 65),(R u71 Z2018 71),(R u121 Z3059 121),(R Z5017 u78 78)⟩,⟨Z1082,Z2258,Z3665,(R Z5345 u96 96)⟩,⟨Z1388,(R (R Z2585 u54 54) u58 58),(R Z4774 u76 76),(R Z5615 u96 96)⟩⟩,⟨⟨⟨Z531,Z7459,Z531,Z531⟩,(R u100 Z1799 100),(R u127 Z2865 127),(R Z4945 u78 78)⟩,⟨(R u84 Z905 84),Z2070,(R u127 Z3247 127),(R Z5039 u78 78)⟩,⟨(R u7 Z1148 7),(R u126 Z2380 126),Z3776,Z5403⟩,⟨(R (R Z1497 u94 94) u125 125),Z2657,(R Z4821 u76 76),(R Z5636 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5758,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u127 Z1595 127),(R u84 Z2705 84),(R Z4865 u76 76)⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z7757 u28 28),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,(R Z1919 u69 69),(R u57 Z2939 57),(R Z4970 u78 78)⟩,⟨(R u84 Z1007 84),Z2145,Z3388,(R Z5238 u96 96)⟩,⟨(R u84 Z1221 84),(R (R Z2475 u46 46) u64 64),Z3862,(R Z5510 u96 96)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),Z5802,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72)⟩,(R u65 Z1700 65),(R Z2769 u125 125),(R Z4891 u76 76)⟩,⟨Z764,Z1974,(R u126 (R u121 Z2997 121) 126),(R (R Z4988 u78 78) u96 96)⟩,⟨Z1054,(R Z2238 u108 108),Z3547,Z5304⟩,⟨Z1317,(R u121 Z2541 121),(R (R Z4737 u76 76) u78 78),Z5579⟩⟩,⟨⟨⟨Z440,(R Z7198 u108 108),Z440,Z440⟩,(R u100 Z1750 100),Z2837,(R Z4931 u78 78)⟩,⟨Z859,(R u71 Z2023 71),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5023 u78 78)⟩,⟨Z1105,Z2323,Z3712,(R Z5349 u96 96)⟩,⟨Z1392,Z2607,(R Z4784 u76 76),(R Z5620 u96 96)⟩⟩,⟨⟨⟨(R (R Z543 u67 67) u76 76),(R Z7508 u108 108),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,(R u100 (R u68 Z1851 68) 100),Z2874,(R Z4949 u78 78)⟩,⟨Z935,(R u57 Z2086 57),(R u127 (R Z3259 u125 125) 127),(R Z5044 u78 78)⟩,⟨(R u71 Z1165 71),(R u126 Z2391 126),Z3800,(R Z5432 u96 96)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z2662,(R (R Z4829 u76 76) u96 96),(R Z5641 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5648 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u62 (R u30 Z1516 30) 62),Z2667,(R (R Z4834 u76 76) u96 96)⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z7628 u108 108),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,Z1871,(R (R Z2900 u54 54) u64 64),(R Z4956 u78 78)⟩,⟨(R u84 Z948 84),(R u121 Z2112 121),(R u127 (R u126 Z3292 126) 127),(R Z5052 u78 78)⟩,⟨(R u71 Z1174 71),Z2429,Z3827,(R Z5438 u96 96)⟩⟩,⟨⟨⟨Z268,Z5772,Z268,Z268⟩,(R (R Z1631 u28 28) u64 64),(R u100 (R u84 Z2712 84) 100),(R Z4872 u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z7768 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1924,(R u121 Z2951 121),(R Z4975 u78 78)⟩,⟨(R u84 (R u68 Z1012 68) 84),(R Z2183 u108 108),Z3491,(R Z5243 u96 96)⟩,⟨(R u121 Z1265 121),(R Z2503 u108 108),Z3875,(R Z5515 u96 96)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5823,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1712,(R u126 Z2806 126),(R Z4899 u76 76)⟩,⟨(R (R (R (R Z805 u72 72) u76 76) u78 78) u96 96),(R u7 Z1986 7),(R u57 Z3022 57),(R Z5008 u78 78)⟩,⟨(R Z1072 u69 69),Z2245,Z3619,(R Z5327 u96 96)⟩,⟨Z1341,(R u121 Z2550 121),(R (R Z4744 u76 76) u78 78),(R Z5606 u96 96)⟩⟩,⟨⟨⟨Z459,(R Z7288 u108 108),Z459,Z459⟩,Z1782,(R u127 Z2856 127),(R Z4937 u78 78)⟩,⟨(R u84 Z892 84),(R Z2055 u36 36),(R Z3121 u108 108),(R Z5030 u78 78)⟩,⟨(R Z1126 u94 94),Z2336,Z3737,Z5375⟩,⟨(R (R Z1443 u76 76) u96 96),Z2613,(R Z4792 u76 76),(R Z5628 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5720,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1553,(R (R Z2691 u20 20) u36 36),(R Z4855 u76 76)⟩,⟨⟨Z637,(R Z7683 u108 108),Z637,Z637⟩,Z1900,Z2921,(R Z4961 u78 78)⟩,⟨(R u84 Z998 84),(R u121 Z2121 121),Z3319,Z5199⟩,⟨Z1202,(R u127 Z2437 127),Z3833,Z5468⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z5781,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,(R u1 Z1672 1),(R (R Z2741 u54 54) u61 61),(R Z4883 u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z7838 u108 108),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1957,(R u121 Z2957 121),(R (R Z4981 u78 78) u96 96)⟩,⟨(R u84 (R u68 Z1016 68) 84),(R Z2188 u108 108),Z3505,Z5273⟩,⟨(R u121 Z1274 121),Z2507,(R Z4445 u96 96),Z5547⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z6978 u108 108),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1734 u36 36),(R u126 Z2813 126),(R Z4923 u78 78)⟩,⟨(R u1 Z823 1),(R u71 Z2012 71),(R u127 (R u121 Z3056 121) 127),(R Z5014 u78 78)⟩,⟨Z1077,Z2252,Z3649,(R Z5342 u96 96)⟩,⟨(R Z1365 u28 28),Z2576,(R (R Z4748 u76 76) u78 78),(R Z5612 u96 96)⟩⟩,⟨⟨⟨(R (R Z490 u66 66) u76 76),Z7421,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,(R u100 Z1793 100),(R u127 Z2860 127),(R Z4942 u78 78)⟩,⟨Z899,(R u100 Z2062 100),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z5036 u78 78)⟩,⟨(R u7 Z1135 7),(R Z2346 u125 125),Z3760,Z5387⟩,⟨Z1485,Z2635,(R Z4809 u76 76),(R Z5633 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5755,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1591,(R u84 Z2701 84),(R Z4862 u76 76)⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R (R Z7744 u28 28) u108 108),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,Z1908,Z2928,(R (R Z4966 u78 78) u96 96)⟩,⟨(R u84 (R u68 Z1004 68) 84),(R u121 Z2128 121),Z3373,(R Z5222 u96 96)⟩,⟨(R u84 Z1209 84),(R u127 Z2444 127),Z3859,Z5478⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5798,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u65 Z1694 65),Z2761,(R Z4887 u76 76)⟩,⟨(R u71 Z749 71),Z1971,(R (R u121 Z2964 121) u125 125),(R (R Z4985 u78 78) u96 96)⟩,⟨Z1050,Z2233,Z3525,Z5296⟩,⟨(R u121 Z1280 121),(R u57 Z2524 57),(R (R Z4734 u76 76) u78 78),Z5573⟩⟩,⟨⟨⟨(R u65 Z430 65),(R (R Z7133 u28 28) u108 108),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1743,Z2821,(R Z4928 u78 78)⟩,⟨(R u65 Z849 65),(R u71 Z2019 71),(R u121 Z3060 121),(R Z5018 u78 78)⟩,⟨(R u30 Z1087 30),Z2261,Z3691,(R Z5346 u96 96)⟩,⟨Z1389,(R (R Z2586 u54 54) u58 58),(R Z4775 u76 76),(R Z5617 u96 96)⟩⟩,⟨⟨⟨Z535,(R Z7464 u108 108),Z535,Z535⟩,(R Z1817 u67 67),(R u127 Z2866 127),(R Z4946 u78 78)⟩,⟨Z908,(R u100 Z2073 100),(R u127 Z3255 127),(R Z5040 u78 78)⟩,⟨(R u71 Z1158 71),(R u126 Z2382 126),Z3780,Z5409⟩,⟨(R (R Z1498 u94 94) u125 125),Z2658,(R Z4822 u76 76),(R Z5638 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5759,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u127 Z1597 127),(R u84 Z2707 84),(R Z4866 u76 76)⟩,⟨⟨(R u30 Z666 30),(R (R Z7759 u28 28) u108 108),(R u30 Z666 30),(R u30 Z666 30)⟩,(R Z1920 u69 69),(R u57 Z2940 57),(R Z4971 u78 78)⟩,⟨(R u84 (R u68 Z1008 68) 84),(R (R Z2157 u46 46) u58 58),Z3436,(R Z5239 u96 96)⟩,⟨Z1235,(R (R Z2477 u46 46) u64 64),Z3863,(R Z5511 u96 96)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5803,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1701 65),(R Z2770 u125 125),(R Z4892 u76 76)⟩,⟨Z770,Z1975,(R u126 (R u121 Z2998 121) 126),(R (R Z4989 u78 78) u96 96)⟩,⟨Z1056,(R Z2239 u108 108),Z3550,(R Z5314 u96 96)⟩,⟨(R Z1336 u94 94),(R u121 Z2542 121),(R (R (R Z4738 u76 76) u78 78) u96 96),(R Z5602 u96 96)⟩⟩,⟨⟨⟨Z441,Z7200,Z441,Z441⟩,(R u100 Z1752 100),Z2838,(R Z4932 u78 78)⟩,⟨Z864,Z2030,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5024 u78 78)⟩,⟨Z1109,Z2325,Z3713,(R Z5350 u96 96)⟩,⟨Z1393,Z2608,(R Z4785 u76 76),(R Z5621 u96 96)⟩⟩,⟨⟨⟨(R (R Z544 u67 67) u76 76),(R Z7518 u108 108),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,(R u100 (R u68 Z1854 68) 100),Z2878,(R Z4950 u78 78)⟩,⟨(R Z938 u20 20),(R u57 Z2089 57),(R u127 (R Z3260 u125 125) 127),(R Z5045 u78 78)⟩,⟨(R u71 Z1167 71),(R Z2396 u78 78),Z3803,(R Z5433 u96 96)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z2663,(R (R Z4830 u76 76) u96 96),(R Z5643 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5650 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u62 (R u30 Z1518 30) 62),Z2668,(R (R Z4835 u76 76) u96 96)⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z7639 u108 108),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,Z1879,(R (R Z2904 u54 54) u64 64),(R Z4957 u78 78)⟩,⟨(R u84 Z952 84),(R u121 Z2115 121),(R u127 (R u126 Z3293 126) 127),(R Z5054 u78 78)⟩,⟨(R u71 Z1175 71),(R u127 Z2430 127),Z3828,(R Z5439 u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z294 u66 66) u69 69) u72 72) u78 78),Z5774,(R (R (R (R Z294 u66 66) u69 69) u72 72) u78 78),(R (R (R (R Z294 u66 66) u69 69) u72 72) u78 78)⟩,Z1659,Z2719,(R Z4873 u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z7792 u108 108),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1925,(R u121 Z2953 121),(R Z4976 u78 78)⟩,⟨(R u84 (R u68 Z1013 68) 84),(R Z2185 u108 108),Z3495,(R Z5244 u96 96)⟩,⟨(R u121 Z1268 121),Z2504,Z3881,(R Z5517 u96 96)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5825,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1729,(R u126 Z2807 126),(R Z4901 u76 76)⟩,⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u96 96),(R u7 Z1990 7),(R u57 Z3034 57),(R Z5009 u78 78)⟩,⟨(R Z1073 u69 69),Z2246,Z3620,Z5330⟩,⟨Z1355,(R u121 Z2551 121),(R (R Z4745 u76 76) u78 78),(R Z5608 u96 96)⟩⟩,⟨⟨⟨Z476,(R (R Z7358 u28 28) u108 108),Z476,Z476⟩,(R Z1787 u36 36),Z2857,(R Z4938 u78 78)⟩,⟨(R u84 Z894 84),(R u100 Z2057 100),(R u126 Z3201 126),(R Z5031 u78 78)⟩,⟨(R Z1127 u94 94),(R Z2342 u125 125),Z3738,Z5377⟩,⟨Z1447,Z2619,(R Z4794 u76 76),(R Z5629 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z5721,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1554,(R u100 Z2695 100),(R Z4857 u76 76)⟩,⟨⟨Z638,(R (R Z7693 u28 28) u108 108),Z638,Z638⟩,Z1902,Z2925,(R Z4962 u78 78)⟩,⟨(R u84 (R u68 Z999 68) 84),(R u121 Z2123 121),Z3326,Z5203⟩,⟨(R Z1203 u20 20),(R u127 Z2439 127),Z3835,Z5469⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5786,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u1 Z1674 1),(R (R Z2744 u54 54) u61 61),(R Z4884 u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z7844 u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1963,(R u121 Z2961 121),(R (R Z4982 u78 78) u96 96)⟩,⟨(R u84 Z1018 84),Z2189,Z3506,Z5278⟩,⟨(R u121 Z1276 121),(R u57 Z2509 57),(R Z4447 u96 96),Z5555⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z6988 u108 108),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u100 Z1739 100),(R u126 Z2815 126),(R (R Z4924 u78 78) u96 96)⟩,⟨(R u65 Z843 65),(R u71 Z2013 71),(R u127 (R u121 Z3057 121) 127),(R Z5015 u78 78)⟩,⟨(R u30 Z1078 30),Z2254,Z3651,(R Z5343 u96 96)⟩,⟨Z1368,(R (R Z2581 u54 54) u58 58),(R (R Z4749 u76 76) u78 78),(R Z5613 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z492 u66 66) u76 76) u78 78),(R (R Z7449 u28 28) u108 108),(R (R (R Z492 u66 66) u76 76) u78 78),(R (R (R Z492 u66 66) u76 76) u78 78)⟩,(R u100 Z1794 100),(R u127 Z2862 127),(R Z4943 u78 78)⟩,⟨(R u84 Z901 84),(R u100 Z2067 100),(R u127 Z3245 127),(R Z5037 u78 78)⟩,⟨(R u7 Z1143 7),(R Z2347 u125 125),Z3762,Z5392⟩,⟨(R (R Z1495 u94 94) u125 125),Z2637,(R (R Z4813 u76 76) u96 96),(R Z5634 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u127 Z1592 127),(R u100 (R u84 Z2702 84) 100),(R Z4863 u76 76)⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z7750 u28 28) u108 108),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1909,Z2929,(R Z4968 u78 78)⟩,⟨(R u84 Z1005 84),Z2131,Z3382,(R Z5236 u96 96)⟩,⟨Z1212,(R u127 Z2446 127),Z3860,Z5489⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5799,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1695 65),(R Z2766 u125 125),(R Z4889 u76 76)⟩,⟨(R u71 Z751 71),Z1972,(R u126 (R u121 Z2992 121) 126),(R (R Z4986 u78 78) u96 96)⟩,⟨Z1051,(R Z2236 u108 108),Z3545,Z5298⟩,⟨Z1288,(R u121 Z2535 121),(R (R Z4735 u76 76) u78 78),Z5574⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z7135 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1746,Z2825,(R Z4929 u78 78)⟩,⟨(R u65 Z854 65),(R u71 Z2021 71),Z3071,(R Z5019 u78 78)⟩,⟨Z1088,(R (R Z2316 u46 46) u61 61),Z3708,(R Z5347 u96 96)⟩,⟨Z1390,Z2589,(R Z4777 u76 76),(R Z5618 u96 96)⟩⟩,⟨⟨⟨(R (R Z540 u67 67) u76 76),(R Z7475 u108 108),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,(R u100 Z1845 100),(R u127 Z2868 127),(R Z4947 u78 78)⟩,⟨(R Z915 u66 66),(R Z2080 u72 72),(R u127 Z3256 127),(R Z5042 u78 78)⟩,⟨(R u71 Z1161 71),(R u126 Z2386 126),Z3782,(R Z5418 u96 96)⟩,⟨(R Z1499 u125 125),Z2660,(R (R Z4827 u76 76) u96 96),(R Z5639 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5768,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u127 Z1598 127),(R u100 (R u84 Z2708 84) 100),(R Z4869 u76 76)⟩,⟨⟨Z705,(R (R Z7763 u28 28) u108 108),Z705,Z705⟩,(R Z1921 u69 69),(R u57 Z2945 57),(R Z4972 u78 78)⟩,⟨(R u84 Z1009 84),(R (R Z2159 u46 46) u58 58),Z3437,(R Z5240 u96 96)⟩,⟨(R u57 Z1239 57),(R (R Z2480 u46 46) u64 64),Z3864,(R Z5512 u96 96)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5804,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1703 65),(R Z2771 u125 125),(R Z4894 u76 76)⟩,⟨Z771,Z1976,Z3018,(R Z5003 u78 78)⟩,⟨Z1058,(R Z2240 u108 108),Z3572,Z5317⟩,⟨(R Z1337 u94 94),(R u121 Z2544 121),(R (R Z4740 u76 76) u78 78),(R Z5603 u96 96)⟩⟩,⟨⟨⟨Z452,Z7225,Z452,Z452⟩,Z1755,Z2848,(R Z4933 u78 78)⟩,⟨(R Z885 u20 20),Z2044,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z5025 u78 78)⟩,⟨Z1114,Z2330,Z3716,Z5368⟩,⟨(R u84 Z1422 84),Z2610,(R (R Z4786 u76 76) u96 96),(R Z5622 u96 96)⟩⟩,⟨⟨⟨(R Z545 u67 67),(R (R Z7527 u28 28) u108 108),(R Z545 u67 67),(R Z545 u67 67)⟩,(R u100 (R u68 Z1860 68) 100),Z2884,(R Z4952 u78 78)⟩,⟨(R Z940 u20 20),(R u57 Z2095 57),(R u127 (R Z3261 u125 125) 127),(R Z5047 u78 78)⟩,⟨(R u71 Z1169 71),Z2401,Z3805,(R Z5434 u96 96)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z2664,(R (R Z4831 u76 76) u96 96),(R Z5644 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z5708,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u62 (R u30 Z1519 30) 62),Z2671,(R (R Z4836 u76 76) u96 96)⟩,⟨⟨Z599,(R (R Z7648 u28 28) u108 108),Z599,Z599⟩,Z1893,Z2912,(R Z4959 u78 78)⟩,⟨(R Z969 u67 67),(R u121 Z2117 121),(R u126 Z3301 126),Z5194⟩,⟨Z1182,(R u127 Z2433 127),Z3829,(R Z5440 u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z295 u66 66) u69 69) u72 72) u78 78),Z5776,(R (R (R (R Z295 u66 66) u69 69) u72 72) u78 78),(R (R (R (R Z295 u66 66) u69 69) u72 72) u78 78)⟩,(R u1 Z1663 1),Z2735,(R Z4874 u76 76)⟩,⟨⟨(R u71 Z739 71),(R Z7813 u108 108),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1928,(R u121 Z2955 121),(R Z4977 u78 78)⟩,⟨(R u84 Z1014 84),(R Z2186 u108 108),Z3500,(R Z5245 u96 96)⟩,⟨(R u121 Z1270 121),(R Z2505 u108 108),(R Z4103 u78 78),(R Z5518 u96 96)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5829,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1731,(R u126 Z2809 126),(R Z4921 u78 78)⟩,⟨(R u1 Z814 1),(R u7 Z1996 7),(R u127 (R u121 Z3045 121) 127),(R Z5010 u78 78)⟩,⟨(R Z1075 u69 69),Z2248,Z3635,Z5331⟩,⟨Z1358,Z2556,(R (R Z4746 u76 76) u78 78),(R Z5610 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z487 u66 66) u76 76) u78 78),(R Z7407 u108 108),(R (R (R Z487 u66 66) u76 76) u78 78),(R (R (R Z487 u66 66) u76 76) u78 78)⟩,(R Z1788 u36 36),Z2858,(R (R Z4939 u78 78) u96 96)⟩,⟨Z895,Z2059,(R u126 Z3202 126),(R Z5032 u78 78)⟩,⟨(R Z1128 u94 94),(R Z2344 u125 125),Z3756,Z5379⟩,⟨Z1461,Z2632,(R Z4796 u76 76),(R Z5630 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5722,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1565,(R u84 Z2696 84),(R Z4859 u76 76)⟩,⟨⟨Z641,(R Z7728 u108 108),Z641,Z641⟩,Z1903,Z2926,(R Z4963 u78 78)⟩,⟨(R u84 Z1001 84),(R u121 Z2125 121),Z3335,Z5205⟩,⟨(R Z1204 u20 20),(R u127 Z2441 127),Z3854,Z5476⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5794,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u1 Z1675 1),Z2757,(R Z4885 u76 76)⟩,⟨(R u71 Z746 71),Z1965,(R u121 Z2962 121),(R (R Z4983 u78 78) u96 96)⟩,⟨Z1023,Z2212,Z3519,Z5281⟩,⟨(R u121 Z1277 121),(R u57 Z2512 57),(R Z4449 u96 96),Z5556⟩⟩,⟨⟨⟨(R u65 Z427 65),(R (R Z6997 u28 28) u108 108),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u100 Z1740 100),(R u126 Z2816 126),(R Z4926 u78 78)⟩,⟨(R u65 Z845 65),(R u71 Z2016 71),(R u121 Z3058 121),(R Z5016 u78 78)⟩,⟨Z1079,Z2255,Z3663,(R Z5344 u96 96)⟩,⟨Z1373,(R (R Z2582 u54 54) u58 58),(R (R Z4771 u76 76) u96 96),(R Z5614 u96 96)⟩⟩,⟨⟨⟨Z503,(R Z7451 u28 28),Z503,Z503⟩,(R u100 Z1797 100),Z2863,(R Z4944 u78 78)⟩,⟨(R u84 Z903 84),(R u100 Z2068 100),(R u127 Z3246 127),(R Z5038 u78 78)⟩,⟨(R u7 Z1146 7),(R u126 Z2377 126),Z3763,Z5394⟩,⟨(R (R Z1496 u94 94) u125 125),Z2652,(R Z4816 u76 76),(R Z5635 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5757,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u127 Z1594 127),(R u100 Z2704 100),(R Z4864 u76 76)⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R (R Z7755 u28 28) u108 108),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,Z1914,Z2930,(R Z4969 u78 78)⟩,⟨(R u84 (R u68 Z1006 68) 84),Z2136,Z3384,(R Z5237 u96 96)⟩,⟨(R u84 Z1215 84),Z2449,Z3861,Z5495⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5800,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1698 65),(R Z2767 u125 125),(R Z4890 u76 76)⟩,⟨Z758,Z1973,(R u126 (R u121 Z2996 121) 126),(R (R Z4987 u78 78) u96 96)⟩,⟨Z1053,(R Z2237 u108 108),Z3546,Z5300⟩,⟨(R u30 Z1293 30),(R u121 Z2538 121),(R (R Z4736 u76 76) u78 78),Z5575⟩⟩,⟨⟨⟨Z436,(R Z7168 u108 108),Z436,Z436⟩,(R u100 Z1749 100),Z2826,(R Z4930 u78 78)⟩,⟨(R u65 Z856 65),(R u71 Z2022 71),(R (R Z3092 u58 58) u64 64),(R Z5022 u78 78)⟩,⟨(R u30 Z1093 30),(R (R Z2318 u46 46) u61 61),Z3710,(R Z5348 u96 96)⟩,⟨Z1391,Z2605,(R Z4782 u76 76),(R Z5619 u96 96)⟩⟩,⟨⟨⟨(R (R Z541 u67 67) u76 76),(R Z7484 u108 108),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,(R u100 (R u68 Z1848 68) 100),(R u127 Z2869 127),(R Z4948 u78 78)⟩,⟨Z932,Z2083,(R u127 (R Z3258 u125 125) 127),(R Z5043 u78 78)⟩,⟨(R u71 Z1163 71),(R u126 Z2388 126),Z3789,Z5422⟩,⟨(R u62 (R u30 Z1504 30) 62),Z2661,(R (R Z4828 u76 76) u96 96),(R Z5640 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5769,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1600 u96 96),(R u84 Z2710 84),(R Z4870 u76 76)⟩,⟨⟨(R u7 Z719 7),(R (R Z7764 u28 28) u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1922 u69 69),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4973 u78 78)⟩,⟨(R u84 (R u68 Z1010 68) 84),(R (R Z2162 u46 46) u58 58),Z3447,(R Z5241 u96 96)⟩,⟨(R u57 Z1242 57),(R Z2501 u108 108),Z3866,(R Z5513 u96 96)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5808,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1704 65),(R u126 Z2800 126),(R Z4895 u76 76)⟩,⟨Z774,(R u7 Z1981 7),(R u57 Z3020 57),(R Z5006 u78 78)⟩,⟨Z1067,Z2241,Z3611,Z5318⟩,⟨(R Z1339 u94 94),(R u121 Z2547 121),(R (R Z4741 u76 76) u78 78),(R Z5604 u96 96)⟩⟩,⟨⟨⟨Z453,(R (R Z7253 u28 28) u108 108),Z453,Z453⟩,(R Z1763 u66 66),(R u127 Z2853 127),(R Z4934 u78 78)⟩,⟨(R Z886 u20 20),Z2046,(R Z3118 u108 108),(R Z5026 u78 78)⟩,⟨(R Z1123 u94 94),Z2332,Z3719,Z5370⟩,⟨(R u84 Z1429 84),Z2611,(R Z4789 u76 76),(R Z5623 u96 96)⟩⟩,⟨⟨⟨(R Z569 u28 28),(R Z7562 u108 108),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u100 (R u68 Z1863 68) 100),Z2888,(R (R Z4953 u78 78) u96 96)⟩,⟨(R u84 Z945 84),(R u57 Z2097 57),(R u127 (R Z3263 u125 125) 127),(R Z5048 u78 78)⟩,⟨(R u71 Z1171 71),Z2402,Z3806,(R Z5436 u96 96)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z2665,(R (R Z4832 u76 76) u96 96),(R Z5645 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16990 ok16990)
