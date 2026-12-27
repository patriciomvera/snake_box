import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s44681 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277079) (lf 7231790286609372577804) (lf 90117)) (node (lf 11611185315) (lf 125351842578443) (lf 11611185315) (lf 11611185315)) (node (lf 1663171) (lf 100064014762038) (lf 1663171) (lf 1663171)) (node (lf 122610245099679) (lf 1130507969470382092) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 9887652997285959254020) (lf 3547567) (lf 7674755343157132083220) (lf 9887652997285959254020)) (node (lf 8633859947400709554314) (lf 9150593952646429409308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 9150611986836148224064) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 1130517866014703642) (lf 16577781927) (lf 16577781927))) (node (node (lf 14295670933) (lf 3359091) (lf 7231952432688632627242) (lf 14295670933)) (node (lf 12282388627) (lf 9150620983040286703660) (lf 12282388627) (lf 12282388627)) (node (lf 1712335) (lf 9150548947436481200212) (lf 1712335) (lf 1712335)) (node (lf 131407344681134) (lf 1130514568553513002) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 103914386186381) (lf 112159514787898) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581241) (lf 9150639001836842729524) (lf 1581241) (lf 1581241)) (node (lf 16577716439) (lf 1035953266137808996) (lf 16577716439) (lf 16577716439)) (node (lf 1121531563521933496) (lf 1103509466953613406) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1597579) (lf 3178789) (lf 6125039685380314759180) (lf 1597579)) (node (lf 161631833481250) (lf 9329164400) (lf 161631833481250) (lf 161631833481250)) (node (lf 125907840311491) (lf 117655261069370) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101206689) (lf 1130494775867523092) (lf 15101206689) (lf 15101206689))) (node (node (lf 1187979) (lf 3178833) (lf 7010483408616565243930) (lf 1187979)) (node (lf 95119232770189) (lf 8486313016404165951532) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221763) (lf 954873079682203720) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608659657) (lf 1103496268653133856) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 963870386419851410) (lf 774704907143184412) (lf 8781695115361749106744) (lf 963870386419851410)) (node (lf 34638441930791) (lf 819754095744565300) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192777) (lf 9150639019429028773972) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 1130517867491098672) (lf 974899) (lf 974899))) (node (node (lf 12819095707) (lf 1116998270033264704) (lf 12819095707) (lf 12819095707)) (node (lf 864795044384964764) (lf 7527136373262611120182) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16711950537) (lf 128651317084266) (lf 16711950537) (lf 16711950537)) (node (lf 69826438225983) (lf 8190984947447971807240) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 9463472261) (lf 3522861) (lf 7010591487311040937996) (lf 9463472261)) (node (lf 12416589991) (lf 7896026204447548293148) (lf 12416589991) (lf 12416589991)) (node (lf 15503909071) (lf 126452293746746) (lf 15503909071) (lf 15503909071)) (node (lf 15504007331) (lf 1130491477466808342) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879456905) (lf 3440987) (lf 7674584212968361459744) (lf 11879456905)) (node (lf 16040452267) (lf 981879282807029804) (lf 16040452267) (lf 16040452267)) (node (lf 44535388872717) (lf 8634103157169387765832) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 1130514568150859812) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1515669) (lf 1008900883859898412) (lf 1515669) (lf 1515669)) (node (lf 105015642742935) (lf 864790092957876276) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008921229322190992) (lf 9150621006130030886998) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056371) (lf 1103512762938409016) (lf 2056371) (lf 2056371))) (node (node (lf 12953329823) (lf 112157702848523) (lf 12953329823) (lf 12953329823)) (node (lf 105565935485086) (lf 9150503894947532996662) (lf 105565935485086) (lf 105565935485086)) (node (lf 9224371956933029675210) (lf 1103475376321282056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 7674566185375712411656) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122437) (lf 3211577) (lf 6051252713483388846100) (lf 1122437)) (node (lf 828759099600830600) (lf 864776898818342940) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399365) (lf 9150539929242110165056) (lf 14027399365) (lf 14027399365)) (node (lf 9003074083391570215076) (lf 1103509462121775126) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14161207443) (lf 3228009) (lf 8191183121224739258404) (lf 14161207443)) (node (lf 12953460909) (lf 963864886713696300) (lf 12953460909) (lf 12953460909)) (node (lf 121509793800333) (lf 9150539935839179931724) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574827) (lf 1103489671985922086) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 120407060603027) (lf 98965375549492) (lf 120407060603027) (lf 120407060603027)) (node (lf 1405189058732695606) (lf 981883682330198068) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 186922681647124) (lf 1117012562409291866) (lf 186922681647124) (lf 186922681647124)) (node (lf 8523800631) (lf 1103509465208782916) (lf 8523800631) (lf 8523800631))) (node (node (lf 11208532131) (lf 1008926169741606923) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389089) (lf 8634085132875273601078) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826911) (lf 1130531058946473992) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 7453367386077380771848) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3195163) (lf 8559955859918876213260) (lf 155659)) (node (lf 125906229436579) (lf 126451354222603) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235375299) (lf 1008911876090232890) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926708908190) (lf 1130517865075179532) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 112710479126669) (lf 3408201) (lf 8191048005539336503318) (lf 112710479126669)) (node (lf 1417261) (lf 9150611967044938924060) (lf 1417261) (lf 1417261)) (node (lf 50032947060803) (lf 1053947873438023744) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500755045) (lf 1103472079396962336) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 152835740327954) (lf 3506547) (lf 7674674293757002055728) (lf 152835740327954)) (node (lf 31339638464533) (lf 1053936879261270060) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966972619) (lf 1008922872280514644) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913489) (lf 1130525563669954602) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 103914386137229) (lf 123154631229498) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576050203) (lf 1116991672091082804) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761493) (lf 9150639028225121796196) (lf 1761493) (lf 1761493)) (node (lf 2056413) (lf 1103512766159634536) (lf 2056413) (lf 2056413)))) (node (node (node (lf 873787397950750852) (lf 3260711) (lf 7674566187574735667212) (lf 873787397950750852)) (node (lf 11745419427) (lf 7084324429206577840156) (lf 11745419427) (lf 11745419427)) (node (lf 125907840311429) (lf 119854284357690) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 1130504671472320532) (lf 7181475939) (lf 7181475939))) (node (node (lf 1302667) (lf 3342673) (lf 6789149501329412243482) (lf 1302667)) (node (lf 6936768500368374268044) (lf 810742499382820908) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129206509461699) (lf 8265105225299742343240) (lf 129206509461699) (lf 129206509461699)) (node (lf 15638257865) (lf 1130531060557086752) (lf 15638257865) (lf 15638257865))) (node (node (lf 1237141) (lf 1035913685531148316) (lf 1237141) (lf 1237141)) (node (lf 34638307680279) (lf 1008905279020417076) (lf 34638307680279) (lf 34638307680279)) (node (lf 12396716473473078771784) (lf 1117009264277127252) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1666396739890462770) (lf 1130531061630828592) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14966841503) (lf 1008916274136809483) (lf 14966841503) (lf 14966841503)) (node (lf 69823350956087) (lf 8265006136212335362102) (lf 69823350956087) (lf 69823350956087)) (node (lf 1117015867253227720) (lf 1130480481410842632) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1040481) (lf 8559955857719852957704) (lf 1040481) (lf 1040481)))) (node (node (node (lf 10000375941) (lf 3260721) (lf 8191183108030599725068) (lf 10000375941)) (node (lf 15637880999) (lf 9150404801462079504412) (lf 15637880999) (lf 15637880999)) (node (lf 126458200178888) (lf 136347495825466) (lf 126458200178888) (lf 126458200178888)) (node (lf 57731139018789) (lf 1130494776001740822) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14027202705) (lf 3318163) (lf 7010591498306157215776) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 8486367059599694495788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1495239061920055308) (lf 8634112164368642523208) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9224444023324234301610) (lf 1130525563267301412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1515657) (lf 94565516541963) (lf 1515657) (lf 1515657)) (node (lf 9076653869361651925158) (lf 9150485879449511854132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167571) (lf 117656200806486) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 1130514569895690302) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 106113677893777) (lf 963886874261880843) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356228145) (lf 954863184077553718) (lf 35738356228145) (lf 35738356228145)) (node (lf 9224371956382669815962) (lf 1103483072902791176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 7231862342004387381256) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646729) (lf 3359035) (lf 7231844334202947633172) (lf 1646729)) (node (lf 1044936280432230536) (lf 9150503880653881835548) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1712329) (lf 9150548936441364922432) (lf 1712329) (lf 1712329)) (node (lf 61029808365607) (lf 1103469879971020826) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1220629) (lf 3391851) (lf 8191120071929467584550) (lf 1220629)) (node (lf 864788446912544912) (lf 9150566939844758159404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707800064226900869260) (lf 9150593979034708475980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324327) (lf 1103503965637296166) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 981870491076804746) (lf 864791188308672523) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 136901614297269) (lf 9150593965840568942644) (lf 136901614297269) (lf 136901614297269)) (node (lf 9003002017000365523092) (lf 1026943867859796064) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 1130517869235929162) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476983971) (lf 1117012563684425818) (lf 11476983971) (lf 11476983971)) (node (lf 869299194305118368) (lf 8634103147273783115830) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 52232909938767) (lf 1130484879725854732) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162383) (lf 8560199052099731406856) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548899) (lf 3375389) (lf 6272568601973985820684) (lf 548899)) (node (lf 12148056197) (lf 128650377510923) (lf 12148056197) (lf 12148056197)) (node (lf 55530505183301) (lf 105561572507706) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338129) (lf 1103512759985618956) (lf 6510338129) (lf 6510338129))) (node (node (lf 112711552966797) (lf 3195211) (lf 8191120063133374562326) (lf 112711552966797)) (node (lf 26941055082509) (lf 9150638988642703196188) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979607107) (lf 105561572900928) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500755017) (lf 1130496975696117792) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1252047979033059346) (lf 3449251) (lf 7674728341350577111096) (lf 1252047979033059346)) (node (lf 1387139475112755220) (lf 7379517383576880857140) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16040845519) (lf 1026937270790029396) (lf 16040845519) (lf 16040845519)) (node (lf 62129856716849) (lf 1130534359763107882) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8117414157133615939724) (lf 7516667915) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1414164371814563866) (lf 981884780365168694) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1761481) (lf 1117018060370149476) (lf 1761481) (lf 1761481)) (node (lf 2007229) (lf 5682227753418909384712) (lf 2007229) (lf 2007229)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 6789140486433576091660) (lf 2483101701)) (node (lf 15503581351) (lf 774704905331245084) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 1035951066443415610) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181459523) (lf 1130514567077117972) (lf 7181459523) (lf 7181459523))) (node (node (lf 1695903) (lf 3473749) (lf 7010528444612839030810) (lf 1695903)) (node (lf 8707709974640019669132) (lf 8043600165833586163756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8634004080183119200394) (lf 8265123239698251857992) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117020816129425608) (lf 1130496975964553252) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12416376969) (lf 85771236130844) (lf 12416376969) (lf 12416376969)) (node (lf 101717107957927) (lf 7822284277342989189172) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573321) (lf 8634085150467459645526) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007251) (lf 1103489673193881656) (lf 2007251) (lf 2007251))) (node (node (lf 158333969637404) (lf 109960491827272) (lf 158333969637404) (lf 158333969637404)) (node (lf 1432213955031851066) (lf 864791191529979958) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 50033349713947) (lf 1130485978969063432) (lf 50033349713947) (lf 50033349713947)) (node (lf 991297) (lf 6789095448238279049224) (lf 991297) (lf 991297)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 7674728317161321299980) (lf 13221666949)) (node (lf 15637815461) (lf 981870486714007580) (lf 15637815461) (lf 15637815461)) (node (lf 44535120437257) (lf 900825486107148352) (lf 44535120437257) (lf 44535120437257)) (node (lf 1603336999258325028) (lf 1130504671606538262) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1812111379) (lf 3391845) (lf 8781478929385495396384) (lf 1812111379)) (node (lf 1369155863667154988) (lf 864785694911365164) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 112713566560397) (lf 1053952271484534856) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726093) (lf 1130534359360454692) (lf 15906726093) (lf 15906726093))) (node (node (lf 50029725442067) (lf 94567329153068) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076653868811560468630) (lf 9150539922645040398388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916739) (lf 1008926171754922074) (lf 14295916739) (lf 14295916739)) (node (lf 2007221) (lf 1130531062570352702) (lf 2007221) (lf 2007221))) (node (node (lf 15100813457) (lf 116555749425163) (lf 15100813457) (lf 15100813457)) (node (lf 4362592305) (lf 9150548930943806783542) (lf 4362592305) (lf 4362592305)) (node (lf 14832853149) (lf 1103489669972656136) (lf 14832853149) (lf 14832853149)) (node (lf 3178761) (lf 7674611221371986198536) (lf 3178761) (lf 3178761)))) (node (node (node (lf 352267) (lf 3506491) (lf 6789194534027151147028) (lf 352267)) (node (lf 58827831861283) (lf 8265105201110486532124) (lf 58827831861283) (lf 58827831861283)) (node (lf 1646729) (lf 9150566950839874437184) (lf 1646729) (lf 1646729)) (node (lf 16040927463) (lf 1103475377529241626) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182981046450943836164) (lf 3539307) (lf 7231952430489609371686) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 9150593961442522431532) (lf 3959873587) (lf 3959873587)) (node (lf 1695823) (lf 1035940071998275660) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541573198) (lf 1103512761730449446) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 18143888236557) (lf 1008906381418037302) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515703) (lf 1026919678603984948) (lf 1515703) (lf 1515703)) (node (lf 1540295949585891350) (lf 1035951068054077536) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16577781943) (lf 1130531063375659082) (lf 16577781943) (lf 16577781943))) (node (node (lf 15235113123) (lf 1026943869671735392) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 8634112154473037873206) (lf 1597507) (lf 1597507)) (node (lf 12913153249393756520526) (lf 1103472078054785036) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3293455) (lf 5682263784414951669772) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 6789095450437302304780) (lf 1335429)) (node (lf 125905692565637) (lf 128652189614186) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 1053954470104891450) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321425) (lf 1130488178797658132) (lf 15101321425) (lf 15101321425))) (node (node (lf 7527046286980976582794) (lf 3440973) (lf 7674728322658879438870) (lf 7527046286980976582794)) (node (lf 1351104630041640972) (lf 1116978477951549468) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291233317385788735498) (lf 8486421118188385828936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642313) (lf 1103486373048336416) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14429708439) (lf 3219847) (lf 7674755362948341383224) (lf 14429708439)) (node (lf 9002857884217955877012) (lf 8043600170231632674868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192783) (lf 1035944470044786772) (lf 62128917192783) (lf 62128917192783)) (node (lf 7583965233) (lf 1130507971886301232) (lf 7583965233) (lf 7583965233))) (node (node (lf 10805829783) (lf 918839882200645643) (lf 10805829783) (lf 10805829783)) (node (lf 12953559197) (lf 100063074795574) (lf 12953559197) (lf 12953559197)) (node (lf 1843413) (lf 1117019159479058534) (lf 1843413) (lf 1843413)) (node (lf 1126034063100707004) (lf 6789032397843495747592) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 8191102043237306908684) (lf 4630618117)) (node (lf 11879637157) (lf 819740897981153308) (lf 11879637157) (lf 11879637157)) (node (lf 15503843529) (lf 123153758814266) (lf 15503843529) (lf 15503843529)) (node (lf 15369789635) (lf 1130531059751780372) (lf 15369789635) (lf 15369789635))) (node (node (lf 10805715085) (lf 3424599) (lf 7231952423892539605018) (lf 10805715085)) (node (lf 12819243183) (lf 819749697698054188) (lf 12819243183) (lf 12819243183)) (node (lf 1679437) (lf 1008916275210747976) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098570) (lf 1130504672546062372) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12416458901) (lf 954857684640038923) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669479) (lf 8486367063997741006900) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085524113) (lf 1026938370301657174) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023635) (lf 1130517868027969592) (lf 2023635) (lf 2023635))) (node (node (lf 1297089473536073756) (lf 981896878281670732) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 106115691372703) (lf 9150485880549023481910) (lf 106115691372703) (lf 106115691372703)) (node (lf 121510733373595) (lf 1103472077786349576) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 6272613635771236352008) (lf 3162371) (lf 3162371)))) (node (node (node (lf 17716813828) (lf 3522869) (lf 6125012668180596998164) (lf 17716813828)) (node (lf 12416589961) (lf 8043645193033766928412) (lf 12416589961) (lf 12416589961)) (node (lf 1477224663142137864) (lf 8412634137495366893632) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 128108474179749) (lf 1130514567211335702) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12013707411) (lf 3539301) (lf 8191102056431446442020) (lf 12013707411)) (node (lf 1369155863667154988) (lf 9150539918246993887276) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 130306155323589) (lf 109959619412040) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 1103483074916057126) (lf 15906480301) (lf 15906480301))) (node (node (lf 10404368996933625331722) (lf 963869282075574283) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 66524816023607) (lf 963869283820683316) (lf 66524816023607) (lf 66524816023607)) (node (lf 14698569923) (lf 1035947769519194202) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 1130514570298343492) (lf 8121147479) (lf 8121147479))) (node (node (lf 2617548835) (lf 1008923970718318603) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421881) (lf 8634058111277509328950) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832804045) (lf 1130517864806744072) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 7674674271766769500168) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1400971) (lf 3244351) (lf 8191183112428646236180) (lf 1400971)) (node (lf 10994736881380117200906) (lf 8634058096983858167836) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15638012101) (lf 9150593972437638709312) (lf 15638012101) (lf 15638012101)) (node (lf 16040911075) (lf 1130504671874973722) (lf 16040911075) (lf 16040911075))) (node (node (lf 10537312389) (lf 3309935) (lf 8560118003799113007142) (lf 10537312389)) (node (lf 12282405043) (lf 9150611975841031946284) (lf 12282405043) (lf 12282405043)) (node (lf 6375989323) (lf 1117004865827897420) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994799) (lf 1130504672948715562) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88521223397525) (lf 100064014286859) (lf 88521223397525) (lf 88521223397525)) (node (lf 136902151184565) (lf 1035926877858742324) (lf 136902151184565) (lf 136902151184565)) (node (lf 2023639) (lf 1117015860944175200) (lf 2023639) (lf 2023639)) (node (lf 8121032761) (lf 1103509466014089296) (lf 8121032761) (lf 8121032761))) (node (node (lf 29140078338053) (lf 1117015860944044043) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 1053942375879884854) (lf 1614019) (lf 1614019)) (node (lf 123710025195727) (lf 1130496974353940492) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 6272559594774731063308) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155653) (lf 3293463) (lf 7453151215494289850380) (lf 155653)) (node (lf 12148056227) (lf 1117018059967332363) (lf 12148056227) (lf 12148056227)) (node (lf 1728707) (lf 1116992771602710582) (lf 1728707) (lf 1728707)) (node (lf 1008928926708973774) (lf 1103489670241091596) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 9887797112474035109892) (lf 3178821) (lf 8560226080294565445652) (lf 9887797112474035109892)) (node (lf 1053937981860438154) (lf 1008892086894460956) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1663051) (lf 8634112159970596012096) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 1130525562596212762) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7822230220957683957892) (lf 3391859) (lf 8191183124523274141738) (lf 7822230220957683957892)) (node (lf 819754100241744018) (lf 1035922480751755308) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14966989007) (lf 963886876946251860) (lf 14966989007) (lf 14966989007)) (node (lf 131407076245678) (lf 1103496269324222506) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 88521223348365) (lf 116553870163979) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 1053941277307781172) (lf 16711688377) (lf 16711688377)) (node (lf 14967038103) (lf 9150621013826612281444) (lf 14967038103) (lf 14967038103)) (node (lf 2056427) (lf 1130531064717836382) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335443) (lf 3162407) (lf 6789122472035066576908) (lf 1335443)) (node (lf 161635054706722) (lf 136347898544139) (lf 161635054706722) (lf 161635054706722)) (node (lf 125907840344261) (lf 1117010363385823290) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714698912) (lf 1130496974890811412) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1302673) (lf 3244369) (lf 7231844337501482516506) (lf 1302673)) (node (lf 97318390243469) (lf 8633886968994110799916) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206375243971) (lf 9150539933640156676168) (lf 129206375243971) (lf 129206375243971)) (node (lf 15638257893) (lf 1130517866417356832) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805764245) (lf 85771235573788) (lf 8781695136252470034526) (lf 10805764245)) (node (lf 34638441930775) (lf 9150404814656219037748) (lf 34638441930775) (lf 34638441930775)) (node (lf 12396644407632502292552) (lf 1053958869493825620) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 811091) (lf 1103503966308384816) (lf 811091) (lf 811091))) (node (node (lf 14966579355) (lf 105561572507659) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 7822284278442500816950) (lf 1564735) (lf 1564735)) (node (lf 1843401) (lf 1117021358905032810) (lf 1843401) (lf 1843401)) (node (lf 14093884494345342271550) (lf 8559919828922833928200) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 7231952416195958210572) (lf 10000343173)) (node (lf 11879637129) (lf 8043600157037493141532) (lf 11879637129) (lf 11879637129)) (node (lf 117661570236610) (lf 128650377510970) (lf 117661570236610) (lf 117661570236610)) (node (lf 15772442819) (lf 1103472078725873686) (lf 15772442819) (lf 15772442819))) (node (node (lf 14026940553) (lf 3490139) (lf 6789149504627947126816) (lf 14026940553)) (node (lf 12819226791) (lf 1053936877918699564) (lf 12819226791) (lf 12819226791)) (node (lf 1495239061920104516) (lf 1026930673720262728) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411765419) (lf 1103496268921569316) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12416458889) (lf 1035922481624170540) (lf 12416458889) (lf 12416458889)) (node (lf 135802505322663) (lf 8265042163909842763828) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008921229322158224) (lf 1035945570495938646) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859795) (lf 1130534360702631992) (lf 1859795) (lf 1859795))) (node (node (lf 10805813393) (lf 1117004865827602443) (lf 10805813393) (lf 10805813393)) (node (lf 864796144030826654) (lf 918834387998048310) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956933029675162) (lf 1130496974085505032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3252619) (lf 8560009900915381501960) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1187977) (lf 3227961) (lf 6125039689778361270292) (lf 1187977)) (node (lf 1044936280432230564) (lf 7527172387765978988572) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1646789) (lf 954868682575216704) (lf 1646789) (lf 1646789)) (node (lf 9003074085041038983332) (lf 1130531059885998102) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013756563) (lf 3309929) (lf 8560118002699601379364) (lf 12013756563)) (node (lf 11879686289) (lf 8486484153190006341676) (lf 11879686289) (lf 11879686289)) (node (lf 130305886822541) (lf 963882478899740748) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929871) (lf 1130514568285077542) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 711654513434574986) (lf 1116991672963498036) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1405189058732695604) (lf 9150566944242804670516) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1531270608053633044) (lf 119855224062042) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798679) (lf 1103512763743715396) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476967587) (lf 1008926172627337306) (lf 11476967587) (lf 11476967587)) (node (lf 106115691323553) (lf 1008906379606097974) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034775) (lf 1103512759717183496) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260685) (lf 7674728314962298044424) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286731) (lf 3244315) (lf 8781316788803793485836) (lf 286731)) (node (lf 12148121765) (lf 126453166243942) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 1053947873035026490) (lf 1613893) (lf 1613893)) (node (lf 1008928926440472734) (lf 1103503963892465676) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 112711552868493) (lf 3457353) (lf 7231844335302459260950) (lf 112711552868493)) (node (lf 26941055131685) (lf 1026906485403975708) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979623499) (lf 9150639008433912496192) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731273498697) (lf 1130493677161185312) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 152837887811602) (lf 3252619) (lf 8191183127821809025072) (lf 152837887811602)) (node (lf 1387139475112869924) (lf 1116987273641852972) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913457) (lf 1103509463463952426) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6936696433977169445004) (lf 125351036928011) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 32439015923739) (lf 864791188308705334) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101255881) (lf 1053967665586847844) (lf 15101255881) (lf 15101255881)) (node (lf 2056381) (lf 1130534363923857512) (lf 2056381) (lf 2056381)))) (node (node (node (lf 1089541) (lf 3309863) (lf 8560009903114404757516) (lf 1089541)) (node (lf 12282290339) (lf 7895981168451274506268) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172896167502018) (lf 1117012562409111610) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778806339) (lf 1103486372243030036) (lf 6778806339) (lf 6778806339))) (node (node (lf 1433739) (lf 3375445) (lf 8191102050933888303130) (lf 1433739)) (node (lf 8707709976289488486564) (lf 819749694074175532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129207314800843) (lf 963880278936961096) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016101) (lf 1130534359092019232) (lf 16712016101) (lf 16712016101))) (node (node (lf 10805764233) (lf 1053928084040663068) (lf 10805764233) (lf 10805764233)) (node (lf 34638307581975) (lf 1053941275965210676) (lf 34638307581975) (lf 34638307581975)) (node (lf 12396716473473078755400) (lf 9150566962934502342742) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2023669) (lf 1103512762401538096) (lf 2023669) (lf 2023669))) (node (node (lf 8191210140627843104918) (lf 1026930672914726923) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705591) (lf 8412580088802280210486) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794139) (lf 1103463281693196296) (lf 1794139) (lf 1794139)) (node (lf 1040449) (lf 5903633718300100444168) (lf 1040449) (lf 1040449)))) (node (node (node (lf 11074117765) (lf 3309873) (lf 8560117989505461846028) (lf 11074117765)) (node (lf 15637733513) (lf 819740902544556060) (lf 15637733513) (lf 15637733513)) (node (lf 126458200178882) (lf 8456634426) (lf 126458200178882) (lf 126458200178882)) (node (lf 1603338648727339076) (lf 1130496975025029142) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 7674638256168252833928) (lf 3342687) (lf 7231952427191074488352) (lf 7674638256168252833928)) (node (lf 1450033) (lf 8633941012189639344172) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 1035937872975020104) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224435015574619766954) (lf 1103509463061299236) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 828750302433935496) (lf 1116987273641295883) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653869361651925142) (lf 918833287546896436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107603027) (lf 1117010363788755030) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 1130517868430622782) (lf 2040053) (lf 2040053))) (node (node (lf 123705863938193) (lf 1008922871206674443) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356228129) (lf 9150539923744552026166) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101305051) (lf 1130504670667014152) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 7674584199774221926408) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3391803) (lf 6789140490831622602772) (lf 1138699)) (node (lf 1044936280432214152) (lf 918820094346887196) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15638077641) (lf 8265123235300205346880) (lf 15638077641) (lf 15638077641)) (node (lf 65428391780391) (lf 1130491477735243802) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 46732801187861) (lf 3441003) (lf 6789194543922755797030) (lf 46732801187861)) (node (lf 1466419) (lf 981879285223211052) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 8486529206778466173004) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076833871) (lf 1130525563401519142) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 981871590588432522) (lf 864791193341919286) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953526455) (lf 1008905281033994292) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 1026943868799320160) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 1103503968053215306) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013854883) (lf 119855223881739) (lf 12013854883) (lf 12013854883)) (node (lf 869299194305052832) (lf 1026920778115612726) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 69825364451415) (lf 1130485979237498892) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211535) (lf 8781587002582412951560) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 9518817198302440800260) (lf 3490077) (lf 8191029985643268849676) (lf 9518817198302440800260)) (node (lf 15369412773) (lf 1117021358502264843) (lf 15369412773) (lf 15369412773)) (node (lf 55531042054213) (lf 1008916274136809530) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332689952801) (lf 1130534357749841932) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 6346382602072256233604) (lf 3244363) (lf 8191147084731138834454) (lf 6346382602072256233604)) (node (lf 11068262641749675245580) (lf 1053928083168247836) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99739700883462732043010058) (lf 1116998269160849472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642341) (lf 1130500274231050272) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12282159251) (lf 3473785) (lf 8191237175415384080440) (lf 12282159251)) (node (lf 99517816152213) (lf 7527091336166825705524) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 9150611997831264501844) (lf 1712209) (lf 1712209)) (node (lf 7584161873) (lf 1103483075587145776) (lf 7584161873) (lf 7584161873))) (node (node (lf 8117414155484147122316) (lf 9329049658) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1414162721943142426) (lf 1008906378532044854) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 2040023) (lf 1053968764158951526) (lf 2040023) (lf 2040023)) (node (lf 1941725) (lf 5903588682303826657288) (lf 1941725) (lf 1941725)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 7231862344203410636812) (lf 4630585349)) (node (lf 15503646887) (lf 774704906270769180) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172895966150788) (lf 1053965465221333050) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181459491) (lf 1130517865612050452) (lf 7181459491) (lf 7181459491))) (node (node (lf 1695919) (lf 3490133) (lf 8560054946807259938842) (lf 1695919)) (node (lf 8707709976289488437388) (lf 8264961094718503436332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8634058124478226456714) (lf 981894678385999944) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1925227) (lf 1103478676735262756) (lf 1925227) (lf 1925227))) (node (node (lf 1237129) (lf 900814488306286603) (lf 1237129) (lf 1237129)) (node (lf 105015777091751) (lf 7896071253637961613364) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 1008923971792142422) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007219) (lf 1103492971728814136) (lf 2007219) (lf 2007219))) (node (node (lf 158336117121052) (lf 1117002666804314123) (lf 158336117121052) (lf 158336117121052)) (node (lf 1432213955031851062) (lf 9150449851752004452406) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1558297154224275530) (lf 1130488177992351752) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 925793) (lf 7010456377123196321800) (lf 925793) (lf 925793)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 8560172032700990390284) (lf 13221798021)) (node (lf 12416491657) (lf 1053928081825677340) (lf 12416491657) (lf 12416491657)) (node (lf 57729259970569) (lf 9150485886046581620800) (lf 57729259970569) (lf 57729259970569)) (node (lf 1603338648727093284) (lf 1103486372377247766) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1812127763) (lf 3424613) (lf 7674728328156437577760) (lf 1812127763)) (node (lf 167133284016172) (lf 9150485875051465343020) (lf 167133284016172) (lf 167133284016172)) (node (lf 121509793849485) (lf 9150639012831959007304) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726061) (lf 1130496976098770982) (lf 15906726061) (lf 15906726061))) (node (node (lf 50031738724379) (lf 900818886352863243) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 954862085505450036) (lf 1515577) (lf 1515577)) (node (lf 14295916691) (lf 9150612001129799385178) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 1103512763341062206) (lf 2023543) (lf 2023543))) (node (node (lf 15101075617) (lf 116557561593940) (lf 15101075617) (lf 15101075617)) (node (lf 4362592289) (lf 963870384271835190) (lf 4362592289) (lf 4362592289)) (node (lf 15101305045) (lf 1103492968507588616) (lf 15101305045) (lf 15101305045)) (node (lf 3211529) (lf 8560054936911655288840) (lf 3211529) (lf 3211529)))) (node (node (node (lf 614411) (lf 3522875) (lf 7010591491709087449108) (lf 614411)) (node (lf 10994520700901422022666) (lf 8412679153700431380508) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15638012041) (lf 981890280339488832) (lf 15638012041) (lf 15638012041)) (node (lf 131407277777063) (lf 1130496975293464602) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10537312403) (lf 3162479) (lf 7453313359374526644262) (lf 10537312403)) (node (lf 3691405347) (lf 1008900882987483180) (lf 3691405347) (lf 3691405347)) (node (lf 5436465227) (lf 9150621000632472748108) (lf 5436465227) (lf 5436465227)) (node (lf 13503584177088541540430) (lf 1130534359494672422) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 15944730714125) (lf 1053942377691824182) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 9150611980239078457396) (lf 16711622839) (lf 16711622839)) (node (lf 1761491) (lf 1053965465624068192) (lf 1761491) (lf 1761491)) (node (lf 16577650871) (lf 1103512764146368586) (lf 16577650871) (lf 16577650871))) (node (node (lf 8338730055520019054755) (lf 1053965465221333003) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 1035927977370370102) (lf 5033730115) (lf 5033730115)) (node (lf 12913288357932669026382) (lf 1130493675819008012) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3326223) (lf 5903624713299868942348) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 7010456379322219577356) (lf 1597573)) (node (lf 8412526040113556504708) (lf 136347495825419) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 1053958868151468090) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321377) (lf 1130491477332590612) (lf 15101321377) (lf 15101321377))) (node (node (lf 7527046286980775231620) (lf 3457357) (lf 6051252716781923729434) (lf 7527046286980775231620)) (node (lf 1351106279510409228) (lf 6715425585324827770924) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 113813212455107) (lf 918844282663174216) (lf 113813212455107) (lf 113813212455107)) (node (lf 13282160193960349040712) (lf 1130507970812559392) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14429905047) (lf 3416479) (lf 8560199078488010473528) (lf 14429905047)) (node (lf 9002857885867424645268) (lf 8264961099116549947444) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395977) (lf 9150621005030519259220) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488242360368) (lf 1103489672657010736) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12819112095) (lf 1008911876090232843) (lf 12819112095) (lf 12819112095)) (node (lf 12685058221) (lf 1116992771199549494) (lf 12685058221) (lf 12685058221)) (node (lf 16711852233) (lf 126452293828710) (lf 16711852233) (lf 16711852233)) (node (lf 8523735135) (lf 7231754255613330292744) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 2483200005) (lf 3440941) (lf 6789167508031340363788) (lf 2483200005)) (node (lf 12416508069) (lf 7084369465202851627036) (lf 12416508069) (lf 12416508069)) (node (lf 15503909065) (lf 1053967664244621370) (lf 15503909065) (lf 15503909065)) (node (lf 15369789603) (lf 1130534358286712852) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879456909) (lf 3490135) (lf 7674674281662374150170) (lf 11879456909)) (node (lf 16040468655) (lf 9150404810258172526636) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921925) (lf 9150593976835685220424) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545429098538) (lf 1103486373316771876) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1319061) (lf 954857688331354156) (lf 1319061) (lf 1319061)) (node (lf 105015642841255) (lf 8633941016587685855284) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229322191048) (lf 9150611998930776129622) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023603) (lf 1103503966845255736) (lf 2023603) (lf 2023603))) (node (node (lf 10805829789) (lf 1008918473160097803) (lf 10805829789) (lf 10805829789)) (node (lf 864796144030826654) (lf 8043699250522946633782) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245066955) (lf 1130493675550572552) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 6789122469836043321352) (lf 3187075) (lf 3187075)))) (node (node (node (lf 145140366778372) (lf 3359031) (lf 6789095454835348815892) (lf 145140366778372)) (node (lf 15637881009) (lf 8633941003393546321948) (lf 15637881009) (lf 15637881009)) (node (lf 1477237857281671176) (lf 918839884616663104) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 9003074085041039229124) (lf 1103496267982045206) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14161191059) (lf 3359079) (lf 6789167521225479897124) (lf 14161191059)) (node (lf 11879702701) (lf 8634040091381441675308) (lf 11879702701) (lf 11879702701)) (node (lf 114912724033677) (lf 1117002667207360584) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 1130504672680280102) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10404369013426366930954) (lf 1026919677798285323) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 66524816023605) (lf 9150548929844295155764) (lf 66524816023605) (lf 66524816023605)) (node (lf 14698569875) (lf 1053962167089184858) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 1103496271069052996) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885984291) (lf 1008923973604081750) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421873) (lf 9150566945342316298294) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832803997) (lf 1103503963624030216) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 8191183105831576469512) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1663115) (lf 3277119) (lf 8560117993903508357140) (lf 1663115)) (node (lf 129204361715875) (lf 981870489130188828) (lf 129204361715875) (lf 129204361715875)) (node (lf 13490495625) (lf 1008911878103760960) (lf 13490495625) (lf 13490495625)) (node (lf 15504007335) (lf 1130507970409906202) (lf 15504007335) (lf 15504007335))) (node (node (lf 12147990677) (lf 3342703) (lf 8781478932684030279718) (lf 12147990677)) (node (lf 12148170915) (lf 1026915281496997932) (lf 12148170915) (lf 12148170915)) (node (lf 7449731147) (lf 112158642667596) (lf 7449731147) (lf 7449731147)) (node (lf 131407344877774) (lf 1130507971483648042) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 88521223397517) (lf 105557411708939) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515701) (lf 9150620987438333214772) (lf 1515701) (lf 1515701)) (node (lf 1761431) (lf 123153758945376) (lf 1761431) (lf 1761431)) (node (lf 1693419988264484920) (lf 1130531063778312272) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 55528894341157) (lf 1117015862219309152) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 9150639002936354357302) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195679) (lf 1130500272888872972) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 6493920523659648335884) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 286725) (lf 3326231) (lf 7674512144379207122956) (lf 286725)) (node (lf 15369281699) (lf 1117018061242564708) (lf 15369281699) (lf 15369281699)) (node (lf 1859779) (lf 963875879145439290) (lf 1859779) (lf 1859779)) (node (lf 8265145767599913156766) (lf 1130514566540247052) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 9887797121270128132100) (lf 3195205) (lf 6272586621870053474326) (lf 9887797121270128132100)) (node (lf 1053936882281627786) (lf 8486529180390187106332) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 50033081294923) (lf 1035933474928508992) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 1130531060154433562) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 3424627) (lf 8560118005998136262698) (lf 1237015)) (node (lf 1482805) (lf 1053936878321745964) (lf 1482805) (lf 1482805)) (node (lf 16040730831) (lf 9150566961834990714964) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 1130517867088445482) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 103914654638221) (lf 117653516009483) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711688377) (lf 1116991671688364084) (lf 16711688377) (lf 16711688377)) (node (lf 16577650839) (lf 1035953267077333092) (lf 16577650839) (lf 16577650839)) (node (lf 2056411) (lf 1103512765488545886) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597587) (lf 3211559) (lf 7010483400919983849484) (lf 1597587)) (node (lf 161635054829607) (lf 136348771008632) (lf 161635054829607) (lf 161635054829607)) (node (lf 125907571875973) (lf 1008926169741606970) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859683) (lf 1103478675661520916) (lf 1859683) (lf 1859683))) (node (node (lf 1433745) (lf 3260753) (lf 8560027925209495666714) (lf 1433745)) (node (lf 103915460010125) (lf 810742498443296812) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314784459) (lf 954873080621727816) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835915977) (lf 1130525562998865952) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10134659209) (lf 864776899690758172) (lf 10134659209) (lf 10134659209)) (node (lf 31339772698647) (lf 819754096684089396) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396716465226540220488) (lf 1117009263874408532) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 811059) (lf 1130525564072607792) (lf 811059) (lf 811059))) (node (node (lf 12819095703) (lf 918844280247222283) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244535) (lf 7896071254737473241142) (lf 35738356244535) (lf 35738356244535)) (node (lf 2040033) (lf 136347898544240) (lf 2040033) (lf 2040033)) (node (lf 1040505) (lf 6789068426640514777096) (lf 1040505) (lf 1040505)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 7453313345080875483148) (lf 11074084997)) (node (lf 15637815463) (lf 8633895967397272535068) (lf 15637815463) (lf 15637815463)) (node (lf 126457663258818) (lf 1117021358502264890) (lf 126457663258818) (lf 126457663258818)) (node (lf 15772442787) (lf 1130493676490096662) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879587985) (lf 3539291) (lf 7231871362397781671968) (lf 11879587985)) (node (lf 16040452263) (lf 94566456180780) (lf 16040452263) (lf 16040452263)) (node (lf 1495239061920104460) (lf 9150611991234194735176) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9224444023324234498250) (lf 1130517866685792292) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1319049) (lf 1053936877918584843) (lf 1319049) (lf 1319049)) (node (lf 135802505322647) (lf 8412616116499787612212) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008921229187940496) (lf 1053959968065929302) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859763) (lf 1103489673596534846) (lf 1859763) (lf 1859763))) (node (node (lf 12953329821) (lf 1117004867103031372) (lf 12953329821) (lf 12953329821)) (node (lf 105015575691422) (lf 7896161326730020814902) (lf 105015575691422) (lf 105015575691422)) (node (lf 9224371956933029609626) (lf 1103478674856214536) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 8781370829800298774536) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13490069641) (lf 3277113) (lf 6789122476433113088020) (lf 13490069641)) (node (lf 1044931881714614408) (lf 9150485866255372320796) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15638012101) (lf 8265105220901695832128) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 1103512760656707606) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 3342697) (lf 7674728330355460833316) (lf 14161240211)) (node (lf 106114751766673) (lf 8634058105779951190060) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132676) (lf 981896877409255500) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574823) (lf 1103496269055787046) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 8043492070650799079562) (lf 98964502642699) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288719541) (lf 8634085131775761973300) (lf 106115288719541) (lf 106115288719541)) (node (lf 186922681532436) (lf 1117012562812010586) (lf 186922681532436) (lf 186922681532436)) (node (lf 7986798647) (lf 1130534361507938372) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013838499) (lf 1053962168901124186) (lf 12013838499) (lf 12013838499)) (node (lf 106115288670369) (lf 9150593966940080570422) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825498701915) (lf 1130534357481406472) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 8191237149027105013768) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286739) (lf 3277083) (lf 5682272791614206427148) (lf 286739)) (node (lf 11611185285) (lf 1117019160754192486) (lf 11611185285) (lf 11611185285)) (node (lf 55530236715075) (lf 105560632983610) (lf 55530236715075) (lf 55530236715075)) (node (lf 1004422578034032798) (lf 1130525561656688652) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 112710479093893) (lf 3490121) (lf 8191093041535610290198) (lf 112710479093893)) (node (lf 26941055131661) (lf 1035913683719208988) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829174300739) (lf 1053947874377547840) (lf 58829174300739) (lf 58829174300739)) (node (lf 66528037642343) (lf 1103473178908606496) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1252047979033059346) (lf 3375481) (lf 8191210153817619808312) (lf 1252047979033059346)) (node (lf 1387139475112869908) (lf 94566456623148) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1827023) (lf 1008922873220038740) (lf 1827023) (lf 1827023)) (node (lf 7584211025) (lf 1130531061228175402) (lf 7584211025) (lf 7584211025))) (node (node (lf 8117288054694580748428) (lf 128649974464523) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1414164371814629418) (lf 900819985864540214) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711950551) (lf 1117018059967430756) (lf 16711950551) (lf 16711950551)) (node (lf 2007277) (lf 5460866824533992112136) (lf 2007277) (lf 2007277)))) (node (node (node (lf 872488965) (lf 3326247) (lf 6125057699778824273932) (lf 872488965)) (node (lf 15503515811) (lf 8486276978811053899804) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 119855223881786) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181492323) (lf 1130507970007253012) (lf 7181492323) (lf 7181492323))) (node (node (lf 1695883) (lf 3391829) (lf 6494019610548032061466) (lf 1695883)) (node (lf 8707655931444491223180) (lf 7084369473998944649260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129207314768067) (lf 9150548940839411433544) (lf 129207314768067) (lf 129207314768067)) (node (lf 15638241481) (lf 1103473179177041956) (lf 15638241481) (lf 15638241481))) (node (node (lf 12416458903) (lf 1116978478823964700) (lf 12416458903) (lf 12416458903)) (node (lf 93696104730989123407855654) (lf 98963563167796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912858317001) (lf 8412724221582542372950) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056437) (lf 1130534360165761072) (lf 2056437) (lf 2056437))) (node (node (lf 1318945) (lf 1053952271081603083) (lf 1318945) (lf 1318945)) (node (lf 1432179870104240182) (lf 8486367065097252634678) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 52232909905947) (lf 1130484879457419272) (lf 52232909905947) (lf 52232909905947)) (node (lf 991345) (lf 7674521149379438624776) (lf 991345) (lf 991345)))) (node (node (node (lf 13221601413) (lf 3326257) (lf 8781478918390379118604) (lf 13221601413)) (node (lf 12416589989) (lf 864776894657544220) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 136347898544186) (lf 1646665) (lf 1646665)) (node (lf 1603338648727339044) (lf 1103478675795738646) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1204243) (lf 3514795) (lf 7674674284960909033504) (lf 1204243)) (node (lf 62126769446957) (lf 864785693971841068) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082829) (lf 9150620998433449492552) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444022773874507946) (lf 1130531060825522212) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1269787) (lf 1116987274916986924) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 9150503893848021368884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107619411) (lf 8634085152666482901082) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 1130525565012131902) (lf 2007269) (lf 2007269))) (node (node (lf 123708011454621) (lf 1035944471856726100) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592313) (lf 8265105215404137693238) (lf 4362592313) (lf 4362592313)) (node (lf 14832853205) (lf 1103486371437723656) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 6789149491433807593480) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106507) (lf 3440955) (lf 6789149498030877360148) (lf 106507)) (node (lf 1400875) (lf 954848890426392604) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 8634058116775067467840) (lf 14027399305) (lf 14027399305)) (node (lf 13208400242012188368994) (lf 1130493676758532122) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 46732801122309) (lf 3457387) (lf 8191147093527231856678) (lf 46732801122309)) (node (lf 3691421747) (lf 8634085127377715462188) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 1026932872743518284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324303) (lf 1103509463195516966) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1286173) (lf 918834388870463542) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 8486529193584326639668) (lf 12953526455) (lf 12953526455)) (node (lf 1540295950055694418) (lf 8634112177562782056544) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 16712130743) (lf 1130525565817438282) (lf 16712130743) (lf 16712130743))) (node (node (lf 15235080355) (lf 119856096591962) (lf 15235080355) (lf 15235080355)) (node (lf 869299194036617376) (lf 9150611981338590085174) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 69825364451407) (lf 1130488178260787212) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 8781695088973470040072) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3178785) (lf 6051225687487578062860) (lf 1138821)) (node (lf 15369281669) (lf 1117021359777448042) (lf 15369281669) (lf 15369281669)) (node (lf 55530236715013) (lf 981896874993221690) (lf 55530236715013) (lf 55530236715013)) (node (lf 6510338081) (lf 1103464382010146836) (lf 6510338081) (lf 6510338081))) (node (node (lf 7526974222789667537028) (lf 3260747) (lf 7674674279463350894614) (lf 7526974222789667537028)) (node (lf 1351106279510458404) (lf 1116978477548830748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291179273090748661770) (lf 8043699260418551283784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227529) (lf 1103483074513403936) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14429642899) (lf 3539321) (lf 8560172056890246201400) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 7822239241346715402292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750412361) (lf 1026937271729553492) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584161841) (lf 1130504673351368752) (lf 7584161841) (lf 7584161841))) (node (node (lf 8117414157133615890572) (lf 136348770959418) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559221) (lf 1035927976698921014) (lf 12953559221) (lf 12953559221)) (node (lf 15101239497) (lf 9150639029324633423974) (lf 15101239497) (lf 15101239497)) (node (lf 1941693) (lf 6051162634893771505672) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 6789149493632830849036) (lf 1409392645)) (node (lf 127005875364007) (lf 8486313007608072929308) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167501956) (lf 123152819290170) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023779) (lf 1130525562193559572) (lf 15504023779) (lf 15504023779))) (node (node (lf 927837191354318986) (lf 3539285) (lf 8781415875692177211418) (lf 927837191354318986)) (node (lf 11879702699) (lf 8412535047308448284716) (lf 11879702699) (lf 11879702699)) (node (lf 8634058123378647646346) (lf 8412724213885960978504) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076801099) (lf 1130500274499485732) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1515671) (lf 918828887084204043) (lf 1515671) (lf 1515671)) (node (lf 105015777091735) (lf 8043645206227906461748) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912724066449) (lf 9150593984532266614870) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056439) (lf 1130514569493037112) (lf 2056439) (lf 2056439))) (node (node (lf 1297089473536073756) (lf 1117002668079775816) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 1432213954964701238) (lf 864791192469504054) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1558297154224275482) (lf 1103469878763061256) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 925761) (lf 8781343808202534502408) (lf 925761) (lf 925761)))) (node (node (node (lf 7231862348606289805445) (lf 3473717) (lf 8560226075896518934540) (lf 7231862348606289805445)) (node (lf 15637880997) (lf 85770363158556) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874249) (lf 7822338327135587500096) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474425541) (lf 1130507970141470742) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 10134659219) (lf 3457381) (lf 8781695102167609573408) (lf 10134659219)) (node (lf 1369155863667154988) (lf 8265060173910305767468) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 130305886871693) (lf 1053952272424058952) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 1103478676869480486) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738707987) (lf 918833289358835764) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953558581) (lf 8265105214304626065460) (lf 35737953558581) (lf 35737953558581)) (node (lf 14698602707) (lf 8634112174264247173210) (lf 14698602707) (lf 14698602707)) (node (lf 8523817079) (lf 1130534361105285182) (lf 8523817079) (lf 8523817079))) (node (node (lf 123708011454609) (lf 1117009263874179083) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737953509409) (lf 8265123229802647207990) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101305037) (lf 1130514566271811592) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 7231952413996934955016) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155211) (lf 3162431) (lf 7231952420594004721684) (lf 1155211)) (node (lf 10994736873683535806474) (lf 963856089681149980) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027399365) (lf 8634085138372831739968) (lf 14027399365) (lf 14027399365)) (node (lf 16577798375) (lf 1103478676064174106) (lf 16577798375) (lf 16577798375))) (node (node (lf 12147925139) (lf 3244399) (lf 7674674288259443916838) (lf 12147925139)) (node (lf 3959840803) (lf 8634103141776224976940) (lf 3959840803) (lf 3959840803)) (node (lf 6376005711) (lf 1035940072937799756) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538450182222) (lf 1130500274902138922) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 18143888187405) (lf 100064887177270) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 1026919679543509044) (lf 12953526453) (lf 12953526453)) (node (lf 1827031) (lf 9150639026026098540640) (lf 1827031) (lf 1827031)) (node (lf 1117028512710705334) (lf 1130534361910591562) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1351717) (lf 123152819290123) (lf 1351717) (lf 1351717)) (node (lf 5570601027) (lf 9150620988537844842550) (lf 5570601027) (lf 5570601027)) (node (lf 12913288357382577635406) (lf 1103473177566429196) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3178773) (lf 6051198665889813790732) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204363) (lf 3293473) (lf 7231817308207136849932) (lf 1204363)) (node (lf 1368103) (lf 136348770959472) (lf 1368103) (lf 1368103)) (node (lf 125907571876035) (lf 116556688949306) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025113761) (lf 1130493676355878932) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 647179) (lf 3490125) (lf 6125039693076896153626) (lf 647179)) (node (lf 97318390292645) (lf 8043591158634331406380) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416455883) (lf 9150503904843137646664) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196226605860044872) (lf 1103489671583268896) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 118209782145171) (lf 3359103) (lf 8191291218610912624696) (lf 118209782145171)) (node (lf 1499191) (lf 8486322028001467220020) (lf 1499191) (lf 1499191)) (node (lf 62127843418185) (lf 1035944470984310868) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 1130514568956166192) (lf 974947) (lf 974947))) (node (node (lf 14966595743) (lf 1053947873035026443) (lf 14966595743) (lf 14966595743)) (node (lf 12685058205) (lf 100064014319670) (lf 12685058205) (lf 12685058205)) (node (lf 1745097) (lf 1117019159881777254) (lf 1745097) (lf 1745097)) (node (lf 8523735103) (lf 7453115184498247565320) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 7010528436916257636364) (lf 4630683653)) (node (lf 11208532105) (lf 7379517370382741323804) (lf 11208532105) (lf 11208532105)) (node (lf 15503843523) (lf 1053968763756265530) (lf 15503843523) (lf 15503843523)) (node (lf 15772475619) (lf 1130488178931875862) (lf 15772475619) (lf 15772475619))) (node (node (lf 14026940557) (lf 3359067) (lf 8191183115727181119514) (lf 14026940557)) (node (lf 11745452199) (lf 819749698637578284) (lf 11745452199) (lf 11745452199)) (node (lf 44535388921869) (lf 1008916276150272072) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545428901930) (lf 1130507971080994852) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12416360585) (lf 981879286095626284) (lf 12416360585) (lf 12416360585)) (node (lf 105015642841239) (lf 864790092018352180) (lf 105015642841239) (lf 105015642841239)) (node (lf 8265082710607389065360) (lf 1026938371241181270) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056419) (lf 1130525564609478712) (lf 2056419) (lf 2056419))) (node (node (lf 106113677910173) (lf 1026932874555457612) (lf 106113677910173) (lf 106113677910173)) (node (lf 105565935550638) (lf 8486421108292781178934) (lf 105565935550638) (lf 105565935550638)) (node (lf 122610245066907) (lf 1103473177297993736) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 7231844327605877866504) (lf 3195139) (lf 3195139)))) (node (node (node (lf 145140366778372) (lf 3424567) (lf 7010456383720266088468) (lf 145140366778372)) (node (lf 15637815433) (lf 864776897878818844) (lf 15637815433) (lf 15637815433)) (node (lf 1477237857751474184) (lf 9150503900445091135552) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 9003074085041039229092) (lf 1130517865746268182) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403111059) (lf 3408231) (lf 6789194542823244169252) (lf 10403111059)) (node (lf 106114751783085) (lf 963864885774172204) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510062301325) (lf 8486457149184428113996) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 1103486373450989606) (lf 1957999) (lf 1957999))) (node (node (lf 10404369013426299748362) (lf 1035926879670681652) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1405158271937331252) (lf 963869284760207412) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1744981) (lf 9150639022727563657306) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 1103503967650562116) (lf 8523800679) (lf 8523800679))) (node (node (lf 2886000675) (lf 1026938369496236043) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421857) (lf 981884782781349942) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832738461) (lf 1130525561388253192) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 8560117987306438590472) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1155085) (lf 3309887) (lf 8781478922788425629716) (lf 1155085)) (node (lf 783720904639398026) (lf 8486511165991677591580) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15638077641) (lf 8634103152771341254720) (lf 15638077641) (lf 15638077641)) (node (lf 16577847527) (lf 1130511268944838682) (lf 16577847527) (lf 16577847527))) (node (node (lf 14295474325) (lf 3457393) (lf 8191210143922015158310) (lf 14295474325)) (node (lf 12148170899) (lf 8634112148975479734316) (lf 12148170899) (lf 12148170899)) (node (lf 7449862223) (lf 1117004866230616140) (lf 7449862223) (lf 7449862223)) (node (lf 131407344877742) (lf 1103489672254357546) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 86322065875085) (lf 105562444922938) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 1035926878798266420) (lf 16711622837) (lf 16711622837)) (node (lf 14967038163) (lf 1117015861346893920) (lf 14967038163) (lf 14967038163)) (node (lf 16712130793) (lf 1103512764549021776) (lf 16712130793) (lf 16712130793))) (node (node (lf 55528894275589) (lf 123153758814219) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161584323) (lf 1053942376819408950) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162959) (lf 1103483073171226636) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211543) (lf 6789068428839538032652) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 548869) (lf 3162395) (lf 8191020978444014092300) (lf 548869)) (node (lf 125905692565667) (lf 125352782102539) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 981890277923356730) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708973726) (lf 1103496267310956556) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 95118293082253) (lf 3227973) (lf 6789095455934860443670) (lf 95118293082253)) (node (lf 1053937981793255562) (lf 1026906484464451612) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 58829174317131) (lf 9150620994035402981440) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129454243941) (lf 1130534358689366042) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 47832446984211) (lf 3473779) (lf 8781505956480817807402) (lf 47832446984211)) (node (lf 31339638579237) (lf 9150638997438796218412) (lf 31339638579237) (lf 31339638579237)) (node (lf 1695947) (lf 8634085149367948017748) (lf 1695947) (lf 1695947)) (node (lf 7584211049) (lf 1103503965905731626) (lf 7584211049) (lf 7584211049))) (node (node (lf 121506840682637) (lf 119856096297018) (lf 121506840682637) (lf 121506840682637)) (node (lf 2039993) (lf 98964503134260) (lf 2039993) (lf 2039993)) (node (lf 15101255893) (lf 1053967664647323748) (lf 15101255893) (lf 15101255893)) (node (lf 2056429) (lf 1130534363252768862) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1597603) (lf 3227943) (lf 7231844329804901122060) (lf 1597603)) (node (lf 1324114369164140578) (lf 774704901707366428) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 125908377247941) (lf 1053962166686400570) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 1130500273425743892) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695889) (lf 3293521) (lf 6272640667264605274138) (lf 1695889)) (node (lf 130303739076749) (lf 9150395803058917769260) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410416439491) (lf 8043744296414825070664) (lf 120410416439491) (lf 120410416439491)) (node (lf 16712016103) (lf 1103509462792863776) (lf 16712016103) (lf 16712016103))) (node (node (lf 12416376981) (lf 981870490002604060) (lf 12416376981) (lf 12416376981)) (node (lf 65424767508503) (lf 981883680853540916) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396716473473078771788) (lf 116556689178708) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 679987) (lf 1103509463866605616) (lf 679987) (lf 679987))) (node (node (lf 14966579351) (lf 954873077803057163) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956091) (lf 8043645207327418089526) (lf 69823350956091) (lf 69823350956091)) (node (lf 2040009) (lf 1103458883646619656) (lf 2040009) (lf 2040009)) (node (lf 1040497) (lf 7674512142180183867400) (lf 1040497) (lf 1040497)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 7674674273965792755724) (lf 13221568645)) (node (lf 12416508041) (lf 819740901605031964) (lf 12416508041) (lf 12416508041)) (node (lf 126458200129730) (lf 128651317035066) (lf 126458200129730) (lf 126458200129730)) (node (lf 1876069) (lf 1103473178237517846) (lf 1876069) (lf 1876069))) (node (node (lf 14027071633) (lf 3277151) (lf 7453232291282698944544) (lf 14027071633)) (node (lf 16040583343) (lf 8043645201829859950636) (lf 16040583343) (lf 16040583343)) (node (lf 1495237412451287052) (lf 1026930674659786824) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9224444023324234498218) (lf 1103503965503078436) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1515681) (lf 1053936880133685292) (lf 1515681) (lf 1515681)) (node (lf 7010591510958326464662) (lf 8486403092794760036404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728595) (lf 1117010363386036310) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 1130511271360757822) (lf 1728691) (lf 1728691))) (node (node (lf 15100813469) (lf 112158642372619) (lf 15100813469) (lf 15100813469)) (node (lf 1581121) (lf 8634031089679745056822) (lf 1581121) (lf 1581121)) (node (lf 9224362949183415074970) (lf 1130500272620437512) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293443) (lf 6789140484234552836104) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13490069641) (lf 3309881) (lf 7010483405318030360596) (lf 13490069641)) (node (lf 1044936279761125512) (lf 8633995046589074866204) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13490495625) (lf 963875880890449984) (lf 13490495625) (lf 13490495625)) (node (lf 61029942616103) (lf 1130534358420930582) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7748434236364146507923) (lf 3359083) (lf 6789167522324991524902) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 981879284283686956) (lf 12953460881) (lf 12953460881)) (node (lf 8117504253868195217548) (lf 1008918474234003532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574799) (lf 1130517866820010022) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 981871590655615114) (lf 100064886734902) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12416639157) (lf 1008905280094470196) (lf 12416639157) (lf 12416639157)) (node (lf 14295802005) (lf 8634103170363527299168) (lf 14295802005) (lf 14295802005)) (node (lf 7986667575) (lf 1103496271471706186) (lf 7986667575) (lf 7986667575))) (node (node (lf 15235063971) (lf 119856096477274) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305118384) (lf 8486529194683838267446) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69825498701911) (lf 1103463281961631756) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326221) (lf 7674755336560062316552) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548883) (lf 3326235) (lf 6051207673089068548108) (lf 548883)) (node (lf 15369347237) (lf 126452293746699) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 1116998268757737530) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1103509461450686476) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3162443) (lf 6789149499130388987926) (lf 112711552835717)) (node (lf 24741897609229) (lf 1035913684658733084) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979639883) (lf 1116998268758130752) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243913) (lf 1130494776672829472) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 152837888065559) (lf 3408249) (lf 7453367412465659838520) (lf 152837888065559)) (node (lf 1387137825643986964) (lf 1116987274044571692) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1958095) (lf 8486529211176512684116) (lf 1958095) (lf 1958095)) (node (lf 7584210993) (lf 1103512761998884906) (lf 7584210993) (lf 7584210993))) (node (node (lf 8117414157133615939732) (lf 128652189450298) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1414164371814629402) (lf 918834384642457654) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843415) (lf 125352782200932) (lf 1843415) (lf 1843415)) (node (lf 2007261) (lf 5534653800828964536328) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 6272631652368769122316) (lf 1409359877)) (node (lf 12282355879) (lf 8633850931400998748188) (lf 12282355879) (lf 12282355879)) (node (lf 8412634141899923931268) (lf 1026943867054456890) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913024067) (lf 1103489670777962516) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433759) (lf 3424597) (lf 6789167515727921758234) (lf 1433759)) (node (lf 8707709976289488486540) (lf 7822239236948668891180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8043708269824413548682) (lf 963880279876485192) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712016073) (lf 1130494776941264932) (lf 16712016073) (lf 16712016073))) (node (node (lf 1319063) (lf 85770362912779) (lf 1319063) (lf 1319063)) (node (lf 93696104730989123407855638) (lf 7527136372163099492404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085573325) (lf 8486511197877514797142) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007267) (lf 1130507972423172152) (lf 2007267) (lf 2007267))) (node (node (lf 53330676293661) (lf 109958679560203) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732696719620923932726) (lf 8633941017687197483062) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 52232909840411) (lf 1103464381204840456) (lf 52232909840411) (lf 52232909840411)) (node (lf 991329) (lf 5903651732698609958920) (lf 991329) (lf 991329)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 7231979437793722482700) (lf 11074183301)) (node (lf 11879620745) (lf 918820090991296540) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874309) (lf 7527172407557188288576) (lf 57729796874309) (lf 57729796874309)) (node (lf 13134550210374361710628) (lf 1130500273559961622) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1543675923) (lf 3375461) (lf 8560118000500578123808) (lf 1543675923)) (node (lf 167130062790700) (lf 9150449846254446313516) (lf 167130062790700) (lf 167130062790700)) (node (lf 130305886871749) (lf 1035937873914544200) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726117) (lf 1103512761596231716) (lf 15906726117) (lf 15906726117))) (node (node (lf 32437539397651) (lf 94566456066059) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076653869361651826838) (lf 954862084565925940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698586323) (lf 1008926170815397978) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 1103509464806129726) (lf 2007253) (lf 2007253))) (node (node (lf 12953329809) (lf 1053958868151468043) (lf 12953329809) (lf 12953329809)) (node (lf 35738356162593) (lf 963870383332311094) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853197) (lf 1130507969201946632) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 7674593206973476683784) (lf 3514795) (lf 3514795)))) (node (node (node (lf 221195) (lf 3473723) (lf 6789167512429386874900) (lf 221195)) (node (lf 58827831877675) (lf 954848891365916700) (lf 58827831877675) (lf 58827831877675)) (node (lf 1908937) (lf 981890279399964736) (lf 1908937) (lf 1908937)) (node (lf 15638257891) (lf 1130494776270176282) (lf 15638257891) (lf 15638257891))) (node (node (lf 10182836931262867980292) (lf 3506539) (lf 7010591501604692099110) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 1008900882047959084) (lf 3959857203) (lf 3959857203)) (node (lf 8707854109071898083468) (lf 9150611993433217990732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666995278) (lf 1130531060959739942) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 18143888236565) (lf 981884783653765174) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184567) (lf 8634103146174271488052) (lf 136902151184567) (lf 136902151184567)) (node (lf 12618104422856248672278) (lf 1035951067114553440) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 1103509465611436106) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013887651) (lf 1026943867054456843) (lf 12013887651) (lf 12013887651)) (node (lf 869298094524989600) (lf 1026920779055136822) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 69825364418639) (lf 1130491476795719692) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260687) (lf 5534689831825006821388) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 6125012663782550487052) (lf 1204357)) (node (lf 125906229502117) (lf 128651317035019) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 1008918473160097850) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510223393) (lf 1130485979774369812) (lf 6510223393) (lf 6510223393))) (node (node (lf 7527046280383705464964) (lf 3342667) (lf 8191210135125922136086) (lf 7527046280383705464964)) (node (lf 1351106279510458380) (lf 85770363600924) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99740291233317385855918090) (lf 8265060189303468556360) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500738633) (lf 1130504672277626912) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12282224791) (lf 3187075) (lf 8781532985775163473976) (lf 12282224791)) (node (lf 9002857885867424759956) (lf 7896026217641687826484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843434569) (lf 8634112170965712289876) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 1103486374122078256) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805829787) (lf 9329164346) (lf 10805829787) (lf 10805829787)) (node (lf 12953559213) (lf 1053942375476838454) (lf 12953559213) (lf 12953559213)) (node (lf 16711950549) (lf 1053968765098475622) (lf 16711950549) (lf 16711950549)) (node (lf 1810621) (lf 6124949611188743929864) (lf 1810621) (lf 1810621)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 7453232280287582666764) (lf 2483134469)) (node (lf 1035927981531652258) (lf 8633886960198017777692) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503794371) (lf 1117015860944044090) (lf 15503794371) (lf 15503794371)) (node (lf 15772459235) (lf 1103509461987557396) (lf 15772459235) (lf 15772459235))) (node (node (lf 9731940489) (lf 3359063) (lf 7010591495007622332442) (lf 9731940489)) (node (lf 11879702695) (lf 8633895976193365557292) (lf 11879702695) (lf 11879702695)) (node (lf 8634058124478159274122) (lf 8634085142770878251080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076604459) (lf 1103483074781839396) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805747849) (lf 918828891312324652) (lf 10805747849) (lf 10805747849)) (node (lf 101717107859607) (lf 8265006135112823734324) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556881) (lf 1008923972731666518) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 1103496270263746616) (lf 2023651) (lf 2023651))) (node (node (lf 158336117375009) (lf 954875276826345483) (lf 158336117375009) (lf 158336117375009)) (node (lf 106115691372719) (lf 7822320307239519846454) (lf 106115691372719) (lf 106115691372719)) (node (lf 1558295504352788506) (lf 1130491476527284232) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 794689) (lf 6125039683181291503624) (lf 794689) (lf 794689)))) (node (node (node (lf 1122313) (lf 3506485) (lf 6051225691885624573972) (lf 1122313)) (node (lf 15637717129) (lf 7379562406379015110684) (lf 15637717129) (lf 15637717129)) (node (lf 1477237857751474244) (lf 8265060184905422045248) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 130307766132933) (lf 1103489670912180246) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10403094675) (lf 3506533) (lf 6789149506826970382372) (lf 10403094675)) (node (lf 167133284139057) (lf 8633995055385167888428) (lf 167133284139057) (lf 167133284139057)) (node (lf 121510062301381) (lf 1117002666804641864) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 1130500274633703462) (lf 15906676909) (lf 15906676909))) (node (node (lf 10404224881745549475850) (lf 954862082686615563) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 66524279136309) (lf 8412679166894570913844) (lf 66524279136309) (lf 66524279136309)) (node (lf 14430134419) (lf 1035947768579670106) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 1103492972534120516) (lf 8121147495) (lf 8121147495))) (node (node (lf 1335331) (lf 1117009265149542484) (lf 1335331) (lf 1335331)) (node (lf 4362477601) (lf 8486484158687564480566) (lf 4362477601) (lf 4362477601)) (node (lf 15101304989) (lf 1103496267042521096) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 7453313342881852227592) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1269899) (lf 3211583) (lf 7674674278363839266836) (lf 1269899)) (node (lf 10994736881380184383498) (lf 9150548916650155622428) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 114912455598217) (lf 1008911877164236864) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 1130500273828397082) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525670547) (lf 3285391) (lf 8191183122324250886182) (lf 117108525670547)) (node (lf 3959840787) (lf 1026915280557473836) (lf 3959840787) (lf 3959840787)) (node (lf 7449747535) (lf 9150639015030982262860) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 1103483075184492586) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1279038238836817932) (lf 1116992772475125814) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953526453) (lf 8634112153373526245428) (lf 12953526453) (lf 12953526453)) (node (lf 14967038103) (lf 1053965466563592288) (lf 14967038103) (lf 14967038103)) (node (lf 2039929) (lf 1130525566220091472) (lf 2039929) (lf 2039929))) (node (node (lf 55528894275619) (lf 123154631360608) (lf 55528894275619) (lf 55528894275619)) (node (lf 6644342851) (lf 1035927978309894198) (lf 6644342851) (lf 6644342851)) (node (lf 123710025195735) (lf 1130494775330652172) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195157) (lf 6124985642184786214924) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335435) (lf 3326241) (lf 6051252709085342334988) (lf 1335435)) (node (lf 56628540137507) (lf 8456634379) (lf 56628540137507) (lf 56628540137507)) (node (lf 117111747289283) (lf 1008923970718318650) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101305041) (lf 1103473178103300116) (lf 15101305041) (lf 15101305041))) (node (node (lf 18120032266) (lf 3539277) (lf 6789122479731647971354) (lf 18120032266)) (node (lf 97318390292621) (lf 8412526040109193527340) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206509478091) (lf 918844283602698312) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835916005) (lf 1130514567882424352) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 118209782210711) (lf 3383707) (lf 8560226100085774745656) (lf 118209782210711)) (node (lf 31339772796967) (lf 8633895980591412068404) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192781) (lf 1053958868554301524) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 1103496269726875696) (lf 974931) (lf 974931))) (node (node (lf 10671579287) (lf 105562445316160) (lf 10671579287) (lf 10671579287)) (node (lf 12684992669) (lf 7379562420672666271798) (lf 12684992669) (lf 12684992669)) (node (lf 2040021) (lf 1117021358502314090) (lf 2040021) (lf 2040021)) (node (lf 8523604031) (lf 7674476113383164837896) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 4630814725) (lf 3506477) (lf 6789194529629104635916) (lf 4630814725)) (node (lf 15637733541) (lf 7527091322972686172188) (lf 15637733541) (lf 15637733541)) (node (lf 15503909059) (lf 126451354222650) (lf 15503909059) (lf 15503909059)) (node (lf 15504007363) (lf 1103469879702585366) (lf 15504007363) (lf 15504007363))) (node (node (lf 10805715081) (lf 3391835) (lf 8560117997202043240474) (lf 10805715081)) (node (lf 12819226795) (lf 864785690750566444) (lf 12819226795) (lf 12819226795)) (node (lf 42336231399437) (lf 8486529204579442917448) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630361895557480490) (lf 1103489671851704356) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1220745) (lf 1008900880973791243) (lf 1220745) (lf 1220745)) (node (lf 100617327796375) (lf 9150449850652492824628) (lf 100617327796375) (lf 100617327796375)) (node (lf 941365585509941392) (lf 1035945569556414550) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056403) (lf 1103509464403476536) (lf 2056403) (lf 2056403))) (node (node (lf 123705863954589) (lf 1053954470104891403) (lf 123705863954589) (lf 123705863954589)) (node (lf 105565935550622) (lf 918834387058524214) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245001371) (lf 1130494775062216712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3219847) (lf 7453205256490795139080) (lf 3219847) (lf 3219847)))) (node (node (node (lf 17717329929) (lf 3178809) (lf 7231817312605183361044) (lf 17717329929)) (node (lf 15637880969) (lf 9150449837458353291292) (lf 15637880969) (lf 15637880969)) (node (lf 12101532530700077006856) (lf 954868681635692608) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9003056068993060733092) (lf 1130525562327777302) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 12013723795) (lf 3457383) (lf 7674674287159932289060) (lf 12013723795)) (node (lf 12953460911) (lf 9150548925446248644652) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323533) (lf 954875278705459276) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929895) (lf 1130507971215212582) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 120407194837147) (lf 98963563118603) (lf 120407194837147) (lf 120407194837147)) (node (lf 11511308769138242404404) (lf 8634058110177997701172) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 186922681647172) (lf 1053962168028708954) (lf 186922681647172) (lf 186922681647172)) (node (lf 8523800663) (lf 1130525565414785092) (lf 8523800663) (lf 8523800663))) (node (node (lf 3422871587) (lf 117657073221718) (lf 3422871587) (lf 3422871587)) (node (lf 106115691389105) (lf 8412724203990356328502) (lf 106115691389105) (lf 106115691389105)) (node (lf 8265136760400524181660) (lf 1103509461182251016) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195149) (lf 8781478916191355863048) (lf 3195149) (lf 3195149)))) (node (node (node (lf 42334217805837) (lf 3350935) (lf 7674728321559367811092) (lf 42334217805837)) (node (lf 1053937981860438178) (lf 1008892085954936860) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14027399305) (lf 1026926275673751616) (lf 14027399305) (lf 14027399305)) (node (lf 16040911015) (lf 1130514567479771162) (lf 16040911015) (lf 16040911015))) (node (node (lf 12147925125) (lf 3482023) (lf 6789194546121779052586) (lf 12147925125)) (node (lf 12282388643) (lf 1035922479812231212) (lf 12282388643) (lf 12282388643)) (node (lf 14027448523) (lf 8265105231896812109908) (lf 14027448523) (lf 14027448523)) (node (lf 1076488969238724782) (lf 1130511270018580522) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 103914386186389) (lf 109955995090955) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622837) (lf 1053941276368257076) (lf 16711622837) (lf 16711622837)) (node (lf 14430134423) (lf 8634112179761805312100) (lf 14430134423) (lf 14430134423)) (node (lf 16712016057) (lf 1130534362313244752) (lf 16712016057) (lf 16712016057))) (node (node (lf 10773132750418740527108) (lf 123154631475296) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235326147) (lf 1116992771199991862) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099727) (lf 1130504670935449612) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227927) (lf 7010429357724455305228) (lf 3227927) (lf 3227927)))))))
set_option maxRecDepth 524288 in
private def p44681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c435cc0a501660ae479691d323a23dfc755914315ae3e1a2d6c35f1e2207dc8f783bd07822b4405982b91e5a16b419a8f4307aa3aac35c811b15c11ae6562895123ce3a1c0a98a330f0a15ac3068f870bc6071c57945ad86be3c440fb91ef07820b0c56883bd0e821cd41a683730f622c3a29cc91f120109c61af8f1103ee2b143c18b0904e2254447e8afb00e2477c17383df1e8614e41e280b5063a13c42d691ad1de516b63968233048a2c0c7c5868922ad14e647e8afb0f062c243148ac506be3c440d481a503420ee47c38e671d0e2af42d785ad07160c9c35c8539120a23aa8efc3c706be3c440388f2d23c206a48ef51e1878e0d7c78880711e5a474c7bf878b0f0a0f141b591e107dd0d7e3c181ff80f247920fbc1ff078e07dc8f7878500e247dc7c391f9014a02ac05982b906be3cb28fcc071078e0f1418e83411de607741108823104e1eec3e188430fda47e41678f2ca3f30b9c1f191f923f702d4278809ea3f33aac3c5878900ea01dc70981911d0e05c449051f780e207fc1e381f723de46ec56b83c5063a0d0477991e983ba46b68f58220a2c71fb404f4ad7a37647e2517c4cd096507fe0fb91ef077a0f0418e834105720afc7798f2d1e22077411088230f76210c3d587a705a107de8f787851cce07fc7c381f7078202cc15f860d1e2215ac8fb8821819a034c8d641f783fe3e1c8f78785078e07dc05280ab01660ae415f8f2d1e2201c41afd1d123a63aac13fd1431efd07de1e381ff1f0e399c8f788fd15f61e143c187410e6a0f1418e836b1e860d34115827f1e22208474380d3021207dc1f8835f1eea01ec8b1435f8f0612444a38a2e83ef1ff43df87bd0ff61eec3ee80d300e207dc015801303b63b44027804b1c76384c0b9808083ef0f1c3fd87fd0f761efc42f87bd23d2086c1af8ad71da207dc00951e9878e0c141ae4ad784360d7c0fe8ed0945f3a1c3c1849109122b0c56b81530a1a28bc8c580b486bf1e941af48219e861e2c3c287410e5a01dc0b58017019a035c71d83170436042476887fb06121eec42f835c83ff399c8f788fd0f161e143a0872d237617ac8f880730b5e3a1c03b816b23d2005c01180cd01ae3c4471d91f7078e47e41e2831d06d604447a183170ff6086c3dd8ed11042076c184803b03fd47e615c91db1e5947de1de83c1063a0b0c0888ef323eb200c0ee822123e71f2441551f18f0a1e0c8dc51ef8f0a1e0c0d481a11f0e3a1c8f6c5af237123a648d88e8a3d720ac04f87c90fe1479e3c291e6a3d31e0c8f2c2bf0505473e0ee822091fb23f41de91b7239e02ac05780b305720afc7968f1100e247928f3c0dd02d547961e3878523a23aac8f1d1d31efe47868a191df9f0e46ec8ed51dd838a024a8edc2cf23b3027c8ebc84323ab245c3f451d38f0a1e0c16788430f761fa404f84f3237147463c282cf108621243dd87c50fd2206c04f91bb1f0e182430781b502da46fc0b38e86a39f23f48db83bd0f161e1c3c287830e7a1cb41e280a9016206a40d281a103363e1c7338e8701a6472c7ba84b707f6196c3308255239b09441f751cb9d0e3aac8df91bb00de47262d791c782b2471640491c38f7e47063f5809ea37f05b40b781711c76384c8dec049012546ee3c2878309f246e66798f74a36f028c8dac0a5078923f68d587350e5a1aac1b987808f9b1f3447e51ab877e46aa8d9c0a5018246c61f783c0877f1e941df51af86663d0a8d6d1a91d0d46ae58787a7161546a63c291a780ee05aa1dfc7ad16190ef61df80af0779466e3c182c70e0a02c41e041eda33621a20f5c1eb03da1d228c5c3990bba462a8d2c11b0699468e04484ee90a3246c428519f8ea2467a8d0c7630ad9467e17c8316a33b079c014485b923e216a8cdc91f109d46662a58560915f24444575197871e465646188cd10e1464e45588bd923e22f2482c911120946462b688ab116f247c45b518f861a1f3e42b87cf1166158257dcafb0f4e2bda429c91110a546362a685b4a31707240448190a26b1cf43979134a3130e643cc5187857e09f22a2c2bd050114ee29d80a70a8946162a4855ea307005c012842ca30301e40f182bf050145f6286917ca2ff160c2be80e6a29b10048a6517d8aea4572679c07b0a0e100425b4cf18ea20dd41ca831499db33b467886870d2633ca678ccf90d1233c2676ccef19da1a34675517b800a45e611182d322ef208c8bac917108545ce28681a70b06181243ac91710e945c61cb8798a2df11143b78442a2db23dc400516b888a45a633786750e91459e056802883cf07940f38748a2cb141c22151638a1212da8b0c5110169457e2ea84eaa2bb0674302515b89e6149a8acc5d509dd455e39a8781161d455630e85030a85454e3c18c46a2a3245c450514f85761c0a8a6c07b0a0e12ba8a5c5030a86028c30451499baa16bc6ee51478a021184303c3f90889180e30380b10c054516280913ca287067430e85030c114506280846d088944fe280846d088544f62368542a2771b6439f8731227317741cf8798a26f1cfc3989135873217743cc513383d209f2468c91b11a144c62ea8798a25f1d1c39c837104660d32896c67f224d14e631487288a6314c429c80b4923b247c48e512b81ca05922a9c5510aa600a2894c6e3013d449e0f482bd046d44962f1854d0b6533a628e852119d1) (q (ReplayFast.packedGroup 6 0x53c16183c507820ccc1e38af307dd053e8f1814f028e3aaa0a7d1e103ee0a8c79688211bca0a847888ef303ba145c0b692031d0e012c13f8075012a01c41448b03077a0f1c16791d310863dfc3dd84db099a1ee44178f651eea09cc01983f3029e004a8f1c8211bca3bcc8f18eab160647fa8f1d1e103ee0a8c79688211bca0a847888ef303ba01c414491e3077a0f1c57951e39de61d0439a831d069a08849138ac5958a208a579c78523c520868f081f705423c4477981dd04a63d0c90c812b1cce20841928af2a4333bcc9108eaa8a2f4784915831d03ee0a8478885170f761fec41191cf1de60d0473388210211145e91591e103ee0a8c79692191bca145c75582890e821cd43e8884300b2489c167802f078e38ec1e0813905860d32916c17b240548ae8f081f705463cb490c8de50a2e3aac1508f1105120ef41e283c707c20b0c7a18ef303ba0b3c42188470f761f0c41187d504420c949138e66a45300bc02c52278246489602c802f1c75486628b81451d55145e90c82c31de6145c9108de48a2f47840fb82a11e2248641618ef303ba0a8c796807116060ef41e38516960747840fb82a31e5a0a8478881dd05120c741108b031046399c3dd833510863d0c911c3d5059d48868f081f705423c440ee82a31e5a06b414482531e8647fc1ea831d243f0b3c8bb8220a43b245c4115219835a47840fb82a30f160f141e0836b07dd47860fb878b0f0e478403c80a9243a0ac28f0ce1303ee248c90b8eab00da1e2c3c39219056248740d481a503423e1c7338e8702e2478290ec1f71246485c75582b91c260a241e083c7243a05b40b892031d0d487603681b1102e1efc3ef8081005a093c6f2521b9232202290cce1303ee248c90b8eab057201b414487850f060a741438ed10046009c01b91571d0e05c404087dd0f76201c90c83c1016206a40d284b71f0e399c7ba80d30b5e056290cc1f705c2248e3c587870f060abc1598079057e1f1213fc1f70f161e1c3c180a1014602941e082e504fe0abc44ac2b30f8b078c143427f83ee028c05283c105ca3cb41e380a701420a243c28783011602f42598f7f1eea01cc8e941f786be3c440fb8923242e3cb41468e1301720d7c7888923242e3cb40fb828d1c2601d41458ed10096024c0bd8e8702da07dc1af8f111246485c796828d1c2601d41458ed10096024c0c18e3b00e21e1406888951cce1f1408487ff0f861fb404f91b923763dd47c384f304fd22560fb835f1e22248c90b8f2d051a384c03a828b1da2012c0498097112a46e47ba85af1f0e15dc0cd87850c1a180c05981cd078146e63c2878319e522563c28783112a46e28e3c9190fd52256796828d1c26060c71d80d100e222547bf84f3238d225625c87852286136c7c38f652376225290bc19b05720f8c1e047c59246066c3e28f43063a0c941e282c31de5248e1af8f111d56248c05181a9034a06847c38e671d0e46ec8df9212912b0fcc0ac8493101a23dc44a521380e2477a903c8150365474606991d0a40b01c41ea920e92473aac3e2878b124605b4902920307de3a1c1e080a5237d46ce3c591b292470d7c78887c523fe481c1a08ef303ba0c747558923014a0f041e3921292470d7c78881f712461f148ff920706823bcc0ee831d1d563d0c038921524220ae479649238f161e243c1807500ee0644495826f124548561ea9213844206c44118917102948461e080b5078e13c4907c1b1241b027c905d1d510294826092818ea40f1f148ff831d1d561e2c3a087351cce0d3416183c1078e0fbc41081090ff61eec40a81b1240b05b49018e87237e05c405d8e12a4071e14900c07702cd46fe8df817100ea384a8ffc78b077a472e1e282b907dd1f161af8f110f8a47bc8e58f2d07be0ef418e83331de60774126825904423b446f291fd904600c48fcc7bb23ef1f4402c51ef83360f841e051cb86be3c440fb828b1da20a34709804b00ea1f143c28eab04a637948e5816d0126028c8db8167063a0cd41998e871cce3bcc8f2c0d303ba2bca8e5c071239606a40d281a11f0e399c74391e1a376477e069809f23a31fa43f587ed0f761efc3e1881510121ffc0d981590bc6042a8e5c071078a0f0419983c71de6077428b5157834246a23e2c1f706be3c4403880a501560b0c15c8ef31e5a0774145828d1da2384c025809302da455c1de83c707c23aac28b82531bc9145e0d888151032206c3dd87c30f8a1fa441187d51092027c111805f00b20b5c332851700663dfc8a38f64a2af0d7c78881f705723cb41458ed105863bcc0ee831d066a399c1298de51607088441187bb0fa22bcc57dc00300b12bce0848aeb84422b9e40088f710512b8e0848ae180b22b5e3fd8ac5922e1f4235cc81704e324643fb41f78f0a07dc57586b904e21eac56346b98f0a24f43c180a3035206940d0819b1f0e399c74380d3239646e2138c3c706be3c443c281f7127a01c435c827106be47e478848fd8972124a138c1f711fa2bec3c587850e821cd47338271078a0dac1a6823315c62b141f7824515ce1a1c7c54ac59cce09c41e3835f1e221e140fb893d00e20f8c79691d31efe241606385ad8a0202d2138c3c706be3c443c281f7127a01c405280b305860ae41db8ef31e5a2ac48e883251d560f847a141f786be3c44038878503ee25448f785ad078e) (ReplayFast.packedGroup 6 0x92c4188eb51e520a3c0ed870904ea2bfc3748b0ca3c3393c78a80711e4a13f48f18dc7047a478475a91a9240605e406692431c4d478e0169238a3c308f409b92469453248c161878b23c60fbc1de83c1063a0d040d481a11452495c6fd4a298f161e240c8807124da0a3451491e109fa027c3f687c30ffe484a8f1c071058608ec1998247077a0f141e381a923c649bc9198df3247636a2937ceb52476371a919c071051a476a8f1c7850f0613ec67991e2a45f2a84491835f0586053c77a8df924de48cc199922f078949be03682c3033649bc1e083c5078e0c741a08e4b23b649ac1488dc3047a3ac2937c78509ee13f478291431e11494e06680d322ae39ca919c06d05861e2c1f78e91077a0f041a081a90342392c78492331ce528a67528e8324a605c451452138f0a1e0c084800d01a6484c6798e7ea4db37ac7068ded09fa496a935c09f0fd21fb43dd87c30fa21ffc934c05900060422925c4f724954906920809ea4cf1adc79a526581020b3c931c7df24c32464422525f80f613fc05a525780e20b0c3c583ef1d260ef41e08341035206847278f251cee48ce27e817123bd2aa63c18b99157209bc5fc4aa1954208ec550804b058601d40fb814f0f16486455481a9034a06840cd83ef077a0c7411f8233246639047278e511cc60f543858c84a467495c27e878b07de3874919925b1ced4976928809ea467387403a923324ba0f5492a8c8505121c2c0498f0d02da481292ece6b24b7034c926d24d013d496648587fe990b1e0c64252578f160fbc3c18f251f06494c3858c85992232243748c84a4ab0f548ed51e19c82394472f83d523c1494e75283d51e7948ce7288e7901a6042491992518ffe493e48587eca49b1fbc91ed16d02112aa61619219154201d40fb814f0f160f041e280b5078e0fbc1a0922d15520a2491e524b813e1c44920c7f105ab0b543e4c7c9109548f63c28783247a39dc77a8cf30a02143478e8f211e4a1adc2d78d5b0e1208fc794523d9c3a49228e4c6b71cb1387603780711ce52aa60f0804b00ea1e2c3c387410e7e1cf43968097248a0c5c073821b22ce08fc210865a95430b0c03a81f7029e1e2c3c387410e5a0aac8e48e1d07820f141e3831d06660d0418a921907de02d49169245248248f45508aa906123c549258e789553389c9258e1895431e0c5548aa304661ba4550524b80de492627891daa4831e2c3c382ab07de49141e39247248248f6736806f2479491e73b8eb51c9e3c5471380d32485491603a81832379490e184835d021248c442f524180ea0a2c7398e4b01a60714049802b00822b8c6e1523d89e21e2c3c382ab00ea1d0439f8e451cda3ac4069923d012e024c25c818301ce459c1f8849b02123b043fe86b70f7e48fe4488494a47b00ac0208ae31b7548c648b87fa9c3b1e2c3c382c300ea07dc155814f014606a40d281a1033648bc03892311c8a39b47458ec909fa477c03a816d02de024c0248e1ca463053c161807503ee48bc038819b034206940d480a30f161e1c15592311d2639dc7278f2509fa48ec6e38041012605b48ef523b806248e602c9237813e47568ea87d0a463053c161807503ee48bc0ed8071033606a4058878b0f0e0aac3c28783051648c419983bd078e0b3c4218cf30f7620bc13a86b723c548c63c583ef0f0a1e0c9189213246b33cc74f523180e248c442187bb0fd220bc13a923307aa2b44376809ea4673cf427e809ea46301d43c28783059e0b4c1ea87111e72484c5178f34a45f066c0d081a503521e2c77a8e731c963c2403780d309fa027c3f487ed0f761f0c42187ff245e0fbc1de831d021148be19983bd078e092416b870b1e1948ae47b880ca42701c427d86b704ea470e8e18830a393008c8ab802700321e2c3c382c300ea07dc155814f0f0a1e0c115822d077a46dc1e283c7012602c40d481a5033605b425b83ef049247249098e4f1c8a38f472c8e5f05161adc2d78ae4a4271e0c8f186b724262c2458286e515f9484e35b84fb0f0a1e0c909828b1cda3b2476685af0e16356a909ce931cee484c79251c9a392392a90cc78b014602e48d851e380e23c747608f6d0516478627e91daa39339cc7848f0100de034c27e91c883ef1e0c90c414f8f161e1c3c181f723c201d40a7827f0586478c155921983d20a1a8f1c1f723c609fc0a78ed1063a0d04733921902121fec3dd87d104863794913c03100b148860ed807109b613347b28f75007e0fcc0095219819a034c8ab8e86a3f70ccc1de4b03a2ee0b3a13fc14f1da23bcc0ec91e100ea09fc0fb8b031e5a0ae414f8f1100e248641e2831d0442209c48587ed23f548660fb91e1053e3c4403881a9034a3e1c73391bb013e1fb43e18827239e0c7419283bd07be3d0a8f1c2e1077946be15c82e107812c0e0a78ed11de607648f0807503ee0a243c587870f060b2c15582bf050e008c8ab8e8700de145c15f91e100ea09fc27891bb016a06a47c34517813e476c3f683c70f860ef4413831d0441053e8f081f705120a841518f111e5a01c40a781a91f0e46ec04f87ed0f86209c28b8ef323b6473c410c3c7063a0ef228bc14f23c207dc1508f1100e20a8c79681a91f0e46ec04f87e90f76210c14482cf029e066c75591e103ee0a8c79683c707aa46bc1de414fa3c207dc1518f2d05423c4403882890f16))) (q (ReplayFast.packedGroup 6 0x3be48d884fb00e6479c94e8f38a4a72414334922f11ea0afc39a8741069a46c40a784fb00e6479c192926b2546494c8f48dc2a4a748bc47a82bf0e6a1d041a683bd078e46dc27d878b0f0e1e0c12b82ab254a04dc92986b724662adc953c28b1be5494e9298eb12486388a952c1c514694a8e39e87350d0647bc35b8f0d25431c2c3338bf2a3df1e0c5fe8bf90dca2fc28d8c14f09f601cc33491e7120a1e0c3a087350e5a46c476986b723de0d349178edb077a46dc1e392a1254636fc12b8eef0f021c2c3bc8d9ea547027c8ed91e30fd20a246fb87bb248a1f449148e20a5433b6c769878b0f0e1e0c3a0872d05563abc130831505162a8c18481371c4147be0a7890523ce13ec039809f0fd21eec42191ef1dde1c2c16b83c7253f0dc41de51ef84be09546df923b1d5d46c627d80730f0601e415f8283050e0a241008eaf11ea48bc91d8dbf24f2097c3858eee91eb1d0439a819b23de0d341e24669920a1e0c0d291b1120a1e143c1866911ea4a566798ee2a4e724643ef51ffa4e61eec7afc7d100bd23d60a78905034a250c47a8669252a38748f387850f06199c67992131ebe3dc47b6828905160a3427e8ec11c0a095403a804b013e1fb43e18827239e0c741de91b723ba47fa94ec71124e61eec04f88430fda0b5c3e183c7104e0ef494dc31d239d19ae0ee8275105e20c43dd87bf108620948e7831d077a0f1c1674669829e4a5435b84fb034a250c70e91e70f0649cc3dd88430e1e0b5c3d58da08b631e94622438ba4263dda168c6670cd219ac0ee86b70f161e1c3c2878304ea20bc41887bb0f7e210c41291cf063a0ef41e382d10dca2c246af91530556083c2d8838b03ea362c32685398e5214e446752998f36357a94ac1a51286387447a814f23ce24143c287831da639cc67992131e023c2427d85af013e1fa43f587ed0f761efc3e188431122209c94a8221063a0ef41e382d7252f1b9436f8d5ea52b1e0c3c28cf31e0213ec00884990dbe1ba46b15287817a49ee025809291eb06944a1814f23ce24143c2878319e6484c47a927b1da63c247398f0109fa01cc943809f23b61fb41e387c3077a209c18e8224a52704ac6e15287834a484c78485af00e64a1c04f5291a41228d2943c28900e61fac3f687bf0f8620244488827044a088c18e800d002246dc1e28159092602ac0b684b900fe02646fc527b834a1e0c8d8c079057e0a0c143927b078a080419a8263034a1e2c3c3825704be0aac09582bf236123d60d292131286053c8f3890511ea3d7c35b928f1cde4a1c775528f80e2077492b928d84ea4a2e4129289923220c2943c14f120a479c0d288f51ebe1adc27d826d00e21e2c3c387850f061cf439a85af1aaa2b9434186a70556082c12a8d5d16be027c8ed87ed06b61f0c76d882724ad3d7e03881a524261e0c3c28cf31dc63db40ee84fd0a2d23d603892130f061e14679894305120a2c14688f50e221c2c1668f5f2511493e92788269ebf13ec35b8f5f00e21e2c3c28783250e01d48b187c3104e495c7738e6f1d5e3bbc05e85010b5e012c23582550a8631b4049923f839a0fba7afc0711c1a3b247758f7700ea012c05e809724ae12e426d88251ebe1efc1f9923e91eb484c4a1928b09f61adc37788f50f86209c94692571dd54a363c287831ab6495c2d78e6ea51701c490987830f0a33cc944cee31eda495c27e91eaa4271434909528780e249fc6fb528582e2027c04192838fd2245c3ee527b8f0601e415f828324f6248a542c29105a528d603a8041012528b65168a3503f62a12620c78318821b8461e52098f161e240959208a5031e2c3c480410086064a517c4ff145d49fe8f592568f97027c3e587f2a4fb47ac112527b80ea06943c182bf05060f14150833504c147668ec82d6a4f3476416952778f7649ce3f4809ea4e3075c143525783ba088a517c0750f0a1e0c517523da47a20a2923c82901a648f2917c78b0e821cd41a683ef0779479e8f38075029e28a44828ed70f06495c05781a50342393c73b806f013e1fb43e18827245e0c9478a92471e52199c11181d703ba0a1c77a5257a3ce01d44828ed7029e49c49398ef524ee02cc92b81dd0f0a1e0c4a18e7724f2088c6798f1d0d6e484c79285af1abe1b946ad52138f0a484a93cca2923d549de4828ed7029e479c9398ef503ba01d49388a29078a49d618e91aca4e701d43c587830e821cd415f828305420f041e2836b069a0fbc0958260a4e31e0c03780711cee3bd4937d1a9057e49b60118286a4af393c514809f0fda1f0c413922f063a0c941e28f15057e3bd40ee82230cce3ca4923c25504be49ba917c7830442473c0eb8ef5057e0a1a8f3c14f1452241476b89231bf60d7c0368ef523ce027a909c5830c19479e0ee806d0f0a1e0c3f487eb0fda1eec3df87c30fa220c441382230cce3ca46798f1d0d6e09d41478eb504ae371c8f0c02d00b12a860a28dc694531e143c184fb12a333cc78e494380ee479a482c14f245e01c4550892305861e14514819b23de0f041e283c7063a0d0411991e112a237ac482828b1be608f46d4926b09ee13f470491431c1924160388943249624147044951878e1e14146923309e213dc27e8943016a031c0ea86091eed250e3c18951128e1ba44a151e180e21e146fd91e122863c8427b809f23c61fac6e387bf047a) (q (ReplayFast.packedGroup 6 0x1e2c3c292f787d2065c0e28166a5eb1e0c3c5872d0e6a4bb41f382511b421e043d68da2a5db01dc3c587850f0609341c183eb1b46065c0b381cd0f5e35da51bc94307460e441d38a369553250c1c882890e821cd45544a3792860e4414487410e6a28dc554c34b0f4e2aa251bc94307221e0c51b91b3975e0e0c3d28bfa946f1e0c1b583730f4a322a1c8c7410e6a1e0c5fe834b06d60dcc64687b11b450bde3c5872d0e821cd43c1838f07220bdc17882ef0fea2ff45c18367062e0c5451b92c112860d2a51bc7410e6a39ec9738a371b66219c1e081a5069a4b2411c8904946f4b9c144878b0e821cd411e824f069a39dc0d2828d078237b492283ee8feb4bb43fa91e71b664be48d992e7051228dc90b8e77051a37b497a8a34946f46cc3c587890e5a1d043c192f7031e0c5c51a92bf146d4be612c82531cee0a2c73652f79cd639e497b81a51c7a04243fd8801122e23dc42f882906ba473c1ea8e6f048639da97bd2e70f161d0439a83c507820fbc121812506994bd60cd81c507811fd61448e7b1b9e4bcc70089431caa4bbc71681090ff6200448b88f70fea20a407791cf00763b7c11e8ebca5e70a3c1468ebd049e3c62976d2ed25e639ea4a1c19f12854bce978828900b21f443e989171232208c3fb91cf1dbe03bc700828f051a3af411c8f1881df01dc3c292ef1c5a03bc0b6816702d2028c00b8092a5df01dc3c292eea5e301dc3c2802d005e380471692ef81ae05f40b452ed80e24b9c8f38867078206940d48e3d1d06042440088f70fde027c974c4f9237239fa433d2e70f060f1c9758e7925d20d744338865119223dc3ec882900b2473c0188e6f047239b2974c2891cee0a341458ded1cda012c97452eb86d60dd458f52e980ea47763c583ef243247728f3d2e70f161e243c2807703424b040b392cb0782479c03e81c503294b9e16382b905a1479e0d0894325821e2c39687410e6a1e0c8f382df07be0f1418b834d04662dfc37e8b7725cb1b940a751e783421e2c8f38dfb058e48b492983eea59706844a187410e6a1e0c16582d1058e494c1e292cb06994b8e17883ab071d491605c9244a5c31e0c16392df8a0a1c0296ec7f712321f4a96dce730d6e39fa8d9c0a3017e46ca8a4d1491b654b663c192b98a221c02924d2b905961e2c16882c724920ef41e2819b07dd49261af92b9259a0b2c16882c70e821cd41a681a507820f1c92452d78a1e1c0296ac7830e014b4e28280b4a493250c70e9248a5a3199437e52498f06492438052cf8a221822966c2cb05a20b1c3c5878325920fbc0cd83c5259708cc37e52c9877a08cc8cd52c789f24a52962c1a5066a0f12961c0b714694b0606b9156a37b028c05491bca57f4afc9608de902de37b2960c17502e2386295fce1b1cd605cc6f752b9a5724af6163878324a64aee0588700a5730b2c16852b78212034c0678e18a55f245c41752a7a55e4a9c6fc52b58f0a1e0c6798f00a55301e415f878325514ace4858826a563042472552af85220a34758526f903248be48587d480d71e0c035806f00e239bc76981a124dd1efe3c2878309f64a52334c09f24a20442168c9050f0a1e0c16892950f0a1e0c67986688f7747ac1114669920a19a494f87350e820d341de83c70f7e0b440a791e71cb23cd4917832503ba088441187bb10860b3c16b826f0dc22e72950c73d0e6a1a0c9508f70a557247c4344f7b8e221c2c7bd525387820dac1e251b785164a3a3dfc90523ce19a416891b725561cd43a083bd069a0c740a787850f0633cc03887830e7a1cd477181dd239e20943df883104ea0a2c76082550d06494c7b852ab829e1e0c8dc8f011dc601e415f8283050e0f0414481d7035206847b68e7f09fa01bc28b51b7a36e0b4433491e7120a053c3c2878319e648ba94ec0b1078948be3c18f011dc601e415f8283050e23d4144802303ae48bc8ab836b1cfe0f1403781a90a2e13f47b651b785a219a48f389050e821cd403892ab069a48bc8db88f5015646e472c8ee31e6a077419291cf104a1efc418827505120a2c1468ec1253a3812955c2d123ce24140a787850f061cf439a92ab0d064abc9298cf31ee14abe3c2878325294aae16889050f0a1e0c94a91e704aa01c416887850f0619ac14591b199e63b023e1cc8b0f4a3232168c14f05a246c427d80730f86479a952c783190632143728c8ca53f0e0494f47c3813e1fa43f687bb0f86210c41391cf063a0ef41e3870f05ad0b4616891b1029e13ec03992a506be027c3f687c3104e4aac6e1825f04a63c347588667255b076411152ab813e1fb43e188270fd21eec3e8923b1d62016412a80051e1a199c11152a585a2053c27d807323ce1e2c3c38289254a0aac12a8f0d0e1649e2952c92300ea0a248d8814f09f601cc8f38783057e4a9414352a985060a1c14492a583ae145a951c83124c20b4a929c70b0cce364a168d1b1029e13ec33491e7120a1d0439a834d245e0ef48db819b11ea0f1c05582bf24a6392c9198deb245a38f416882890516391494ec04b23b90b4635b807305a24a3a929c9050cd248bc47a82bf01561cd43a0834d077a0f1c0cd91b72362053c27d807323ce1e149298ef9246637fc9168e7901a64a748a18f3d0b5e077428b809f05120a2c3f58eb90f7e012c404809302da056294ec14f120a19a491788f5057e) (ReplayFast.packedGroup 6 0x4b9c1e092cb25821e2c3c4872d0e7a1e1c3c192170472091417381950cba1bf403e814f10ce479c14981fb1afe1b946c3429385263a2c038921090cf1e0c5c18d8b03f60a6a077c78310ce286414482f706be39cc97380ef242e066c73b83c105160a340e781c51cda49ec6f640ef8f06219c0778bfd05120bdc1af8e73065a39e497387410e6a4adc737834d239e069441183c1122e0f1c42f836125fb1eb46d052b78f161cb43a0873d0f0e1e0c95b8239048a39b418a9308a56f1e2c16883ef259128de396873d0f0e07d4145865d048a39da433c28905ee0d7c739832d1cf2387497380ef10ce0a2c1478e771bda01d405d8a371c7a4adc464882b239e39bc1218db3006248ec02c84f10fa202d448b81a90ff63a0c2f7810ea56f485c7358e3d017601d4401881d256e0124049816d0f5206ca51bc35f1ce606941e283c106820f1c73791cf1046245c42f87a506c1219e14482f706be39cc1968e1d25ce03bc17a8869123e213c7368a37034a0f141e083411cde473c41588c90fb24bf41278db310ce0164177802f061d4bf6144835f1ce64b9c1688e77051a37b403a92192337143c05a4a37a5ce1d0439a8783146e0f141a6823304722aa637e82d0946f38f43c287410e6a1e0c0d48e83146e2f641a68233077208e48cd82d0946f17ac2f6885da4ba043a3fac8f707231fbc04f432da53e0bda193c2ef06150bde07782f71cf6250c1c883271e320cb41268ebd0f564c2a196c2f701de39ec1448b3b15523bea193c0ef05ee39ec4a18e5505122cec77d839105ea21a448f884f05160a3470092ef1c5a033c3fa82ef06160d4c55440ef85ee0bd4436891110ba21a448f884f05120c741788a3712864c1472a8b3b1df603bc76f92eb1e5e0c9c97e832ca5d708ec1208ebd05163c62077c31d260a0a2459d8efb00e2250c72a83251e5e03bc145828f1e32380412c8dcf25d6068c7a6923b262f13e498ad1b91e914bae05d80770f0a1e0c0b58025247613c405a84b705764b767a484fb1ea92cee03b878325d503be797807705121e0c75e830b04a609346e78f1901de38041468efb0fef078c14240efa5e2250c72a92ef1c5a033c91492dd01dd0cb64a1831d260a395403b82890e5a1cd43c18edf065a0d4c59d8ebd047a078411f82391b9e0a143c08f1925e23bec14680591c021f4c97789191c5a1fdc06780ef06aa0d5c6454b3b86a6250c18e930500ee0a243c18b3b235202bc0cb82831df60a2c1478f191c02090c977814a96771d043c5872d06a607d418a831d260a01dc14487350f06008c06b82851c5a3bec184828b16763c641ac8245261b1e045c05307832e48b47005305a5ce4c060d083c4946f0bc418e82f705ea21b4488885d10d2247c42782891cf60d7c97383bd078a39cc70e81a5033638f451b876126020c9494f8e78a60339ec18e92e7078a066c0d48e8301620ef43c587831cde0cb41a983ef0472090c3808e6d1b66053c8d9c4fd247528de3c5930103ea28dc1a9832507de08e47374a378f0639e4185837517050bde144878b0f060e8c51b82f707560e9450c8c8d236639cc14182b525eb0e041f351b38f0628641d182890e82250c97a8cf1170646cc975c2850506008c05791a8a3671cb439e87870f06392c758832b064607ec7698ef91b16092432e42f7946e0e8c3c587850e821cd43c191b3074e0bdc975807712860d2c97b8baea5d70a243c18e73260a01e43e151b3946e0e8c144878314320e444a18e73260a1f0e0eb828485ef1e0c17b836b06e61f0a17bc78323662ff217ac7410e6a1e0c17b83a3146e0e4c17a82f105de4c144a18391074e4c1c986823b25d60d445d7530d928601dc3c5872d0f0a1d0439a878306962ebc58f83e9062e065c06b816aa60f1d0439a8783260e4bac678834b163d4c1e3c5872d0e821e0c59d8baf06ce0c52982c2890f0a1e0c7398079050a0a0c01381e901660b0425b8e6f1d0e39fc110807309f647aa97cc7f1013d28de1d18289146e4c1498383a716de4c3497c823b04aa09346d98e6f1d0a39dc8e7828d1056208c6f688c9122e01d402587d910860b5c38b8e81017a025c26d8e7d2627114c988c03300b94c365b7878b0e821cd43c1930d04720d247378baf239e0fa441588c9100604bc09d92b71c794c365b7878b0e5a1d0439a878307ce2ebc1a48233047e320c3c08e8519161a346444b778d12322a5b7c2890f161cb43a0873d0e6a1e1c3c18e6d05160a3c73b8ded26160c549868349046609143c08e850cba4c3c5b78b770d122e02987ce7905121e2c3c181fb061231f470c924507d14c3673c878b0f062ebc58f83e90612491470c530b8e5a1cf43c3878304b619749858baf17d207ec975530b86d60d9c59d81fb18f94c1e1d1872d0e7a1e1c3c18bfd260e39b41458e772616096c1b39308a6171e2c39687410e7a1cd43c3878306920c541229309970619740fd8d8aa60f0e8c3c587410e6a1e0c98383491cf208e473b83e707923232983c783049a0dac73b8c8d059a3682982ca370f060eac1d28c8d26020e04981c3a30f160f9c73c8239064239ba980c72d0e821cf43c387831cda33c41458b831cee07ec6c5865d04b61aac73c83571b4528de1d18783146e0eac1d28c8d07024bf2766c1fb0d263b3297fc26d07ca48b49538dfb051e3ad297ec07725f7)))) (q (q (ReplayFast.packedGroup 6 0x39e41f387811d0a0f2463e8b7719052b9673b8e7b0f161e1c3c1898d055608ec73c83e707922b6e58f8c0a931b1e0c5958ac290d309fc17a878b043a4bd443449478f161e1c3c1807900ea0abc4a3486984fe39dc17a8e7b0f0621a48a98c0b07520f245cb83711cf121a617a8e7b0e821cd458f866b86e20d22196c783239e08849388e7285eb09fc3c192e705a20bd495d83c085eb09fc07782f51cee0cb47379249124601d416892e70f161e0c1e392bd24320fbc0cd83c5016a0c742858e7f00e619ac1678e73108e0a1c48581d7104e0882196d249124601d4973878b0f0e07dc96682f784760aaa17ad2e70f161e1403b82f484ff03bc3a087350f060bdc973832d04fe250c98281a124a60f041a682e104662c1437e92e515f909fe077832d05ee4b9c3c2878304fe0ef41e282e103522b9474185eb0bca2b6c2c78aec84ff03bc19682f725ce1cb439a878310d20b841ef835f160a39cc13f824504661e047428afd0d1a2c1a13fc7831cde4a3c33286e50dfa09fa434c0ef05ee4b9c3a0873507820694434929f069921a697383c103523a0c054823904864b240fb8e6d1b66053c70e91b2865b0bdc973872d0e821cf439a87870f062c241708da1077a0f040d081a515ea2dbc1a642f785ee1cb43a0873d0e6a1e1c3c1832d1cf626341708b1f10d20e9c6d08af506922dbe11c824504663a1432e8d970d0e362a57ac72d0e7a1e1c3c1824d04b60dcc742865d1b461a4c6c5486985ee0cb473d898d05c22c7c16d87410e6a2bd4119834904b621a47424af58f061bf49528e86931b0cb473d82f70e5a1d0439e87350f0e1e0c58483a707562b2c55b836b160a0d2411c824504663a1432e8afd0d0e2bd2196c2f70e821cd43c18943065a09041a8898d163e0b84595cb0907562ada58fc783163e0e941d58c8c963f1e0c5fe83a7175d2636196825b1ea221a43c187ab0f6a3682434c7830e7a1cb4126878704b6197443482410e6a2b2c63e82db19121a1c2d88c8290d30b841c18b0515ea1a4c583432d928601dc3c5878525ee1d0439a834b05ee1cb439e87870f060cb45d78c89191a0eac72a8f2f064a3b7c11c82450f0219747a88c8b0d2631f2196c7410e6a0d2c17b8783065a0e9c1d28bfc865b1d0439a834b05ee1cb43c18e55065a2adc4348251041e1e047a88be917f61a4c5fc48698f0a1e0c5ec8f2f0f161cb43a083151d7a2c7c184830706b60e3c5fd88690b3e247c5e387f791564662196cf2f0f161cb43a087350f060c941aa83591dbe08e4122831526190bde3c5872d0e821cd43c1915315860b8416d8c4318160bdc19689430fee0d2c5cb83a91caa3cbc19283551dbe2cac11c83148fef1e0c62191530e5a1d0439e87350f0e0904126825b06a219745cb8c3b07523d443438c3d0b634b5c341432da2a61cb439e87870f0639ec1d48b97065a093412d83731d0a1974622869318750cb673d85b11cf10bde3c18c4322a60ef41e080b103420694380929f029e1fdc3728233187903be3a087350f0603bc8a9832d25ce0bdc4a193050342494c1a68233188630f437e92e485ef0cb4973828906be0bdc3c180ef131a39cc94f8b6f1cde1fdc0ee81a504f20f14419831d1d9b242c41391ce96df1e2c39687410e7a1e1c3c18239048a39b418a865d23ce2caa3fbce3d1cf21d0439a87831cde0d341928b96865b0bdc07791530e5a1d0439e87870f060cb473d87f7049a096c736865d187607ec5958cf106ce302c51bc3a9172d1fde73d8783131e0a243c5872d0e8239e42d88c0b05be0a0c73987f726060c8473683151cde0a3c51b8b2b261e37b23fbc7830512263c73d8e790b62302c16f82831ce61d0439a8b9716de08e41a445b1a2a61e2c39687410e6a1e0c1d48b97069208e412283150f022cac1ad8c44865b454c3c5872d0e821cd43c18943065a0d2c5cb85b118160ea472a8f2f06aa0d641928b2b188a3b7c18a823f0f0116c63c1898f25f50cb68a9872d0e7a1e1c3c1824d04b6197461d87ab18160e0c1ba8c4516563b3462142f781de454c39687410e7a1cd43c3878305ee0cb44a187f70b623c648ee8c0b07522e5c1a88367047609245958eb50cba479e0fd8c3aa3bb0a2459d8ef51286393c78c87f70f161e0c1b583eb172e065c97f832b04763b5a2d8c7f70f06454c8ee8c0b070616c28eec783059a310a3fbc2891676250c8a9878b0e821cd43c183e70696302c5cb83a91e323bec79783d5051a4c1c74d432d81de0bdc3c587831cf639dc1968e7907ce0f24605432d9cee03bc17b8e7b0f06263c8a982890f161e1419680a5015e02cc3fb8e6d05160a447398ded050a0b0400c8e8701261e84741860918860b3460581cd07d51fde07782f71cee0cb43c1898f051208ec3fb8e6f01661e0c4c68e73059207745c1c2791066242c4138aa9a4ae286633286fa865b1e0c077898d131e0a241418e73051639b411d82551cde3a140ee82791066242c41392570cca199c37e8e8685ef0a241af82f71ce639dc145828d1cda37b4025929f05a24b9c3a08735065a0ef41e092c910cf06941a6432d8f06263c8ee42f7a5ce1e0c4c7878b0f0a0bd60d0816724a60f04149c1c507dd03be3c5872d0e821cd43c182f510d2247c41c82f725ce0cb40778943260a4b041a6831704662aa403b87850342059c0b693050466) (q (ReplayFast.packedGroup 6 0x3ac2994d31f23664c9495a532799e63d22992c07124754c7e8d9931d029a03bc0d08073263e1adc77d83231df208ec990d23b1d614c7e18e931d03424c7c990867f26473d54768832304763d0a990c0b1015e1e0c11b870503c23b4298fc07324754c7610e814d01de250c72491b31c9646e472c86b71cce4c6e05880af26071e0c4bdc67f0e0925e63098528843b068c4a180af12f625e472f92ff043a4c0c04f87ed1216209c938c0af01521e0c8e7822124e2392a10ec943034225e472a81971c8225ec3a08735043a0d440a680ef0f160fac72783cf12d22bb298cc0af01521e0c8e7822124e23a42978d269119220ac110800d000a2b8a4bcc97b034602bc054878312f249a4464882b239e08849388f08a4d31f64401926892f325ec05880af0f0625e447b87ef10520884112800b0cca027c382924f89fa46ea4bcd2f112f6250c0d087410e6a08741a8814d01de065c05880af0f064c64986931b12f21c046008eab0dbe44a49278224a637065c05880af0f061e84985531990362004978897b128606843a08735043a0d440cb80b1015e1e143c18bdd261e1e8497b930b8e023aaa978c97b128606843a08735043a0d440cb81a301521e149788e9b1e9a01643e887d50fae245c48588f70ff620649868109021e2f7406685e726154c3e3c28bdd074e2e42986c81b100202a43c28109021e03342f1930b82d205b40d9530791ee21ea97dce9122ea3a2a97bc0a90f0a04240d880cd25f525ee97b897aa417027c90581b692f7053407781970342250c3c58e411caa4c1c1f592e5079e2bb44bd83ab13452bb64a181971c82068472a83cf0346397c97f80af23b60a2459d8e4b04de2bb460853098e02399a983c943260e37ac01681a31cbe4bfc0579303247147e68fc87e8a60f250c0d18e5f25fe02bc981809f0fd2245c3e892ef2452385a981c07100da392c9468deaa5ff1e143c184f919e6396297bc1a106564bc402c87d1122e1fa497b52fb82da05a297bc1a103463d343c2878319e63d2403992ed89f2027a972cf190656393a966c2b926014b2e51b8c0aa38f004c04f91c70f7920de4648836a5931e0c75a8ef500f21f1219ac335128d4af695e8e86a2eb078c8ba52bd87123c42443c90b110d4ade15a8ed2a51b01d43c1829f050549963c184f10f7e3bcc925c2bb0e01479e941809ea2a3027c29491510fd1477606880cf1cde250c72451d59dea0e2478c51b380f22c226ffc16d02e22c7c6ff51758f0601e414e8284a2a749bc0d851238f4a363a6cbcbf30756366a2d8c73d0e6a1e0c2d84c838102016c63ed22f0fc130f606981089877068415c83c097d301c41394be18f161e1c3c182b305622f1e15a828696131e0c584486b923621aa5d7c1b102122dde92c881896df23dc41a4b2b915221fc3f34b1f80ea02ec151927a8f971f2c4544b0983d20af414347c791921f1a576c9430f0602c40d187011cbe1e847334ae5813e2ade8ea805a931b1e2c093812307d1251e1ef83bc917f246c45f48ad88d614fa434ce7b12863952417ce3d2582385a17ac91b115907de177830c82cf0bbc1c740ef8f0a1e0c077827f05ea251c43481f71e3220bc74d8167015e02c40d18f4d131a3bec143802703c612dc75e8f4900e613e492a927924763cbc6e7870104be3d543858f50931b1e0c4c687011ea9263627e8ae482cf07dc4178e9b1e32251c3c587890f0a1e0c0b581670046009406b8195131a3bec55b8acb1eaa2b9427884fb096e3d22572c071013e495493c87eb1e5e1c2c48c8f511062092413a81dd1dbd2b2e28792d4956f3bec4a387850f0602cc25b8f49156e0b1476f8a19251d2ade78c8efb00e23d5416484fb24aa49e4551cf2f0e1609247a8498d8f0a1e0c59d82870542024405982c11d7a12cc7aa8f4900e613ec92a927924763cbc3858dcf04be3d42417c94703ee26344a187850f06065c0b58167245a008c01280d702da3804716806d006a02043ef87dd1232245c3f5882f15460a1c05982c1096e3d547a484fb013d2a8e700806d0f161cb43a087350f0e1e0c77d82af04ea2b2c0ee81db1dbe3af411d834b1e5e0c5c55b83551545263678c878b0f0a0f1c1f5819702d6059c91680d702da3804716806d006a499217bc2871df507de4a189470f161e1439e87350f0e1e0c17b81f7131a2b6c1f383eb0706065c0b58167245a008c0e682af05660a1c11d8255041e02cc16086830c124bb457287850f060eac5ec8bfb17c22fa45f891ef0bca1a248914ae58f0a1e0c8a98c27188a30cc61d8c3d0bca1a247c141f7928e1e2c3a087350f0e0d441a5822f03ee08ec1b582ab15d90bde4a3878b0e821cd43c383c715da28dc1a8834b045e07dc17b4a37878e1e0c51b486985ea1e0c73d886915ca0f1c51bcb1f146e454a57ec82f22ea0b3a572c78b04fe0bd473d886925ea2b6e3c18ada90d321a4057827f1cee0bd473d80ef0e821cd43c1831d045e39bc1a4835106d62b941608e8715fa39ac1e78c8d0f42484c7414afd9d0e39dc3c2878307a232343d08e8322863a044ce924a95eb1c446214aed8f062b0c58483a715952b967398e1d03ba4a348e7486985ea09fc0778ae510d239ba572ce7b128e1e2c3c181f715ca08cc5768ac316120e9c565836b07cd2bb673b8e7b0f161cb439a87870f060aac11d823f041e) (ReplayFast.packedGroup 6 0x1fb448b890b1086209c16b82230dbe19949525233843a39ec03780a3015e02a43c181bd07ca4b949a08f5509fa476c14482831df648cc1458e0124f63af2923c0af020a01ac1c3821d11ea39ac9a9821d1cd602c40578783248e0c9474b83df26161b74168491b80d6041410e80af269e4d6c48d8e7b11ea39aa9adc19d03523a6a48dc0af020a01ac9a79351078e0e1c9a9891aa6b311149abc44d00b9246e74d9355064a051c79749039236240c394535585ee01bc3c28783044220ac46487f119e64bb47a45353870e01ac08280af11ea0ef418e9247a48e4c629a8cf4d11ea3a929a7c387266f0cac978530f851209ca963c09f0fda242c4139318a53f3a0c0ce8e6aa3ff11a42a1438780d6041410e80af0f0a1d0439a87831cde3a3c47a819d06a23b7c77583871bfe16bc94a4dff8f0a4c3c1d283a918590e1e05780b10f060e1c94f4a558f0a2e9c63983ab180d0e1e0358e8f033a3bac057810511ea3b7c10e8e6f0f420e1c7698389038230421c3c06b1d1e067477580af020a23d476f87a1258e1d0439a8351043a39bc03780b101521e143c182870506009c14484b71dc616bc6398bdd06463b6c1f291db1dad01ae10e8a55070e06a46ff8e6f00d63bac8ff9337063a0ef417092c723be05b40b781711c4246f46fb5341816202bc96a533794aa0e1c6ff81a91dd64b1c035821d24b639ba94fc7011de547fe1c380b1015e1e0c38082d09bff4bc418e83bd0f1606b46ff929f07dd37fe9788325063a06a410e80b1128e39e479e806f01a637fc75c803103b2489c3e887d5122e242c3dc87fb1032004c08581b707e215ac3098f3923a311a42214dff843a39e40378dff23a2027c27c91b91e690e1e1c392f1070e06b4082821d035629540578e6f1dbe034c61e9337175e1ffc6fb816d02de242c7108879237a4d3c76987bf87120eb21c3c1ad020a08740d58a55015e47fc7378edf06464cdc6fb934102da05bc71091bd269e1efc10e8e6f1dbe3b4c1c48edb0f160fac60883870f4a303a9a7c289251a0a8476b8eaf269b00c41678059269348bc4235341a66e37dc10e8e6f14aa02bc05487830362499440d838911ee3b4c4248283251a0a241678ed6a66f0874737806f14aa02bc054878302e206c4932881b071223dc76987e305060a2401680808f7f01bc05880af0f064a3458f8ed31d5e0e240ed926502de38848de828904e61c044188ef312321efc8e0526581a601bc99b8156a3ff06b410e80b10f160c941958e7b1e5e0bdc03780d323fe05b49a081b107d6206448587c10faa1ffc085856b24ca016c009844d07e2110a932c031049a3af28ffc21d065639ec03782f7020a028c054934526923d2c9a6802b005a00c40198e011d7a3d1c0498095163e0a2426892e51e9213cc8ed4a55843a028c05483c724ca0c741de8a55065639ec0379341268a0bdc9a48f4b269a00ac01680331c023d1c04a84d11e9213cc8ff534d843a39ec069806f016202a43c2878300b61f4448b87b90ff6004c08583f10ad612dc7a483f31e8e4d2e2318442a6934d1410e8e7b01a601bc0d68105035602c405487850f064d2c02d87d1122e1ee43fd801302160fc42b584b70c063d243079348a697028c054802b005a00cc700934b1e8d4d2610e8e7b00de016c3e887d5122e242c3dc8819002606cc1f9934d1e8d0bde05780a90f06075c0ee82f6a68b06b4082821d03561e149a28f4b0aea4d229a2c57526894d3605180a902de05c47168e0100924d2e26d8094a69318643015341843a0c741de832b1cf6034c0d6810503561e140b693410366206448587d50ffe017c085856b0c064d149a3c6191e954d1622680b108a23d1c9a1c3f908854d060d6821d063a0ef408281ab0f0a183c2ba8602a66f1e144058809121624643ff88172663042c0d9856b263f183c3014a55878e499418e83bd035a08743c587891dbe0c8c1d283a91db6295498ec141031d295610e8e6f14aa05bc0a08e20a4cb08749788e6f00de30f440088f70fde499404f530d805a4c32932d2c71dd606a476f83cf24ca3b5a986c17101014bde78891751da1087605880af01521e143a087350f06250c0d081a3032e087498e931f25ee0d4476f8eeb1d1e4ccc99b8ed316760a1c1448023004e05a425b816d1dc601cc99883cf261e3b5c986928d11ee37dc3f18080a6634ccc0d88baf1036477447b8e210fc64bbc0408df6a5ef02c4057878323664bdc9a1933126814d0e038807325694d0698f926b26394cfe8f38080a5ef46cc98f931d032e068c0d08f4d1d4a3c24038933f013e1fa43f68917121620543ff92f707960f3c79e82411e494cfe0d187850f0625ea98fd31d043a068c0d087850f064c7c7758f4d23660c8c7848f3d00e208ec764923b12f725ec99eccf31ed925ee05880af0f0613ec4bd8f86a6771adc7b6531f843a065c0d080b1015e02a43c28783263e3b7c74792c726664cdc7698b3b050e0a24011802702d212dc0b68ee300e6470448c87df010237dc9468ed726730f3c8ed5337843a4ccc99ad2c700e248e2999c02d005e37dc9778e20a58f1e143c192c6a63f02c40578783263e4cc627e870123754cbe77d83231df14cb61e782d6a6533d241918f34a63f4c740d087850f064c7c98a8323265246c411d8cf31e6946c63c2878323614cae8d98ef90476))) (q (ReplayFast.packedGroup 6 0x3e1c8dd809f0fd21fbc48b88f7108621ec1d69323246b0a2c1674c6f843a01ac373890507a231ba902c7850f061e84894819d246944a63c28783267932363c28783246613f40ce933c98df46cc3c2878326b639ec7aa8efb1e9a4c5435b85af15471eac6af46e780d602c405787830e02241463786e7079e0f545518f548dcf01ac0588783015e1c04482878b035a0fac63791292366087470e87850f0e32343738e871e224af49aa8c0718160abc8ed91d3091e3dfc5178f748dcf087403591b31c3a1b9a646c21d00d646cc70e8f550dcf476c3c186e30dce3232894c0b10f0602bc380806b236644a47aa8efb0e160a2c7a8823f1d7944a616680b10f0602bc380806b236608748948c0b15b64af411992a4a2530b3414480b10f0602bc380806b2366087405187852252301c60886e11d0e3c448df828b051a3b44709823f04763e2c7a187171efe4814517848f1ee944a60588783015e1c0410e806b2366387495e826f22521c2c3f48f0d047e245c75887d1244d31be3c581ad00d602c43c180af0e0224141f591b3043a1e149b092eb192231bc6068c8904de3c447398efb0f4205540a983ab1e12069c5d78e4aa5d746cc1e783d51df64bac797536180d646cc0588783015e1c04482878b035a0fac10e93611c3a1e0c9208c91181a322437692bd1ea94d861e78f5526c213ec98a5361843a01ac8d98e1d24f14d7e7a681a71ca94d765178f48a6ab0f3c1c48abea4f7027c93c87e9122e210c9968efb05163af2035c0b1015e1e0c380806aa3db387493f8e72a3af027c1e78df3a3ae0b5a1c3c389184901ae0358199034a0e1c10e80af01521e0c6f98ef31d0e3aac7aa8f87237601bc04f87e9122e1f448f68f11050e078c9138ed0a3db0874743806f2376027c3f589191062202405187850f060e240ee8273051246fc8f6815a9be701ac0d28387043a1e143c18df31dd63d34741927b1e120e249aa935989f64cf29aad27b1e12077410e8e8300de1e143c1809f0fd624644188279261b1adc99e527b843a3a0c03780b1015e02a43c28783050e009c0eb81e3096e3b247b6803109f64c326f9c06b033206943c587851be60fac9aa935926ba49ec7478edf1dc63b5c3d0935ea5930f3c639527ba4f61e2c0d2819907d602bc05487850f06075c0ec82f7050e4b243d08e911e024d7e1e785af18e549ee27e806f013e1fbc47b88c70fda242c41387e9122e210c3c581a503320fac3dd8221063a4d843d0935f24f63a7c2d78dfea6c3199427e80b1015e02a43c18f491df63c642d782870506009c144844b05a615ac37285f4a6bf1e8493d83cf26be37fa93dc06f09fa1e14639927b26bf16bc78e53598f1601ac0d2819907d613f410e80af01521e0c7378e7b1cd639dc73987a1079e0a1c4d181d724f54d563c5806b034a06646f983eb09fa087403893551cde39ec7358e7703ba0f3c93d4df389fa08743c287831be603bc737935919e64b6a9acc21d016202bc0548783050e4a3401381d71bda01b4016930d813e4bee3dd87e90cca245c3e893589be713f4035819900de027c3f489170fa24d546f9922725f537ce27e806f013e4d549ae87ef11ee231c3f489170fa21f7403581a5015e02a43c1935f0f4237cc2d78f0105064a34144930d1c094d7e03780af01521e0c77d8283251a0a249868e009be701ac0cc80b1014617cc30786131be647fc7824df3843a02bc3c587890f0a4a348ba819114f605c49138df2a6bb02c405780a90f0a1e0c24184b7004e0a1c95a535589fa01bc04f87ef11ee21ec0358199034a1e143c18cf30f0a1e0c97f935125323d229a8c7a107120f4c1d852ff8f0a1e0c97f8e9aa6131adc61352ff9d3e0e2435b85af184d01ae1c3806b043a02bc05487831c7a392472f806f24e24bfc9848e4b050e009c9a08e670f7602c433286671cc611bc222530980d602c40578783261201ac1c38e5f043a38f43c287832372396494cc5af248f1adc94c438780d6069c72481a91caa067472087410e6a0d4405880af0f060e1c51b8dff248e4c22985c4f3013d491e1e58e51079e393c938821d1c7a01bc923882b11921fc404f848f23723962923c2230cce096c731438780d6069c7249271043a38f403781a91caa06743a0873506a202c405787850f060e1c111866526161c147278e6719e6396427d809f0fd21fac48b89190fba20c49238e4b07121adc13c530ba4e2087471e806f1caa1e2c16583eb15b64d0473386eb24f549c605780a90f06075c0ee82871c950e1e03581a70352395410e8e3d1c9206741c3806f0e821cd41a880b1015e1e2c3c1882b1046232448b87f1108649c497283eb05ae2b6c8949308a4e3069c035821d1c7a01bc72481a91caa20ac46487f1013e209c485887910661f9405880af0f06491c72581dd07120ec413c86ed2611491e10e81a71c7a01bc0ce8e41015e02a43c18283251a0a249868dea870f01bc05880af01521e143c192711056209c464890b0fe221e404f83ad0712392c1438027096e396427d930880d70e1c99b806aa4671e143c184fb2469246e144828280d708749238e7b00d63a6c1c38105015e4d6c9a8891b26aa0c94797923326164d047aa5353815e1c02985c3251e5e087473d806f05ee041427e927b25ca4c2c3dd534f8d6e3bea985c66704b63d4293dc09f0fd2) (q (ReplayFast.packedGroup 6 0x8748d98e1d01461e143c1809f0fd21fac48b89190fa220244188891191a33cc8e480d302ba0e2474d8f49268a4bac94fc00700b5472672a8e59237b31bc97551b1a68201ac71a81a9236638a48d84e35a68201ac4bd8277043a46cc70e87850f06027c3f58919101222448de81a5029e38d40ac800f01a6392c679929e9c6b087403591b31c3a027c3f58919112209dc37387850f0638d467991c9001e034c94fd2eb1cb147263c1878519e61b9c71a821d00d646cc70e809f0fda242c3ff87eb123222443f489170fa209dc94f8e411d3e4bac085856b23914a7e3c1878519e605b410e806b2366387404f87ed12161ffc3f5891911221fa448b87d104ee1b9c0b89365021615ac8e492eb1c0a2c7c8efd23b1d81472605883f1000e4d5c2214e3582da087403591b31c3a3a440b88e351bf146f63f788f7118e1fac48c88911062202470e80b101461e143c181ab237a056c0ac800f237e0e247aa8cf325d63d228dfc7ef11ee231c3f5891911223bec95a8e911e123c4424987a1097217cc30786131e0a11a429e51bd814602a43c2878302da263464691bd1d3633cc0b781711e9238b470086b70092125c25c8094a37b1e143c18389185a309c67991bb8f424cea646ceab1eaa46fc1c4828902ba0034139498d8f0a3bec74893631e123c443d085f3035e263463947f38fe6027a13bc6e7043a01ac8d98e1d0f0a1e0c13b8199033606749b4936712f6027c3f788f710f64d04679848510420e2460c8f6d0f420ed4120932898330e243c191ba9043397c2d78e58890b3e1c2d791f084ef01ac05880af0f0a1e0c41081a9034e09dc60c8c8d19e64c0c96e83891c2e49942424e179cce13ec72c4c8da3664c0c7144c1984ee20840d3821d00d646cc70e80b1015e1e143c1809f0fd62464404883119e64c0c3ea8c1902ae003406982792392399a60cc82104ee1f543f6890b0ffe1fa448b8815035217843c2815507124cc474d47d58fda242c3ff87e9122e20540d4806b23663bec94f8e9084ef20840d38e17268209dc242cc8d1d5509de03591b31c5205440a9816d0dce087470e80b1014605bc0b8827709f646e472c8e311c0a2c7c8de8ec1051200c40ed82731066242c3e087d50ffe004c02d810b07e211342b5844284ef05c40a881530f0647c48df8e1309e6123c242828905463dfc60c82771da24884419890b0f8138a695a84fb1e21385e41081a91c52054c0b6821d00d646cc70e80a301521e143c1809f0fd21fac3f689171232242c3e88815101220c444887ff236233cc70b8eab26b63a7c63786b7092a09dc25c807f051202646f74e1782a2054c0b681a703521b9c10e806b236638743c2816f02e2385c0858c3d0ad60c74301860f036e477c95286b707a63d22952c21d00d646cc70e8279146e00149a2805aa3bf0f4c7aa4e179c2e37ac58f930ea363087403591b31c3a027c3f6890b0ffe1fa448b88150dce3bec95a8f11254a38d658f93209c534c6c0354821843a01ac8d98e1d12f638a40d5809f0fd21fb448b890b102a1ffc71a91b11cbe208475251b19c6a01ac8d9821d1c5225ec70e87850f0616bc6798e9f23be396271ac21d00d646cc70e897b26ce38a40d59341029e027c3f5891910621e143c1816d02a638d40a9816d043a01ac8d98e1d0dce25ec9b39341013e1fac48c88310f0a1e0c2d78cf31d3e05bc0b88e311c0a2c7c8de8289236138a6035897b23664d9c10e8e1d0f0a1e0c0d293690712027c71487eb12322024418934102ae0034139827905124bfc9868f86a5ff087403591b31c3a027c3f788f710f61b9c05180af0b5e47c43d083b1078e0ba24bdc0b1015e1e143c192d5249e25ea714c16d00d646cc9b381a526d20e2410e8e1d0f0a1e0c04f87eb0fde246447b883110f64d047148f871c6b3a94679816f02e23db471a8e0d0d6e46f414482769c534da41c487850f0616bc8f887a1076238a467992fe9c5305bc1e58135025238a29b4c7850f063d3467985af1e914d9e95a85af1e114d7e3708c28a6634cc49af48218362208461e53659bd62c7c9138e44a363087403591b31c3a09cc13b81db1da21adc8d853639d2205bc71153618062016a987ce4b1bd639148de81db261d4cae03591b3043a4c5607792db1d0d4bae35b8498a53f087403591b3253e39ca952c06b23663a4410e8e730f161e246fc819102e24a64784929f834e392c61e9265074a06c294cc7850f4216bc53d51518c264542902d22f11451b9e03580b1015e1b9c9028f1926062412902c06b23661b9c77a821d1cee0e2405880af0f0a1e0c6798f1d26063cb48ddc6b70f3a311a637c389001e00440ae849104f11b9e05880af0f061c04373821d00d646cc3c28783120a31bc9ad8e7b1eaa3bec7a69299262931be637806b23662414373821d0f161e0c8dd8c8d253e39ac74883eb0712304460586b72409323627d8c8ca53f06740cc86e700d624148d98c6f2376087470e809f0fd21fbc48b88f7108621ec95287a1253e3c2472f8389075a0c8c79e823b246a3b22952c21d00d646cc70e809f0fde23dc43d819918de0ec49528e4b071238f2952c21d00d646cc70e809f0fde23dc43d8c6f07660ec43f489170fa20c8c952922726554a9610e806b236638741c480ef04de476a8ddc21d00d646cc70e8eab1e224af40cc819d1cce) (ReplayFast.packedGroup 6 0x1ac0a88f4d1eb23bac16183c5063a0d0492d88209eb309dc10f8f591e120b44037806b05720f1418e91e89eb301bc035878300f22c2415f8eeb050e0f140eb927482a309dc10f8f8702a246cc60c8f0882a309dc10f8f8709f601bc04f87eb123220c477581511e121adc1c481dd04f1054610f82771f0e13ec037809f02a23c9438784889eab0eac37282248913027c3f489172655054603c87eb12321ef43f489170fba087c0378783056a4a3414182871c1a0a240eb802d07620204244815100252e0e61e8e5c932f01ec4cb4acb87f602ec277499789fe032405a4833829e3d521d8c02d0109087e3c1878519e616bc41993510b5e087c780883304ee3dd4927806f07121e844cb82b71e3a027c3f788f710f60f441d8499784ee16bc7ba821f1e02493c03783b5813e16bc77187a107121fbc47b887b17060ed210fc833015609dc2d78f75249e01bc15f8b09056a3d247718f1d0f42027c3f788f710f6087c1da83b106560c841e78aca843f09dc927806f106616bc15a8f1d013e1fac48c87bd01562c247718f75057e3d243d080b323be05544cb86650cce451c7b88f5908d600cc22484450ad60fc4009821f0af619a44104997813e1fc446488f90e1e1bca419d1df04ee16bc7ba924f00de01ac4198f01261a265c7a483c5063a027c3f687ef121623dc3ff882710f64c8c99f49979e020e243d08997016a032497f530d8a02477a419c2770b5e493c037883325f5477e13b85af249e01bc998809f0fde23dc43d930d1e02477c9a8d2e71e91477e2d78f691eea0e243d091df056e4d428efc5af23be3dd2986d24f00de3da404f87e9122e210c7ba82bf056a3d2478e871126194cc62d782771eea493c037806b26624bec780809f0fda1fbc48588f70ffe209c43d933f26ae3d241e2831d26454d5e7b48f7507121e844cb80b5268a03149a8cf1d0e22312a9a2cf690f12188c74f861318714cfe0358ee3267e3d2494dd29b07894cfe1c487a126a2265c1d88e9f016a03141e88f1ca5f71e0c03c8b09050e3b8c01381d703c63b0404f803125f54cc62d78277249e01bc03588331e02027c3f687ef121623dc3ff882710f64cc49b483c5063a473c9918ee2a66316bc7ba8f6907121e848ef8c4b0e221c2478e82451ee1477e1c487a1076a16bc7718b83a6a20cac1908acb9d3e20840968f34906702b413b85af249e01bc3c1828703c6477a13bc7850f0633cc13b45ed80ba48bc41942778bda09dc03787831eda2b2c2829331058a0b047758f0903ba4cfc2478b82a67f141499dc783261d4cc69818acb8bda3db403787831eee13cc56580b3058a0b04775931b1e114cae421930ca2ef0b5c8bb91cea6470d0461e88208dcf1e0c14381e30dce3b222f6cacb058e4da456585af04ee01bc3c2878319e60b0416282bb01663c0478e8ee303ba1e0c37d866504461eec41385ed1216312c419887904e60b341d853219142149298dc1dd261f28643dd530d87a20b5a97fcf1d1e020e8c3c58787018e02f474f83eb1c0a0abc932c28d26a948863c587870f0601e41418287016a078c93245178006016a13bc51704ee4bfc16392211e994bfe72f806f00d61e0c9108f4d078a0c7493591b189e21c0213bc15300de46c497f8513261a0aec16382c104ee3bec98b8f19005a0a3499f530da5fe4c0e28292d4a5ff46c497f82c726d14bfe97f850b25a94bfe8d885af0a2e01bc03588211e923da416383c509ea4b1618e926a8a2f01ac3c1851724423d3416383c506823bac96f806b058e0f1418e83c10f064a949628f6ca54b3ddc03784f3254a47a478452a59eee13cc037878300f20a0c95482e11e494886037878307123c2403c8b09058248841438eeb1eda075c95292df1eed4a963c184f325a21eea28bd1b126d24b848d89369058e16bc03787830a2e4b147b484f52549145e8d885af0a2e4d9c27a92211ed14b162858700a54b01ac7a482c7078a0c741a091e91dc5486616387008a2f01ac3c487850f0e1e0c28b807b0a1612cc91084b71df60fec16392c509de02d405d92188a2f01bc03587831e023d2403c82bf16120a0c1e082871dc60a240eb851705c23c728d8c5af00de1e0c1c4936700f22c24160828703ae488496f91b0a4cb02f4159522180f21e0c1608287004e1e1428584b6a3631e0c7b48ee30a1e13d471ac705156f19943dd497b8a0a1f563c182c10e011b9e04f8031156d121e310854284ef3d347a58e010b5e4d7210ecf091bf23c142d78a2f1e0101ae03580b1015e1e143c1821d19e64c0c995421d8dce087403591b31c3a02c40578277090e06640cd819d12f6027c3f587ef123223dc4048831112221ec46393030f061e1467987d50f824724069815d0712385e7a68c8da48e3d223e0ce670f823d523eac7851df6392c7848f110f4217cc3db83b318e60f9499747c181a60e240ae448784ee087403591b31c3a1e143c18e350352069c9a0848719e61f043ea880912321fac04f8e1725ba0e246168c2724ca1bb475547d582b2056c06983891ca91f06035821d2366387471487d5013d121e9a08e35034e06a413b821d00d646cc70e87850f0605b48d88c8d19e6385c96e80d3071230b4613815d0dda202c75591f1121605c427984870f821ffc7098c3d1efe30549109322991b05b48d8934100d638d40d481a704ee))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c06280b5130e27b43d092bc870f1fbc47b88c70bc21b9c8d981510f0a0e1c3d08c2d0be60e243098e90a6d7385c9b586e6937312f44dc4e178dce0adc037806b1c2e485c1e083c5078e0c741a0938b013e1fb448587ff0a1a477a9c5c06f013e1fa43f68917121620543ff8c3d27152dde5bb81b6a71746ec7204e178dce46cc28781510f0a1e0c9c58efb106633cc2868e16a7171b9c8d9850f00de027c3f788f7118e05443c28783272e18449a7838926ef309c9af8c2ca69f143478446e780d61d0439a86e705720f041e283df069a4d3c278935924960e2e15c814f249e13ec1c5899724263db29acc4f127163bfa9a7c6e7057201ac0a887850f064d3c9bb93591dce03244cb924b016a3b8c0a7807913ca1adc7695359a6b21b9a9a7d3770dce01bc9a785011dcd4d3e03582b9078a0c749a753778dce1cd43a082b900d60f041ef83c5069a0f1c90b806f26b23a3c9098eeb2417184c9055359857201ac1e2831d00de4d3e04f92f78fd21fb448b890b0fa2209c02c8005044146ee30981b68dcf1e143c191bb0dce13c4925924799e64b72373c6e723763d2c037806b0f0a491c7a685030c1a15ac04f87ed2426242c72a87ff271d491e37391bb1e9603240a8806b0f0a1e0c97b924b106633cc7a492fb016a0ad492352fb8f0a1e0c03c934f13c94bde37391bb256f14047a551bb80d61e148dd84f124ea1e143c192b7249e4d647c352b789e2492a8ddd3510dce054403587852736492c8dd8eeb1dce3bcc3d080c9185a27b405a8389256d46ee03786e72736492c04f87ef11ee231c0a887850f0633cc97b92fb0712309c8dd8c2ca5f71e0c3c28cf300de01ac9cf9377256a0ad497d539f9eee3c24064933ca6ef054403587850f4227b42f9860f26ee02d415a8f05273e11342a1539f82a21e142348cb2a6ef05343c58789019202ec06293771d4606449cec17125314bde037809f0fd624644488831101205443c28f7f25ee47c4064838903ba31bc249898702b609cc25c807f02da0a2404c8e12a7371b9c0a8806f0f0a143c04f87e9122e1f442808f771efe1e8461683891e0a45d49138ec4a7330e243cf8c2ca7271e0c968529f92322242373c6e700d61e1494f9274a67b01e415a80b4a53f143437347c1a53e124a373c15100de1e143c186e71dfe1f0476f8cf31e92492c419809f0fd21fac48b89190fa222449cc83f100224a7c22693929dff1e143c184f509e64cf23e0c6e702a201bc03587852496027c3f788f7118e1f047758ef30f4230b44f685f30712184c7698e8f056a031405a47c18f061e14679806f013e1fac48c889102a23bfc9cf939d071230b49cd806f02a21fac48c8809070e04bc3e0539d8fde23dc46387eb123222440a8806f273a4bda9cfc44d00de0fc40089393956e111277fc7eb123220243f489170fa2054403793931dfe0e2428bc51702b94e6e975939e9dff1e0c3c28cf30fde23dc46387eb123222440a8806f25ee4e6c3d085f319663bfc15a92fb0926147c6b14effa56a124c23184bb1dfd4e469c88d5ea743027c3f489170fa2017400287ba8dcf054403787850f0602b405984f10dce3d34679850f1e9220cc04f87e90fd6245c48c87dd11224e6400393a1248f491c77d53a18f06087c1418e01051212f40425399a5d6124c77d84bd043e3802373c4f102a201bc3c287830a1e027c3f587ef123223dc44888c719e61b9c9cb9399273a0e249758c2d273f1e847b6539d8a261e243c2878727361e842f9851b0926339495a821f09d54e6e7b68f090926087c25e8e0ca733054428784f100de027c9cb806b0fd6246440487ef11ee231c9cc86e7089a1fb4485882707e200449cd856b088e1994111539b89e2496c9ca8e5f0af604bc9b153978fd62464418880900de47c497b8c6f272d4e662788eeb0c223bca373c7830f0a33cc3f788f7118e1fac48c889109e205449c993970dce18463d086110be51b9e27880b3015a054403786e6a72f1fac48c8891101213c405380ad02a201bc8f892f709260e2425c84bb097a056c7b28e1302da013404a46e78dce3db49758f08a72b1e842fa53938fd2245c3e8929ea7231b7c6b143878a261e2431181510f0a3e1c75592f70c260e1a9b1c7410e6a4d8c090813506914d8e05980ad00de1e0c01180cd01aa0a1c0ae815907124d8a9c7c0d302154e36035878526454e2e3c2860d0e821cd415c83c1078a0f7c2bb834ca713027c928810aa70f1e0c90c538586820f129c1c7850f064e0603d84b6988f1e0c62386e5187d09de61f8277188d31063889278987f310461f537f86564df635b8b96a6f70adc05a53798f0a3a4c8a18f20a6ef382410f8f04a6eb3c4410f8e12a61b1e0c27b930d23e14dce2288522a6e301ec3c28783096e0fec2598787056e265c05a80bb22b14dbe1e78c0aa6db1e0c986536b856e4b5292dc06f24b54d9628185111efd295e1e78a56a6bb088c9adc00500b14d5e0eb87ba82a305449a8c06b267f1e14998c50d24e94cae037806b0f0a3b4c909850d1c961834069832b0ad619a2991c6190c114bde3f489170fa2489c97b530d858a1c0297fc78500d64a3628892758aea1832925c7832495496e069832b0cd105463c2878319e605428efcc3d1cbd3d663748c4284ef1b94621421f856a4a320a8c277043e3e1c7b684fb00de) (q (ReplayFast.packedGroup 6 0x209c003805d1e963b7c4198cf31e92495c975866507e6451c7a3405d80de05441c48afb02b9001e28b806f124e027c3f788f7118e1fac48c88910fd2245c3e8838702a201ac3c28783000e3d2c95b8edf1df633cc9108f49014a17cc8a38f4700660fcc02e8493089a12e4224853d0ad615d430785f11e9917ce04f87eb1232224439e87350cca1a0c3dd846b11f9001e28b806f124e027c3f788f7118e0e1c0a8806b000e3bcc76993511dce140477592210f42240c2f940078a2e01bc493809f0fd2245c421861102a21e143c18c2918de01e43738b830166199400393910f0a1e0c37486e51eca309a003c61100de027c3f489170fa247c4003805d089a4ddc2244c6f924e184428b838702a201ac3c5878505923c449d1932b191a1e844f680b5018e0fac9648e9098531e143c18f051efe2e0c332929713c92e0e03c809f0fd2245c421878324fa1eec18e81d71bfe0a1414482ce8dcf01e430887830dcd2aa605e809294330a141449278924f01bc3c1850f124e2864554931b1dbd2aa6037809f0fd6246441888090a1e18440a887850712261c0ae815b001a05b41398289051a0a2c99d8aa89433145c03789270a1e1e0c98d8ee6924f249c28787d5256a3b4c50c844d00de027c3f589191122143c0a887830e021bec0528ab711fb14fc00888fc955337dc9438eae92a31e0c55449278c22145c3c18ee71e0a3d2c03c82c10dcf0a1c14181d705124c22308c3870c220b443088517070e4b8479046118a2e0e1c790815100de3c643738f2d013e1fac3f7891911ee20244188891118e184449391b3237a3bd2493c5011e323cb40a8806b26e23c9449387a11dea17cc91089038c1e02943c287831abe140439e87351ac6150c36f846b0d063562373c06f013e1fac48c8809070e145c790815100de25ec8ea815d01a2034c37345178a2e13c427b84f323e24c349c384f709e647c477f84f102a201ac3c287410e6a1e0c38082c1256a33cc9098f491dc60d4472c87c187120cac5c846118f0a1e0c4a84517870e240c168890302a201ac3c287c10c2230a48d98d570a2e2e0c93a8c8c8a2f240c61491b300de05443e08d57013e1fac48c8891106220243f489170fa205343c285169853240c3e0815100de1e0c61488331dbe355c38891df00f2199493c87bb0f870a243e14c2980de027c3f4891710861f040a8878518de1c446b18c291ecb0e9c16b4c6f98de01e4481806f013e1fa448b87d10f8218448f88ef3000e017422684511eca0fe422193778ad615ec92d8e66800f01bc04f87eb1232224440481510056001c0018005005a124c0ac93091c2612e40b68289013531be3e0935118dd18463e0890302a24ddc8d986111aaf1e143c188331df61c446798d568c2301bc04f87ef11ee231c3f58919112220c440487e9122e1f448d9890302a205343c2850d191a184428b53778f061e140a889030f8233cc05980ad00de4ddc4198f490e22356c93c86b705120a0c77d537782a2240c28680b3015a1e0c63782870506075c14493091de62e0c775530980de027c3f6890b104e05448ed8221063a37fa637c06f013e1fac48c8891106220243f489170fa2240c0a8814d0f0a32345c18517a3e23c4495e8c6f0a2e30a428e849297071e1438887a11ac51f061c3890302a21e143c18f191e5a2e0c6798f1d26124dc479287a127221f029b8c06b26d71e1493a47c180de027c3f888c911f21fbc47b88c70fd6246444887e9122e1f440a887a10be61bcc290851f0f814c261c3807916123b5c0a8806f0f0a1e0c059850d050e3c940eb87a127221eea481c9030a1e4e1a481c903252b143c9b649038a1e01bc3c192951dbe1f5498d8efa91bb19b448188dca52b01bc04f87eb1232224440487e9122e1f4428781510f0a1e0c37d93090712145c0ae8c29001e003428e8ab709264a52984c50f0f061bec38082c1143219c422a8f0ca3bf1c444f24a1980de1e0c7698a192741355e7a486b71ab5145e0a8806f0a2d2e0e3c2878323aa4ddc79649e58f0a1e0c6b18d5b0dd2355a493cf19273e3cb2373ce4f0252389a1c3c15100d61e143c186e723660adc1c384f1124e4b5492791df106613ec5c180c9016a27b437689e4a3bf493c9844b838f0a3ddc7b493710c11249e27884f709e64db48f84387870e1b9c15b91b302a201bc0a6806b0f161e243c2878323be485c1e083c5078e0c741a0936b25aa053c9cb809f0fda242c3ff8b830192265c05a807513ca064435b89271d3e05c4702539780d63c147488e4b0192034c05a8baf00ea05c46fc536b80de027c3f6890b0ffe14045c151df870e1b9c15b91b302a201ac9d192d5272e4dac8ef93a4a72f3d2c41980c9132e4e5c05a51df8f0a477a9d2c7851e223bec78287a1019227b405a53a38a1a143c9c5939b256e32349cfc78507121e84616539b8a1e14047bf538b8a023c128efc389185a261c3d080b501923dfa70bc7b31ac50e1e70b86e7056e01ac3c28387078a0c741a0938b24ea01bc92e91dea7170e1c373806b056e0f141a0831d07820f1c90b938a870f385c373806b070e4db49b5933f1e994e5e97d8f48a6d746cc984c15126a232363c287831e123e1c679838926123db21c3c06f0dce027c8d981510f0a1e0c9b583871df620cc6798c8c870f385c37382b7236605440a6806b0f0a) (ReplayFast.packedGroup 6 0x1ac0b580d700e619ac04f84f109f213ec93a8f868cd7001c07791b30fd2245c3e886e70d6e19aa373c7e9122e1f44912405d80ba12cc50c89431c6612cc02e8a1900ee250c3c2806b02d6008c06687d50e821cd41a88e19170613e427d84f30dce3dfa5c1cb3b00e61e1403b806b02d603344a1809f0fd21fb448b890b0fa21ffc6ab8b831bfe4ccc02c4dff80e6027c3f6890b104e1fa448b88430fba0a2400380ef05a6476c36f8dff0f760894245800503b20cac0428e45054237aa5c1ce4f17063b5a70cc78500ee01ac0b580cd128638a48de4a19800e3a1c7628e771cfe39bc03984fb00f2001c0778783013e1fa43f6891712161f444138e191c7a0cac93e82210dbe075c50c4e19800e3bfc06a92291c313bfe03c8007244e0164736802b0066078c01483f91cf930b61e781b0985330a47334acb9e3a3bd435b8f2c8fab1e0c0598c2c8967143c9b6850f0faa01dc4a1806b0f0a05ac06b92d505820334565860d0ad63bfc7698e491dc601c408587fb1002245c47b87d10fde12cc04f4eff8a1e1e0c37d850f0f0a01ac565860d0ad61f5403b894302d6035c96a82c1019a199477f925700e207744158ab711921f6440184b31cb20cac08844b38e821cd41a8805d000e03bc3c5878509e6123c259892722860faa565c50f0faa4b541608acb1da64ccc99a8eea9597143c3ea894325aa0b0477f91b11eca2b2a8d8c7830df53d960ee80710cca2adc92b84f91056397c464832b24d13bfe99b8e4a8fab001c03587851cfe39bc93a80070faa39cc0ee80730f063a0c974930e9c673b8c565d3371cb119ae9148e22896f00bc91c44b3a45238ca02ec00701de1e143c18611096620cc02e86b7264d0176259805d056a3bea259c61100d61e243c287870f0619ac7b291b3056e145c77f8ec50a2601ec25984b715964dea7b2c7850f0633cc308866b00d61e143a087351eca250c28b835124ea46c28dece671e223bcc19591f51aad46c615a878500ee01ac0b580cd1286001c07791b11c524ad48948ee31cb207743d0832b0212200447b882918021b7c1134e298f0a01dc035816b019a250c00380ef00e613ec35b8ed31c52392a8d8c78500ee01ac0b580cd12863c447c38d5700e2493c92e4f6580d61e0c7628079056a0a0c17180b48a2f1e2c3c487850a2d3b1600393148cd7001c07787850f0619ac76291b327364e2c35b8cf30a023da27a3ce4b175e3a4277fc00701de01ac7408e87132e4b6a762c0070cd602cc056861100d61e143c18ec518df14047404c2d850e31ba335c0b3015a184403587850f06143477f8c2d128605ac01180d70cd633cc33291b3000e13c4077867708723d1c038809f0fd21fc448b88c90fa223e47b286b722523dc43d087090de53d9671d8f8b005e115402d4f479e223c2478687a10e12115466c4eff8c2202cc056806b0f0a1e0c6168ec5928605ac01180cd050e33cc6374e2986564932637c4f1000e03bc6378071013e1fb448587ff1aae1adc7718b831cb1355e7338b831de531be27880b3015a05447698e4b00e60cac04f9251256130b627880b3015a001c07787850f063a1c67992db1cfe45d410f828300e639b46f68289013e00c425e9283010930a635b8e4a97070cac0844a558f121e143c3807700ea01ec6f684eb137239fa335c7410e6a08dc120834a8a2f01dc901816b01ae145c05a46118f060aec96b4517817603140ca43878a0a492a02ec00700d61e143c18e7b1df601dc02e4151800e01ac3c287831cfe3c0402ed26d02d5001e1c3805d05a2017400384f1270d0176003838702a21e2c3c2878300ba19ac92786110a2e29541c48c27185a1bb47c3914307d63aac554c3cf180d2956003866b0f0a1e0c923466b800e19ac514c2c50f0646c2335c00709e201ac3c2866b262e49d47a6466b82a20e1c3c5866b25ea249a335c7410e6a19aa493cdff14a9017600384f1070e0544035878b0f0a1d0439a878300ba493c30885170dce13ec7148079161244a48a183eb246633cc90983511e9222461e78a548dcf01ac3c293231f0d145e00385170f0a1e0c7bf84fb19e63da2308ca291e5901760038011256a13e497f8f08802313c43ea4007870e001c1688783000e0b1c28b801125be4a547734011802201ac00382c7078a0c7403791e88023184428b8007058e4b8403583c5063a0f041e387831e0a01e4584835f050e3b9c14481d7243d001e308851702a201bc03587850f06001c8d9809f0fd6246440488311122017437389271e9620cc6798f4925f61adc9758497001e004425c815904ea05b4144828d1c0202f404c492780de1e141c4898702ba056c493800d01a2034c0b6827305120a3414591b9155247249cf921319192aa671d8e131da2013c55449278f0a30b43c18c2726be3dfa373c05d0a2e01bc30880072366027c3f788f7118e054403587851e223bec78293a30dce183464687a111fa3c34481c70b1ac523f6235867708911b9e78881510ad615d49ca8c8c8be71ecc16b405d8a2e01bc3088007013e1fac48c8831101217cc373805d1e951b9e162851702a201bc3c28389130e05740ad800d01a205b41398289051a0a2c9818e331c123b149b6804f014e024a2f9d1b31e0a0176282936c800f145c0a8806f0f0a1e0c493809f0fd21fac3f689171232242c3e888091122))) (q (ReplayFast.packedGroup 6 0x2f569a0800e977b249c4b9815313712eee0378f051da6392c2798a3f865649f251dc78b0f121e1c2758191147e0e244b98bbb06563b9c7478a3b1bed2eee7208e5d147637aa51fcf051d223b4c6fc8e4b097a05c41958a3e971f1e2431187851e0a3a449b38f090c262f546a883ab1849292e7068ea51eee28ee0b884bd149d263e3c48623000e1e148a48ddd1bb236dc3098c2492e71e143c18b971722122c5c7496787124df243cc0071b860e244b9400f800e1e243c3800f00f2087c15a8879131e39ec73f8db31cde3a1c6f680c1016a4cfc52a825d12ce31bc74184eb1d0a12f43d0866719e9263e43c800f00f20ad4003898f1b9e20cc06080b5267e09744b39369256e3d4438489e4931f01bc43c800f0f0601e415a82830512087c8ba826d0e821cd499f8a55177a292c1a8896704ba20047b88ee31eea3da489487090cce1e846cd48018f0e1e242758801177628ec4c7832b13ca3b9c3848eee947728ec8f786e90dbe30025ddcef306562eea4b3c73d0e6a259a5ddc7851efe4dd424284bd17752ef600383b51ba9295606485ac9497003c99f821f0f161e243a0873504b20d24092812b03260fa495f851713710ed60038de509f60ed251dc7850f062f5c5f8848b177928e63d68d629373292c51c83a71475263606489878a0602d243cc00f0a1e1e0c15a870090031e1c3c484eb0f0a208472e8deb097a305467283ab17750ed60038dd91b7636a401b84bd0223479c042400f800e1d0439a800f06a20ed498a8801130e373c7a48edf1066395435b887901a61e143c18bd926d21434306856b23ea04424c3c7410e6a0d443c287830712261c7718e591eea0774069832b173a2e5c3d086e91eda089c286860d105615ac46488030221261e3a0873506a226344c3832b1832399a1f2c98f191a249c9cf83e51705263e2d7882106563baa4c6c3890f0a1e0c5c88b97091e16bc61486b71de63e1c286860d0ad6496a4c3cc191de525ce00387831b7e36c49bf8de490030ed498a87410e6a003c1a880070f0a370c77d8ed31c963c44069832b0c221434306856b0222200447b8829049e3ac44b6c1d90441259e12e86828c231e1478493670b631e845ee43b58e821cd40078351000e1e243c382bb070e16c40778e7b1cfe36cc7378e3d1d020304195850f016a01d41da8a548b63003c2d8850f267e0e1c15d87410e6a0d443c487850f0e184406080b500ea13ac4b38f4926d23d2c4dc8e0092cf1e143c1838912ce261c4c789811042122c1958ee290f30c9412c8f2e8f8339241908e508c231d0439a8351000e1e146df8db11b9e45243e045b1870e0aec3a0873506a2001c3c487850f0e1e0c6e18efb1e023b4c72580c10656143c05a807512e625bc1dac4eb091625b2007c00f0c224c5443c812b001e184498a898d242621e406087850f060ed47a48e9b26d220cc97d86b7016a48242d88a7902e2380261dc6131a990ed690993151c3a30ec60c9129249e0ed49cf4c3b8712484c06087851d5612144c380b5241216c452881711c2523d67c3878911e9309e16f80b491eb188c47a8f7e931b184400788790256263213bc6b704ed2e0e77983211e8526360078611242614044c68f491eda3dd41c487a1268926363c48623131a3d3450ccc191f0d26363c287830b5e4e8c47a8e9b1066184c35b8d4c91eb1e141c4939f184a184c7554879800e1e143c18dcf1baa37941c486b7184e484c8a4482f9d9a21e23fdc259069101762d780070f0a4e646e7400f80ba003a2fac70917e501760039292801f3c043088f1109f639cc70e805d001e027a2d8c0c124120b6c51a400fa4261fbc47b88c70fd624644048f1109f6001c6e180c11e1216bc4c68159001e46fa02ecf011e2213ec04f8f11269e1fbc47b88c70fd6246440484fb1df61e842d7805d0be9145e18e8007124e452412c838b0b5e3bac1908f3c87173b8c1908f3482a309cc00681dd02ba3b8c2d78eea80d716c437e405d8ad64d8a003d1b900ba0e2c03582c3078a0ccc1e0878b0f0a1fec03b920302d6033428b83ef039202d42788007013e01c40398150800f017403582c3078a0c743f487ed122e242c3e887ff0212017403582c3078a0d040039229105d145e3c2807700d605ac066920302da017496082c3078a0d0418e83c1078e46cc90b85171e8e029c27880712422027c70d802f23f11fee02e838b00d60b0c1e28341063a46cc0038ec51c3a38f4514926a8dcf30ec96683df06990e2e1c5805d05a21b9c278938700b91b9e02e86e725ce1e1403b806b02d60334011920302da250c02e878307820f1447a8287078e0c747a38071013e1fa43f68917121620543ff81b102123902373c38b000e39dc73f8e6f0dce13c427c84f31d064e3474046e7800e39fc039805d00d6027c95487ed1d8a39cc48582c7104e4a6a1c5c05d000e01ac3a0873505720f041e283df063a0d344a18e7f1cde01cc97b809f09e24d6496a838a80bb1e143c1805d0dce4c9a3eac51126d91b9e02e800710d239ec3c2807700d605ac06b8e2d24521f4448b87fb0fd201cc066809f021613c427c856b0c1a3d32335c7110a4901763c1878519e60172259c00b04450176259805d23663b143c2807700d605ac06b866b1c623c04017807123f2027c278924f24ea3db2335c4b300ba46cc762878500ee) (q (ReplayFast.packedGroup 6 0x2dc28680b4843b1c5c7c541b5801e01743c583eb0bea1e243c382af032206d451381510f16003c1f587850a2e140c304860d0c1e087228bc1510f0a1d0439a850d0a2d06d67488df9079e05c40da87a914c1056e00387831bca370c6db86b707124dba0a8c00f00ba1e2c1f5861105ee056c0a887f482b72aa417b815b11ea3baa2facef518323cb202ec00f0f161e1c3c1805d00f20b04141828703c60acc2fa80b923361e0c02e82c1257517d602e82c10f0601e41418289001e01bc2fa8f1d1d3e0f3c00891da8beb003c3c1805d05824aec3c3878b0f0601e41608283050e078c15981d7051201bc00380110bea144405a80b71542371a2fac78b07d601bc3c4878514b62a8405b80b50a0a188c43c8ee71d1e17d4775487980de21e43f6890b104e1e0c96882229543001c99c8db694b7001c3c487851b8e3a4c79280b70b5e02d428286231e42184c6358c25074e354202ec78300ba29360589352944f3a3c9328df68feb3bac2d78b8c8c231e2c00783eb1da60544308405d801e01743fa8007028a37523facf0107123c743c5878507d63a7c1e7928d03571e146038c111eda17ac2f28c050b1e302202ec00f03561fd451381450f0a450c003805d1bb929160038aa0944f1e148a18007148a370a3fac1ab0a0a003c037878b0f0a1e0c1f587f51da63b5c7478389079e302c603848f0b5e027c77587e90c12245c3078815036d1fd60d585050f0a4c8c0a8421d8ad601bc3c587890f0e1e0c1578191036a0e240ee821d17221fd46f7828d158609cc24791c28feb1fd41c48b910f161e240c88783079e4d546058a4d051a123c95f925b024a37aa3fac0071b6e49946d4421d8712001c6e38e931bf605c45138a4d051e0f2c75a82531e2906d603787850f063bd46fc8e9102e20f3c0da8a5b14b2206c24787f482a31e2c00783eb00de1e0c17b8aa9043a0e245cb8b8d0b5e3a941e78c0b091e027c3f587ef123223dc404883110f605443df828b06423b241298f3c971b1e2c1f587410e6a2e325cbc7410e6a3c945cac5af171b28ec5c68926843b01f43c583eb0a261d0439a8ef51d2208744488a3b171b04c41a84aa98f161e243c382af03222aa41c48b8d172216bc75292651c192e463c28c0715820f3c1468dee971b1e147498dfb1e4a05c42d78a5095531e1477a8df91d223c240b883cf0b5e296217bc0070f0a370c6e38db722920e2455441ab801e06ac0a282f71da60e240078ed70f161e141f58e8f079e301c2d7928d1dd50bde00781ab028a0bda525c0d102ad29167848a438b5e050c51dc78b0e821cd41a483e7124d0bde00781ab0f161e141f582f7251a056e05b806f0c220e240ee88790fd62464404883104e60a2451a87fb02da056c0ab80d3104121e698592ed1eed1fee05b92908c231e2431187851dea3a447848f050beb0f3c2d7861318d50bde3c5800f07d61e243c287410e6a1e1c275819105ee144428bc60d0aee0d4451d42f78f161e1c15787890f0a188c17b8389149616bc5288c15184a301c560807f035e37ba17bc7890c463bd46fc8e911e123c1425e83cf0c26315a0d5c06f000e36fc6ec8dc31b8e13cc1c481dd013e1fac3f7891911ee2024418887b04e60a24146828b1b5236ec03a804b0356491405c8dad012603440b6815683570e2400387851b6e263c1e785110c1a1efc19585771b61003e3c1800f015202bc05180b1035639fc03982f7262a3a1c8ba821f050613ec7368ded051200dc08880071b6612e425f84bd1cfa3a0423b853e85ef02c492541ab801e001c03781ab1b9e3b7c17b8bd510664b7412e8f5104ef199c3dd41ab801e02bc05480070e821cf439a878317aa06ac6ea8ee31eea09dc1a88e590656145c7808287004e09743418f712282199c2fa8f688a2f3dd43c18389173a2e5c1dac6e1173109de5ea81ab1eea001c6ea800f0f161e240cc81a70ff63a7c7b687a104ee0e24780821f1c0a064412c817107160fa44dc4277800e37545ce8259071506ae5ea800f015e02a43c587890e821cf439a87830a2e0d440d5819d04ee45d410f82870322009c1da861100de001c3c287831b7e36c46f28db71b7636a419584fb006e05c452292850916290a1dac00f015e1e0c0548277050e009c1418289043e45d439a8bd500de02c439e83b504ba1a0c400c471088912167bf8e131f1612f46764277801e06ac3a087350a2e0d445ea80b10e7a21e413b846d04ba1a0c2ba844887cb1adc965427790f21cf439a878304ba1a0c1f2838904ee1cf439a86830f0e1e247798e671f160cac5ca897317321394347846717190f967888ed31776199c78641ab8e821cd428b835117aa003c05780a90e7a1e0c0d583e504da45d410f8283050e0a2401384850b62184612e8683228116c600387851b7e36c46f291491bba0cac2d8448580de1cf439a83b504ba1a0c40043e58c220e241f284848c233c447698e4b0656184228bcbd5001e06640d38517171e11b4058873d0e6a046412e8683089112163c28783172e2e4435b8484971f001c3c587891bca45246ee8db7273e370c10f819114334e746d44517801e069c0cc8bd50f161e243c38bd70ff6286410f84eb032209641f48517177928665c78a1911eb16bc9cf88f48ff71d0439a87fa97af1e2431180070f0a37948a48ddd1bb236dc3d086131aa1) (ReplayFast.packedGroup 6 0x1cc3a087350f063a0c974809f0fd21fb448b890b1086209c09e83491cf20c849968b8b176a25ac196927d1eaa02cc33286fb1d0d04f673b8e6b1cfe01cc74192e9013e1fa448b88a110860f3c0038db3027a4cb40da8e8704be1c2c74241b58f06141438086fb058219948f6413d9d0639ac0038db31cfe03bc3c487851d02188c3098c6b0916456c38b825f1d09017602e81b5027909ce0ec84f3267506d600381451b9d04f602e800f1e323d240038dcf00de1e2c3c283eb1d3604f441992dd013e1fa448b8843036a0f341e88f2f07aa0b5c3888f4b090209ca1e8c00704be373a1e6c8331e321cf439a86831ea21c2c1eb8c84836b3a6c0378f191dbe4b7404f87e9122e210c419878b07d63d240038dcf0f0a1e0c7a685af036a095c12f8ebd1e5e07641ea87bb05ae1b7c63641b590663c6439e87350d063d4438589e4827b3b7c0da813c84e74d1c8a541b58a221e0c9a9936a827b01bc7a684f9027a25ec282809f0fda242c41389511df504f674d8f191e9a16bc3c583eb0f121e147a586230c260f5c635405d80de001c3c2805d027a0f4c8a181b51baa3dd47b484f7013e1fb448587ff0256050c72c838b187906d602e800f0f0a04f41e991430e821cd40da8273079a18441a483d110961c443fa8ee69097303464883ab17611fd656d87110dc23ce41908bb48c2304f40038611028636fa308c06f001e017409e878507a6450c0da827309f60f3430881430f0a450c00387410e6a3764388812d06a236c41958b99074e3002308c73d0e6a240c12f86831ef632121e6c1b50e821cd476b87f506923c5419083cd0c2120264b983a717850f963c1838907c91f0e7828e091e720e2414683c9157d09ce03787831e5a3bcc7bf84f3013e1fac3f6891912162024418882704e601e443c8b831e860f2457987c3044109ce0038de5017e01bc78892bd03ba09cc144828d1c2628d4922816d149638ea0dac785228601bc3c5873d0e6a0f1c1f381b509f61fd4481825f0d063dec4b38ee705ae212c46487f12615259e39e872d04a61e1c12f865d033a0e0c1b5891b1b4a363c6cd8c010d120cac9098e6292371e0c48d83ab1eb230fa48dcbf30dd247ba481c0071bb2225604f87111be51fd60d680070e7a1cd46e38ed726f2097c3418f290cce1c243ce8d9a8b63001c3c18dc31bb20e2435b8af4836b0f1c3c29143033a001c6f28f2d1efe02fc12984f31da21fd48ed8e1305120a2c51a8f11039a06d430443d380ba003c00387410e6a0f4c44a8dd51e3a3dd47b687a10b62097c1a48f3507160f245da45b19eea3c74771873d0e6a16c244ac3d3027a017400780070e821cd444a8a4512063774775891b04be0d2479e83c90642184248dceeb0e7a1cd43418f830e16199c6428c3f074e366a481c7410e6a16bc51d8927025a0d4247ac0071b8645249cf8ddc912b001c6f28a431f0d0f4e02e800f000e1e2c39e873507ce0f4c6ea8ee31e3a3dd47b687a104be16c63418f710e16199c6cd43d3801e1e2c1f3813d00ba001c39e873510f20f4c6df8eeb04be1a0c44a43d390f20f4c39e87350b62097c1b58683112a3e0c38586671b2e30fa2d8c36b025a16c244ac7850f0616bc3d089e51abe21ee36f8d5890f3001c0a18de48feb3b4414891da87a7001c0a18dc6876b001c0a28dc282a30a2c560413d80ba003c037878b0e821cd43c183eb02a202a4057813d1dc63c747ba8e9f079e21e47b681a706a2396456d832b17162ed41c486ed0dc23c0448d9240827b054405780a90f16003c1f5805d0e821cd43c1813d034e0d4449387f505060b241e98e8f1d5639041958611146e122c43d83b517390f4e14487410e6a0d44493806f07a60f3c56d848f23b50f4e3a0873506a23b5c79692e507a6184243dc92702a60e9c4dc809117851fd63a0873506a21e2c1f587830bea1fd47478e911d56390419589668feb249c03783cf15b6123c614809f0fde23dc43d88950d6e1fd476948959de63c4419587be8beb1e0c56591d5259504f63c5800f07d6001c09e8b971b8d145e35b8f8682a31e2c00783eb00ba01bc3c281511e3a3a7c1e7851710f23db493a84f10be921e674f8f7500de1e1492787a1013e31cc60887e902a6245c40a81b08a2f3c7474f83cf1eea1e2c1f587831e020e246058c1109131b846064151801e0174037878502a2145c09e84891d5649d491980790f0602cc28182831d460a2462047f5865618463ce8bb489130f3c0378785091213ec93a85f580f21e0c05982830512476a244c3cf00de1e1493a81b580f21e0c059936505060a248e9413d8f16003c1f5805d027a17d43088489036a3baa308c7851d563a942d787a11476097c4818ea8891302dc3c583eb0c2201bc27d809f0fd2245c40a878b07d606d41e78489036e183c8a2448989f601bc7bb8711091118460378f87249e16bc04f8a3b11221fb418e890b104e094c11081d91da117d600387851bca36dc8a48ddd079e1e84639413d8f160fac3c481910bea18443c58789032217d47558ea50b5e4a6451d813d257d18461e78611036a38340b8879d14c118463c28f871c2616bc0b88a588beb001c6f28db71432377228bc78b07d6001c3c28dc7036a4cc479242c980f21e2c3c38783112a0a0a0dac7410e6a2e520a8c78b001e0fac02e82c90bea05440ad81b500ea)))) (q (q (ReplayFast.packedGroup 6 0x176007814d01de001c02e88691b9e3d2476f807304b2093c12e8f2f1d7a3d4419281d9065a0ad4035883325ba09da196c0731dbe3bec8e786b7105620cc46483870fe24c2c7a5415b8f6a06da02ec00f12861d0439a835100ee1e2c3c487850f0601740ad821f056a0a1c0118169027e0652095c12b124d056e00789430e821cd41a8805d04b209741e6878b049e0fa40ad873d0e6a017412e86830e821e2c396824f04b20c54060814d01de0cb41c58ee31eea3cd47608e311ee20f4c184866716f90e2e060832d1286053407780770f161e243c283d1090a065404882e9015e0e2c0b5448580ee1e140b4838b804a4502196c78b0f0e4bbc06b82b1235202bc174415b8f16003c0a6894301de1e1c0ad82b125de0cb474f8f351d8239641c58e3107960f96067924287a71b8448d43d1924e30a424583d102790cb60398c29065a0f9435b8e3b019e0f4a1f2ced31e223c34195866724f90f4e0398c29065a027c3f6890b0ffe04241e8c32b1da61adc77943cd801e250c3a0873506a2017415d825d00d5056e3c583e9001e05344a187410e6a0d44077815b1d3e3c0479a838b03570f2c0d5415b924e250c0a680ef0f121e1c039848f0916056c0da8151027a13ac97791e902a23a3c7108edb1d5e47741dac3cb248506d67248e411ca20f2c19081ab971609bc556406b8f0601aa0adc73d0e5a1e1c32e87350f023b4c7488e4b1df23ac4786832b079607643dd8bb30d122eaa095c48b025604f40a8c32306563b6a09ec809174104ae7248e411ca20f2c1908ba080bb0534077894300ee001c3c287831b7e37546d880730656010c6f284fb0d6e370c59d9175043e0ad414382891b7636a40118037022246a424581a317ba1e846ee404380e6001c3c182bb070e3764279809f0fda242c4138043044e075c0ee82871b85010e15d9392801f001c3c58787001e46cc0218e7b1b6639cc98a82c500ba39dc123823d25b20f9c73c8e6d05563a0c1e4828b0f3e2b4202ec043001e001c1218db28087003c8d980070f161cb43c287410e6a1e1c0218dcf1e923bec02e8f190496091c11e878107ce3cbc75e82ab062a0a2c09585af1e9a1f540d5412b953a2ba41ad8ac680bb001c0da4043808606b400791b30f161cb43a087350f0e017409e838902a2092c123823d0f020f9c15583b502b61f541e8812b06960f941e643d18f063ca45658f2d26f21c2462143b59e3a3cd41da8ec082b71d043c5872d062a0e243c2815b07a616bc56083d107af0a2c75c43d39e7a3b241dac3c905162afa0adcf251e2a16bc1e84151827a0e2402e8043001e46cc003878b0f0a371c0ad83b502a208ec1f38dcb0792301a0a8c0071b8e1e2c3c287871b760aac0a843cd9e86399c1e4832317150ed600387d52291056e0038dc71baa1e146f288f5228616c209ec00f23660ed4021405d801e04f402e8243000e375460c8de4827b003c003813d001e010c02e824302b50bde0cc80b4843b009c219415b87120bdc06280070f161cb43a08735043a01d411c82411b961e0418a83cd02b60f463c28c0718560d6c59343cd8e821e2c396823904820c540038dcb1b7601d4062878526820b849bd92450a2236b48a48309164d0bde15b87830ce61bf210ec007070e376406287890f0a1e1c6d484eb097a260460a815ba2920674288937a80bb003c8d980070486370a021c00f236601740218f491df6056c0d5c8330d6e20cc8d98efb1e32001c6e7878b0f0e1e0c125823d1ea23af4155870b05162c120adc783058a4b7c74d878b07d61e243c28f4b26da14443118f4d0b5e184c6a887ab18d5010e3c5805d07d6003c8d9878300863c7474f8f01079e0e246088c0b03561f542448f7481fb08f415540438f1601741f5800f23661d0439a878702b60bdc02180c301fa11b42808247047a0aac29f821d146a48241a585f507ca3aac1e68ed0843b46cc3c48787043a13b41f28233228d0f361459354843b1e2c3c382af1e5a3aac953935481fb46cc70e8ef51e223a4427d824b047a3c34385927a80870bdc007805d0f160fac0ad91b30e5a1cf43c383cd0712010c125823d05561974196821d016e03f2196c4f309f63dfa07ec78b0f121e1c03a8097146a13940c7846707f203f4218421d8f161e1c00791b300ba0fac0ad823d05561cb4123873504961e0417b83cd071238741e8832d046617d41f2821d0f850f4639e872d0f0e19743c484eb090a0cb435b8c46879b3bd47888e911e0a0f3c388879d19210cb604f87e9122e1f741968e931d6a37ec0b88037051e0202196d2a724f1010e3c487850f0e1e0c02180412502011c95f84ed14a2294c2458a4e85ef4a54007415ba366001c6e382f70faa056a02ec00f000e06d40078007027a017400782432366001c6f28c191b85017600782b70f064ae4007800700ba06d61218dce80bb003c003805d027b090c6ea405d801e01741218b8e80bb003c8d983870486001c6e18389131d003e007805d000e05146d9400f80ba39bc73f8073001e39ec73b80ef0f161e0c1f58e6b079e04f40da93151d0e01e427d809f0fd2245c42191db265a0a2436f9357050906d673d8e6f01de1d0439a81b5091e22441a89341242506d603991d7065a06d4740432d8a221e0c38b86fb0ce23a1209ec00f00ba39dc7358e7b079e1e2c1f58e6f1cfe) (q (ReplayFast.packedGroup 6 0x1e24007921705721cd43a08011069a06941e0878701fa39ac7418e73262a37b41c384eb1d02188c30984bd182e09bc1708ad4828721fc44b40fd801e010c15c87350e8200441a681a5063a1e1439e80fd04ba01ac088c683029e2794370887a81fb0ae41e085af1dd609dc1c392a48087003c15c87350e8200441a681a50782010c02ec2e106bd010e00782b90e6a1d04008834d034a0c7402e804300ea4cfc0078007242e0ae48a48a55000e37746db87890f0a1e0c6ec86231875010e0079217000e36dc6d982b90f161e243c38783032236a40218171229224ac4c68dd909d612f4533405d800e370c3c1803b0d6e02b43808de48023096418e8011001e0ae41ef83c10352001c3c2878322920172021c0071b6e03bc3c587890f0a1e0c0c88da902e229e2008c011001e0ae41ef83c10352485c039804322ea087c1af828904b2001c6d98db7229236ec6d480d3006e05c404081590fba027e48b88068087003c15c83df078202a412c803b800e36fc6e186b700863792008c00f05720f7c1e081a901620cd43c287831c9238f49388e5f104213e401d801100bb2a8c636403b801e0cd415c83df078206a471e8821242e39043c587890f0a087c0c88deb02e229643d58a7a802301cc3c18c290e0a19948f58226801f001c3c587410e6a1e1c007814d1286017401d83e7069603bc04f8dd51e923c7479a8e5926520f245c5801123663c0413780fd022100463a08735001e250c01d834b00ba1e2c1f3809f1cb24ca478e8f491e6a0f245c580071baa053407780770f0a3b8c0088e9f032e48b4901816b02f20334718812b24863c0476082c904ae0b049508f748023027c02e8f1d00763b8c3c583e70e821cd40078943069639649948f491e6a0f245da8b8b12d20534077812b1e022cec14492550dda00447ba412ba39e09bc5814111955a2aac1d38abc813f003c02e809f028a0f3204fc073001e05343a08735128600ec1a580ef00ba1e2c1f3838b013e3a6c7978f1902223b7c8d9823d1df63af435b828b106628a492a411187aa0534434807301de1e141928ba71716123c92a828904de2cec77d409f801e017401d838b00e605343a0873512860d2c077878b07ce1e1c493848f091604ac8d9823d0556050c0a891a9015e06ac04f8e971d163a441e4832305162ab204fc14d0e821cd44a1834b01de1e2c1f3811125de027a0d5ce931e2a3bd419181aa82a305343a0873512860d2c077878b07ce033406b8151013e3a5c7458e1b07920c8c921409f879e027c8ed832307ae4cba0a8ce931e2a3ad471383230769050e03983d08257003c0a687410e6a250c01d834b01de01743c583e7124e123c1c5807300ee1e0c0a883d3025602bc0d1814304e604fc19687c5013d0cb67478e1b2632033c91e409f879e476c04f8b8b0fda09bc4858e230ffe09fa139ce931e2a3c941e5879f1769050e4a18aed1c9d04ae4a1814d01de04ac0a88927091e01dc3c587890f0a480c0b580cd01ae06540488b3b028606d608492510659050e0da8e4a807701740078943000e00ec6ea8f491e3a396412382531dc63b0419581d9044220ac46487e50286065c91692031c0a05b40368291006e02020a1c00f00ba00ec0038dd5048e3b8c1298ec103b23d244a18e5906560884411891710861d0439a83511e3a0534077878b07d63a7c1e78b8b059e09bc1448b3b1e0100ee1c5824704be094c0a1838b00e61e0c1e98edf1ea23af40ec803b235202bc05881a31e9a4c5c3dd86650cce1c14419403b83b201cc0a680ef004a033406b8e2d007609cc3dd8223091a1222139c0730cca199c419850f228209cc7a543d38f160fac4a187410e6a0d441c58073029a03bc493848f0922122c1e88485015e028c1e98e8f06564b1a1e9c94302224bbc1e983cf013e476c3f48289122e28d440a816d036104461648111079e4a9c8ed41119bf63ad477a828f006e0442242c3d100ee1e140b580cd01ae12147478e8b1c360cac0ec803b0442122600987c7105512163c2807702d6035c901816d12860f4c1e7920e87a73b5c7138eb525ca0764575827e87a3250c7208e4f1c8a0f3c8ed828905162cec725438b80e60534077894300ee001c3c587410e6a373c6e383cd07d636dc1c583cf16762c24144835123b6123c44843cd80e6065c901817902da48b400387851b8e36a46d68035079a02043ef89190fd64c2c04f8dd909f2450c6ee43cd800e0a241468b3b1b850e2e0398943000e371c6d88db7079e0e2c6d680cf079a068c6ee84f9013e1fa43f68917121620543ff81b70212042c18e85e3124d0f3600389431b6201cc3c2920302da06c440c881b121623dc3ff87ef0216027c2b584f109f218346ee438b800e370c6e3878b0f0e4bbc06b8da9055e46a414681a315a21e7c6ee432d80e6027a13fc0cf02110176007814d00ba09fc121805d2366001c6ea8dc3252a1adc6f242778a2e3c2209ec025086501760078943029a01dc003878b0e5a1e143a0873506a201740cb922d240605ac0bc802304ee04f44348dcf1dbe38047168efb04b2093c9798f2f062e3af45f08325065904f603b8785032e05ac0118277240648b40a680ef1286051409e432d86122a6a13bc783178d05460a887c0827b071449380070f121e1c6df8dd51b62370c195848b0d6e04f46f2838709d5) (ReplayFast.packedGroup 6 0x2d2574c21f10dd2b6e075817695ab209c14c4ad187264aac4084acb8c6e1972563c2ef07252b06039806d15812afe0398071157d2b0e17083e69583147c2624abf8c521afa556c3830a2d2aae2a585b695530afc9804aa380e613ec93b4aa180ea02e405a4a9d8bba462c1cc80b500ea064254dc5cf0b8d23fe1fc934a810306c447f808094f7013404a4987833a031c4c34a67806a299c13f8a79a4621f72533c1750101298631e85b094b7175c0ca4a5980820252529c2bb0a0a1bfa2ffc5ff0aaa1702528c19f01ba058a527c6d909d912462de849094970c8c0844a45810223fc0d94a4381c6058a51dc3cf065928de2aa85cb0bee170251ac577024123de36788f69453058c90080e50b81224614581db1121191603791ac859319141644a27804a036406d844b0cf319e433e87489433176c3cc49e5880a100c3a449b9958a088a4c7c5010889263615c82e89303178c0d9497b87960cb24bcc1d9244e2b14110497385f20c524b5c50d089525a6232844492cf13d493b49518f6628724a3c1a50169250e0168451098224ae02d8c7d0105249e15d82e8923f1b44331491ba462481a48cc6370cb522760ee807122c64acc44e405d8642017248bc3c706592446059853c82af0e2404f92af02ae003413c490b857202ec15182e882af0e240ab4909835223e2483c7030e0218f433149038af604821a8c1a506a124060d9808311ff49cc40b48fd854e10c247dc325187923e6163916091ef18dc33148f5864a30f4479cae7044923b63eb87d90f821f242f9c5f3036d239e93781b291cb15d4471c50d08852386177838c91bf130404148db8f6e06c246ac4310daa457a469c50108852336280853c91970fe421648c98e961e62463c6670e1645e2461d277240d22ee93b932091730b1c38148b38c32150a454c6630c6e191410d489d8442226e18e83ba83cf079c10d4897a45e016a303c50f0c0d0ab6163919a85530ab43ca82a891234a8c13a488f87f21194218488d858e0f0a445c56d104320843944885878e0eea440c08110ff21cc3f0487da45e017a43dc00510e50ffe0b7802f06590ff61fc8430866b01c414581db0669061e16987b5059d06160c281870f310a9e1ff83fd0e910a9615382a490f3016456b8c3c90b7216c4274873a45e01621a7c57b08850d1e1a3873b069d21a627a897890cb01b464143b180da0ec2003c0072291055e0378156810b01b4042427580e209d20acc06f02b10576037815c810301b4040449580e61252249c0730925125e0398496810701b4041427980e209e224cc0730931218e48888b890b32444469484b92162382420c90b10c51fe648587f88f3b245c3ce483d922e23ca418c917111d20be44088729057220442c482791022102411c8cd1185208646688ba903723344594813919a2272406c8cd111920264668812900f23fc47647ff91fe237a3fdc8ff11351fd647f888a8fe323fc46a479f923e1e7a3f7c91f11cd1fb648f88da8fd721fc47d47e990fe23923f2c87f11951f7e43f88a88fab232447c47c79192238a3e2c8f7118d1f0e47b88648f8323dc40d40139232004a3dec91911091ca648487288f73241c394479f92021ca2009c7bd00251e763dc80128f03140447e472da5ce494a2a2c0790a891b9e03c91868d9b186c8be46cb81864512364c0c722a912be03d84ae813701d404d409780ea025a32ec74d0cb90c663a88318896301ec25844b580f612d2363c7830d8d0a1e03c828684fb01e413e428180f20a02141c07905051b1603c9132850b01e414245c38f0a170a331c7830d9517163c285c48b8f1e142e345c18f0a170204ac0750129024e03a8092813301d404c465b8e9a196a330c74d0cc5197e3a6865e8c231d3433045698e9e15a22fac7830d9117263c186cc8b631e0c36243178ea20c5a18dc75106350c563a883148a2f1d2c3c0449180ee44aa0b2c07702c9058e03b816282d301dc0b4448f8f0a1722008c4830021123620091648913001c6ea4485800e372a1ebc0071b8d0f4e0038dc287a3001c6df43cd800e36a21dac0071b650e2e0038dce870f001c6f042a5854a1e621a8c2c725a50cd657e8274865b454c02c42c98c8600a213bc6d10f3109ce42a821f91fe20f20c6c6d50f31062e0c68797031506ae36c82aa82d70f3c1674151a4c220c20a7c6d909c904461958c3c81fb01bc0ae827916de2032035c8c910f9017641787be80770c949784011801e1d0439a801112861b9a008c00f00220ef402e800f057200441e281a50162251c3c2873d0e6a1e0c01d806b17b2357c07e825d0e02356c34181ab029d03f60038db11b960c946df406b807603bc00782b900220f140d281a9128e20842d78eeb1e7a3c24021c32523c900ee00782b900220f140d480b10f0600ec0358701262900ee0078011128e0ae41e280a9034a00ec05887850e7a1cd43c1804280d702c40398783091e16bc7758f0904ee077471a404384ba1c04088403b800e36c46e58dbf064a00ea008c00f05721d0439a8011069a06941e0805d0086003c39a874100220d340d2815101fa484c07782b90f0a1cf439a8783049e09740358683029e05ac2d78d5f13ca06ae3728d5482d73bac7848e0d1d923e0c1478667251d054639a8741069a1fec00781a5235d03f600787350e8200441a681a52426))) (q (q (ReplayFast.packedGroup 6 0x2e3e1fd84ae942b0f2c90745bd8b7a469a506c3c905ad27ee2d7815c93d3033c52549e38b7e45324edc2b7053e07a4140457f81c215fc09049d783aa14dc31141bf837e26224dcc413136b18a432549958e3e1c848c749898bae188a4bbc4110d2e192a4bac19b1875109632e865b00a62e5220ec41d084a00a209ec017027925c6026809a92df439c87986b721f525063d989fa92432e3c46c48d580ea01e436b821705611c1e03a807905c2082c1544125824a1c1c6ec89948e2b26e402d4707824a16944c487b31325049649085a502490f6e03d80750042005446a84e6824b24846e3897114420e046e78125015a02ac0548079129a24b44a085d5143a0f6c4f481271c0a0f14512870117b228521edc94d143a17546e3892d05e202ac03c801f00ee054c4b78a1504de42bc84283250646429c858823707b642cc3398245216a1c3c85643db80f201dc1378e710e2a1c1c8568df907b618a43cc86d5140925be2ea894d00f601d400a8079003e01dc47b86d11c0a28148af86630e9e14cc31e8799136a283435883950d16258c10d81fb2149250609280ab015201ec03a807900ee271403f894104de285447b896f13d2054c80c900d06460f1480d496f940a271405580a900ea008400a812713ae10cc1e28a25082e0eac8274941824a02ac054807500f240ec8088323078a40f2490ca211242254249ec395062924862c9892113b61ecc4ef493b80f601dc2e885c4924324841cc8381015602a41e28de492631da428b49218ad625c41c08125015a02ac054801f00ee25d430289210ed208dc1e28941127624f41d5896f02a624c249ed10d212e0c9487e49218b3e248249dd0bd21120c948554921824a0e044b889751242145c49d856b015a02a4302893d128325044f185eb13fd25062f187b313cd24f6092807500f224f44bb894121d20a3414790ed04a243624bbc07921220a34147909304a242324a0c079064a440c146828f22160944870493da092404c1929038927702ac00f86a7046d24862b580ad0152181417880771282248449d893d02a6152c2f190bd0b6a4224191919692eb0e042b5897512ee1abc28b49778ad602b4010844292eb02b4054807b00ee1ce4305848e92e325dc4b887b312e925de51085a512ed28863d287ad144138760e983ee9c0b01ec03c88f700ea008400a86d11c092f661d58bd88e531ca470dc81b0abd386640d87289c2717742754e0d8e061722704d06520b605c47fe4e0589da13ac29984309c0319346ffc7f110a937ee176830c9b8f0e6403a80771b8d37de37987d525f137be83081711fe9378616583a307d53756314864c9b9f02ac054807b078a003a6e3c5d7039a06422d9c48b0b65049e03d80770b9a049a6e1c8571036233a4d0c82b1169049e2a785c6824b268405580a91baa37846f78df7078a0f1c00e80a9024201d403c8077024e164c496897705e2370c6e390b120360e3c43688531b9e03a4091812507da3ecc016805905c21f5c4a687c3051e0c3c1b14dcf825e373a6e3c01d0152048403d815313d228dc4a84dc380ea01dc6e390b70246370a093c385024e24b24d0cdef003a02a40908593025b26843d58a24824f04b40938dce9bef37bc6ea801d015204842c98df69bf309bc1c986bb100e21ba4a8c95113f537de4bb83ab144937ce3f8864a93db201c35d496f93da0eac4b74dc780ea01dc6e34dcf80ea01dc6e5cdcb1b9d37be00e80a90242163c3d787ad13ed372e6e5906702e640926e7cdcf21412dbe3a88b6e9bdb21cc40c4c7d8a8613aa42dc02d00b631f41d8432f8eb60bc41ab830d10b60cba6f5c3991bcb07141f44de180ea01dc094812f0315375600e80a90242164c4ca858f1ba937763cb83ee9bb31eb44c94dd58f5e26226e7d05d02ea406a6e5c16f02e23ffa6e3d0b7208205cc8394dc3a08205c48644dbf95ae04226ddc04d012d36de0f781f10e9136ce03892f89b632eac1cf80949b5b182c05185409b53186c305496987f225a26cbc0d32711357e25893810b9e2f1a6adc07309f249da6acc1a102c5355e0628d55833a02d26a6c50f089133d6280853e853b0ad414e8ced83c609f2665c6970d26332a661c68d0d221a246614ce58f5a1e9466c4c8d990a32343d387ab191d32366d287b5192532163d687a50f623242641c6290ca131ce25e84bb200131be06380b9200931b63888c6b8d6e224262bc02d097a020a623c5af0925310e33f823698831adc24a4c3fa40a149261dc079057e02d2615c0cf01a63fc2614c0e3234d306605380a50e010546167815117d130560ed828b04e9302e38882d6980f15ec602c19f01ba04825f9c57517e314342244bbb8a0e2eea1ddc1a1057e0eea5f0c5870b1610b25eec0bb012d2f6613786e1220d2f5e15c83c486ff0dfc18b4bd58c4e1932467c5490ac11fb63f688ce978f15542e14bbd81ae058a5ddc401088910d63928650885710ac00d8434975702f404b4b97809a13445cac3fb08592e4639b865c971f20ac1854a0f8e8a1842504ca0f0f4e28225c6c2f511a2192c391855e9717153c2b44b8386ee0c6a5bec39504260c6a5b7c3950f312c9e2138610961307b40fb4b058ee6046c1a54b038dc21af257ec6370b612bd60e683e895e7173c25285c095db18ec0144aeb857e0f020e5c63b0c7200a20dfc1cb037e) (ReplayFast.packedGroup 6 0x150a4facd1f0dca345a4f9c6e10dd234624f7c5570e9127762a58aab2326157a4eac72b0f31274636f8d1c935f27443da87b7135d27464e887a90f4e31da4e8cc910f6631ea4e7c0eb119d272e2099184843310a410c8610938f2a540758d249387270c3d387a51b3d270e97e8da29383065c05a49bf8f4a1eb45c349bb934a1e9c3d68b88936f35ac3d38d6893671ec463a49af9af61eac63b49ad9aee1e9c6b949aba0ee4194309907893531e9463049a783d20af414349a5970e1e945c2499d81ae040a4ccc7a5150526463d28b6a92cb1ecc54b495f85de2b440bb494f8f4a2d024a5c6871c6525260d38a34928b140c6d6493f8a1e289a47cc07511f124e601b8e6c87b717541ed49358d12332a499c0c919e923c60ce8da890cb00b443248ef89e63af2475c1a31d35235601a8e80913f17547024899834a2e52446c68717a921be1628c4290b306a44464853817a36c241cc37516f91b163c28169004a1e0c90080b12702068400746a58d9e2bf22dec1a30b79166e1cd88d48923068c24844c5857a1b1214cc95f00da01c4262859b0da61b3c4a48a0103f60a6441c92ab0d4920fe025821a8e1f27d43d48a1e8d4b20ec4c846158c2a06ca2cdc95f098a284435284b900de01c42cd89490db6264438782ef10de0e4a2cdca110b361a9241dc06f00e22b1a413c51110270b0405a470f80e601b4038821f0ff6201c14c84c70d7e07d420586250c5a197c3518a088d7b14342ba88fe8b431e9450f459b80e601b436b8a01157e23bc40984c7082e10444e889af0b2a166c4fa87af143513164af84c50d7a1e9c50b44c58d9e1b4c4af84c5113e209c3d38852898b257c35286cf00da01cc26386bd158220ec262851d107e168438787ad13a920fe35286bd158220fc41d45a1882e1682429c06d00e2253c50381fb05311686039806d0b4226ac28e840f098a226445791850b1e27722d0c5a110a520fe35e86a500e601b42ca8597107e1b3c42986d311e224cc28e8411098a226442c88ea92671eb44d948f18d2a1a4c4d948eb8ca607ec49a48538f5a280a41fc7ad142520ee352807300da01c44f986d30d9e24fc4f781fb053220fc40984c70822105c4d4859d13951fbe3578aac8e1b07344c446bd8d4a1af403980710e1a2afc581894f0dae281a386c6a500e601b44778813098a147426387ad15821af438687ef1366280c4fc84170b2a27523f7c07300da23bc40984c50a3a131c560870f13de26a420b859b13951c3e2d085971356105c4d3470d8dae24cc49f85a112951af6039806d00e21c3435e88f111de209c4098ef3052d1c3603680710e1a1c3c14b470d80e601b441f88130e1a1312352c6a50daa27043d389c68d4b1a9450087a7140d1a9603680710d4a1fbc4e086d11422252455f81fb15aa23c23f7c6d913811a9647586a512721b644d285a70f5a270a352c8eb00da01c40fd8299107620e442987ef157e25943928627061628243d68353128a1da428b86a5134a1b444d6496580e201b40fd829910721fbc55f883b10b2193434286870d2628244a287690a2e1ed41c18964928b284c36889c2927323ac49985a7126b1eb44a548eb933223ac36986d1126923ae4cc86950f5a1ecc49c86d9137e26ec4e18abf11d621644dc8597136d24e64a2894b127e2afc47588591372165c49c49998d2a01b403881fb053220ec41c88590fde194c55f84130f5a1ecc4cc86d11426273c2cb89f2933326dc4dd8597138525964ce86d11331257e4b2895e9de71c6426249658f4e2592777c6370d9e1972773c325019e3b9c0844eeb844a2b1402c4ee7805e2b82771c7d700b13b7e3a3834c9daf0a2c0b54ed38a160b04768c6c30dfd3b2602781029b07446c89086b7220933563b187590ebe3672667c6950d1e1a646c14cc99992333c36f8cd499931b943708cc8999b1a1c34a8693199932fe6628cc3197d220601688808b7b03942de48f9816e23e252cc0b714b1153e2a785c29d8b19040144ec187f2234a75ec3f30976124a75cc67117b115160f485449d6b0c8493e4a0f807e113c324841a8c870e6c50744a38da2190c25185b09d6306941e146fd83c208da37dc6fb01661bf2757c04d01253aae2ee81949d5317642b44ea58a96157a73dc0351cf53a8e41282209d3f20941114e9b8b7e059274bc61f0f313a4e18e83ba9d231e943794e8f8c3e150a745c06d00e640da743c5ab09253a1625c842c9d07173c2754e8182ea020a73fc07103ba004a73ec7f9101539ee0ba89009cf31d0c2b44e77828236aa739c6d50d6139c62cc810291cf239c02c4e6f80e613e491c4e6d85220212402c6650d611f962f887e510091f2e3e5852695f749dc9c487d115f539ae0fd83111ccf37fc32944898f920b3a008c0110911398e7f384bf1f3d397e35184309cbb18d432e4e5980de4a1272ad2310211394625285b09c9f0cac42e4e4b83b21eea713c1fb0ca50dce1b98e269c9300cc02d841b0f7a1f4a722c549234139063eb87c306c538f618d825107cd38ee3b6836f0a2d38d636b87989c6724845ea4e31a6920b4a716c7bd083138a61138ae70219389e3b685169c4717443cc4e219b8607da6fcc9a103ed283e36b8217141e0c52410c763104246826eccad7021d07ce3a1874703e5225e44b88a29b9f459c2224bd98a1e11125cac2c32709)) (q (ReplayFast.packedGroup 6 0x139e274879309cd475e190896ca3ab114498851d390521f5c9ae4d9780de365a31fc63f08852ed607581f6974f01442164b418576355a16ec2b305620b741434b3580ea01ec2764b25964a2ed41ab8b4096332c645d38b34a393044c1a651c3847a0d325d3c357174d2c661ad83591631324e6018c9306aa2e228dfc0b7012d46f60a28194966f3cbc59b45ff8ba217fa592c35906b62c925d1cba3162946e60c58c05029546ce3a28737069546c690d87d29a831d546a051af8732073452d51ad828204fc13445ffa216171c2ff81a30169464e0318268840f18ec103865c9a5734ac64950ff8336062a3abccd50ead0a56137829487af17dc5e343cd8c5a0bbc806435f87ae0d7c1e649ef8ede27ba86dd0ff21b60a4481d4d4380f6464a0b0c1611a8546a615a827c9f1709bc1c643d381463e2a1afc35f24920a341e948df8072237a8d1c1a1234d465e0c8819500ee455c06b92c100a2003c8c9c3fb005112d625a863907f618428c7c0cf0215462e15f8286a30f1adc13a5157804e008c3c291a722ae02c48bed383001d458620384aea127028c8494d4199aa3502382c2c70e0944a62868444a10b45845874d2b989a0e946014d05a10a34ac682415f82be170a607d129181d45e615b8682a2eb0fe48aa5165869a03843a451619b4609bc62647738ee627ba394c2ef0e51455617d82fd0051452e17f914aa2a71554885514b860200a28a4c5030a79303e60783ab176545160b085c6a28715342f591a0a2831dcc8d24e138122384a899c11b068d44ae07d831aa2530ea41d38b9aa237036406d8748a21b1b4c3c18798a1431d5485041bb838606ea527c5dd149d442e2e885c0a20f0c9c1d381ec9a87156c2e147578eae350a882c7a51895440e3a686d3073e1e0c87ec5d70f3143b636987830bae45c25d1cba30eee0d5c58a50e98ede1a0a655ccab0f4e32ba733ce67061525de3148976a1c31d543ac8d48a1b31d543ad8c00a19330140c74b798d121a4c5bc4a1f8f5a287a85ec7ad16fd1afe13686bea16f1c443e54d418eba350235fc4830d7d42d605280a3078542ce1fc8446a1631a2c6cc50ad85720f0a839d07306292b363d887ad1599423620b908c8a4f2cac29350ab961607ec5c250a799b61e9c66b50a58f4e351a850c75f0ec22f4284bc37907d1424e053860c911b14e44465091838e2622846c413193942260a083e8a10b152c2a68d008a6f14dc29780b49bff37fc185507988f20992390c7210c993b1631f8ec4883f107c2b44bdb98e20d545ed50738406084401450678c2e3b0a82ec8310fb926de4db87a90f66363a82dc9a10ac5413e20b841319353db620791851eda13226ffcdff1905412670c8562a0830e443e285f09d571a544dc408d811a3aaa81ec4130e5140e60a6818e901b203446b503787063c8229ac5090c0914b629685349427158c50989b4a04b2794225501b882e3a94809ca130ca5353e6a887a71a9d130e28e84c2a0231d8c806c5490e513ece053860a9f1702c429e4f878426197a7c1c73b0a2d3dfe0a3931c9ef714242584f77881e46127bac6350cbd3dc6487877a9edb1fec4584f4d8032009c21649dd8916277263ec4210c212e8e1ad8ba2966f2cdc1ac8b1a966301d403d80a1015a31f258acb5116620d6458a4f2f9e5e3d325fbc7550eb61d5c5fb46bb8c5a1b7c35d4f6987d209341f54f658336063a7acc0a70c093d5603b80750325324664884ec9ea313b405e85429e9b2f941aa8c789e970ad414046b981e21ae40d94f4987f612c27a3c69f12613cf63b882331e6b18d435186829e5f0d5c1ad8ba89e5b1a0c794c50f08853c9623e85429e431a9c4984cc187f612d2490c9210d261a6466049219b0e1a5c66847218e42248278ec04901253c666ff8bd49e2b1c941874f118176024a786c63b040a1972784c35515753c163b787489c3715244dcc4131372386c46b4d2b8a9234aa4eec40f13b93c062ee91a29dff152c2afc4130abd26464c88d1c9df7014c2184b8d882e2e3277ac0b901253bce7258ff69d7b0bb43b2879e9d0318b4374866c95db198432e842915d939b6176830a9c671dc41a64e0585da0d541854db18096026a51ac2ed06ae0c2a186c30d146a215a263c07f098d26463d789909b5b1e945ba49998f5e26626d4c04b012935d646b88d91056206c6ba830e9afb13fc3114d77841e0aaa6bac7270ac528d640d8564936728d43d789b29a3b2e243d48b689a2f13fc2584cd38802141c25849a38f6e1ea44d14ccb879e1e844d14a17872e285a648d38109fe13ba63dc6930d2a334a63bc35717d531d61b5834698c70e5c4644c43a32a0e4a5cac153158d2df65b587a70f4a34925b5cd270f5a34a2581cb030f4e1ea46844b039a4e1ecc68649a996061eac4d44b0398c61ec46944afd95fa2c0c3d387a51af12c0e57e8d7b0f5a35f257ec7a90f661ebc6d249ad935a1ea43d98da095ab2b545b387a716d52b563d487b3170d2b463db8d78957f2afc560c7af0f621e9463d4abf957e1eac3db8d7c957f324c3d48c78946b322c3db8d74929f1ec44a74a27944e1ebc3d88b36944f2da43db8b3e943f1ec464445358a6a02d250bc2e1056506ee0dd80b483db07b44704a139036235a508c50b05820a1c0139380940f067c06e81649407243c42882f5061a1c9c2b04a01818e) (ReplayFast.packedGroup 6 0x2b5c51e879106960d4c1f3819b0f4a25d405583c492eb0d2c3c8835307ce073c0cd83c70e5e1e34588812f016a25d416182c70d8e3c3c7788e651e560c945ce812b17f92c463a6874b0a1e3e2422086b095af28f43a5874f14e3074c2d44a3d83a607142c887af14e10f963d28b5c86970d2c2c88b4706120f94097831d215a2c4411c8e4306463aea1f2ca3d07ca2d1c18483530e561ccc097814516da2b5c11c834d16f12b5e6dc8e432452033c56b810c96f31d343a58bb917da1a545ff4b6d9ef23b2c7308ddf019e04348b687d723aa4ae251ec3e506962d1c184835706b62db41278243147a3b2a5b6cb4706ae0f945b68ddf24521f4491892cd025e39825b6cb4706b60d5c1a58309147a08e46dc92290fa248c4966812f1c8528f61a987330e9e1d445b69141176e2e7c0e28a3c96db1d3439587330d2e1a648d28bea96af2de45b6868d16e12d1e5ab877917492d163a687511c8e2d143448b469c8f1d343a886970d222db25d2c3e5025e05145d24b5787ca0d2c3a58751170a2d5c7bc8591169234d6290858f16d12d5e3a5874d0ea22dcc34a85911691289e2c78a2686970d2c1f2812f028a2d5c5d2ce611bbe00bc02c8b598fa248c48c74b578ea21d2c5ad874d16ae1a4c5ac434b8e960d2c58bcba3162e071c69a434b86b60d4c3a78ba506960f8c5e2c7ad18cd0d2e3958733025e0d2a58bc1c517450f961f28bc507c604bc58b830906a61cac399874b0e9e09441228e43069a3ab45d2832517a12c5e1a9872b0e661d2c3a88b5b16660d64122834d162d2f161f2812f06a61cac39987510696391c5e28b169c8f1ccc1a9872b06961d2c3a78ba517a22f161228b10974b0d5c1ad8bc5174a03ac0e28a4087cb091439983532282094412e874d0e96164409790ad16224b541e386b10cca394c9638ead07ca391a963c225105248748b687d113d236bc9138e429ca73b747298ee71b992c469638edd064a394a51ecb1101d628f296ac58f254142b60cd83e321594b1e19183211c8d34d69638d34a5a316fc8ae52cd819e04320efc1d903be0c2a965c1d9044d4b263d68a74a58f1edc63452bf8e4a0c2a684c7a71a111b1626680bd0d8914e629c864aa57b1e9c6944a7f94fe2a0a95dc74b15f94ae67b092b780a64a5a95acc610f5a317a958c4d108654aa626d8a7aa54f189c75e52a581d62d32544c74d0e961d445b980eb15114a863a58abe990f1d2c3a88c8697471d2c3a892a0962b2e8c58a8bcb06aa3182951c74b0e9e1d446518b4901d62992950cb5b0e961d3c680929b81d629da540ca8101d6342a94cc74d0e9e3d6c6eb804707f94a5e3a6874f07f94a563d38d909a331d343a5874f1a26349434a8ca2939b0dac1a4495d8f6a3202494c0e90f1e1e447aa874f0ea2273449480eb12b933fe3a6874f19fe1a343498d0e99ff1d343a78d110d1234625aac7b71a6929c63a7875114e22d540758cfe87270bbc137839295870e0c5614a198e9e0e7c50c52938aea1232203c4070b764e02948c6a904cd4a3e024809aa51b083c36b865c968314445a0527b8a22142453051bf8f261e540c84a7d951e1ea453e46b9819e1ae2020c041237d45f68be83fb001d0e368c2854923210bc61d582f1071916ce2a685b2a13f144490c4963a4f6258c0b9909e830f0a449598847030d4a1e2ed856886cf0d9c4b9528586420892941c533157d4a063c8878f031d49ee0ba8962a02f05d40b79016a4eb1b0c14050a385820a1a831c5010891417e1198262a0b30dac1f6501da03a05cc0b79026a03b40740ba90a2a03340647fb5023a0be05c48345019a0b205c48314963a04605bc80c494d940a25340fd8962a4e31f04424526f8f4a1eb454b526d81a6056213dc6f904f61b1a935c399032149966db827ca4c337b40dc525d8cb22e4292dc4cb24a11b1627f853e876b1b141da525388c23b02928c0a3016214fa7a4c4ff1e910e3e178838ea49f068c0b141db86820cdc1f6415183b60a2c0a843359ff63fd419a8ff896ef2ddc084524b80e20a2c8ed52498f4e2a62923c6652559490e31a869f0cb949062838401089547b636791eca42718d49094e9f89fa1bd273fce7f1d3d48f61c08ba1872e2b0a597c4a515352c4e5978ba106b62c4a597c35906ae2cba390c0eb1bf50406080831a8e3b1c743904e319c62016a919c2c50df90876029821d043548b621f914b22813e0e27985249723014c10d437d86fa084c7c183150f2a2e42912d155005203d418b5221842618d418a87950cb910263a185c30b8e10247bd521f8a1212ba90bc7830da223225c8cb910a2d481e1ca9206a4271a8c32e5211872a084c903520f895a170253fc7a714fd482681b83830d5638ec893826286cb0d948cf520786ca25ca6a1c0531a8546568ca85b4990f2ffc1aa8b8497eb2fd4643835516f5480e33b8968a3f30b4c29287df109946c601780d102de05648d8805aa3eb12ec50751f180f20af405a51ef81a205620f8c28304fa07c42d843dd87ba1e62565c6cf0d5a2b2a8f6c6370d8d153e2e6854e91130bd444451eb8d5e0dca8f4c7d700b547962a4856ca3bf06c4937805aa3bb1d1439b834ca2570bbc3cf4a4f8122293a1cec39d2255086636c821894231b0c5084b278daa2c9a47cc1a911f113a6235893287af172c1eb41618ba20582103c6d7040d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x401405f8f8d08aa2f9480188f125252f9603984f3274115fe21d86650afe0c741128bdfa43a3d7a478c43b0a1a23c230ec671201219fc7fb866505821be47fc807103ba495c3dd882d0fbe1874364900509e64a4c801461d833a1434226843b0c16183c30e90050e2e13cc29590030972334a2bfc1210afe037c33c4bd182663e32584cb0902cd2f162328eb897730e7c043819492c7258c70445818af215cc3a4457d8afa16040f54bb7981e34aa5d4cdc5079e373252fcc6114be03ac59f45858b0a1d220afc5d102bd2e965d29081097e40125d2c4c10976400a5d1c89716b52e7e9138ac5255910ce0298432972f01240814b6d809a1d343a78b6c96f301440814b6d87f64ac25adc4bb1f0526068b6922b0f82042c4c0815896ab2cac2924b1b809a4a5a559cb1b156607ec5ef4b498032009c21847cf8f9e0c3a5a3c23304d12d162058a269667288459949f18f5e27c24cfc7b10f5a267a599ca25015a00842d3859308852c5e0e983e88e0f1b6489c41258e0e0492264c07f09912c466f79056960b407c84d817320c109ce139829488471b54598842316692bb60b9902095d302ac05082e8944b28743d38a2495bb05241314ad7815a02ac03d80791c192a6e0b881b2950345b40854a7d8daa2bb251ecbbb131e13aa513c6d50cb5109e2ec84271cf22c9a485c0250ab22a6c92785c087cb12742fc85c0853701e403d88f683870ac40dcc0bb012903b6076874b0e9e2df2076c1b907ca03b41ad83570386242c5e281b903860f94076835701d6242c96483530f22070c1f481b905c20e8c1f2830901da0d5c48582cb01d21e3c0ca928100fa05343d68add05363082485c35301d2163c53e834b8f5e1eb45f141b983861e441a983ef07ca03b41ad8357061203a45e2879106a60fbc3a687330b1e16440dc9141147a2c141198ecb1d663b0c38b893518fd06e63d78ba881db0f9418481c306a603a43c7874d0f221d2c3a7878d0ea20d2c07683ef18d23204630858f01d631e452f81950b22314c20981b90096242c7ad8b970862009c41f8e130855242e3c8874b07de314c2908c8e8373419c74440ed87ca0c243a5874f01da34043a7874b0b1e342c2c88ca31a4a34642908f7904a23b0a076c2cb06960f9418481c306a603a43c787910e9603b40dc8ba318d2065494083e905c201f40a683a315be308c14dc29b15d2059a0dcc35301d2093c2bd814a81db0f9418480eb01da0d2c0e1835301d21e3c3c881b9031e2e8c513890a83733a241a9874b15020c7453e8361108220646a587a903712a063a5890b17a23014540490b9d863a242c7890b150204cc1968db895030d4c0a58e4304860c94756490b8e96185c5f2434b838603a41a983e515020d2c513928112160c2474483cb1d76068415c83c70781242e1a58791038603a43c783531502289c0ca83c70e561ccc11c890b0691289e0748a7d17450d2e54083e50612070c3a58a2715ae0d2c2c885a316a90d2e1a980e90f1e1d343c8874b0e9e2c146808d3b174632b40ca841300962c441a5845512ea2c5c1ea888f1d392c5e3a6874f111e3c6a588c72b0e6604cc8e14b058e561ccc8d2811b047a052a56bceb307aa3a22540c3e506aa1d2c5e8858f0f6e2f921f2c74b0ea20f945ad858f0ea21d2c68e4a7d8e561ccc8d2811b0486052a51ec72b0e66469408d824b0295289e75083d51e3d0f961f2858f0e961d444c84925864a2dda1f2c75107c90d2e6da83d51b89070e513834b03861d2c3a78a3d14fa34940758a95038a323c6438591124929f60e1834b144e28f41848591028a04bc2c78a7d150207149504a818e961d3c9518521150129f66eb8ec31cb608fc7738ee4947b1d443a58b85147a1ed459f4a3d8e961d445c281d30f662da2513c1c30e962c5a1a5c1c30e960d2c58b4929838e2afa1a5c5910696070c3a589290612289c7bc8ecb028a04bc6ef8b6d12ea0d5495181c518a5289e49481450612289c53e8455147a3b0a53ec3530e9a1d2c66b8cc5254633340e282690466314c1aa8b78947b114c22a92b71eb5289e68c874d0e96375c6e28db90e2e335c6c68413256e37424bac451257124a63a6874b0ea22dcc5a48b850d2a34d47bc41c383861d4449487b116661d443a58a26924b0d4c0978974838724a41ad87ad0386164463341c38f5a0d6c494874d038631fc34b8c5083871eb41ad89290e9e317c3d6835b125224940e18c66924b0d6c1ab8bb0838703a4494835b01d624943d683530e561ccc8d28b050586070c58849258f1e1e447aa89248387070c52e49758e561ccc5ae834c92532b5c51e879106960d4c1f383c70e9a1cac39981d3039e07144ba91a5076e2d1c3428cc312522e945a28cff01d629f2494c74d198608cc4944b478e561ccc1a991a506962c4400f8015003a00846e7867f0cee2edc7c44b118e561ccc1a991a503360d2c05a8b1116ba2eda4bac14506961e441a983e7147a2b5c0e78b47173e25d43a6874b078e2edc358812f177237147268ee70cee3b525dcc6651772375c91487d90f921eb416b4bb989ee1c446058843107a3a425dbcf271ef205146ef92292692302a5cfc74d0d0a2e945a28357173d2e960cd8ba5088202d25d2c72f0e560b0c1638682973f330c49a8be696bb1d343a582330d612d1e3c8878d00f201d4157812492eb) (q (ReplayFast.packedGroup 6 0x3fcc40081b690f3069c0d18fef1856292a400c60f0496402463c883d075a2004332867f10f2402c7758fef034a069c7ff90070f4213f43794801816202bc11b8027100144f61a982cb075a44f48d28ff504d619dc89392351ff146960f0823f10de40248e1900aa27b0eb40a2824b047a3fcc8048ff52386402c89e91a498f31f4440a88430dfa3e340a2824704863fcc7fe8ffb07aa06dc3078c78a27b0a2c9114c79849640241218ffb048e3ff40a28ff307aa0b5c43cc0b101461c5c89e90048dfb1bf4804823f23ed1bf61d680b1015e4c4c91390011fea1bf433f88ff201615ec7758fee875b08cc1d68f8d10f208fc8048c790fa24c4c02f900108aa451c8024c79875a21e411f9009063a48c49648c7890f30eb47c6831d1fea00c402c87d124624b241d68ff510f23fec1229009063a48c463cc8b91fe601ac08b8fee917306640cb92a290f30eb47c68031063a01643e8923125923ffc45c8ffd04920cdc8048fef10f201ac63c8ff0a59306940d092a3a5463fba45cc3c9269a0a2414592c8875b08cc18e8145048e090c11e81171fe63ff47f78eeb201601a41d68803021e15ac6a643ad9dd6402c7fd8ff504661f2445c8fff075a3b5c964c4c51ff122e605888b8a58f115427a8ae4a573069c0d4819d1fde01ac7f952b784923fda2e9c5d30ad14a5e27e84f709f6401c802900308d24a4a8a8c47d090d3bae775819b22a23fca775cfff1dd605141258243048e3fcc8048ffb1ffa0f3c385832305ae211c421925910ea30f41d98ff10f424a5a8ecca4b1ff93bae7c68fff23b23fcc0cb819d1fe2401c27e8eeaa3b304140d6806b201209240a55151834206a47f8900700de454427e824b0486091c8048ffb1ffa1c2c1ea91d8a5631f2416b51518352401c27e81a11fe202c48a88f8ca54730f47f8406b80d6402c05880af0cfe1c0a94bc1a3200d4a0614591a5a25a3fe2035cf8d1ffe01ac7fd870b265a211c8d2922f23ef489c7fa406b9f1a47dc7f881a31ffe01ac93fc323249d01ae7ff90070f4249a403583b30796493e1208ffca3ef3ffc7c691a51fea00c443c805906461f647fe87c904823fec1e791c38e160b5a8d2c1ad020a08ec0a54eeb81a601bc9269239064600c4775515180de365c91c856b006623fc80042ad966602d461d82c31ff23fdc03881dd055a1eea8a0c507200a400c22a8be4a27319fc2b58027215b143c225509b834a0482840c7db00bd0bde06282f6a0cf13cc1f9849490231c243889009048a3fea239c47320110ebe037839082ef05dc40892ab158e1e941d7495f864607641108829256645b48b1800902110eb619183cb03ea0a24154816b04da211c421884924b2210443a87c1187a0d741d6895f036141861918feea0af091c7fe502591e6043a80fd3371ffd3e0e2268453088a0fe480042ad9666199c156900a8fd70af47fc8071056e3fec162900b016602bc27b87110fe647043f5921b0dde1bcc35b87a12006401c30685ab0b7e3fc4615838902b90d3e805871109ee1994059856b08760d3c7f782271fee0af47fc8db30faa1bcc3d08dd8844f0cac71491630cd24acc00682269c5300240058e28869f10fc1a748bb8e2222ea7afd00b09fa37662ba90068afb03047c68031019240140528f5f1fee3e0c279857d200608dc920831d0ad6376402c4f8381824c947c6457d9bd2379c27984f52006401c2be92409ebf01c44bc923b00764cdc18e84f509ee3ff47ff900720163d261ef8858910b0a2c442934c9de713d48a848a788d240121a1c531068616f627b9004868711343078531200a1c4429488a70ddd0cee2de81a9057e0f142868de91bce0cec1a187490cf615d48124eeb9ffa08ec7fa4ee784a63ff2750c00d04453a4606080b49d13056c4344e7980de00047f891df1ccb05b40b14e53819240140628ff3014e028c8008c7323aa11443e887db10621f7c47785230b56183c3098605200d391e1a08fff066e3ff41628ac50226045c18e812f1fe61efc7fc81e9142b1b0c14347bf879601c41c88a15260e05b43df81631fe1384e03891629c1b1bfc11f86b30669187627984f509ee400c803900b00f649045a0861d1ff52b160998f8d09e2046c18e8e0d200a13cc27b9003201623fc92090010cca19fc8ea8ac51fed38360998f8d09e2046c19fc31d1bd2379c23488ff20c6110c80086650ee22794019833f1dd63fda562cac5044938268018def88d212325efcbdf04410a9e6f48de7244e01647fa802b03c200cc01482a7200134d612b8ff49a572fcc33286771de534760a48ffd1a330f540db4d0b82663fba67fc00d0441330e38b8528995b0a2c1694c878a12101a63cc1971fe53186038927e87773fe41dd8ff08aef15dc3054c0fa3a61f0401d81b11fde05b460783211ffe308c0378ff101ba3562611d2770f761f449ad4c2180e201cc7fc900309fe30ea607c22524fa487400091f697fb132c7a44bed8b7e33ca5f3c69d0f620b5a416c70b0cce261c038800b1ff2231c11182bf051220b414187eb0d661bba4c3c7bb24f2075c0ee82890dce3fe2478c6670e2a4e82453c7d5114d15fe80286650e2a2ccc02b82cb1bd2379c9d084f709ea402c803861d019624247ff93371fde069c2c1857f09191c56000800b0e291876332819d0a1a19fc3388ff720122ccc30e8987016a) (ReplayFast.packedGroup 6 0x4be43098c6100e63fe480186c3091a33cc2b585ab0be1067e287857517e64a4c35e84430ce2400c80083f123ea40220ccc2bb25a505261e383e324163fca088c503018622ca035c8e5022240240358401200601cc80284f31a5634d2088c8e50802400c1fc900100421434006806b200a139c5d284f3089e2fcc332811101824dec99e8ff7023331847fc4111a00a3fec38b8c9a80d71864365400d80d63fdc0069005023204447c681451fe6052480381a70352068c7f78fff1fe230ac195806f249a14540cc4149801a40140888f8d028a3fcc30984f502923fbc0d2819f1ffe3fc403783910f822ada0a4c00d200a13d40888f8d023211340358ff7016205240d08fff065628fc3328449177615ac801807310b905267f8806f1856003480284f502223e340358ff7249a0c940a48ffc82230464226800d200a01ac7fb80b108a21154800900912d223fc35e86650ad615ec8038fef075a089c0884119801a401408c84f5200e200c37e8f8c90070034802811909e6400c27a900708e24a4a0ccc87916ed04660069005023206647f988f11f1a24947ff81a51fde06a48038613034230ac7f8806b1fee05247fe832511f62ddc40183d523e63fec12792cb1fe924960069005023223c47c6892503323fcc1c887c1147e3fbc0d390070c262ade0db8879879e0f2c43c8ffa947f01ac7fb8a3f124b01ac7fb80b100e601bc8018ff10802067c0d08fef1ffe089c2b58471088523c60cc8ff3001a401437e90070c26017c3eb87db0f821f7c74443af8f6a21a20ccc11900d63fdc0a281971f1a3fc403793a0823319940cc8f8d08e20034802806b1fee02c4222844917760fe4201856b2006139c0398c7302323fbc7278fff034206a47f8848f200e16bc64a41998cca02c41d7844517760fe4801900100e606621d7c66500d63fdc05880af08de118c804900111e200cc8058ae500e201cc7fc8ed1200506660198ae482233ffc0d08d971fe100360cc81111ff600347c6806b1fee09641278ffd1fea475c7ff81a51fde0c944b643038b1e150a0ccc1111ff600347c681451fe601ac7fb80b11bd2379c414916d0f864c1c1d789251fde09647fe819911f60c948038ff10212043c0d080cd0ad63ffc1a383cb089244fc1d9835d004e100c3d08305060619e48054925801a2f4243cc2591ff90ebe006847f1f1904460068f8d08fe00347c681451fe60444804806b1fee02c405185430c1e0ebc43c89251ffe0f3c0db881910822adc7fe825302623fd47f7832b12d92ade19092850d1a0d82492c60f028a3fcc0358ff7034a06847f78c2b02923ff41ea892490f305147f988290f8234721d7c06b001a3e3408883af05962b721d7c1451fe601ac7fb82531ffa0f5416b884724b24acc0998fef064a33fc0844199835221e47ff4111801a3e34240806b1fee044480383ad033201bc0048ff1033e06847f78fff075e0cac55b41118222069c7f7411183463fc40d48fff00d63fdc1958111156f2b9c0358ff7001a3e3412b896d1fe906660068f8d04ae3fd41c892f922da47cc55b81991fdd2ade0358ff7034a3ffc12f91d71ff906660068f8d04ae3fd40358ff7075e30ac0d08fff12be06621d7c00d1f1a01ac7fb8109064a066612f8ffc801b003480481991ffe06940d081a91fde3fc4615900700de11ac1d683af22da042c2b58ec1142b40040199238875f003480481991ffe06a480381a108d60eb41d78ff0875b13f427c900b1b6e400a0ccc00d201202c40518a151fde067c0d381991fe2401c7f9806f075a3fec63c8e09102a2ada704cd5b24ee400c27e900b08d636de2008eb898f30f2c12d8ffc875b28547f781991fe6003480480b101460f3c1d68ab7836e183c79243ad942a3fbc0cf8ff100de069c803806b1fee20543e0927723a619941d64a1580d6212699b8ff6801b2124801807300d63fdc0068a15262601648008005156e451a50ac073246d2126234840100d63fdc34280b1015e37a46f38bbb091a45bc332925b200200cc229805b0fa2487492b8ff9109233cc2aa88b99b6e0a1a424c63d0d861a0a006c0b101461bf480384f920060034226845320022006265853e801b4a5c80586fd200e00343e884f92006100402d802b006611a4800848d09962f841e946fd80d63fdc0d381a9203e3fba006d21d246201ac7fb86fd0cca495c11182251ff2075c00688011fde0cac7ff81a9200e042c27c856b1c11200605781a7200e13e450a90028dfb48c40358ff70dfa3ffc1d69007034e4cdc7f746fd834a06840d48fef1856401c08584f90ad6490480143ad89f2400c1d2c469177501ae63c923100d63fec1228243048240247c688491ffa4ae437e8fff200e1f5c3e083a51fe60f2c0db91bb0c1e401405880a323fd0e960cc9061117101ae63c80af10023ff4123824904763e348048ff50dfa4ae43ec90070f9221247ff8d5b200601ac7f781991fe60f3c76b816b23863fe4144900b03d249d2035c8011ffa091c4248f8d0dfa1f643e4824920124ae4803922f075a08ec7fa8c79013e48c4775806b20163fcc1d29281059d212663c9231075a06940d08fef18563bac085900b227221ba1d2c199032e066c45c8fef1fe230ac7ff83a5021601bc0ae85e922c5200640083d507923fcc0cd8ffe900344f44238849245e1f0437e8f8d028a))) (q (ReplayFast.packedGroup 6 0x6d47c680fd01ba3fbc0338fff06560c8c82b8ff680cf06d47c684f1004a00740068067016a0b1c7af900b227e16f2033c067018601ac80284f5200d06d60da84f102ba199406e8fef019a009402f844d088615ac085916d23a63fdc33f81d1a52e402a0dac05709e203f418e80dd1fde03343e89231243a042c2b582f7200a13cc27b84f50c3a400c805900703a23fdc1958325036a3ffc7fe8f4901950bde01284f1019a03747f787d12462042c2b591d0836b057433280fd01ba3fbc006832b24ae3ffc61d8ff882bb00940ae8445114e00940ae844b1bb200940ae844509ea06d42388f8c836b00940ae8445089a112c2b580dd1fde0334085938922da00048f4415d81ba3fbc06684f10a0e400c03993890a0240142788507200601cc93b87d1004a15ac223846308e240048ea8f8c81fb03f406e8fef09e2033428381b5200503f606e8fef004a003407e8443088a15ac332815d200a0bdc7c685ad046240947fb42f7804a03f422185570ad6111406e8fef019a15d4803810d22da199406e8fef1bd2379c8e98ff70cf619fc071900b1fe213f46cb415d804a03f42218dd9004a03f422286650886155c2b580dd1fde03346f48de709ea19a40378e291fe23fdc071867a81fb05748b687d708e23e34231846f01fa40020e8c0dd004637a46f384f709ea402c803886f0d820c045f6840701cd057606e8fef019a042208ec0dd24fe3fba07ed31320110386195822081bb03340128de91bce037406f80e11fe201bc07e811d20160b1c1608fff1ff20e240ae8531200e161480189fb09f247120aec11d0ee6402a08ec0fd023a3fec15a82b71ff23fdc0ae882503a2199492b41d181ba3fc4037815d072247020aec0dd1fe203f408e8ffb05723ffc15a8ff907120adc7fb81dd016603340129289243609e40ae86b30d6e16ac9c09002823b04747fb80fd01660094118857b0895047607e80b301ba3fc40378025023a401c27e81d11f1a0bdc332866708e6111217bce4b18c23fd47fc82bf1ffe3ad477341d181ba3fc40379163245e03f40598025022a017c2268442823b4a5c07e80b301ba3fc403780e101be00946f48de725f21f2408e8fff03a23e340a28ff3265a1c2c3889009200a12048b541d181ba3fc403780fd016600942c1844b0886199422693a0823b02cc052800d1bd2379c1568583201245a422540fd803a003407e80b5023a3fcc637880320160bdc7fd871109ee07447ff86811fee03747f8806f0ede261a08ec11d2006200c805801d001a00943b7832f09fa13dc37e8835200e40147fd86b30b06234c1a1852d12890cbe06e8ff10ede200c80586811fee01bc01192f90faa0cbc63086f51ff21acc143476f823a400c332857b24810cbe06e8ff100de03f43408ff70fe61f7c08e90031006402c06f8025065e199433386e524821114804917f089a11ac803886920090cbe3408ff701ba3fc4037800d03a20cbc7ff411d801a07447ff876f023a0f123b7c803201613ec00680fd03a23ffc3408ff701ba3fc4012844b0cca1dba401c0fd0e061dce6f38de901be038433c476f80de0cbe93e831d078903f63408ff710063fe40ee84f103a23ffc06e8ff100de038408280cd001a1434283850f200e123c801900b0b5e1adc97c87f30f761dcc07e889d23e6050c33391cf0ede402441c86ab16be0cbc6ae48038a0e03747f8850f00460a1c3b9d00309e201bc3f981430d661a943b785af0a1a401a3b7c4f1004a005c24c849707e612e48008463085d07460e8850f03a2038406f8de91bce19e438181d08b0b42b442e85848a63160c85641d1a01607442bd80dd1fe201bc3408ff707221fcc0a192f90faa009429890070ede199c8049241088e200c8018465200a16bc47790008edf1e8474f86b30ee514c6012896a8723037c06e84fd09f6401c801917f2481074680580dd004a0074006866511061cdc3b7877303a213c427e84f7200e4014305853111a50746359866520163fc4037802325f20e443ea922b0f821bd43d0900703a2142493d85c90da609f20e8c0cd003a003405a860d0c1616ac30781d102ba3fcc1d381b68ee703747f886811fee008c3b948838cca402c06e8ff10d023fdc07080df004637a46f387490c7a1dce1438ff903ba0e243b982790d6e400c630883581be0374012801d001a13c427e84f70962401c802852d22fe234a3b9c06f019a20d4944922b2382057427d85ab19e6400a340c11301c2037c0118de91bce08dc33dc67b0d021d22360c025004621bc33f86c106021dca43cc03115c51dce3b990ac8b5b007406185ac90eb15ac47f485d8a161b046af480388d6234a3e2c6650f8a08b47fb47c583ae007c00687c500e201cc7fc9003056a078c2838ff51d223e348fe82228f8b13dc9ab46fd89ee13ec802899720051b0e06680031856399419645778062015c006824520122ccc22a850f00b64dec3eb80c505ce1f042bb86c31fdd15de7fe8ff3001a1bf47ff83cb237606dc803860f0aed1bf61a090b48d8704140a541778fae1f0c3e88875079625ec1b0817706b917c612290088a2b13dc8b141a79ff201c491b41a58a1e003415d8b331d21067e0a28ff30a1e11c40cf8665088a2eec5f983f107f2400c80390011ab631cc12f8883141e40220cfc1d90446209441491f30f7a1f140cf900709ea) (q (ReplayFast.packedGroup 6 0x40041588451124e016c80584f7034d05de035900908d63a3a098c131016905463329009001a140452a846b02630084222412b8be201ae02e8f8d166601ac332812b1fee05dc15b805d1f1a07ac17b412b80d62ccc00686670222402a035c12b201600340a88ff702624cf40358ff882a30544095900b166600349bd84f1056e2ccc033800d14aa141c21e90052006067c01587c522cd067e039805d1f1a0adc599800d14aa401422a8ae482a32ccc02e8f8d001a05447fb82b714aa07ac8024151801a04c499e8ff924ae48743e8805d1f1a3e0c02e8f8d00b600cc80083f908c61112098cb3300ba3e3400680b314aa4502095cb33001a044615d919a813b00a41fc84012002400c2278b5a80bb01747fd809d034a402a04ec11120122ccc006805d1ff6027474884f104863fdc1278ff50cce4ab4959916300e6141c801409d80ba3fec1218ff70222402415d82b520163fe4333806ba52e318202ec111201205147f9809d200a11b402e900b025608f41298ff71ffa199c1ea806b2386401c42387c909fa4acc25992f882570444804805d20161c2c599809d200a030c0068501016a0b2c0a28ff31fea04ac7fb824723e20b0c1188ffd07da3fe415483d500e20a2c44892790dd62b22095c11120121c2c0a28ff30cce076411188c725660a2c4238ff9265a0afc7ff405d82222ccc04e90050186003428080b5059605147f982c505820b1c7fb8ff91ffe0f3c02e8ff504c60cd40a8812b065604c47f7405d828a3fcc599809d200a030c0068501016a0b1c7ff83cf058a3fdc1608ff903ba019c1298ffd0642017490a8e651fe102760a28ff3013a3fdc1238ffd07aa04448048717028a3fcc0cf81b7256220720cfc1451fe6184c0da9006813b342c0a28ff30222402438b809d08e20cdc97c87c905ae4cb41ea8fff1ffa20b4129900b033e3fd219bc4f309ea400c9499006813b01cc801806f1fe201c47fc809d08e212345dd856b0cca38a4113831d15523ffa0dac47100d504460a28ff302663fbc088900504ba092c12b825f1ff63fdc7fa8ffd07aa0c944b68829256647cc8b687c1108e042468c82d70012146497c41118d0a06d4805848102663fbc0618111200e13f412b8ff5001a092c12f8ff71ffa0c944b6895f25663ffc610916286633fec38b850f0a0e402c801833103c207a47fa8c6b1ff10cc6283900300e6143c80584f100ce0cc47c68145048e3fcc7fe83d511290cc622a807309e222ec5728c7300560fe48b341eb9bd2379c11c8ff500620cc428785072016400c122900908aa1c2402d8ba30fa2400491883f908c6111c2b5857b0ae615e47f781eb046e0c740874331966605da153c50d0d7a0a9c2ba8bf32002112c920846f00660084801900902ee3fec38b8ba282ef00340bb937a854f113422a90090cee2fca120cff9035a0c747fd8067001a14c47ff83cf0712090419b833906623fbc15386c31b7d09062988fff035a0c7402b8067001a3ff412087be87133ffc7fc80771fe20e2482c897c8a6306b402b83410666052a171c2331ff60b8c504822b045e3ff40d6805704fa0a240a58ac524a90b8e115822f1ffa0f5418e827d0512488c9a688471fea48bc420823f00be0d84348900884832b140a5417784723fd401880c51fe60324802806702ee449c12282410aee3fe402c9009201615f43ed845510223fbc3ef88691292401a0bbc5f1019240140628ff304823ff411c8ff500ce003422a805f245e05dc7f783411ffe0f2c73c85150aee402a0bbc0c9200a115411c8ff500be1f4491880c51fe609047fe831d006215f461e8ff902ee07a47ff82e30dcd1016289866517ca15fc80143a98c6e18420dad009075206d412a80a50a0a11f43bf867112d23ae437f86b1080a1b3c30843ad82ba401a0dac3a920124adc80483a904be09547c68ff500620eb47f9850500ce11f42a1860f0c32401c0da81351fde4cdc91d88e71ffe01bc0b684739ab23fc21d6c0c70a0a45421d4d00908fa3ff41d68ffb2012141428983a9014231bc0618ff31f1a11cc7fb85311ff2155c1ea8597200200cc47680588b2f0c744bc8ff503c6019c2c2c0530b070fe401445579ffa3e347fb803b1fde019c00689028a630eb47fd8ffd0a2640241d48c6f1fe6030c7c6850508e63fdc01d8fef07aa019c00680710a620c744a48121200e164c0da924b2472303c7fa80330cca400432c86b08a630eb47fd83d5239e45dc41487c30f5a0d82239c0a50ce61c0a1d4c3a91ff9101e1fc8bc4875314142a1853f1ff6003430c8621200e3fcc0da83d508e63fdc203866507520b1c1608fff1ff20c847668e1287531bfc1d480b48a5b00ec7f74473801a0b1433991f11c19101e0068c611ff201e440943ada01219c400690090a0a0324529847d0a7e150c0cc83a98536227c2cb86b0872300343e88b33016a0b14551900a86870f3c0db41b588d60eb20ccc0c903310576278800d0c3215d4305411d858a0b1c80f8ff6823316fc30640fd8a124b4206ed3371f19019e6f48de701fa0574332806701ba3fdc33f86772016402408c8ff100de4be43e487d5036a3ffc08e8ffb0e16470c197c3a90de506d60ae80dd1fee08c40da42f78a02401208cc0e301ca19ea06ec06702ba199406e8fef01fa0cac7ff8119036b03f418e800d0789046615f811880cf) (ReplayFast.packedGroup 6 0x48e457d87d1256600142b5805f044611343328448823b02747f7805d1f1a01c40378ff91fe23a4c97840e1801602747f7805d1f1a00ec9788ffd063a0f7c070807100de0eea070c09d1fde01ac053805d1f1a48e40018033271221d4800400b813a3fbc02e8f8d1ffe212404e8fef00ba3e340058ffb1ffe08e47fa80312476016400487d12462292c927400b80ba3e3404e8fef1ffe212402e8f8d001649dc3e880dd200203840158031021b3fd40f0806b0142019c2c140e180ba3e34005923881bb01747c680330219002e7ff809d1fde0004004800b01ba3fd408687d1246248740708ff704764762086c05d00b23e3206ec07320060024165809d1fde3ffc035805d1f1a07d40908ff318de03747fb832b12da04744148265200245b423c810d0ad6123206ec06b1ffe03740908ff318de01c47fc91270cca01747c68009013a3fbc91388790fa21f64191883d0f923ff433f824920164024385832f1815048602e8f8d00de3fc40008067001a399451d40dd813a3fbc7ff805d1f1a019c18e80dd1fee0484038807300123fe480181e902a240046a188791fe903f630d80fc82a304840048001063a02747f7806b00ba3e340a88ffb019240142288dbf00b50546090806f1fe2002418e809d1fde01ac033800d02a231bc7f983cf1cca2eba0a8c31d013a3fbc72a805d1f1a1f448ea4121813a3fbc02e92c51f19037604e8fef1ffe017406e411d806647542288ae50fa2002c90e8220813b15ec033800d02422b1418e806b014e01747c6812f11fe04d47f990011ffa027480280cb08a2475472987d1245e400c90e92410cca04747ff83cb044a39e47fb85151c8e402a08ec067001a01747c68121158a01ac05388ff025e02740658e53200649043329001200a47543e8921d063a0d047fb91cf25963fe414e8ff4813b019c006812100d6029c02e833f1f1901ae0ae9005023a02747fb805d1f1a01ac800803308a22b9438a80730cca400c5dd8591248101ae0cf8ff900f20574802811d00d602747fb805d1f1a00341fc815122c601cc8018507187602d47ff82c1201605dc332834f0e2a0696226848c82ef01cc8018507013a3fdc4b48a090cce40220a8c19f1ff201e40ae900500d600340bb8151088a30ec05a84431ffe0b041a7415180d6141c801850d200e356c421815d200a143c805871105ae0f1c0cf8ff9001a05445758ffe82a301ac28390030a1a401c6ad884302ba4014287900b0e2228349968150833f0574802811d00d602747fb805d1f1a003403881dd18c236cc8b18665106e1f5491791d520020fe40bb8bbb17b21114801900b01661adc388889504f21bc41e383a7113a3ffa0bbc05d1f1a0574802922f23aa118c800415d82ba400c039817702ba400c039805d1f1a04743329147142905de08e809d1fee01746118f8c82bb0e943328469013a05747ff811d1fee12342b58227033d0576280811d013a3fdc0068c3b055a3fe4804846b17761994630411d82ee3fbc02e8f8d001a4a5c805815d200e13d427c90052006047492f415d8d7a15d480081a502ba40120d2c05d1f1a01ac04e8ff709e611448018405248105de033800d158a240a0a8cff3028e3ff204ec1a5200a05441618fff057a3fe4059806b00ba3e3404e9203200200cc2288176813b02740a882c5201601ac0d29005057a3fe402e8f8d201211540da82311fea2eec0d3409d82a20b14805806b034a401438884f7057a3fe403882c31ffe02ac02e8f8d00ce003422681b51fea07842379009013a401c1538665087608d409087eb1fdd027602e8f8d00ce4b1c93b802b114202720f5c2a7200d06960a8806b034a0b1480581eb0e1611ac80441eb858a402c15e8ff905863ffc02e8f8d089a06d47fa846b08c2402480093130fb21f24506823b1ff906d6038803100b61f443ec92af0f92305465686e324ed06960a882bd1ff20b14805806b00ba3e340d290090e1606d47fa8891195a1acc35b8847200648bc5fe9313200106d60a881a52012069c1188bba834f078402e8f8d02a202cc055806720060e449898585200106960a882bd1ff20b0c7ff82c5201601ac33b8bbb20060b2c35b8249047e3ff41e4833482ef01747c68249047e016c7fe8ff50fb20f24145848882a30544802800d0a022ccc05a415180d60b2c006815120122ccc19880b482a301747c68677047e0a9c7fa9007006213d42378bbb200605260399238825700cc2288ba280d73fec095806b201201747c68251048a3fd45cf8ff68257052403590090cca04ac802850108d213a48a390630a862eec276858d1ce504ae02e8f8d00d640241288ff50062096c7fe812b1fee19940a884f10a0e143c801900b08de05dc80083f9088e15ec296419f8af63fba0bbc51308a22e945d183f300b61b7c3e888310929054602e8f8d00d640241288ff5006204ac7fb825b1ffa199400689692002114402d87d1243a475c7ff82b908de04c20a4c06b201209447fa825b1ffa04ac7fb8665001a1e5c18d817705be0b840a89005029225a409880b520021ab403d8ba509ce24dc4de81fb12a90526278850d0a0e401c801807302923ffc8b192b323ad05de035900904a23fd40bb805d1f1a00c4283900300e613c402e92391f1905de0bb90050f2e1e4c02e8f8d00d640241288ff5006219940068969267a)))) (q (q (ReplayFast.packedGroup 6 0x156401449658f26188a4afc4f70e2214a24aac637129320dc23949459d922de430849378d560dca270c4e114f509d66b48d390bce363a0eec1dd04e924d62318bba924b449c36349238c3214ea48cc4c503fe0d22413c079104d242e03792769207068452148f3993233742098cea91e3028c058854291db17942f18cae91cb2a643d38a94918f351c45dc7a71a9522e627b88ba916736746d286871b21229e5808b0b0d0e2be244fc5cb0bf2171244ec63d0b01226e0c581950ba2468a3dfc7bf0b9e12848aa48918736082c18d488594a242ea29ac0c90a8514b629a852c910713ac75784e490f3024436c8c9090eb461444484568a17142c5c7486980c60982410c54d0bc6208242ec3970b26163c55f48498f6a30d2421c93924c62a1241ec0250036040a41bc6f914c10e3e0a9854b232a0e3a41ac0530cb2223a106c201041a00a2416c2cf24e206da40ed18316f1204e34a8a94902319bc4b4480d9bf24662401c14d25c50aa612289a7055120065898b4d18ba0d545e047f393420c3a3f5c73b0e661d043a388b881bf037c84d47e5869e171a3e2c7930b611efe07181688f43167c3c0c59915f91d563ad875517a51dfe850876718051dce406845689431284485476f872e2b0a3abc6a3244119ae27b866a8e2b12ec833464188aa4d8220fc5d9083d0d7e491835e87cb172c1f2427b8c8209ea37fc02d00b51bf60b791ee8d831ddc36046f58baa275a379c6cf12310df6355837c8de31e0c287878519e6486400746eb817a4aa2371c30122c90b761cb82dc8d871e2c8cb46c18eaa1d5a35dcca71966179c65846ad8fca463a340c48d1d8213aa33dc5b10cc6143c4094669817229ea333c4611199187658c8bdb16c5069e2df81a68c17013c8ce460189fe20022ffc7391dbd17ee3d08df68be7060474145858b0a2d943d98b7e83930e6417381c907dd17c62378eb8866b0e6419a45838b06272a2dec0e9207116e6246814e8b5b18d45934597846631d22c2d0bd0b4a2e02113c205044d160e6f988b08aff1b5c1cb82e11aed15f607585648aef358c0a98a968aaf155c59e8b8506b22c822abc55717620d6c5ff455786aa0d5c64745358a6a36643748d9e8a6b1b843728d948a632c94649452d9b3a369436f8da28a2b01b48f144b3864a27a4573896c891317fc25580b5090318040af44738cc616c4160870288db18d4782444b85de0c3a21dc6ab1c75101613083e1858608da1eac1dd1cfd0ea636783a88797155457943c983f623444288f150c990f060fd88d110a20eee95f864c87230274341438987120e441cc81a9058e0f141b583a4875b1a543498cda874f413c650841119bd0e9617383ee873b1ddc57e4391858e06a41e0438983520b1c4848077078249ac6e385d1259d0da61778e6686cb0e5484b434f82c605a40d185c0801713ec00543419fc612f47f0433f80fa0a3486d433b805a00dc01c8fc88673279422143378046009c7a68a7d08610cd61b68de4866313e4623432f832201240c7432384de1aea17bc0d702c9065e0cb816485c7012404a42bd9c2e3542156c369233d0a9e4f2844684ff25945414241966e09fa004c009199e090434b86911b01090666782411b1909fe7978b6884f317ec0af425380d21aa413542478da23942120c647199e42c211ec37b0739089e0e5865e84430e6c8aa831883d70e545c141e9873e063a0e8c07b0a1235520dac79507cd069e0d18534833f1d3471a417787322bd20aec06d051a49e20a8c6d90a7d048697383c0823b09bc178410f829a2b1a086d0c9029503860d4860a81bb129448f409d8e8a1cdc1a440718dae083c909406b89a23302033c32b11e609fa02ec39907d500ee0d090fe801b0e541b2400b87e63102004ccbf126a333466b40058df61c0c2858662800701ac002800318de187427a8dd88007001402e800b00d6032c00690031fe602747f780091fee000c3e89231243a11a42468bbb0ad61994750810a801b13e41d640039fe600247fb809d1fde01747c6800b00d6032c02c80dd08d2000c80091471d8219942b58a8123a500260048005001a3fd40f0886f03a1003602e8f8d00163fec004806b014a003491387d90f9200ec7fc8ed7110a3ffa01dc7d90f92002c7fd800900d6449c89686772016402438591c3265a0f1c85a8ffe80170024002809d1fde01ac052805d1f1a003406486fd200a402c27a800b200e3fdc01d8ffd1e92407a004c005013a3fbc02e8f8d063a00249788ff680130c7404e8fef00d601747c680091fea002c8028c6f01923fcc913887924d209043e88c2b0f9248c4087856b0f024024033900b0cfe11a46a6406780d6002c80280c91ff631bc7f9870b09fa4cb4803833b1ffd002e02e8f8d09ea13dc803900b0cfe0a9a004c06b00ba3e3411c8233047600247f98c6f09ea07aa004c05d1f1a0b8c1204005801600147fb800900ba3e3491c802b006600c40869000801302747f7806b014a01747c68067001a37a46f3807100e601bc00080091ff2400c7f8805903d235643e886e7134e469c91886d30b7204245dc83dd1135001600580e11ff604741e380050fa21f5c3ec81210f821f242f98ff2800b01747c6805900020012090d231013a3fbc035806707c207247fe88fb08e50476005811d000b02747f7806b014e01747c6927722c6) (q (ReplayFast.packedGroup 6 0x18e45f240df867a037a20fc551083d25d6069898089131554244433f85960cfa19bc019066d1d5e22a897486b30d645fa46bf837e1afc527464b881a18ac325443f8d463dd21bdc6d50cb904060808367990a2ce41ce42db887e4552129c2b305620b6c143410198761a8c31a82131f0e39743ca86d506f6040418d825305fb0fe45d3425386f61d5c35182131cba1e541b3825305fa0284055812505d130ee3d087ad073a163c11e87770b461e9467289c316fa352470d8d8e83e707cc0144bdd86f645545ee4c0d839a175c8d780d724d52fb608685dd17d904361cc8381038a04325f6c1c5073246e4541809697bb48940119072883b06a45eb42fd8e8a0bec17e841d1f0d2eb61518bdc9733084407f81ea847b08f41ce4b5fa30a29d2344cbed0d12363a59cc39705c22f42596c6e11b092c761768b9895db406480b8aed213908f62d1823c86b32c741ab835916712c765d6835b16392b3648181a1177a0c5a552cdbb032917ee27e85fa8ca31c8c328499f85da0d5c4cf4a5d98760aaa4cfc0eb061923ce20788f2847b33943488699047a2fb24b8c0b9055d1de63d28c008aef15dc625423d873a166411e42858b0a2a94596811d170d08f663c807118de08f43bb8c99133d08f65af8c79042632643428c7916be1a647ba8e5d0daa3d343d88779159a08f462d8c8912e2297403f837b050a3034137903a993331e45af821306ea3262650ca4d078932663428f75072a2ccc18a831b00a245d25afcc8519ca2d7c0fa8c790c6a162c3bb86850d3226ec3d28afd0ef230047368857103632648c28c9b8b1e352264cc40b081e289c67d4b5f99ca31e43428f751cba1b5434c8c990d0a397436a87951eea102c2c5877713761e9457e877918020bb418680e916be46ba64cc699103a25c43bb89bb0f4a2c3467d8a9700fe03ac0014c9585da1f3a649c2ef0f9d1f962e587e498f72ed40758dc298f31e9463c8cc70d32363a63cc6930d2e336263bd16d231d31ce63b8b70988f04ec8444c198eee16a25f2c421144d06ee0dd8194971b18d41fc8f2c866709ac199826494c305341c9458b8f5a0e7460c858b17ca1a1431b928d1dde1ddc64686cf0c6e2e346768c468b172f9434286f30d9e162c53088fe98df1ddc5be4c6b8bae462260ccc19073a1e946cd86910b46336260ccbe516663cf460c8a4d0a1e02d490c82bb0d0a08cc1b8834702662d1a1b3c21306cd318e4dd92111919162e3d6858a98c30b845734c518dae45c22c5c39d17ca31445f686910f4a162c66c4c53842a08140144c518d0a08cc2208f3d16660dc4899922d243208547774c47800a47b2621ce5d0f263dd435e862298830db41dc8117068d30ee6d482ae986f005c04b4c2b865e025c93544818aaa12020dec1bd07d1309e0f885f498471f9406b85c68c13028c05386089843028c7d94c0f8b821e3c3a44c0b828e04bc1a6463f8d06143431f406180c2099a5fec50106712fb63d28d9a97cb0e741d6c4a70d2e1ddc2d183ac971b0edc16f8b8c87230dac17383ec846b0edc11a83ed0ee20ae415d839086030c048e444ab8f5a1ec463f44a78f5a448a1f2c5f90b820f9438684a70956345a5edc3b901691f3e2a480eb0f9d2f4e0ea83a497a30e0470e4bc58a96416c0fb4b8d83a62e322f2c6bb0bca17ac6544bc1873e02442ee819097731ea465c43ad8f4a0eb25d7cce5214d0eb666383ad19b11be637b86f90169298637b850714c12e962468a6097170bbc1378b8a974727948b54b8d87020fb25c5c48b0a9a054c62185b697070b242e44b7f96fe2e065c084bd0976410a5c0d10f098241121a0c3411cc612ec2608f9c96ff411c88c84bf22212d7e5418dba964f469c935436983f60da20dfc39f164d02a605480af016206840cd8b5f037e137c8df4b7783423d92554c54911192a8e5548aa296d30b9c6134b6581760262446c6270ec62232514ca290b892d8e386819915cd2d7e0589251037d2aa63d68aa8969b2e347b84b3d8db2318a59bc62d1c312c661cc85dd242d22461cb82e116322242592c375072a0b841058b249657074c3114b278db202441584b25912209ac590c13707dd2c6609d83ee8137026c4b8804b0751252e0fd894a9627328c8468cc49623156c907802886830d047cd4b0580620cb257dc377072a2c5a57cc6d515d52bd63688aeb8baa2dba573c399247d2b967dd8fdb0c263f62571c4130c4e160a56ec627201917362e68b8a9593034c2d58158958b0bb46ff4ac3873e024436c82b2957f22c434386271be52ade31386870c952aa63d78cb8954732ec3d48cda95070e041738a82950b0e541f74a83839e0fba540c5b10cc60b0493247eb857e1faa529c0b30789292e61b87ad186928fe39b865e941b28345884a3ba12216a250aca59258617540a749219242362463d8d9e938301dc4e040e78e621ccc0734a0d960a05d40b7901485bb16c416e489589ee22524fdc79107dd27a603f800293af0a2c81849bd886210b44d0c6d51cb91fce2be80eb0fe5267e4cf8c510f5a314a4cfc7b10f6a335a4cbc5bb0a124582005d29f0015261e5108a1c825b267c096497d99021ed46c6497b8dc233f23aac7590ea915a627984bd0a462cac04245538aa615a24bccd910f4e36324b6c5a3157d25ae3d287ad19f5156e2ad896a83d3071c2eb81e892d7) (ReplayFast.packedGroup 6 0x1f5c2d48125078e183c57d86bb091a45d433e81b706be3f147dc86b71f7d0d7e22991e1204d0a0610983c7001a0d4c1ca82110406082c1b98e1d15f6074c127823905f2460418983c7001a074c307830506c6210440c804304460a04004852d0df606dc86a4281872a0f1c006835303a62bec17c812901ea38745e980930c1e0c141b187c30fae210440c82230ffe0a041fc8acd06be06dc8f0902708a62eba140c04304460f1c0068281175d1ffe8b3844285030e1c16f860f078e1d44182885f07f20d8c3e187d71082206414092df091a19f627091e1036e40aa1b9c2230b510a06246867d1072138209bc5010a69010e1ca83c7001a0d4c5788973127a0bec18d82230ffe1a8c0218a85026e0d02021cb99072a0d4c49e82fb06360b7c173825d048a0b84140809302760f1c18283630f861f5c420881906a624f41ca85a90c1e2bec56680df06be0dcc8f08031202a40b48178043201d1ffe1ca822313ca0f1c0068af104461ffc0e98afc8fff0b845cc82e70126091412e83c7060a0d8c3e187d7108220641ca8353127a16a43078afb159a037c1af837323c2223c3ff4af184460944526c39513cb2f442d448bb96161ecc578485f93ca459c19c42099a860fec10484309073390432147ff806222ea35dc2c7194117962f286bb11da32f21d2cca5198e327c80d8cb2862b1e9c3d98cbc85f30c5c06f814a855b0be43b68c0a84470f1c0068353072a0ab428b873b062a0c5c111824f16410bae13483e107cd088e1ca83c7001a0d4c1568b250a2e1cec18a8211062e088c1018e3b05d640dc09d8129188e0f841e38305001a0d8c3e187d700be0f1c00683c7060a0d8c420881910be48c437d8353072a2b3441c83a506be316c0d88cc902e23ed2156c3c7001a0d4c44882eb078e003415683c7060a0d8c3e187d700bd0ab681b82eb078e00341a98395060a0d8c4208819055a24f44b9831b05f604ec0948c4707c2240c3ff42ad872a0d4c81b825107de0f9c09d82ad18f11ffe656835e85d7169417545df864a3eda1b9c3630f863b8a1afc36310be48c40db83a4868310141f342eb8ffe0df481b83c7001a0d4c1ca830517322a0c1b188610f864a7c3eb835f06e6145c59281250df61cd439d809317ba33c418b813b027e311c1f7918120c6190c24683f109ce0bac46484490bbe13c42d583408c874784321845108aa414a321d05508a641421a0c4e10682190c249844f1fc10d7e1a9835f11230e5412b83dd827e0c6a1afc39506fa40dc1a9889115f2293436d835f04a224f418d87470e82311c464890317ea177a1afcb99072a2a0c1a98891012640dc3a883ef07ce04ec1af83dd062e177c566874717eb12345f9848e95f30e5454188f115f209444b9831b17ae311a57cc8f1072a0fbc1f3813b055a2fd2526cb99072a2a0c1a988910126123427348bb806640ca41ccf8f1f2e23ec7c847ffa06e42ca321cfeb1fce1adc7e844e19fd23f4c35b8fec874b3eac7db88fb1f5d0e6e8f0922900050bae36d8f1109cd0b963d38cfc85bb0e6c16e8455089e3f5216ecfdd08a24452158cd3b1aa617ac6c842979a8e35842f58da4844749141d28092830f07640c38222852b1ecc69b421f9a6608663d48d48842f1ecc69741b98f4e300a006c00d0b4a2ebc00682950b4a0b7417286352492169457d839506ee387416581d317f203a407f813f090a2be495e81b9043e22ea0dcc1b906ee0e5432186d7042e08647a690a30561087e2a485611162087c3d38cfd161e421403f829685cb2df41728eab25290b962a488ba85bb0e541bb8e1d03a6183c29686fb1e86434416e8af9107203fc09f81b919523f7a16ec0090d62448214ac5a515f60e8c1ca83771c3a074c66b8a95143a351c6928bf90a9203a407a80ff027e158424288b111561fc410f87ff123a4aac6d2875f18fa0bac6c682950dba29340cc909f0f46188c2f585cb1ac10a5650e8ec5072a0ddc70e8da50596086458582dd240e07d414a8c4885bb2c2c5ff811d189108661bb83950c861b5c10b821905ca067c21683fb09c23d3416e42eb8826328c64182eb03ea33c263ecd471b4a1d7c66b852d0df636647ef8e8108a631f2006c00d0b51146e28d8cf8994718a481e4c7da166445a006c377072a31f4903800d19460dca657c5e7152d31f681b8c7c995b1ecc62d4ca9a09a06dc653c02d1bd9328e09d91cc99331e9c65e4c898f52366a63ec377072a31f439d831718f2311a63ec3770a2e0ddc1ca8c79188e38f263cca530891316e3d48cd898771ea46c74a5381664a72070c1a914a603825fcc31b159a2c7c4b14be597ca1a543478d7e97eb294c2a1453986ee40dc2d286850b260e5409d83ef04a224f44b982eb17ca2fe46a28d931b0e347c3b386270826152429c4be58f6634c46838d6d15c6359a557c4132026272a43accb70f6633422cdcd730f5236821cdd11f1fb2114c88843198d1e1474207887484431e145f24219873608642cd82170c860c5407f8aae8433085c36c831904321d1463e4219842e166c18c82210e8a08625f2c6d70e9a388a57ac7851c452ac62d18ce485ab0b543ec4aaf8842455253ecc532425293e42e879893032abc8cc8ab0856f0adc11b477f8eb21dfa19bc01f066d1d5e22687568aa3154453e47898f062bd2250c5cf09411b0e3c486c28aa3))) (q (ReplayFast.packedGroup 6 0x99c44c814a90eb1eb44dd8b7d111e2a5a31cc2210c721d143bcc6a320bd166e09f859a8c7318e41ce474586d6088231cc2210ef218e231dc1cd0bae30345934639844221d435d8203044218443a287370c7618e41cb82ab134e462c4e646398442080c31c858f0eee1eb43d28c6313860efc4b58a971896358c5c58d488c7308841b586bb0cc2080c30887450e6e18e43a185cb081212c4528834d0496076a3bcc3990ef121d63ca877986da387235dc58f2165076e0e9836b04c2076c0a5466983a64162101c203073912d61cc8af484071664101437580c602d2101c6cf0f061d3463583a90442080c170836b072e0acc33483ee84071b3c3c1874d18d618dc1d4829b04422b2c9098f4d06d608ac101837906ea0b7c023826084430df41108285850a0d5c4df422184420a163d6877884431ddc57e88750bae1d3414286d7044222cc64284b522e2003c35d88f385c20b42459c285220621d2110c221050b1f941be875b0ef622cc43a8c85073207342eb890f0f5a21ac142886b10a237ec074818f029a44149718ac71b4209bc58648b38d9e21d43a6878318d63212448cd631d4a349a110c875073e0882447c0eb132a280c3bd48798d423dd243ac39d0b4621a41be87ad0f4a349c67d8a9718022e1c66c840f133d21a63bb878090bf17848d048398f4a1dec6008357170d0d2e3d787ad06960d5c5b34837894a091c2e784730a2202c45144375a3063d34216855b06e906be0d78c4e8fff129412384730b92141444147ed8ce2453435241c383860b8c05282868fcb1a14777823c8f8b338403f8ad88f13028c7ac41dda39e4a2c0ee477598ba322c2458c708db7012c5d64483890623da357c7b517651a462ee88788c871d8c321468d88521842258cc2309623dec0588bbd0b85126e24d8b1284070de40598202845708ac117837885930b2467c4689a03a408c001467d8a22188a33dc869016919be288847284f309e405a4237816608da336c97b19ed14e624d85390d2223ca31ec63d106e33b433143a5874a194a321c6270cda1fb432645458a8a27cc4fa45c9814a029c381459b808246f22a2cd2713a2348a29cc6910d2e343a28fc5a5135d12a669286e11a5106e60dc826a8387070c155449b893612a468943a5990624821bec37d074a13862d28c8c856f09ac15b826685831b4448f82c10b6112a6207841319dd126e208841319c1082e674820a86ff0dfc45943dd8da2456213bc78304ed0f6e05780a305d10e964d7837d801a168c1be437f8d121a343498d8486fb00342d38afc86f309f417c4375895a1f921b9c7830df60b44128824f070d0d9657e86af1c750d8e36f8b2c86bf11ec23c82688593105c692400d8592163c006431b8d6e413216ec26b0cee0982164cafd0b260032156c66f0b010a7631b86cf0cf5084e5dd8bd90d49080e5c7847281f70094218400d81f60dd4101800d072a0c6c127829281f703ec00640a9835202a2101c2030019084628085428417335c64e851f1975080e0e280fb042507ae2868622801b1e840064125a4a204920dcc67304c103d60dc8bfe801b0e541ba800d01ea0f72080c2e107dd03d6006824f06ea0e541088100801b03d49038cf105f60dd41ca800d149a40dc1a0400d801a03d467882030e8a1cec3a381eb240e04ec2d48afb05c21e243c1875117ae49440d486230f261234540420381ea07ac09d9207206e31e41b240f584060dd41ca82ad01ea38742d48e3b206e0baa092c53f0a0a497c0568b8281eb0b741018b99001a1d442d48a7115f6084c07a83130252082c09282c9053a418c2468bf11a9a1f14311429d85921e0c42f8739091a19e414e85c8862f494452a420b85be08e4173820b04062e641ba839518820d3471986e70e6e2b5c5ee80b5095235342e442dd801a0e5415683750a2e1cec18b8c470e6e40dc1058203091a353437385c8855b0dd41ca82511c3a16a41ca825105ba08fc156837507ce40dc63c435d838202d217cc0050d8d0b06160827c85bb0e541bc83ee8503014421842238cfe3532109c377072a0be41f4421186ee0e544488517027e1cec1bf400d801a1694109400d8b52088c1ba800d12620df41084223801a088c2d289c284470e541118375063600342d4837d0a7221d2111c00d072a09441ba8e1d1359084e00689c2842321d45f2859a841319d419c404394a623c48da8542801b00340218377072a0f741bb8777072a093c080ce1d0b51010e0068377072a010c4b98c1915f6040463c4043842600343bb8a710416080c108800d020208f4021838703ea0ddc3bb8395078e1d4418285a90c1e387457d8b1f05f2460418980f5044610ac47e820915d6175426c8623213e1dd46c1831d06ba21043e188190fae19f2111c39506ee1ddc2d48afb05f203d470e82df17a6040411e80430ea2088c1c3877510bd088e1ca83770eee16a457d823d00860e1c1e38305063a0ee437d828106be1b6c5b785cb04460b741ae848d0f8613843eb86428503497c140835d1b050d7e1ed84e7244a126c05a42818f861f5c42088190c1e497c33e4223847a1e941d240438eee0404358400d878e00341a9839505020c6c09f8395078e00341a98281063604ec1ca83c7001a0d4c140897304462ebc18d80ff127a010c182826b04ce0d8c17382e10a8a21043e180931032) (q (ReplayFast.packedGroup 6 0x6f2034c413156d01860308075003a005400f807706fa1c74323812d00d216946e38b3903a624b44a6821b1ce22832034c06106fa08d41b285a70b2601a43d987a713fd0d9638e8061143a018438e8940846b0184096871d206e2542096c9af0b4a04b403041278b4a04b2034c96113ee282c4ef89b11326189c177882113ce049c4e98413202101861b2858f06a61c743d0836509c2018459c85a50b461c741be80690c8e00244dd8baf0d0e07ec32f8aaf214901a632380091a52346c69286e50c8501862c7877104660c04620806903a616945be83750d0a08d425080a700c214bc2ea86230a2218fa030c68503a62ce41be86470856126c1f281630d0202643448ec900c2040a250cb69232602d21bac5a50466310403481d306ea128468285f9214e26e44e1468b8baa074c5b4860d0cd2188c1db85368bf31b4437b8ba50c1a1bd437c44a183a608cc6208771060201a43458163094217e4221468b95ce0b7c5b4853712790dd63b882330602310432380690b4a074c59c837d09360f940b1868b06ea17e468286f713762ebc4e18e1b2536284a37bc6f7174a143428089648bf3172c2fc8d7d113d0dd66208b690cd209841db83748d17191c24d842b03ea3b246d88689175e2abc53b43e5967207241f2809c8c87346c5a88ad90c863402343cad315be2b8c5804681902629922c1cb850d0e2dea270c4e106cb26bc1b2858280d301a41198981188210e45b4465f99b6352c6ce868b155d160e2c1859315f902361cc81c50119160e340885f0b061ecc32f87298f4e35c22c1c85f0d020df42c18d6f1a662d9c65c8c350c4e15243b184130e51160e42f89af0d022bf471d86850b06322242fc7a11605209e3d48d268cbf326432f87a71a6d160e62d84130b05190e0fd86428d0326bc81b8afc8b071ecc3d4862719b2160c6a4451b8a92217a276c48d0d0213b2105c20b1af2146c66b40dd95e6091c06e8b2f1842068c41349818d522d1a4bdc6d115e612941e64955846638ca38ec37d0e3922a63d6883996fa2a5c6a48c9318951d56027821a8e3b0d9c2c58869073a168c2c787a50eee26ec1df877703f61eb45be8baf155e35221f2c3991c3a0b7c5e980b50b1e175c1f2855912a91a5e3a087330e0d19be209841118a900de01b89008bfb086c0f188a88ba30d2c64244b18b460f221e6c66f0b610f26560834b86fa02a20afc5d102c20f32054c0a90d2e2ac41ce40a98d261c741a980a918c20d2a054c69306960e64054871d06a605dc0e28bd3096206844b940a9815216641a540a986961c741a986930b1e1d542d18ce515ce05dc0e685dd073225cc5bb80a901d2057c3d68839121e0bd41e485fc82bf2f5c89b81a902bd0d2e1a5871c92e7472c1f443c985ea0d5c1e4898092ab110c469893d8a1a1c32490c03306591d6e39a89d4811b03e4046471d8eee2bf459c89bf0e3a243c1e083be8e3b1e943bd875b0e3a2af2482c2e105270e641c082928b7b07dc2de8166813b12c404e91a691fb1ddc1be85308d270df4142890511fa1a4c3d287af1af5247e0fd8c94920b23f434b8ab091fb0df43bb8afd0b32044a38ec1fb0e3917f65b08eff169d0eb61778b1c874321741d041c38386094a1d3c4170ac5076e64281db07390e4611988fc83b701542d184a7075a16642fe81db16720e420edcb3916ca076a1c8c05508561e943d6896b077e2a5c1d3839091fb01a494848b3907a111a1c8c1fb00fe40ca0edcb39251e29640ed41d583aa0e422fec3ad240e26fa1d6c055075a16642fe487580d221d22fec37d0bfa015445985fd11320d5c59c87ad17922efc5238ab9082e03ac0fd8d751c4d22ce3d68c7291330df44df45fd80aa22cc2fe87ad113117f602a88b316721eb43d28d2719f62a5c58684170bf922ce1be8dad0f5a43645a78b4d16952266688888f150d21d6061853e8eff0df4089429d85360a72113c019044d18ee367863a8e0b15ac3bf43878f06048405883bd04661c144828243048a0e1c11e873523f6145c1d1852d10651efe1c08bec83773d540dd41e786fa079a3a2cb3b24c91aee3c28c0e8cc3371c5b1465f8d2a2b8a1e6c3cd1621089e00f82268c7702cc4aa463980ee1efa154c23f055106560ca80d7234509e66e385d707ca09e21bbc3771c3917f60758e6a8aef105c32943cd80ee01ec2e241c38092070a1b6c54d2255015602a8c8484430e641b682928407168c1ce4055873a168c3bb8afd0b32015204ecc370c75015631c8203044201543b886a3046610fc04e8b8c80ab1ddc02a82030c72088417382df15fa0dac6e38177077202d41e685fd0a021c32258c1cd0bae0e6461543cd8d821ddc3d287ad18c6270c5be8baf12d6366c6a48c4b081e0f32204d11b128901563bb805515f9027679e82df08821c0202ac09d00a9044e3d2877710e9027610182210c72074c3518f3d05be4b7c621405590d218e4170839d044218e435d874503a602741dc82030226172c02a8243048a197c44c8bbd08110156101837d0226172c31c86bb0e8a08842bb8055107a04a42ff84b08aef097409991dd0cbd044e3bb87ad0f4a270c5be8baf12d6358c2bb89dc80ab18e435d87450442074c04e858f16ca1d340a5805502260cf41a286610f0e0a9a330c6111442072a04ec3e90f2a1844330824501391aee35d839c9133) (ReplayFast.packedGroup 6 0x435a061c0bd018640d47e682d123c10e2e0b681712152035c74d42d185a243ec06180c908d20e2c879838921ee15d41b982688717032406182d121f611a42008eb904d10e266ad87d0870f30b487742d185a243dc1c390f101863f3405e9035005a031c861857508d2123487984fb097e3964854838923c10b460618fcd017a40d4016806d05a10e263e880bd206a01b493b80a3014a028427d90f313c616fc29b8608870f030c7e680bd206a00b403686bd21ee0b4627e923885533f3487a845112d243c2139ce391c6e1e62123c4a50da2091c4bd83cd08e61cc42e285050be609da0c9c273064d047e1b5811e821f064c136810e840f156c8a280288243271c5c2406b8f6a297a030c0610dae1cfc3c187350e7a1d043c2878b00e2083c94686fb06320484007917d00d613c415982530552097412d81d707a20ed41c5848506421912090c7410e6a23cc1688121077a0e1c12d886680c31b5c3a6839f0bba0244030870722761a5c3ad873d0d86083c18c40618bba0e7c3a6827700c202441cf86d7041e1aac103825280c3018449443798e9a12621a2c26d090616da19ecd9d0f4e366218cc74d0c221e1c3a4429b8df60b1489382f88457004458a4221949203ac5e541eb8b7e487a0eac3f3097e0cc482e80828373160c5b94127802231cc6c6411791f20e2204ec3810a1a2ccc5b481a91bd501e6384852480c72ffc0548bea804316ac301401f96d219ea00ac117076e0dac1be85a51672074c031801f002a01ec6e3829b043602740108c270da2076c5124021853602b4050807b00ea008400a80790022453c48383910da210bc29f81db16fe271204ec0ad00f601e411a8907184d018e0e98b39022e0ee41db836b013a049c11a8ddd184e075431185111212018c483870319da06e20eacc270a0a02d403185c90c7a06e2093c11707722da4280836b022e16641dc8b6905ce02740e98b390b4a0edc1be801103d6309c37c85110b2e19842d185d50b96026490082210012049c35881d5217e05c4825422189420de20f5c11707722da40e9879303d502760e9811707720edc1b582210f261e5411a8bd3013a2da2110c2210236045c1a2822b0b46074c1b58ddd13f61e0c19e83188443045c1dc822b0b46074c1b58ddd04422ce41db837d0bf213fc29b925f00c6052c2cc8923177a20f425785c30e8644bc24f45f98c46163c284860d016a129403180cb251e052a115c1170772141c5b441138b16044a0eac0090226239208bc36b03aa2e8458b81d30cd21e543cb82df166608ac08b8b690b2e309c04ed25f0139165e0cc867c84570dac63a91b30b2e08aa003ca2f000d0c565d785eb0b4a0c522f7c26f03db07b40fb45eb975e33642d28bb88aa31aac556452f85da1fca28ec6350d460dec02a44eb8cca061a270c07500f613aa263cfd71fb616bc7d8435980220d620f1c1e306fa086a255c6d1106d128647b863b19d90f8e2469063216613920dac74d03690dce3388d4c86b713cc25d9372868f1434894916f1e690ce641888ee86330ce45fe81ea81f7005c07d4307814a24420dac6d52261049e3588009219d02ae282870280c30b841078ac2803b49bc4724011803a06d40938010803b00742c78011003a02b401085a308850076030801d00220a6c79e80ad01561c02030c01d206e018200ec3070022008400e8015003e168c6e74307860e2bf2030c01100c227c450243078022008400e8015003e1db43f78dce80230df400842798746003a0c6c74d031907261cb83e312e22972008c1c90b4a004459c8c8c83932bf449b801100c20d1c2d28b39037b06f4255895c837b0d6c6c6409d8a12188a008c011190a0c62008c1b50b1e06d42d184a1036a0d4c18c858b023e06f45738177039204b416f801100aa027410a82050ab609e2008cb6905be0e643a686d5031a14dc89a83730e1a1974284824504ba00420dec1b5063212840de805503ea16643bb8c630f4a22a20dec1b509420d4c08f81bd06321664360877718c61e943d68b7d1072270c54b8d9b1a9215244e78307166d128603084a70631012e0498017009615421bcc63706f20ea218cc319094224dc64644a180c20c644be85a503690c660da858f06310b961728cf886330c642d181b4863306d41e38353063a16941b08861253e12843a6811f0b320c6427084998f061b3c63543198b4a166408f851d0632335c5858d47170a2a546d28d9919f23494624875f081e3ddc177838d202222c42f585ef0c5a18bc3fd8499098d0c663d38cdb1a963674694831919f914762d281bd09c314b4270852d1b4a336c5c48d4b1b3a34a46268da319aa1a3c2a482ef0c5a2372270cd410f4e2c2c6a38b851b32367c6928c490c5a09bc2a482ef13da1ee20dec6d50baa18dc0de87ff0456310434544a1836a1694030897886b72dc41ad8c7e893f08ac2ff4323900e0c8a0dac49f15f9047e3b886a31e7a08cc28781b505be2da4380811f171a1bca0dac2330c6a1dc43a686a31e7a1bc4371850f0ef2314c1fc86f30cb648640da418d8bba06321bccf4d06f110a66b4851d19690dd6545837516e9108621084292295127e0308937136d0f963728d8a86eb03ac68a434780c226da08fc3b9023e0d1a1b2cc4d0f4e3122080c397020108d63ca83ee837b1b44053849f0a5e220a096c3990772))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc7e6806521ee030c87a808709ea00040ae80a300be1f44614890b2151022603290f70112430c06190f50c2613d40ae806d0142148c4b388a08143030c87a84c121e2021c06190f5014e12e425e8b8f21e5022605180a5014e2a8481a806d017e02247e640878b56021c06590a9014240d40b88173218641b405f80c50172013c13040b9800216ac04380cb2152028481a817320da0364032854f0411028603280010e8e16ac06585c30b9e1e5c3c9854f091e42a4043816d014202e4861816f20da0364024928f172e0c4c8aa82fb095a070a065c08702da00040518a428113030c87a8065055a43da043c15d010e40d404490c3017e3f34097908f01be49b406590a881bf0aa440540cb818a43ac05f8fcd02ba0b6c432408980ca43dc06190f50c26021c81a81b300ca43dc06190f500da13d49064087818643d403290f70172430c30980b70366206491782d080cb00040ae80c321ea15d40f390c30d7a43c40328fcd262200cc3e887d30fae027c93987c1019642a404388df23be06cc81a860f01761e2487585ab079e056487780d303d5021e2ba9093011240d40f390c3019642a40b7906d0092000406c86bd21e201940ae80c31f9a4c443e88831010e43d405085ab11de43cc20091550f422e5a065c6bd21e2057406180651f9a4c443e88831010e000487a80a301c60594475838a81131af4878815d0186079c0328fcd26221f4441880872186000487a80a302e2032c85490f301c6059403cc5ab11dd01960f390c3016e40d4032817500f1019635e90f1018643d405b9035010e00042ba88df0fba027c03280df1206424c8478ac921510196060808703ce0574032827c810f1af487881e72186057406190f502da021c04480c1016e43ac81a91bf0982237c78087e70fbe19ac87d811721de0fb41e78471189d022604390a902da1af487880010aea079c861815d018643d47e693110066250c3e887d723be40d404f87c1017606cc875860f079e1e2487785ab01be0564069908e810f05b435e90f100021cec3a3815d018643d40528ed9070e3f349888943245e40d404380890e8a278c87390f309e6384a1c3c16d0d7a43c40f390c302ba030c87a80c1016e43ac81a84c111be1f8c3f387c10fbe19ac87d8117070d09f687590c321de0fb452b41eb81be423a065c1750195079e0f390f10142029c0528d5721d6028c5509035017e3f34000873b0e8e057406190f51db23b6c37f87d1255e0e4425c84bd21e60fec0f58f7b21521acc13e886502e641b406c80510052182c0f790d7182a439a13ec001014a0a24148827c8723057437f87d324e60004052885b12720a2413ec28d21ae439c0f2827c83cf028405380a51aae43ac0518aa1206a02fc7e680010e761d1c0ae80c321ea3b6476d84c1072242a44a1885b02e60a24148906d21ae0364027860b03ce0fc43238e488723028c05280a7154240d406190f5098202846ab90eb017e3f342ba82db07621f74418861b0f12069c1c5c5ab07150b6e000873b0e8e029476c8289051a0b6a1c5c8ef21e50b6e3a290e685a33f340ae805e841305b41be8102825713cc87940cb871641b203cc13f20d9000600080a71db23b6c1048079206a02dc05d826880f33b6c76c80a70002082487c86bd21e215d40ae80c321ea130406590eb01823f34168807921f604ac8a7407989ee01e2095d0f1018643d4260807d0002057476c8edb0cf204ac87984f30a46183c610412b8b76265c64383dd0f11032e00086bd21e2030c87a84c100fa3b6c76c80a7041243e42ba815d05961c5c2f584711f9a032c1c8861b22ba04ac27b90f321f649042dd8678841315d4237820917e1000606190f5014e028c0528ed91db643dc27a80010c26430c05f8aa1018a3f3481a90eb05b60e4423783b5041211221dac46f0af215cc5d1439182ba030c87a90f90dfe1c5c61f42db8002028c05280a7018643d487b861321862a8481a8ed91db612e425e84c121e643c466988ff113a24d2168c8a302ba0aa2156c15d12ce1f4437f42a9a45e1bfa000c0c321ea43dc27a82a9206a02dc05d90eb055a3f3406190f502ba228c450922f12ce000402d42ad82ba030c87a895f198643ec87c86710b910aa603680c321ea43dc27a82a90ad6259c0ae80c321ea029c4508523098223fc87842a9a1ee01b406190f509ea057493b9041114216ac29184b9097a0aa20aec0c321ea029c0ae90f908aa113c7e690f1018202dc05f88ff0d7a43ac81a90c30ad643dc38b8613018643d427a806d0f96410425c84bd0b560aa68a690f282bb113406190f5014e057420383730ce215d41548bbb21ee030405b8b811d1643ac81a82d112ce1f720aec0c321ea029c0508ed91db643ec27b839121ee0ed4878896907f223fc4088665055a19d42b5857b211e057487580bb018a40d4861806d0c260ef4836856700a2446c16d8b7907a305b446143bd82ea246c8c7415da1ee43ec06190f50146029405082cb0e22057481a804d0172452c86183c507da43bc66585fa82bb030c87a90fb0e2243dc27b806d25f217ec3ea90ef0dde1acc3f5815d21cd0ed61c890f7018643d427b84511f9a030405b80bf21d640d4861871109820b4430985268723030c87a84f7089a1af494990f121e6114403984bb1f9a030405b90eb206a479c168c93904ae) (q (ReplayFast.packedGroup 6 0x12e426090eb011240d204fd0f10c1e43d4014906d08e21234879807309e612ec0a2809f218500e6878860f21ea02dc30d90f709ea00e406bc1451f9900e6000845123aa01443ed90f30fbe01ec246924126e614a423784b921f200e466940b7a1e2183c87a90c3016e3f3402890f30b46123205bc471091a43c487a90f3097613cc039860f005241b404fce7b206a0f4450a4051a3aa48141ad40498a1a046201cc7090df243ea014c03900523b6476d8049016e027c87880510ace0fe407983fd174e03642ea86d509da28f431a89ee813f035c014813f1f9a012481a802d0c1e027c87a86210c32430c87b80db21e613e41f984bf01be42a465381b701fe038c44940ff878e43cc01c84930b560bdc0d090ef079e0f6c87540e3a45e478206fc17103a9036e01480b701bd027e05b813f1f9a027c27a84f321ee4a4c87940d7809240d409f8fcd0512035c87a80db089a118c42d84c121e1036e06d90f30052037e2c7848c81b7035c87a8289005200e409f8fcd009240d4016860f09e615a404f844d08aa43c487c80510ace03cc06d83fc81af0a240008029007204fc7e68049206a00b43078ed91db6188430f850108d2430c0a88a451d2e05c442e90a9091a234c06b80d388060d3a024c001005200e409f8fcd05c6034c86b8031009243d430c84cd21ee39bc87940498052000401c82e30baa3c7428980490b2a161c2b385b88093144c014800100720b8c2ea8f1d027e3f3402490f1029e027c27a90f70b464a4a024c0d3000200e417184b900920fe423180f30862008c06a80d7211e42a407180db1379034e014800100720b8c2ea8f1d1db23b6c15240b9817e228a05bc5a30051027e01c80290c1e02e48ea920526e500e6014860f02da00e481a81832186027c87880d321ea06cc40c922f23aa02da069c09f21e200e481a818321860624014816d0c1e000476c8edb027e3f3401981b3103248bc02d844d0a0214fc26f8e96813f00e481a8001013e136c06f40a1897213440958522813f00e481a8183014200a201cc029007243c404f80a101a642a40bf803921e200a40008ed91db63a5c26c80df88c233d2069c09f218604fc7e6802d007243c4014816d0c1e2a6c40c8817245e49cc37f8083089a12e42b382fc81431af44c4409f827e00e4878805102da00a40bc90a9013e048c847409f8c42034c7e6806d0c1e43d404f90f9014248c493b810b09e615ac87984650919028687a8fcd005a1f743e88c5701061bfc87984b9089a0fec5f0848c813f00b422a892b0dfe12e425e87d10fb643cc04f87df24da16ac5c7850b09e243ec3848528807300a409f803902da183c0008fcd128643d431090c30366206440b922f24e64c4c04190f9097214044564029805211a405040cda46e032e02d8fcc818721f4451407994f24e3a014d0f50142164409d813f0252430c7e6908f08c611bc87890f923aa1f4441880c321ee01e401490a8818747543ed87df0fae1f0430984f503664dcc0b680b880f314340d381a321e601e43024029a3aa1f4c3de87d124622ccc01980011db23b6c03780d3271e30f43b3896724ee43dc27b84f321f643cc484893f080243bc19480c30026075c014804f01f2435c05c8a0e81870fd41fb888a817f21f47e640b9800212e426082e32069028606f817d0172045c05040b9819643c400084b905c640d4260815d21e902860be80a1001a04a484781590b2632ac05c8c97035e298a05cc0cb21e215ac06180a10ad603fc09f8fcd019643c4019805b0fa61ef43e8883102fa03a420c85490ac222ac45b848d21e602e48548639017e179427c8e86817f15ac76c8edb21ee47945f984910ea619e48b4863e817320c49188c3d06621d9c8f240a182fa0564050883d0b26234c050817d0252423c0ac8593107a000409f8fcd019643c401980e921ea02e48ea8cab0fa21f4c91887bd038601241718b97133a12e406690a9021201bc3b380bf10620fcc38a88ef083610643ce86290a9646641798e18838743c487a91d50fb61f7c3e88831206a13042468f2921e6139c87d8b5b0e2a1b8464f417d827e3f3406590f102da059487a817d128640d20bec0b902da05f4854806f0bd604fc7e691d50fa21f5c3e081b30a3249da0b2c0010421057600084b9097e0f4c183925f21e505665518117819643c400080b9042243d206fc13b2185032e02880a11db23b6c1fe83f9085a12e406590a901be03cc01180d901aa423c071863513de446c3b485a881c70fe45dd8447088a44a4303821321e615ac05984f121ee4e3c2d787fd253e125c143896e81b7036c06c83f91db23b6c32a916901c6446a079c37d16f1037e050805107f210b41fe85dd084603cc06f40e38af2111a06fc0a100a20ff41fc80290396028402883fd02da032c8548ed91db61af409f8129027643dc7e6908f218625d406f883503ca160485985a90ed22e3206fc7d7244e435a065c0a100a20ff403b80d703960fe421686d5019617740be8a7d1479032e02883fd07f210b436a837d128903169c7908e814316742c480a081870fcc05fc48d21e502e622880b7827e3f32051c617036502862b390f1014243d42ae813f091a3f3487984510066475425d83f31c5a1f4a050c0010b3a0842044c6db04cd021e5aa808280cb13dc27a90fb168243da000c089206a) (ReplayFast.packedGroup 6 0x124879808921e20fcc023802920da42a42d786fd101e050c19884b9097e103c81a91b11f9a296402081e901b50286014906d011243c401e8047009243cc05c90a901a205bc2d780a101e102e60b280b90186423a062c4bf1cf5030e30f860f009243cc02384f90bc201cc461816d140e28dc2e0855911a502e60b2861f0c1e00a4836808921e200f402490f3008e13e403980cf0d724e240b6856b11a6009406940a19cfa1bf2044c02920da02e484780df231e45b43eb808924523f32044c0b9211e00a483680df231e496440c80890366183c050844d009243cc06c903509b614ea05cc04921e6011c27c8073005241b409984b71f9902be2bd92528143028405781331f9902be02490f3008e00a4836802f0712016a050c02920da423c0578fcd005e016c3e89231014102be23a804921e6038c81a84db01be32ac2c7853a8143037c8c74089805241b40b681750dd640d203cc16d014229ea023c04721ed01c6014906d02ea028a010d29f004223ba023c1ad009243cc039802920da000435e90f1007a019487a84f3018a000401480650aea1af428684430806011c2e98038808f2fcc79080710aea143422184030036000401480650d7a16a42e6928722e6181404a814b034640d44b1804680e32fcc2ba850d088600040148065083e00e479085a880cb143430c91fe809301948618049206a00a48368175014613fc00084691bde15ac2bd809f211e1ff41de92730c1e01c429e4049815e133487a804909aa134c03c90f11db23b6c061816d011203f43e891d51f9a293c9614089815e133487a80652186012487b861309ea12e40d2848d0a4611c405c404980ca430c014906d252615d4024844d08e242a47e691b10b564c7c04440c380ca430c87b80cd0c2606ca024c57503460122057c0af0aea02bc03290c3005241b40d2914d091a278c2d58471215246c47e640af80ca430c05790f500f243c487b8613019a06cc0db816d14b23f3422880c3075d033603c90f11032205491780fd23aa3f34238848c815f11a436240658002033481a806509fe1334079406580f243c400090f5028a3f348ea87d10a0e01940e889c121ee42a427a890a80cb01ec87a80d7028a141c920848d08de43e4332807921e23f348ea87d90f8e1f24917845100ca43ac38b8be680cb02bc0008065267a384c87340d780f243c407e87d123aa035a07ed231013d03360a280cd0ad601b403c90f1005241b47e684010aea15ec87b908f013e033c8b693890fae13f498990fb0be243e2066c1a5005201e483680cd215205cc0a28fcd21e200f449584b901fd03366f780fd21ee00a4836806d00f243c401e90f509ea1234062c44d08e2033203cc0c500f240d2062c0c502290466861862114010226286840127021acc8a684b9005241b4246844d0c1a02240d1819d0352205c40a881f2152430c87792730fbe05bc038815721ea439c508852309ee43ea051d0f5005241b401a80471f9a028c879887f18ad028e051807980f20452023c0a3028a430c87a802920da1af402390f7022a184c87984bd1cf5028e87a90f11286237c7e687e30f82051405190c2808f00a4836803508e215ec847809f019e1ff4939827111be020c07890f10972157402388ca822b118c24641118f4216a204fc02920da15ac2bd809e818b01ec00084d11b7629ec026846317764a4c8a68cd30da6057c13d848880f3118c1fd856b005241b403c857b211e463c3fe916d24e61f5c37f8fcd008e051486185891d0a235203cc44d25261134246856b17760fec03d802920da43dc08c90a9022201e425c84cf09a2011c81a803502e6162404184310fc229f492c811501890466226848d000204648a685ab0256180487a412b8ad600a4836800109ea15ec84786ad0c260424861903502f629ea08cc44d091a15ac26584d121ea40d427a8109022f15ec847410980da00a483680cf271101e67e68109089a12342b5802920da00bc8548111097213442bd9035211e05cc03c808282232eec1fd848d000245341eb854f178e199c216842b0f2643d4029924300aa082a084c44d252503fe014906d215205cc7e6800121e2250c87a84ff01e718842a040e3805241b40ba80e30972235473d87e30f82236a071d08f01b200a483680df21e212fc73d860f08fe036a06fc56b24a5036e00088cc81b300a483681750002463c1de87fd24b2183c939881911aa12e425f90f108ee452430a90f6813f463c8474071805241b425c84cd11aa40d201cd0f5000200e41fc809f008e119c218842d2166123479480710d461a941a386d50baa138487d888321f23c342d2823d21ee081c3848296813f00e41fc860f21ea00a48368fcd005e118c22180b109e2036487c8455112e027a06cd0f500720fe4231848d21e602dc7e6802920da00bc30780d922b621cc45140d9807220d487a83f908c6123487980b71e5243ec85984430a1a02c405980010e2243ac06c80db08560a7402a869f0cd9036e2ea84ed0db2188c0e982e881b30fe40268e5e816f12e425e842d009a40d204fcb33000214a4661870921d6044487d4089805241b40ce80b68073183c87a802920da43c401c809f1f9a475402887d721e61f04246846f011213d487b861b016f068c86190a902de06ca044d0f921ea3f348ea87db0fbe183c22893731986))) (q (ReplayFast.packedGroup 6 0x5e686d833f051e4372092c6710d6104562bd848c81ef169408a40cd837a104c115405d989216642d1805d001a269202ec70d039a0e642eb8d2500ba03a452d818f029a163c2d18d470bd61b142a480cd01ee059c4368871115e208c7bb8cf9226e442c09240f787460cd45ff83ab1b49033603e851309be3db467c405d9a4a1c340e6839901ee05dc1a98c4900ba07dc4068bff109e358495580cd1006369207bc0f7189104966b082970b6903de07b89a50b46003207bc0f70b32349207bc05d060a0e8c07b8d612332203445588b506a64aac41588e1089631848558b0b1b1a09bc1bc8d9e81ef0e8c38681cd073203340a681a116120d4c4b940cd8bae06442e285a30d89017638681cd0bae287400880cd0b0e34944068d6122a612045e384ff029a2c241d18b6900b9033600881f710ae206c42792ab117a03340bc81cd0b2a351c38683990bae28741d183b9076e059c4708537029a09b467c818f03220cbc2a780f7017a04946b082970b66367a0bcc36b02ed03366a388cf1a49032e54a8a910dc22a62039c091235d0126074804880df08f43bd406d80de1684036406f8f5a01b6037806d0b4a268c4cd87ab13f901b603685a500df05ec50d406d80da032c0378a230f52032a037c37d00de1ea44f5406f8b3e169c1c2859300de2314417807310760332039c06f1182218c457895912a6255c2a685e30abe3914039895a819b01bc4608863115e260c4c2897f0a96178c2af8e45131601ce7a38a0880df01bc0398aab224a2722065c06d13f227842c989d90a9a01bc039837d0b6e2b54462882f107601a2036c17906fa1c3c066870f0e96032c14c84b515aa01bc036883b10e2202456d87a7125d032e06587b30e1d05ee3d38a2282f3288c3d489f881a71ddc1be87af01a505ce1db8bda82e31b4c3c18a1882df0c2c56a4165a1421c146a5415da18a408425f90c6812b024c04a885d0355056e3d98d6a82b33c64187415789b214ea0a8c4470892009c11b414f8f5234ca0a4c33d00220d2c1ac4143956a0d2c55d412b8b0a08f46ea4119804e128c7a5411780220dbc24241158f6600a2088c2ed1295043e00888008213004429840ff802223f207ec39506ed03ce011822681c7191c1d240df889a14e206ec01118e5036e447802881b30b842bf820f2411035e008824081a700441a58240819b1ecc034ca4b00d2212460440cb8b3e00a2034c593183e169c2cf80cd182600a43be86a7019630c445887f10d5630bc0348c34819b307c2cf80290b4e00345948c13070a38ec4988517172630c439c8737019a22ac4e58f77230a30bc5a28c16819b30e460f80290a9222dc75e91430c4e18b46128c2f186603749468eef0d9e109425040cb8b4e304c01489cb0aa230ba061c47d0d6102fe016803320a502e612384aa816f1f1403f92a4815f32143ba861d1002122c2c2835517f502a61108b2281471d3423640a18ebe1524824409f86fa26ea044c191065e02f405c40798e9a3142038c777002202a42ab40658022155a024c5dd073e024408781be808f009c00d821a80732d5c0dc402f982a00c42f640299a123432010c61323c90006000802920da01c47e6802f008e430c02490f300e611a4237846321ea43e487891d50fa220c447785ab0d9a4b1c87b400180e23f3402390c3000200e4878802108a243d4026c501090d0086010802920da01c47e6802f013e45b43eb80ca8043008487a804d008e0462010c04921e600e487880711f9a11448ea80510fa21f4c3078831004223bc47690f6809b00e487880711f9a012487985010a1a43d487b845123aa014465587d10bc60ce201cc3f9007215ac22180711f9a13c4014906d005e01240a490f2807300a483680711f9a00bc01c8ae1013d00e601c806521661a9c088403980f200e4044807900ca011c8618049005241b451b8587009a40d48af80a30cae05b40b980fb032e42a2026c5870112175402390c31db23b6c02684e307fa061402390c31db63bd442e819e8113022403c8065080e43ec01c83f90b0e163422088350856084c02a852c8073166401c408980f243d4032840721f60fe402490f3088625a451b85870b1a02dc41a842b00aa1fb43368cf880f301e4057908e80f33b6c76c8001011240d402490f300ca101c87d84fb0211019602490f300023b6476d807921ea02bc8478089206a019487b84f90211022626d804d018501e687c80711f9a1154655811700e23f3487c8455005241b40178b5900b501c602381452185011e04490f500e240d405090f10002011c25c8a7b009a025c1cf8079009243cc76d83f9016e10bc2ed819e808f011c04490f50c26012487984f900e6259c3e5881502b5028603c808900e240d402390f50c26012487984f900e600a483683f3097601447e680a1089e43e4099825d211e43ac06790b721f60dcc2b5938881430df401e840b0a46228c45288870f8210640d980eb02da28545a14079808e022487a8613009243cc03c90f100a211c47e64079889a02240389035008e43d4309800108f602fc40c88a300f206ca044c469011243c4023804921e600a483680a1206a12fc46a8d5b0fb90286050804900023b6476d85010606234c201801b004a140405c80c309ba1e640c0834e8187140405c88cd012a214c87e40b989be05445d540a18142) (q (ReplayFast.packedGroup 6 0xa7c06783d51b81033610b8093044e143c24682bb0f1e1e34066820b10ea13b414f8906819b0964113824f042e024c2879343091a002c02883150f1e1d343a5874f0f1a1d4427280cd25323b0c79b864901ba126a066c227042e024c0608259049e143c9a180a700162ccc18a878f0e961d3c2278ee11d7e3cc42d4813f028a04cc3118e2f1cae24242598f44814f024c11382170445002e0058245001601441218dde8017024c11382171a9a024c028800b1666089c10b878f0e9a1d2c3a780a704b609746e48dbd0022033417082e702860c941908daf1b9a0d44484827c819b00440288227062a1d343a5874f0ea201940de822b0826374407d87ad0d5e00440288217064a0c846d7909b1b99029e04982bb00a22ccc1138315042e1d34397872b0e961d3c3a88f2d1bbe3bb4287802507f209647488f611e7e029c17080cc814f3cfc00880511bbe0304049800b042e1d343c8874b124e050c0e0832507d2426c73040938126089c10b874d0e5e1d2c3c680a704ba096424685b10012086c1388f3e814f1cbc3c680a7023216c410b8227091904660288271047a372412d8dde814f024c11382170f1e1e341f180a6812701440058227042e1e3c3c686650126094412d824504ba37246f18db91b7a12340ec92ad1ba6209494491871b8209c405384ed16360a7c272811911a5037e1ab8a9e81271cbc39580930d05029e02882270e9a1d2c3a780a681271e343978217044e12342d880510f1e1d343a5874f048608e46f18ddf1b7208f404984ed014f10ac24d8dd0812708f40288217044e12346e9874d0e962c6c4ed8dd11b82192435b8d8880a30144170807d8e963232028c227042e1e34246878f00a213b458d84e511a601f43a68751008e024a028c2270e9a1d2c3a7842b00a2094412280df100a029a06fc74d0e9e089c02884e9042e09443a5849b03b60a1c64240a79d7e2e7c77040518e9a1d3c113842b042e123402b83150e9616a4307893300a211540dd8f5a80a33dbc7bc80511ec1002e11382170e9a1cbc39587510512002c023825104723cb4223400b8512089c10b80a701be082c469848d24a6418c00d86650126369c6dc8dd11ba62eac25c8199048a0dcc6de8de302324ab46e0800b104906661138315042e1d34397872b0e661d2c3a787510e62377c32485a90c321aec6ed81990702372415880dd8d320372049c227042e234c00d906324a6032418a874b0e9e09ec12f85a90c420a5c2298e0f01263a9a14bc74f042e089c3a585a90c4203247018e9d0127024c0b689170331097e10b822720c61994469801b0a0203243c7878d04b60914274813709da024c0b6860f01922ccc473829705be05dc0e68b69128e068412f429781921cac399874b131a32141a48bb7038e3a6213dc03300623afa12fce951d1a38fc47a8e688417090c12e8227042e1cbc395878d11a612342809063004e1a0c15d91a9120d037e05380df051202ec11382170f1e1e342468b1b09ca025c5b2801b11c6089c10b874b0e9e28ea06fc227042e1e3c3a6874f0f1a381c06f827b1c05037e1138315089e1144707825d1b4d029e12f807d0512089c18a82170f1e1d343a7878d014e0a5c276842b01be06ec1058dd08377114c2278dd681bf1d343a782270f1e085c3c6807d0512097c053829709da10ac2468685056a0c54397872b0f221d2c121829901be126c79681db027e10f40dd429985121e3c3c8874b0e9e1d447ad8f57097a166c09f81db14d202dc71740a780fa029c14bc2b51666089c10b878f0f1a13b418b40a780fa089c18a82170f1e1d343c8874b0e9e1e340538f7909da10ac7b084510936377c2cd81da850f16a40f49090814f0ad411382170f1e1cbc3a5874f0f1a12341b985b11e96009c4718443014e0ba413ecb2b0b51097e03e8227042e1e3c3a6874f0f1a097c13dc4ed085509c6008874d04f1097e03e8227042e1e3c3c6825f09da089c10b874d0e5e1d2c3a7878d09361234331823d04e2004413cc5d1094d09c6138828f1e16096c77b42719d96096c75b425f9d7e0a3c77e42478e9625b2120cc4d18921b846224237976e3d4a113c5a3257508863a58751154e3c24567419987b62ba4397872b019206648bc82e884371d2c37d852d1f11085e3a5858f15f904263a58751002201c41a586e50211084e10986e90dbe363a109c3e51b0d083e7bc8ddf062a181c2288f60841711547ad41d5842a0752104cd8d152a42ac3e74207957e46120bcd0db02f2275c81f41eb84be09741f641958732065493541e9813a0a4a0f3c1e903ce0cf20f4c5a5042e34fa0f3c7ad1a7d0796629851c81ef4ad407b8c5e83ab1a3402a407990a207dc07485dd10d60e640da91af039a134413c85bc80c31754030807883a31e9460e41cb8eee2bf42c787ad0b160044870877a83871d3420441bf80263a8a036c06d247106e60368ef2836f01b445c41b380da22520d7c06d238d06b60368e4a834f01b43dd41a580da458a009c06d0025068e0369276833f01b493c419d80da48ea0cbc06d23b5064631a874d0ee21a84599819108c6196c3c382330dc610dc629419188c621e2055c5c90df602ac28286011291062695588bd02a60d1456341858d4610920c1c7a902f506063d3817a82ff07ec7008e0482fb0df42d28ad482f728e46b285a50579) (ReplayFast.packedGroup 6 0x21e38882d30192211c765922f0eae017a038c22d0186029401e878f0e9a1e443a5874f0f1a1d4406386770cfe3de47c484f70e220324765875704762e4441f87551e7e02fc7b08e0f09de09cc0938e310982021c03880b681931c443a6874f00b611342288f6108562c6c25c88431c1d016e018874b0ea21c444d2874d1c62016c0fd87db1b1a1f7c3d7895e818f030c052803d0e9a1d2c3a88ddf1bae19cc124823f1bc637246dc8711024e01c485540c3814a002c33b8f26814b031c061800b014a371401e8f1f08aa0c5459987910e961d44118823b1e26019421c8a8306ba27ea063c0c3001602946e2803d1e3e115418a86651d6619043ec82330f8e0322061c00b014a00f43898f1e814b00f4052870b0e2e19fc7be40a58cca029401e80c30466113406380c98d3a12c434d40c78fd24202062cec304763cda061c74d0e9e0c540dd84551eb60ff42158b1b00a612e470388431d85029601e874d0e9e375c38b80a5062a06ec6e8842b16360ff425c8da700a6210c6dc40a5846619943a680a50962129a052c44d007a375c38b874d0e961a746c68bff1096211c0528dc90476118c02840a58e961d444d282ed0e9e3494005874d00ca0d542c8829305b2351c1448208807f1cbc3c6858b047a0a6c492403d807e1a1401e800b04d6019e1c0807c80a336e43248dd0808f14b47958ecf05163c3a01fc469007e00f4005874d0e96011c358833304ca0f84013898e808f01440338047007a002c33280c305ba002c12480c51d66029479540c5818a3b3c75684fd034a21ec0d340c5833a13f427c8ef11ee6061c3628e1081873b2c7c480a589fa0672028c03f007a002c02883330a0a002c132867f10de009c2224067807e011c033803d018a030c01f803d00161d343a580a501660b1c15f82c30a86099430c86b11d8e3c8c7748f851e0e19940c391b71c161adc3628f6a818b00f4005833316ba0dc413040c3809a1d343a580c3018a3e0476386b1049219945cf8ee8818b06a41c083c28187002c4fd8f3b03520f0a033c03d00161d343a5835304d6098433b86b0808f013401f803d0e9a1d2c6ef86b1008e18646ed86770e9a1d2c6ef86b10cca00f46dc800b1b8a36f40c381ad1b4e13e43628dd2808f1d343a586b10cca36e4005874f0b5215ac0238daf00ce09846de8141255a36ac63b882880cf002c3a58751049227ec6e480650f66035a023c00b026a046c4fd826105863ac201fc03f1bbe11f4026800b0f220fac03e403f88d200fc061803d001609ac0a3800b1e4e3d3c018878f0f221d2c3a7878d0ea20fac75383cf02820cb407b827302da03ac4a78a5e807f030c01f8665007a0314064804d018e183c0a58249008e019c91387d10fae48743e092ad1d1a0d0c76e406780163c5c76a80671c99031e026874b0e9e14ec2d484b9029615ac1248047042200c400580bd00b21f443e99231243a49cc063918f1c99031e95689391be90136063804c819303a40058677008e0b72062c1350f22002c1f3807c818700fc01e8ecb1d76002c33b82dd1d5a04d499b8e4280db12a4690403f807e4aec0368f81018614cc6ef803d1d962eec7b784f90339030e95d806d1e9e002c79387910c420fac75383cf0e9e03dc3a6914708d23d8418a840f0cde316201fc03f08d21b2201fc00b00da377c01e8ecb228e00fc75380c50fb21f240618264818b016c2268bf28187002c7938f4f1dae05ac78582890989029e0fd8b3e80db1d2c3a680c2807f09ec6e8803f1b7100f6053803d00da1d2c1c0896c808f050409a8dab1c3e38ac99b8e14807b01b412a80c9007a377c12a800b1e4e0c543a6872f0e561d3c3c68751047603147c486831776263c2d88f6f008e13ec1448545033e104c06640c5806604d4730800b1dda1e3c3c8878d06e246b41c0933700b209cc7a787d1019e216491881a31f02042c27c856b091a3dba01ec0c900da095418a800b0e9a1d2c229800901ba08ec3328dbd026a36bc1b891ad028e0e046d58db5019e019c6e682c7007a23c41e1403d807a1d343a8860f0b1e3ca424683f1008e374c1ea80c51b820a846d340c980da09546e88f6101ba0e0406440dd8e9a1cbc395874b0d0a002411d868281931d343a580511ec2002411d8665026a395c0058ee106e246b499b91d31c5e3d148b69229231e21643e8856b1eba12346ad8f5680db07d4289874d0e961d4403680c908d20c54280810f00ca06f434a80dc821f002c3c883ef1c3a280206ec3150e9a1d2c3a881bd0ee6194a064c06d1e62029e029874d0e9e11841fe406d8e9a1d2c3a7875101ba01b406480a681271cbc3a5878d224e1b1c296406d9b9201b479f845308d20c52036cdc90066024c7a0846b021e123479984fb00d9043e6e48f410aea3cec27e806c81bb002c3c88e1d2575033610983631afd03260de822b08264a0c18a40a78e9a1d2c3a78751037a08ac20b810e8127002c3a6874b00a209a433f81e110de004479f8469001101463a6874b08d60492005c78f0e9a1e343a88217044e0c54599805101260aec0058685014e143c7949343019a37440dd8a5524a213b406482670546011a064c227042e014406683150016024c28793431ba21e3c3c681bb05762ccc52a925109da03240538dbd1e520fc46a68665049a05041c081351b7236ac4938daf007e)))) (q (q (ReplayFast.packedGroup 6 0x4f46a18dd280d71e44005878d007e00bc01e8dd7001200e46d38053009e00146de82d3108a49cc42687df00b60abc8fc80850cd613cc8bd8de31ba61994769405b8e961d443a6874f043a2c2c25c87af0a55013e3a68289051a078c6e04047805e11e418a403f807e011c6ef403f807e00f46eb8b6d1ba613cc01c8009005e1d343a7871723f212e41fc8432808f00fc01e8dd716da374c279803900a60024017831500161e443a5878d0ea209546e48047054201448fc80650972013a028c03d00121c646eb404f85260f9c0e489fa808f004406180c6807f2db401c8053007a375c004874d0e961e343a882890bfa00fc12a8dc901861c64032403f807207d4205803d1bae0024002800b0e9a1d2c3a88ddf04d21c5c11e835306e226946cf8d8d158a2ffa01cc005005e0c540059078805f0024002800b0e9a1d2c226802f1b7a00e46e8803f04ca36e43588665030e2c6c6d3403f889a1d343a7802f007237441fc8efa807300f40178dd7089a0024005874d0e961d3c3a8844f1bbe1ac43388de30e2200e412a8dc900220194093829308261a4c6924039807a00bc6eb844f1bbe1d343a5844d0d6219c46f184f70cca00146de81ad1b7100be2268005007a1d343a5802f1dca00e47ad81bb1ef21ac43328671008e095401f40479eb600cc005878f0e5e1d2c3c687510e623cdc00880590fa2487411283251cb60454603812f1ece13942d885c713f602ba01cc02f089a00e201fcb9f1d8500e63a6874f085600f40028ee500121e3c3c683f916363bec51e8e0709d63b0a017c44d001200143a6874f08a211540178eed1dc210ac58d8835080e12e46fa8ead1de21c44421402f88a21134004800b0e9a1d2c3a78751005e1d5c358825500723cc400886711ec61c440328127052627ec349813b024238ba01cc74f106900be228844d000a002c3a6874b04ca1ac40178ebf1636101c6f88ecf09ee1452017c665173d0026002803d00161d343a5874f1e3e371476a80090fa24874017844d08a2115478d8f27106a1ac49238eb2805f00fc017803d00163c7c6e280051daa00243e892310e9e1d4401c835304c2013c764899d01aa39d447d8e4c8073002c0a08f12805f002c712874b0e9e1d440178039007e04840548051008e3c4c1c08a5f0f6e0c543a785a30051011e017803d00163c7c3c8874b0e9e1d44023822b0a322f44014405180a21d3c01787510e9602a4090803d0016001476a831500b60d4c076831f04c209a42a481f50d52223419e405b8e9e1d443a5800b1e260e0403540518e9a1d2c3a78a891a25011e0058dc5007a3c7c00487d1000a3b5407683250ad63934602890b1ce900fe005803f062900e60058315007200fe2d18293254100e63a7802f0e9a1d443d2869306e900be005801106e23c4a004c05f0016475478d874d0e9e11341fc8b1b05020e6a002c071007a002c3a6874b0ea201440028f1f00123de401c803f005e0d4c062804703f60a2c6c68f03059a449c1b58c80808f002c01e805100e200140048f79005e08ec3c8878d008e016c155402f807a01c402880050012002c1358f370022021a004c00b1e3e1d343c8874b0f1a1ac4124823f089a3cdc761936100221f6489387c91e060aac14582cf078e031a002c071012600bc002805b0492002c3a6874b016e002401f80a71d661c5c1c08c8f0b462b42053c03f0e961d343a8803903f636341c087b5014d02de0058f271d960a2c7854005805e01c4002805b86e2449a002c02f0492024c005803d00e21e443c682ab008e3c9c7658f0b000a11341078bbb1f1231b47b74005805e092400580710f221e3404982ab008e001402840478e9a1d2c01f88a6800b002c397878d1e4e3b2c02d80051f1100be049800b00a201c43a6874b04d61ac422680b7224e011c0648f131d6e3bdc02d802f1e821acc37d40c980161e443c682ab0e9a1d2c13586b1018e387445d874b0e9a050c3a8834b01bd031e3a6874b0ea206f411080bf8b46034a023c00b012601c4028826b016e02fc02340c3801627ec1498ef4808f449c005872f0e961e3414d86c7008d02fe005879100e232141a083e713f608a40cd83c4816f1d343a586b1089a002c0088f131d6e02dc05f82890516131477b40bfa6c21f643e4800b1e2602fc3d882d8816f1d343a580b70d61029e3a6874b0ea2029a05bc0111d6e002c789844d018602da053c0a71901030e00880bf80161c6478940b780621d343a58751134a36340fd8e3081270144038803d001608ec04380111e2608ec11f80111e7e00fc117875703c21c5c05282890ea21d343a5803903ea1cbc3c6837f01260be413682a1189237f488382d50dfd02963a5874d1b1a1e3c3a7878d0ea22e4441f8f3109de0b22049c74b0df614b47a040878476078411f807100161e443a5923307c20bac6428093046d0146038803d00161e443a587511b8a375c0438ddf0e2e01440f0823b1b920044175806480a301c40438ddf007e1d2c3a6800b1b8a00f46eb87171b1a1d4401c87910f1a36e402890ab03f60acc5b68dd309e6067a043c03d1bae002c6e280710e5e1e443c68249047e37246dc8011224e3704155828b010e378c002c2c50009021e3a6874b0e222c2c57b810915fd01c605280710cee377a038c677007a01c414480c3014a3de4043867f1f11) (q (ReplayFast.packedGroup 6 0x1160fa8045018a00940b881f500260094349858b0396243c468865308220c542ca86930b16072c48788d10c9a1c94428837d02dd01161be823d0ba2072c48788d110a202fa012c5d118de072c48788d10b1600040628c85002615dc0fa890503b5004e4b580018002173c3c280c50db2029c012801301921eb46a24025802600042e7878511320c142e881cb121e23a4468858b018a1b6431489b51baa102c0fa86bf0f6201cc1cb83a1010d004e3d28001018a004c3c287b10f5e01a403c8c10802717440e5890f05ea080c18a89cb0eb200042e7878511322144468890d0b16031436c82ef03ee03a40098629136a1ec43cf840b0a8e3aa4039839701ed004e2e881cb121e080c18a82f5139600042e780c9018a1b643c287770f6201cc1cb80f70b3226ca000c0c9113217440e5890f117e21ac428890d063a12e406280090026012400080c30a9a18a431587a50f622a4c0a9918d02ce16dc2f483b3092a4a7c43b4001913217440e5890f10a2004c43580c50092002400085890f5a29d42e888990396243c435815302ce0e8c0628589247a1ec404340018ba2072c48788511132004c0fb80e900020bd4101831500123bfc32387a51a060dc408d80b70295004e00987af0b3201a2000c13f0001004e2e881cb121e0bd4101831500123bfc0e840018026174410188990192000401280c50c8e005c2188691060a044a009c5d10002005c011805704060c540e589130fea162c06286d900260332000c05704060c542e881cb12261fd42c580010027102c22d40018ba2072c48782f504060c540048eff0192226442888d10b16031436c800103ea01141008dd5064e033460d4001818a018c0488169018a174418e858b0396243c428889904060c54064809106e2034c04782f500123bfc36c87770002269c131801305fe0dc4323813312aa1ac2009c26d00120c140e5890f10d6033403340018ba2080c1b880c50116024404781cb121e0c5444c885111a2162c18e86d9051206ac04a879701aa092c00081df0026440483790af081a1054068401383ba473c4da88250c961054944801317d207dc0aa80cf0266421a06ac37104c608cc1f140d38486097400090e3222a41ec85f81df03fa1034068c0d1037d018e44c83050ba2162c06985dd0baa176403140d3818a080c06486d9142e17440e5890f05ea0c540048eff0eee324420f89a8819b176459a855280cf1e9403340c98eee32343c180c500f20e7203ec3990bba01f2062c0c5077d031e2e08008818b32141a5858b0022072c48783c11131030e3ac836c817f0eec09540b78b1e09e42c58011016e16241be8062816f1ddc0e28928815f103c18a408981120e64646408986a600446468007838e168c4b981770bae02c40d481a1000e022438640a98e821e0c00889191df101e636c85d500f1029e42e8072814b444c88785af2171024e5398a41022228aa043cc670126169404340938f663192024c32703ee07d4024408798ce1eb46344005800a4432042c005054d01f6002827680f700146354079800a45c2039c0050f3101c6002874880d7103c2614065990a09e4032805b06fa0e6402a85dd0daa1f943bb87a50f5a26ec57e818d0eb644d489b90d918961d0418c877b00f2243a033cb5314de2e5460e406584f201543f2805b06fa1ddc03284270b5a03a45fb877b121e21443d287ad137637ec600406584f21f9402d877e80c71ddc3d7899101b6266202fc5cf0011001e0028c6b15ce0e640bb81cd096a06544b9841d260a00245bb8623027e001a02dc37d0509014e2cc83c880a300140e690ed072e1b64039870701222f048ab92c11ed2094a027c6e10b09011e3478314807f165418a403d88261a541b4403988260c52017c36b0322047a004c1810011002e20b8651074d002600580091ac1002e2d281831a9d00263d2817a800b019c002814500a1001601780050702011a002c03f001600f401c802f062a0024002826104d21a14354831500be013c005879117a24aea027c7d70f8607d43a6874b0ea21ed402781bd06b22f5446c882b00a602fc1b082ed061e0bb43a8874b0e9a06f43a780f7155203b2029c7510e962cfc3d380fe809f1c6479b403f807e013c028c00b13f601f2027c381005e011e1238314807f051c3a58751134a002c01e8039005e0c5400480050e9a098413481f50d0a1aa401f80650002017c3ec87c905ae0b4c14487b11b1a0cf4052862703ae05fc5ef403f80160c541e3803f1e6e0b5c423922f23aa0d7c798403f8e961d444d2800b0e9a1d3c008812700c60d2c149814905da271c0ac4039800a1d3439587330e961d446de8051007236ac0238139024637246d7834d007d011e028800b0e961d440238dc913f60192023ce77007300e402880051b7a1d3439587330e961d440a38c0b025e37246d7803f80ca0c940314039807203a40178051007a375c6da81b91bb6011c25c8dd10976374c2608da7007e01ec002800b0f1e1e441328269026a10044f18f7f01ce08346d84047805e014401e8dd7000a36f40048db50372376c005804704d20dc41c081351b5e06dc6f188591b9a2ea41958bb0808f00bc01fc46f062900e601e8dd7001200e438b80471bbd00e6004803900a600fc6d3804f007a375c017874d0e9e0b4c42687df00b6080403584b9097a) (ReplayFast.packedGroup 6 0x188c0fa81fb116222ac28980010fea1fec895862500f6016c36a80990cba102c34280e6800f00243d38005060a2df457e801d007a2ed442b881b0b1e233c01f4005991a241464683990012002c57e83790702371c5e8802703d242442c785a305be00141d1851325be20cc0da8b7d01161e9c0578055014a023c01780068017002c57e8001191a0e64004800f01120e0418885a3000e215406980150fe237544e1400b81ee0002004cafd00162df4646800f0baa0df44d2804900c21b54032805300120de41cc818d039a44d489b89c30eb61d0403a826f001a2f140f6840b07463da418c400d87320d4c008800680133234029806100ca0df44d2800f16fa019c00480110b46003402e87f6801b32340e9804500ce01945be80630b1e0032004c6d500a6018403285d5001e07dc42792ab00a201ac02e8013016e030c4e18a6100110176955854b02a606240394051801e3882024c00b06fa32345be858f00a6012403589a505de2ce404a4049800226940078051073202240e6807d00ca01e402989c304de064c6f081ec80170df46468afd1672323457e806f0e4a1c8c4d2800b001e2df4034804903ea0c3c42b881b01ea158a024c9a5191a0124047862d13860de41d48acb0136017a024cc8d070226944c39213087e1e545e98027009236ec2d1805d00bf207402f406f934a2bf40378c8d00c601a45be858f001e01ac2d180af014101be17780528017323457e800f16fa01a4000806f014e0df44d28079001635d421a40a7991a2ce457e40998c220ea4312863513861ee4191808e802718dc3c180c5002623dc16083cd03de0262052d1851112028e02380e6813b013c05280dd098d026605b80a28017105c1878d7510ae206c005407b815e132201ec03d16d501ce1c989c280bf01a4033807313d20192027c0ff2231012648481a903a6017c281850906fa07a40248bd107be013c4b9404981661e543cb83d903e217d44418a5313860264024801120760c6c822405f835205cc5eb82930746178402f80c3013a0074043838f0179017e2f083a303522f5c07e805f00aa1664074405f813a46ac0078599014e2df2027c01100f626ea006c0870756003400780910172029c2f086231376013c054855d0a921f3c2b080870f4e07d4455809525561e7c97182f1023a18940a6826d1386033436783a900be47b40c280aa814f024401f87a7137615241d680530ac20254455891d25561e8c178811d0dba09b405340e981222dac2a48c8d001e46442b040498092007205ec58716f902a63d3806a80f70e8c0078015138646ac2f78086809346ac03f808a8057036c8319076801f16941be89bb001e00ac075801c807b0124075803c805716645be400f81d246bc48285d7039a07a43118399031e003c2c7802a801f05343c1873501de28bc00781a1260a0edc396801101524b7c9338f42805703a48d785d7039a07a431180bd120a05b42cc83c70c1e01ec26f8041012e00ac084801106d604b400a8ae70cc2169400290d124c23f7a084c0e9235e175c0e681e90c46241403d84df00820432083d04722120a4486f40ffa23a16bc85d40f783f646aa07ac5a3015d017e02f80c5019903b622c831481cf115c18a40e388ba0c5206fc45f06290376228831481b7113c18a40d788a60c5206ac5210629034e34a831481a316ac8d340098b860022066c5c50011032e24780088193127400440c5894a0022061c5f7001102fe2ac80088173172c00440b78aaa002203ac7850011012e03a804b0131029e8f689c2809f0bbc176804e800300044bc409d800203d204ac00104110176000805c812300040b2408f80020cf2045c00105c9021e000836480f3000485540738002271a037c001059101b6000836080d700046a34069800233e2033c001152901960008b0a80c700046d2405b800233f202ac0011a95014e0008c48809f00045cd404980022e22022c00117fd00f60008a98804f0e0458b400580020df400282e1008a009c4bc81fb15fa01b42d183150826038c46b881b0afa032c04e808900ba00f412040278002270c0248da50dda1e6c29686dd1e7a2ffc3b0837d000a0bb457e806d004e0b84022858f1a8e152446788ab116a22dc3cf882b0ade18cc318830f020e07e40d740498f4e000457e806d004e14b436e8f3d0d460df40028da300021b8460182ed0b1e168c0b28d4b062a152446788b1115622d43fd879f10561ad4187806b03ea268467e404580022c2c58386e1161d00fe00088c6804f000429686dd1e7a18d4351837d000a0b8417380e901d6032c1cc81c5004e0854127823921d21efa013c6a31cba10fc3c986d5154900160008b89009e2692000c86906ce0e743d287ad004e01940fa8899000a43646008a35105624540378001189631bc44c8005190a0de454b8c7b1935009e6378001113200140e5890f121a214417a88b70f5a312c1778bb5064e2a5c0fa851d06e2366c01f83a90816163c4488d490a36009a01fcb0d10d61ddc6d08f8b074605dc64640018002129a013c1611276175c367863703aa057c013820503ca02e402a402596be29b2009c3cb00110016008805a8003000400885d080030004062804503b6004c48280048027014c0124005804a000402281db0bb603141cf81cb121e23440028013004a287c1ce8977007d))) (q (q (ReplayFast.packedGroup 6 0x164c008802f001a0df43d083c701f62d245bc800902960b9c1228c0521363abc0054035802a15f445887f503ea041401a80370032015c0764019802200bc006814b00320ada01bc001020a00542be88b10f9a1fd43f881f5003604042c98011005e003434286ab01be015c0a5801900120b2c01b81e704322adc38d86e51a7900de4558011003a00bc00a8549136e1ecc0184035800200540fa801b02020044017800d004203540a58019056e1aac3d48b0d03f6363a019c001002a15f445588b70036164c01987b3043100ce2a48570805700040998593002200bc014c15104cd006e00081010b2600443d0801d005e003400a800f005229fc01986ab0aa21d4c0158021006a159445588b7006e052c082803b0fe607d400d403b8022007400a872705da15c45e64037806e000201ac02f001a0df43d080db01ba22cc7d4402b8002040401986ab0f42003c2c9802f001a0df401588b3006900ce000801d0f4200a42c9802f006500d60008593005e001c8418fa72166035c83f402b8002164c000801d0f4200a4080802f00561aac019c035007900ae02b8101006622c401587f5007a00ec20580ec806700743d08029001e15942b0840b0072152401d8d2c8057007401788b10fea1ca402380e2804300042c9813f006600bc0158021216600ee00085170e6e00b432d824f0469008600085170ea604043d0801d0076008401e840b043200fc6888275071900fe008800d002a1e843d48b0d1802349c54b81fb0a5d0086080803b007a086461d80010a2e1d4c3d08827119e00e44559069116e008201ec011003a003400a87a1005229fc5f18d691a66247c577403b8f42007401780d5005200d63d38d711ad634dc01c82068057000400881eb0b2600bc63c4023804600ac019c033001d00ae00080230a26003408092c3027e164c008801d005e0f1c8328003005641ec12e81eb04ae41c4835829101c226ac416402b805642cc83a40238002164c0179063001a04049618133027e00bc1e39077219a4254823800f019e05d401a81b11032205c3fc925924e603c48c788d50f5202bc54780a500450046000800d078e0c740088e3b23d6001c01d803d007e010402190cd008a04cc12e825725864254823810714cd01168668fd902960ffc4424043800247ac0038011007e3ce42c9876d005e00340e08bf1088e2eec04284031486013c0654041800200fc8f58007002200bc1e38289072e0404170876f1506070488483b7026213c40cb403f800200f400791eb00670354019403d800200ec2c991eb000e38ec008802f078e41dc01e907501ba3e9412e8d4d20e206cc83e403d800247ac2c9802f216500ee00085a7006f164c017800d06fa1e8445940338f52008e00680150f42349c0758a96801f003c00680150f4200a40758a7e800f013400e8007008604dc1f6400b941a372c57691d7064220a43e1806c800f000429d800702ae135c59884cb09b623c400680110eda38ec3658117167a140429a83ed00463d1c32a842108e601c40ff800b01ca058a011c3ed001a1e8407d8b4902c61b9c011400b801a0df43d080230cb219540bc81c312c6002a011c00d06fa1e8407d8b4916f249744b181790015001e00090370a0204dc5dd8ddd046a001a005c00b146100661be87a10032008c081403183f62bfc9538ab8801b0714006401f8eba1d7c0f3401785de0bb45ce400d80020e641f7800d003e0fa481b82511c76145c3b58c78801b0e641f782e1000200341cc83e907de0ae400b8041018204fc0c5803b04ba01dc05a8e3b14a500b60008a3f0a2d005e000801f0f4240dc00b86ab0876006e15b833701e5005e00081e90b26005c00f800d003a14ec81b839907de006c0b687a1078e10ac016924116fe00cc018904321960cec196403181ba00c2019cfc71f762b9401b8f9880633f6449090cc805b00040f48593003a40dc0b68015078e00443df8129005a00c401e8033065a40a4860888103f626da01ec0111f3e3f2c7d68fc1067606c40408819051e21047e8806d224e0c947e74031802200741be83c701ba036c01888df1f263e547d18fa11f1e09143098f97064a2aca018c7e10fc621043e0806d03623f0c7d582450bbd00b600a83c7007a00b47cd8fc91fca3ef419d8613010224040fd8428805b00fc018802d206500fe00880590fa61f5c93987c300da0cb48459027064a49040a8815d010500f67f190d3160a439200bc01f001a0e641f7801b002e0e641f480f91135006e00080bb012e006c81b8593088d007e2d38000801b00042d38001001a40dc2c980b108910036006839912e5003600081e907320fa41f782b9120a2c642d28283011a1774008876d1c7604b4128824504ba0c0424288c9003e00f406891bf001a138c26a809c807b02b406480c7017e07ca00fc00107320fbc71d824504a204b41f482b9153a01dc00f402fa06e0002013c0010aa21aac39b8a26803b1694000401582fa0002009c5e7071900368df84df0a75002e3d38a32801310141f640079ea214ea002c7a917dd00063c0809f010e2bf42c780070012323457e87a7167246ac0028305007a00745be82ef00aa1f3c8cc81fb1156017400040078012323457e80070f4e2ce48d581d300220014182803d003a2df417780b90b1e168c02a809101d215242f087cf0ac2) (ReplayFast.packedGroup 4 0x2adc05180d51ad5002600080070b26004401780151802366c6c78d4905da1d9401c8adc800f00042c9802f216600043558593002200740068015005a00240fa80af002e1fcc13f40058002164c00d80050816001c057803900161ea40048d8e80171ecc00d40098002004400680150d56009c0168a6b19c62f0c0fa8c94800f1e8400e8b02800b1e8400e8b030002006c2c9800d000e001428b875300121ecc53a8013152d0026000801b000e001428b87530b26004400a87f305da1ecc6008013179d00160008011002a1a14355800901d61fcc6ba872505da193c002400980021aac34285930f4200bc00687b3151a002c01240078002006c080859300221e84017800d002a0df400380090d0a1aac516800b0aca461401283090125002e45888ab0fe21fd445b800b0a921d8c073856d01aa32ba005ca75156e29ca004c1f5002a00241848565005622c400c87f500ae008407640098002164c008802f004600a2003c1f5000e008c004802b00310026000801501d6001c18687270afa22d441587211156006c0808011005e1aac3d9803117d5001e00080150afa22c43fa88ab01d6006c0808593002200bc01a80330e3e1d4c00f85170aa2001c06a80311b1d001e34281f501be015c004800b000e4262005c129000e41fa004c0010202)) (q (ReplayFast.packedGroup 2 0x1ea40078a7f17c62bbc00182ed00fe1f3c67381f506f5002e00e814e801300042c9801d0012087c00480070a921ea4008801d005e00540078d6917c635bc2b092a7115500263d380078002164c00e80070012004c00b800b0072056a00bc01d0529002e8c2800b1161004e00e802f0f6635c2005c7f50fe2) (ReplayFast.packedGroup 1 0x30a3e0002001c001070600042d3801d0f422c0c00387a7000200242a887370d56036400281cf001a012c003813b0b26004400e80150016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44681 : (runProg 6 (evenMask 217) (s44681,get4 s44681 0) p44681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h8 h15 h23 h64 h76 h84 h93 h99 h108 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s44681 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,Z6893,(R u1 Z4 1)⟩,⟨(R u84 Z891 84),(R Z4683 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5507 u120 120) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2440,Z6068,Z2440,Z2440⟩⟩,⟨⟨(R Z268 u8 8),Z3620,Z7158,(R Z268 u8 8)⟩,⟨Z1072,Z5040,Z1072,Z1072⟩,⟨Z1863,Z5641,Z1863,Z1863⟩,⟨(R u99 Z2659 99),Z6276,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u76 Z482 76),Z3833,Z7644,(R u76 Z482 76)⟩,⟨(R u121 Z1277 121),Z5305,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5759,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6472,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z686,(R Z4380 u93 93),Z686,Z686⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5413,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u99 Z2232 99),(R Z5854 u120 120),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z3119 u128 128),Z6702,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,Z6933,(R u65 Z30 65)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z4728 u120 120) u127 127),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1744,(R (R Z5556 u93 93) u120 120),Z1744,Z1744⟩,⟨(R u108 Z2498 108),Z6120,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z318 71),Z3689,Z7298,(R u71 Z318 71)⟩,⟨Z1108,Z5203,Z1108,Z1108⟩,⟨Z1902,(R Z5669 u120 120),Z1902,Z1902⟩,⟨Z2695,Z6330,Z2695,Z2695⟩⟩,⟨⟨(R Z545 u67 67),Z4056,Z7768,(R Z545 u67 67)⟩,⟨Z1346,(R Z5324 u120 120),Z1346,Z1346⟩,⟨Z2047,Z5784,Z2047,Z2047⟩,⟨(R u57 Z2941 57),Z6516,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4464,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1547 u93 93),Z5432,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u108 Z2285 108),(R (R Z5870 u120 120) u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3231,Z6728,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3534,Z6992,(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),Z4957,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u99 Z1808 99),(R (R Z5580 u93 93) u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u121 Z2548 121),Z6176,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3737,Z7406,(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R Z5227 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1937,Z5694,Z1937,Z1937⟩,⟨Z2757,Z6380,Z2757,Z2757⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4228,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1384,(R Z5351 u127 127),Z1384,Z1384⟩,⟨(R Z2080 u120 120),Z5809,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2960 121),Z6566,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z790 76),(R Z4543 u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5462,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2342,Z5982,Z2342,Z2342⟩,⟨Z3321,Z6788,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3582,Z7068,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1017 84),(R Z4990 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 Z1845 99),Z5615,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2611,Z6226,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z428 65),Z3795,Z7528,(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),(R Z5284 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1968,Z5715,Z1968,Z1968⟩,⟨Z2827,Z6418,Z2827,Z2827⟩⟩,⟨⟨Z632,(R Z4304 u120 120),Z632,Z632⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5394 u120 120),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5835 u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z6622,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4623,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1638,Z5490,Z1638,Z1638⟩,⟨Z2401,Z6024,Z2401,Z2401⟩,⟨Z3375,Z6857,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3443,Z6899,(R u1 Z12 1)⟩,⟨Z899,(R Z4699 u120 120),Z899,Z899⟩,⟨(R u65 Z1704 65),(R Z5514 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2451 u127 127),Z6084,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z288,Z3653,Z7185,Z288⟩,⟨Z1076,Z5045,Z1076,Z1076⟩,⟨Z1876,(R Z5647 u120 120),Z1876,Z1876⟩,⟨Z2668,Z6294,Z2668,Z2668⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z3840,Z7692,(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1302,(R Z5309 u127 127),Z1302,Z1302⟩,⟨(R u71 Z2018 71),(R Z5771 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2884,Z6484,Z2884,Z2884⟩⟩,⟨⟨Z695,(R Z4396 u93 93),Z695,Z695⟩,⟨Z1461,(R Z5417 u127 127),Z1461,Z1461⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5858,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u126 Z3198 126),Z6710,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3503,Z6941,(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z944 84),Z4924,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1757,(R (R Z5563 u93 93) u120 120),Z1757,Z1757⟩,⟨(R u57 Z2512 57),Z6132,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3696,Z7322,(R u71 Z324 71)⟩,⟨Z1123,(R Z5207 u127 127),Z1123,Z1123⟩,⟨Z1909,Z5673,Z1909,Z1909⟩,⟨(R u84 Z2702 84),Z6344,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4104,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1353,(R Z5333 u93 93),Z1353,Z1353⟩,⟨(R Z2055 u8 8),(R Z5788 u127 127),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6528,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z751 71),Z4487,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1560,Z5436,Z1560,Z1560⟩,⟨(R u108 Z2289 108),Z5956,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6746,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3548,Z6998,(R u65 Z66 65)⟩,⟨(R u84 Z1005 84),Z4964,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z5584 u93 93) u120 120),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2576,Z6184,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z370 71),Z3756,Z7444,(R u71 Z370 71)⟩,⟨Z1177,Z5242,Z1177,Z1177⟩,⟨(R (R Z1950 u46 46) u54 54),Z5698,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2769,Z6392,Z2769,Z2769⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4243 u120 120),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1389,Z5361,Z1389,Z1389⟩,⟨(R u57 Z2086 57),(R (R Z5815 u120 120) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2964 121),Z6580,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z798,Z4555,Z798,Z798⟩,⟨Z1611,(R Z5470 u120 120),Z1611,Z1611⟩,⟨Z2347,Z5990,Z2347,Z2347⟩,⟨Z3326,Z6798,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3589,Z7074,(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1021 84),Z5010,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u108 (R u99 Z1849 99) 108),Z5623,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨Z2626,Z6234,Z2626,Z2626⟩⟩,⟨⟨Z440,Z3803,Z7575,Z440⟩,⟨(R Z1232 u120 120),Z5290,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1973,Z5736,Z1973,Z1973⟩,⟨Z2836,Z6438,Z2836,Z2836⟩⟩,⟨⟨(R Z650 u93 93),Z4319,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1424,Z5401,Z1424,Z1424⟩,⟨Z2187,(R Z5840 u120 120),Z2187,Z2187⟩,⟨(R u121 Z3046 121),Z6656,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4644,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1655 u128 128),Z5495,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2412,Z6032,Z2412,Z2412⟩,⟨Z3382,Z6872,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3451,Z6905,(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R Z4711 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1724,(R (R Z5520 u93 93) u127 127),Z1724,Z1724⟩,⟨(R u64 Z2462 64),Z6098,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z293,Z3663,Z7235,Z293⟩,⟨Z1088,Z5052,Z1088,Z1088⟩,⟨Z1888,(R (R Z5651 u120 120) u127 127),Z1888,Z1888⟩,⟨Z2674,Z6304,Z2674,Z2674⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z3861,Z7743,(R (R Z519 u3 3) u15 15)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5315,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u71 Z2023 71),(R Z5776 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2888,Z6492,Z2888,Z2888⟩⟩,⟨⟨Z702,(R (R Z4411 u93 93) u120 120),Z702,Z702⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5423 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5862 u127 127),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u126 Z3206 126),Z6715,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,Z6949,(R u1 Z38 1)⟩,⟨(R u84 Z950 84),(R Z4934 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1762,(R Z5567 u93 93),Z1762,Z1762⟩,⟨(R u57 Z2524 57),Z6148,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z331 71),Z3712,Z7334,(R u71 Z331 71)⟩,⟨Z1127,Z5214,Z1127,Z1127⟩,⟨Z1920,Z5680,Z1920,Z1920⟩,⟨(R Z2713 u120 120),Z6356,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4120 u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1369,Z5342,Z1369,Z1369⟩,⟨Z2061,Z5798,Z2061,Z2061⟩,⟨(R u121 Z2952 121),Z6538,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z4504 u120 120),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5440 u120 120),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨Z2313,Z5964,Z2313,Z2313⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6769,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,Z7011,(R u65 Z70 65)⟩,⟨(R u84 Z1009 84),(R Z4971 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1831,(R Z5595 u120 120),Z1831,Z1831⟩,⟨(R (R Z2585 u54 54) u58 58),Z6196,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z3776,Z7452,(R u1 Z392 1)⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z5246 u127 127),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z1957,(R Z5702 u120 120),Z1957,Z1957⟩,⟨(R u126 Z2806 126),Z6400,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z606,(R Z4252 u127 127),Z606,Z606⟩,⟨Z1393,Z5380,Z1393,Z1393⟩,⟨(R u121 Z2117 121),(R Z5822 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6596,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z802 76),(R Z4579 u120 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u64 Z1615 64),Z5479,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u126 Z2384 126),Z5998,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3351,Z6824,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3595,Z7118,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1041,Z5022,Z1041,Z1041⟩,⟨(R u108 (R u99 Z1853 99) 108),Z5630,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u99 Z2645 99),Z6246,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R Z462 u12 12),Z3809,Z7589,(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),Z5296,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1977,(R Z5744 u120 120),Z1977,Z1977⟩,⟨(R Z2849 u23 23),Z6446,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨Z654,Z4344,Z654,Z654⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5405 u120 120),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5846 u127 127),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R u121 Z3059 121),Z6668,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z856 65),Z4652,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,Z5499,Z1659,Z1659⟩,⟨(R Z2423 u15 15),Z6046,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3388,Z6885,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,Z6922,(R u65 Z22 65)⟩,⟨Z909,(R Z4720 u127 127),Z909,Z909⟩,⟨Z1734,(R Z5538 u93 93),Z1734,Z1734⟩,⟨(R u108 Z2485 108),Z6108,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z297,Z3674,Z7267,Z297⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5056 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1897,Z5658,Z1897,Z1897⟩,⟨Z2683,Z6314,Z2683,Z2683⟩⟩,⟨⟨(R u76 Z526 76),Z3868,Z7754,(R u76 Z526 76)⟩,⟨Z1339,Z5319,Z1339,Z1339⟩,⟨Z2038,(R Z5780 u120 120),Z2038,Z2038⟩,⟨(R u64 Z2898 64),Z6500,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4427,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1542 126),(R (R Z5428 u93 93) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5866 u120 120),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6721,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,Z6968,(R u1 Z42 1)⟩,⟨(R u84 Z997 84),(R Z4952 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 Z1797 99),(R (R Z5571 u93 93) u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u121 Z2541 121),Z6164,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3719,Z7354,(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R Z5219 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1924,(R Z5690 u120 120),Z1924,Z1924⟩,⟨(R (R Z2740 u54 54) u61 61),Z6364,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z584 76),Z4215,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1376,Z5347,Z1376,Z1376⟩,⟨Z2074,(R Z5804 u120 120),Z2074,Z2074⟩,⟨(R u121 Z2956 121),Z6552,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z4524,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1585,Z5452,Z1585,Z1585⟩,⟨Z2330,Z5974,Z2330,Z2330⟩,⟨Z3317,Z6781,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z3570,Z7055,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1013 84),Z4983,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1840 u35 35) u44 44),Z5602,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨Z2602,Z6212,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z421 65),Z3783,Z7498,(R u65 Z421 65)⟩,⟨(R (R Z1208 u8 8) u20 20),Z5275,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z1962,(R (R Z5706 u120 120) u127 127),Z1962,Z1962⟩,⟨(R u126 Z2818 126),Z6410,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z621 u15 15),Z4279,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1401,(R Z5387 u120 120),Z1401,Z1401⟩,⟨(R u121 Z2126 121),(R Z5831 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z6608,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4595,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1633,Z5484,Z1633,Z1633⟩,⟨(R u126 Z2391 126),Z6012,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3357,Z6843,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3609,Z7134,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u23 23),Z5032,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u108 Z1858 108),Z5636,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u99 Z2651 99),Z6256,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u76 Z477 76),Z3824,Z7595,(R u76 Z477 76)⟩,⟨(R u121 Z1265 121),Z5301,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1992 7),(R Z5750 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2864,Z6456,Z2864,Z2864⟩⟩,⟨⟨Z679,(R Z4367 u127 127),Z679,Z679⟩,⟨Z1433,(R Z5409 u120 120),Z1433,Z1433⟩,⟨(R u108 (R u99 Z2223 99) 108),(R Z5850 u120 120),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨(R u64 Z3089 64),Z6682,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z881,Z4667,Z881,Z881⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5503 u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2429,Z6056,Z2429,Z2429⟩,⟨Z3415,Z6889,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3428,Z6895,(R u1 Z5 1)⟩,⟨(R u84 Z892 84),Z4687,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5508 u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2448 u127 127),Z6070,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R Z269 u8 8),Z3632,Z7165,(R Z269 u8 8)⟩,⟨(R Z1073 u93 93),(R Z5041 u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1871,Z5643,Z1871,Z1871⟩,⟨Z2661,Z6284,Z2661,Z2661⟩⟩,⟨⟨Z491,Z3835,Z7649,Z491⟩,⟨(R Z1282 u93 93),(R Z5306 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u71 Z2012 71),(R Z5760 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6474,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z689,(R Z4383 u93 93),Z689,Z689⟩,⟨(R u84 Z1438 84),(R Z5414 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u99 Z2233 99),Z5855,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6704,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,Z6936,(R u65 Z31 65)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z4731 u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1750,(R Z5557 u93 93),Z1750,Z1750⟩,⟨(R Z2504 u128 128),Z6124,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z3691,Z7299,(R u71 Z320 71)⟩,⟨Z1114,Z5204,Z1114,Z1114⟩,⟨Z1903,Z5670,Z1903,Z1903⟩,⟨(R u84 Z2696 84),Z6332,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4068 u93 93),Z7852,(R u76 Z573 76)⟩,⟨Z1347,Z5325,Z1347,Z1347⟩,⟨(R Z2052 u8 8),(R Z5785 u127 127),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u57 Z2945 57),Z6522,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4467 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1553,Z5433,Z1553,Z1553⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z5871 u127 127),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R Z3237 u61 61),Z6729,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,Z6993,(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),Z4958,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5581 u93 93) u120 120),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u121 Z2550 121),Z6178,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3739,Z7413,(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R Z5231 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5695 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2761,Z6382,Z2761,Z2761⟩⟩,⟨⟨(R u76 Z589 76),Z4236,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1385,Z5356,Z1385,Z1385⟩,⟨(R Z2081 u120 120),(R Z5810 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2961 121),Z6568,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z795 76),Z4547,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1604 u127 127),(R Z5463 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2344,Z5984,Z2344,Z2344⟩,⟨Z3322,Z6791,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3583,Z7069,(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1018 84),Z4991,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z5616 u127 127),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2612,Z6228,Z2612,Z2612⟩⟩,⟨⟨(R u65 Z430 65),Z3799,Z7529,(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z5287,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1969,(R Z5724 u127 127),Z1969,Z1969⟩,⟨Z2828,Z6428,Z2828,Z2828⟩⟩,⟨⟨(R Z646 u93 93),Z4308,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5395,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5836 u120 120) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z6626,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4624,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1640,(R Z5491 u120 120),Z1640,Z1640⟩,⟨Z2402,Z6026,Z2402,Z2402⟩,⟨Z3376,Z6858,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3445,Z6900,(R u1 Z13 1)⟩,⟨(R u84 Z901 84),(R Z4700 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,(R Z5517 u93 93),Z1712,Z1712⟩,⟨(R Z2452 u127 127),Z6090,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z289,Z3656,Z7194,Z289⟩,⟨Z1077,(R Z5046 u127 127),Z1077,Z1077⟩,⟨Z1879,Z5648,Z1879,Z1879⟩,⟨Z2669,Z6296,Z2669,Z2669⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z3854,Z7694,(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5310 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2885,Z6486,Z2885,Z2885⟩⟩,⟨⟨Z699,(R Z4399 u93 93),Z699,Z699⟩,⟨Z1464,(R Z5418 u93 93),Z1464,Z1464⟩,⟨(R u108 Z2273 108),(R Z5859 u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 Z3199 126),Z6712,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z6944,Z35⟩,⟨(R u84 Z945 84),Z4928,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1759,(R Z5564 u93 93),Z1759,Z1759⟩,⟨(R u57 Z2515 57),Z6134,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3707,Z7329,(R u71 Z325 71)⟩,⟨Z1124,(R Z5208 u93 93),Z1124,Z1124⟩,⟨Z1911,(R Z5677 u120 120),Z1911,Z1911⟩,⟨(R u84 Z2707 84),Z6348,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u76 Z577 76),Z4108,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1358,(R Z5336 u93 93),Z1358,Z1358⟩,⟨(R Z2056 u8 8),Z5794,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u121 Z2949 121),Z6530,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z754,Z4491,Z754,Z754⟩,⟨Z1566,Z5437,Z1566,Z1566⟩,⟨Z2295,Z5958,Z2295,Z2295⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6749,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,Z6999,(R u65 Z67 65)⟩,⟨(R u84 Z1006 84),(R Z4965 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R (R Z5585 u93 93) u120 120) u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6188,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z386,Z3757,Z7445,Z386⟩,⟨Z1182,Z5243,Z1182,Z1182⟩,⟨Z1951,(R Z5699 u120 120),Z1951,Z1951⟩,⟨Z2770,Z6394,Z2770,Z2770⟩⟩,⟨⟨(R u76 Z593 76),Z4247,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1390,(R Z5370 u120 120),Z1390,Z1390⟩,⟨(R u57 Z2089 57),(R Z5816 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6584,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z799,Z4563,Z799,Z799⟩,⟨Z1612,Z5471,Z1612,Z1612⟩,⟨(R u126 Z2377 126),Z5992,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3328,Z6801,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z194,Z3591,Z7085,Z194⟩,⟨(R u84 Z1022 84),(R Z5011 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 Z1850 99),Z5625,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2631,Z6236,Z2631,Z2631⟩⟩,⟨⟨Z459,Z3805,Z7578,Z459⟩,⟨Z1235,(R Z5291 u127 127),Z1235,Z1235⟩,⟨Z1974,Z5738,Z1974,Z1974⟩,⟨Z2837,Z6440,Z2837,Z2837⟩⟩,⟨⟨(R Z651 u93 93),Z4320,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 Z1425 84),(R Z5402 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2189,(R Z5842 u127 127),Z2189,Z2189⟩,⟨(R u121 Z3047 121),Z6662,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4647 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1656 u128 128),(R Z5496 u120 120),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2413,Z6036,Z2413,Z2413⟩,⟨Z3384,Z6877,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3456,Z6914,(R (R u1 Z18 1) u3 3)⟩,⟨(R u84 Z905 84),Z4715,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1726,(R Z5525 u93 93),Z1726,Z1726⟩,⟨Z2463,Z6100,Z2463,Z2463⟩⟩,⟨⟨Z294,Z3665,Z7245,Z294⟩,⟨(R Z1097 u30 30),(R Z5053 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1893,(R Z5652 u127 127),Z1893,Z1893⟩,⟨Z2677,Z6308,Z2677,Z2677⟩⟩,⟨⟨(R u76 Z522 76),Z3862,Z7745,(R u76 Z522 76)⟩,⟨Z1322,Z5316,Z1322,Z1322⟩,⟨Z2030,Z5777,Z2030,Z2030⟩,⟨(R u64 Z2895 64),Z6494,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z703,(R (R Z4412 u93 93) u120 120),Z703,Z703⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5424 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5863 u120 120),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u126 Z3207 126),Z6716,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,Z6951,(R u1 Z39 1)⟩,⟨(R u84 Z952 84),(R Z4936 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1763,(R Z5568 u93 93),Z1763,Z1763⟩,⟨(R u57 Z2525 57),Z6152,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3713,Z7341,(R u71 Z332 71)⟩,⟨Z1128,Z5215,Z1128,Z1128⟩,⟨Z1921,(R Z5686 u127 127),Z1921,Z1921⟩,⟨Z2719,Z6358,Z2719,Z2719⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4207,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1372,Z5343,Z1372,Z1372⟩,⟨Z2067,(R Z5799 u120 120),Z2067,Z2067⟩,⟨(R u121 Z2953 121),Z6546,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),Z4507,(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨(R (R Z1578 u15 15) u23 23),Z5441,(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5968,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6770,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,Z7014,(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),(R Z4975 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1834,Z5596,Z1834,Z1834⟩,⟨(R (R Z2586 u54 54) u58 58),Z6198,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z3778,Z7463,(R u1 Z398 1)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5256,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z1959,Z5703,Z1959,Z1959⟩,⟨(R u126 Z2807 126),Z6404,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z609,Z4267,Z609,Z609⟩,⟨Z1394,(R Z5381 u127 127),Z1394,Z1394⟩,⟨(R u121 Z2119 121),Z5826,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z6598,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z803 76),(R Z4580 u120 120),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u64 Z1616 64),(R Z5480 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u126 Z2386 126),Z6006,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3352,Z6827,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3596,Z7128,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u23 23),Z5023,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u99 Z1854 99),(R Z5631 u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2646,Z6248,Z2646,Z2646⟩⟩,⟨⟨(R u76 Z467 76),Z3818,Z7591,(R u76 Z467 76)⟩,⟨(R u57 Z1250 57),(R Z5297 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u7 Z1981 7),Z5745,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2850 u23 23),Z6448,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨Z657,Z4356,Z657,Z657⟩,⟨(R u84 Z1429 84),Z5406,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u99 Z2217 99) 108),(R Z5847 u120 120),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨(R u121 Z3060 121),Z6670,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z859,Z4659,Z859,Z859⟩,⟨(R u1 Z1666 1),(R Z5500 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2425 u15 15),Z6048,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3390,Z6886,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,Z6923,(R u65 Z23 65)⟩,⟨Z915,(R Z4723 u120 120),Z915,Z915⟩,⟨Z1735,(R Z5547 u93 93),Z1735,Z1735⟩,⟨(R u108 Z2487 108),Z6112,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨Z298,Z3675,Z7293,Z298⟩,⟨(R (R Z1102 u30 30) u54 54),Z5193,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1898,(R Z5660 u120 120),Z1898,Z1898⟩,⟨(R Z2689 u20 20),Z6316,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u76 Z529 76),Z3875,Z7757,(R u76 Z529 76)⟩,⟨Z1340,Z5320,Z1340,Z1340⟩,⟨Z2041,Z5781,Z2041,Z2041⟩,⟨(R Z2901 u54 54),Z6502,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u71 Z739 71),Z4443,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1544 126),(R Z5429 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2282 108),(R (R Z5867 u120 120) u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u64 Z3219 64),Z6723,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3530,Z6972,(R u1 Z43 1)⟩,⟨(R u84 Z998 84),Z4953,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u99 Z1799 99),(R Z5573 u93 93),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u121 Z2542 121),Z6168,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3722,Z7357,(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z5220,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1925,Z5691,Z1925,Z1925⟩,⟨(R (R Z2741 u54 54) u61 61),Z6366,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4216,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1378,Z5348,Z1378,Z1378⟩,⟨(R Z2077 u120 120),Z5805,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2957 121),Z6558,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z785 76),Z4527,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1600 u93 93),Z5456,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2332,Z5976,Z2332,Z2332⟩,⟨Z3318,Z6783,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z3572,Z7058,(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R u84 Z1014 84),Z4987,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z1842 u35 35) u44 44),(R Z5605 u120 120),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨Z2607,Z6214,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z422 65),Z3784,Z7502,(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),Z5281,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1963,(R Z5707 u127 127),Z1963,Z1963⟩,⟨(R Z2821 u120 120),Z6412,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R Z623 u15 15),Z4291,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1407,Z5388,Z1407,Z1407⟩,⟨(R u121 Z2128 121),(R Z5832 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z6610,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4596,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1634,Z5486,Z1634,Z1634⟩,⟨(R u126 Z2393 126),Z6018,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3359,Z6845,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3610,Z7135,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1062,(R Z5035 u127 127),Z1062,Z1062⟩,⟨(R u108 Z1859 108),(R Z5637 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u99 Z2655 99),Z6260,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u76 Z478 76),Z3825,Z7596,(R u76 Z478 76)⟩,⟨(R u121 Z1270 121),(R Z5302 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1993 7),(R (R Z5751 u120 120) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6460,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z680,(R Z4371 u93 93),Z680,Z680⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5410,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u108 (R u99 Z2224 99) 108),(R (R Z5851 u120 120) u127 127),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6684,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z882,Z4668,Z882,Z882⟩,⟨(R u65 Z1692 65),Z5504,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2431,Z6060,Z2431,Z2431⟩,⟨Z3422,Z6890,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3430,Z6896,(R u1 Z6 1)⟩,⟨(R u84 Z894 84),Z4688,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5512 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2449,Z6080,Z2449,Z2449⟩⟩,⟨⟨(R Z270 u8 8),Z3633,Z7176,(R Z270 u8 8)⟩,⟨(R Z1074 u93 93),Z5042,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1873,(R Z5644 u120 120),Z1873,Z1873⟩,⟨Z2666,Z6288,Z2666,Z2666⟩⟩,⟨⟨Z493,Z3837,Z7650,Z493⟩,⟨Z1288,(R Z5307 u120 120),Z1288,Z1288⟩,⟨(R u71 Z2013 71),Z5766,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2877 u127 127),Z6476,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z692,(R Z4387 u93 93),Z692,Z692⟩,⟨(R u76 Z1439 76),(R Z5415 u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u99 Z2235 99),(R Z5856 u127 127),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6706,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z6937,(R u65 Z32 65)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z4732 u127 127),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1754,(R Z5559 u93 93),Z1754,Z1754⟩,⟨Z2507,Z6126,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z321 71),Z3692,Z7318,(R u71 Z321 71)⟩,⟨Z1119,(R Z5205 u120 120),Z1119,Z1119⟩,⟨Z1905,(R Z5671 u127 127),Z1905,Z1905⟩,⟨Z2700,Z6340,Z2700,Z2700⟩⟩,⟨⟨(R u76 Z574 76),Z4072,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1349,(R Z5326 u127 127),Z1349,Z1349⟩,⟨(R Z2053 u8 8),(R Z5786 u120 120),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u57 Z2946 57),Z6524,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4471,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1554,Z5434,Z1554,Z1554⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5872 u120 120) u127 127),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6738,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,Z6995,(R u65 Z64 65)⟩,⟨(R u84 Z1003 84),Z4962,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5582 u93 93),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u121 Z2551 121),Z6180,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3741,Z7415,(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R (R Z5234 u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5696,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2766,Z6384,Z2766,Z2766⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4239,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1386,Z5357,Z1386,Z1386⟩,⟨(R Z2082 u120 120),(R Z5811 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2962 121),Z6570,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z796 76),Z4548,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5464,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2345,Z5986,Z2345,Z2345⟩,⟨Z3324,Z6792,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3585,Z7072,(R u76 Z185 76)⟩,⟨(R u84 Z1019 84),Z5000,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 Z1847 99),Z5618,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2613,Z6230,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z431 65),Z3800,Z7541,(R u65 Z431 65)⟩,⟨Z1222,Z5288,Z1222,Z1222⟩,⟨Z1971,(R Z5731 u127 127),Z1971,Z1971⟩,⟨Z2830,Z6430,Z2830,Z2830⟩⟩,⟨⟨Z647,(R Z4311 u127 127),Z647,Z647⟩,⟨Z1421,Z5399,Z1421,Z1421⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5837 u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6628,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4636,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1649,Z5492,Z1649,Z1649⟩,⟨Z2404,Z6028,Z2404,Z2404⟩,⟨Z3378,Z6860,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,Z6901,(R u1 Z15 1)⟩,⟨(R u84 Z902 84),Z4704,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1715,(R (R Z5518 u93 93) u120 120),Z1715,Z1715⟩,⟨(R Z2453 u127 127),Z6092,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z291,Z3658,Z7212,Z291⟩,⟨Z1079,(R Z5048 u120 120),Z1079,Z1079⟩,⟨Z1883,(R Z5649 u127 127),Z1883,Z1883⟩,⟨Z2671,Z6298,Z2671,Z2671⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z3858,Z7738,(R (R Z517 u3 3) u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5311 u120 120) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5773 u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u64 Z2886 64),Z6488,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z700,(R Z4407 u93 93),Z700,Z700⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5419 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2274 108),(R Z5860 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3204 126),Z6713,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,Z6946,(R u1 Z36 1)⟩,⟨(R u84 Z947 84),Z4932,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1760,(R (R Z5565 u93 93) u127 127),Z1760,Z1760⟩,⟨(R u57 Z2518 57),Z6136,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3708,Z7332,(R u71 Z326 71)⟩,⟨Z1125,Z5209,Z1125,Z1125⟩,⟨Z1914,Z5678,Z1914,Z1914⟩,⟨(R u84 Z2708 84),Z6350,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u76 Z578 76),Z4116,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1363,(R (R Z5337 u93 93) u120 120),Z1363,Z1363⟩,⟨Z2057,Z5796,Z2057,Z2057⟩,⟨(R u121 Z2950 121),Z6532,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z758,Z4499,Z758,Z758⟩,⟨(R (R Z1574 u15 15) u23 23),Z5438,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2308,Z5960,Z2308,Z2308⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6759,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3551,Z7000,(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),(R Z4966 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1818,(R (R Z5586 u93 93) u127 127),Z1818,Z1818⟩,⟨(R (R Z2582 u54 54) u58 58),Z6190,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z387,Z3763,Z7448,Z387⟩,⟨Z1197,(R Z5244 u120 120),Z1197,Z1197⟩,⟨Z1954,Z5700,Z1954,Z1954⟩,⟨Z2771,Z6396,Z2771,Z2771⟩⟩,⟨⟨Z599,Z4248,Z599,Z599⟩,⟨Z1391,Z5371,Z1391,Z1391⟩,⟨(R u57 Z2095 57),Z5819,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6592,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z800,Z4572,Z800,Z800⟩,⟨(R u64 Z1613 64),Z5474,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u126 Z2380 126),Z5994,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3335,Z6808,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3593,Z7097,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5018 u120 120),Z1023,Z1023⟩,⟨(R u99 Z1851 99),Z5628,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2634 u35 35),Z6240,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨Z460,Z3806,Z7585,Z460⟩,⟨(R u57 Z1239 57),Z5294,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1975,(R Z5740 u120 120),Z1975,Z1975⟩,⟨Z2839,Z6442,Z2839,Z2839⟩⟩,⟨⟨Z652,Z4328,Z652,Z652⟩,⟨(R u76 Z1426 76),Z5403,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2210 u35 35) u44 44),Z5843,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u121 Z3048 121),Z6664,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4648 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1657 u128 128),Z5497,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2415,Z6040,Z2415,Z2415⟩,⟨Z3385,Z6883,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3469,Z6918,(R u65 Z20 65)⟩,⟨(R u84 Z906 84),Z4716,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1728,(R Z5534 u93 93),Z1728,Z1728⟩,⟨(R u64 Z2464 64),Z6102,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z295,Z3666,Z7252,Z295⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5054 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1894,Z5655,Z1894,Z1894⟩,⟨Z2678,Z6310,Z2678,Z2678⟩⟩,⟨⟨(R u76 Z523 76),Z3864,Z7746,(R u76 Z523 76)⟩,⟨Z1336,Z5317,Z1336,Z1336⟩,⟨Z2035,(R Z5778 u127 127),Z2035,Z2035⟩,⟨(R u64 Z2896 64),Z6496,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z704,(R Z4416 u93 93),Z704,Z704⟩,⟨(R u126 Z1539 126),(R Z5426 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2279 108),Z5864,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3208 126),Z6717,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,Z6961,(R u1 Z40 1)⟩,⟨Z961,Z4947,Z961,Z961⟩,⟨Z1764,(R (R Z5569 u93 93) u120 120),Z1764,Z1764⟩,⟨(R u121 Z2535 121),Z6160,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3715,Z7342,(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1158 71),Z5216,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1922,Z5687,Z1922,Z1922⟩,⟨Z2731,Z6360,Z2731,Z2731⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4211,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1373,Z5344,Z1373,Z1373⟩,⟨Z2069,Z5800,Z2069,Z2069⟩,⟨(R u121 Z2954 121),Z6548,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z4508,(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5442 u127 127),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5970,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6778,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨Z87,Z3568,Z7029,Z87⟩,⟨(R u84 Z1011 84),(R (R Z4978 u93 93) u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1837,Z5598,Z1837,Z1837⟩,⟨Z2589,Z6200,Z2589,Z2589⟩⟩,⟨⟨(R u65 Z415 65),Z3780,Z7488,(R u65 Z415 65)⟩,⟨(R (R Z1206 u8 8) u23 23),Z5261,(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨Z1960,(R Z5704 u127 127),Z1960,Z1960⟩,⟨(R u126 Z2815 126),Z6406,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z618,Z4272,Z618,Z618⟩,⟨Z1395,Z5383,Z1395,Z1395⟩,⟨(R u121 Z2121 121),Z5828,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3019 57),Z6600,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z804,Z4583,Z804,Z804⟩,⟨Z1623,Z5481,Z1623,Z1623⟩,⟨(R u126 Z2388 126),Z6008,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3353,Z6840,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3606,Z7129,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u23 23),(R Z5026 u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u108 Z1855 108),Z5634,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u99 Z2647 99),Z6250,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u76 Z469 76),Z3821,Z7592,(R u76 Z469 76)⟩,⟨(R u57 Z1253 57),Z5299,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u7 Z1986 7),(R Z5746 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2851 u23 23),Z6452,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨Z663,(R Z4360 u120 120),Z663,Z663⟩,⟨(R u84 Z1431 84),(R Z5407 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R u99 Z2220 99) 108),Z5848,(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨(R Z3069 u127 127),Z6672,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z864,(R Z4663 u120 120),Z864,Z864⟩,⟨(R u1 Z1668 1),Z5501,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2427 u15 15),Z6050,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3412,Z6887,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3473,Z6924,(R u65 Z28 65)⟩,⟨Z917,(R Z4724 u120 120),Z917,Z917⟩,⟨Z1741,(R (R Z5550 u93 93) u127 127),Z1741,Z1741⟩,⟨Z2489,Z6116,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z310 7),Z3677,Z7294,(R u7 Z310 7)⟩,⟨Z1103,Z5200,Z1103,Z1103⟩,⟨Z1899,Z5661,Z1899,Z1899⟩,⟨(R Z2691 u20 20),Z6318,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z535,Z3880,Z7760,Z535⟩,⟨Z1341,Z5322,Z1341,Z1341⟩,⟨Z2042,(R Z5782 u127 127),Z2042,Z2042⟩,⟨(R u57 Z2939 57),Z6512,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4455,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1545 126),(R (R Z5430 u93 93) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5868 u127 127),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u64 Z3220 64),Z6725,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,Z6973,(R u1 Z44 1)⟩,⟨(R u84 Z999 84),Z4954,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 Z1803 99),(R Z5577 u93 93),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u121 Z2544 121),Z6172,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3733,Z7359,(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R Z5221 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1928,(R Z5692 u127 127),Z1928,Z1928⟩,⟨(R (R Z2743 u54 54) u61 61),Z6368,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z586 76),Z4224,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1379,(R Z5349 u120 120),Z1379,Z1379⟩,⟨Z2078,(R Z5806 u127 127),Z2078,Z2078⟩,⟨(R u121 Z2958 121),Z6560,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z787,Z4532,Z787,Z787⟩,⟨(R (R Z1601 u93 93) u127 127),Z5459,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2334,Z5978,Z2334,Z2334⟩,⟨Z3319,Z6785,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z3575,Z7059,(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z1015 84),(R Z4988 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1843 u35 35) u44 44),Z5606,(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,⟨Z2608,Z6216,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z424 65),Z3786,Z7512,(R u65 Z424 65)⟩,⟨Z1210,(R Z5282 u120 120),Z1210,Z1210⟩,⟨Z1965,Z5712,Z1965,Z1965⟩,⟨Z2825,Z6414,Z2825,Z2825⟩⟩,⟨⟨(R Z625 u15 15),Z4296,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5389 u127 127),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2136,Z5833,Z2136,Z2136⟩,⟨(R u57 Z3029 57),Z6618,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4599,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1635,(R Z5487 u127 127),Z1635,Z1635⟩,⟨(R u126 Z2394 126),Z6020,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3372,Z6846,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z247,Z3611,Z7136,Z247⟩,⟨(R Z1070 u93 93),Z5037,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u108 Z1861 108),Z5639,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u99 Z2656 99),Z6264,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u76 Z479 76),Z3829,Z7602,(R u76 Z479 76)⟩,⟨(R u121 Z1271 121),Z5303,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1997 7),(R Z5752 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6462,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z683,(R Z4372 u93 93),Z683,Z683⟩,⟨(R u84 Z1435 84),(R Z5411 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u99 Z2226 99),(R Z5852 u127 127),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u108 Z3105 108),Z6686,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z884,(R Z4671 u127 127),Z884,Z884⟩,⟨(R u65 Z1694 65),(R Z5505 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2432,Z6062,Z2432,Z2432⟩,⟨Z3424,Z6891,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3441,Z6898,(R u1 Z7 1)⟩,⟨Z897,(R Z4691 u127 127),Z897,Z897⟩,⟨(R u65 Z1703 65),(R Z5513 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2450 u127 127),Z6082,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨Z287,Z3635,Z7178,Z287⟩,⟨(R Z1075 u93 93),(R Z5044 u120 120),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1874,Z5645,Z1874,Z1874⟩,⟨Z2667,Z6292,Z2667,Z2667⟩⟩,⟨⟨Z509,Z3839,Z7659,Z509⟩,⟨Z1290,Z5308,Z1290,Z1290⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5770,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u64 Z2883 64),Z6482,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z693,(R Z4392 u93 93),Z693,Z693⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5416 u120 120) u127 127),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u108 Z2269 108),(R Z5857 u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z3197 126),Z6708,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3501,Z6938,(R u65 Z33 65)⟩,⟨(R (R Z943 u3 3) u23 23),(R Z4923 u93 93),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1755,(R Z5562 u93 93),Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z6128,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3694,Z7320,(R u71 Z322 71)⟩,⟨Z1121,Z5206,Z1121,Z1121⟩,⟨Z1908,Z5672,Z1908,Z1908⟩,⟨(R u84 Z2701 84),Z6342,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u76 Z575 76),Z4092,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1351,(R Z5332 u93 93),Z1351,Z1351⟩,⟨(R Z2054 u8 8),(R (R Z5787 u120 120) u127 127),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u57 Z2947 57),Z6526,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4475,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1557,Z5435,Z1557,Z1557⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5954,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6743,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,Z6996,(R u65 Z65 65)⟩,⟨(R u84 Z1004 84),(R Z4963 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5583 u93 93) u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2560,Z6182,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z369 71),Z3754,Z7417,(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),Z5239,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5697 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2767,Z6390,Z2767,Z2767⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4240,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1388,Z5358,Z1388,Z1388⟩,⟨Z2083,(R Z5814 u120 120),Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6572,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z797 76),(R Z4551 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1606,Z5469,Z1606,Z1606⟩,⟨Z2346,Z5988,Z2346,Z2346⟩,⟨Z3325,Z6796,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3586,Z7073,(R u84 Z186 84)⟩,⟨(R u84 Z1020 84),Z5008,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u99 Z1848 99),(R Z5622 u120 120),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2620,Z6232,Z2620,Z2620⟩⟩,⟨⟨Z436,Z3801,Z7568,Z436⟩,⟨(R u84 Z1225 84),(R Z5289 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1972,(R Z5735 u120 120),Z1972,Z1972⟩,⟨Z2833,Z6432,Z2833,Z2833⟩⟩,⟨⟨(R Z649 u93 93),(R Z4316 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 Z1422 84),(R Z5400 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2177 108),Z5839,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3034 57),Z6654,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4640 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1654 u128 128),Z5494,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2407,Z6030,Z2407,Z2407⟩,⟨Z3380,Z6869,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3449,Z6903,(R u1 Z16 1)⟩,⟨(R u84 Z903 84),(R Z4707 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1723,(R Z5519 u93 93),Z1723,Z1723⟩,⟨Z2454,Z6094,Z2454,Z2454⟩⟩,⟨⟨Z292,Z3661,Z7217,Z292⟩,⟨Z1082,(R Z5050 u127 127),Z1082,Z1082⟩,⟨Z1885,(R Z5650 u120 120),Z1885,Z1885⟩,⟨Z2672,Z6300,Z2672,Z2672⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z3859,Z7742,(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5312 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5774,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u64 Z2887 64),Z6490,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z701,(R Z4408 u93 93),Z701,Z701⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5420 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5861 u120 120) u127 127),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u126 Z3205 126),Z6714,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,Z6947,(R u1 Z37 1)⟩,⟨(R u84 Z948 84),Z4933,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1761,(R Z5566 u93 93),Z1761,Z1761⟩,⟨(R u57 Z2521 57),Z6138,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z330 71),Z3710,Z7333,(R u71 Z330 71)⟩,⟨Z1126,Z5212,Z1126,Z1126⟩,⟨Z1919,(R Z5679 u127 127),Z1919,Z1919⟩,⟨(R u84 Z2712 84),Z6352,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4119 u127 127),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1364,Z5341,Z1364,Z1364⟩,⟨Z2058,Z5797,Z2058,Z2058⟩,⟨(R u121 Z2951 121),Z6536,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z774,(R Z4503 u120 120),Z774,Z774⟩,⟨(R Z1576 u15 15),Z5439,(R Z1576 u15 15),(R Z1576 u15 15)⟩,⟨Z2310,Z5962,Z2310,Z2310⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6764,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,Z7001,(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),(R Z4968 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1830,Z5587,Z1830,Z1830⟩,⟨(R Z2584 u58 58),Z6192,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z389 1),Z3775,Z7451,(R u1 Z389 1)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5245,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z1956,(R Z5701 u127 127),Z1956,Z1956⟩,⟨(R u126 Z2803 126),Z6398,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z605,(R Z4251 u127 127),Z605,Z605⟩,⟨Z1392,(R Z5379 u120 120),Z1392,Z1392⟩,⟨(R u121 Z2115 121),(R Z5820 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6594,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z801 76),Z4575,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1614,(R Z5478 u120 120),Z1614,Z1614⟩,⟨(R u126 Z2382 126),Z5996,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3337,Z6813,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3594,Z7108,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R Z5020 u127 127),Z1032,Z1032⟩,⟨(R u108 (R u99 Z1852 99) 108),(R Z5629 u120 120),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨(R u99 Z2642 99),Z6244,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R Z461 u12 12),Z3808,Z7588,(R Z461 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5295 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1976,Z5741,Z1976,Z1976⟩,⟨(R Z2848 u23 23),Z6444,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨Z653,Z4340,Z653,Z653⟩,⟨Z1427,Z5404,Z1427,Z1427⟩,⟨(R Z2212 u44 44),(R Z5844 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3058 121),Z6666,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4651,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1658 u128 128),(R Z5498 u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2418,Z6044,Z2418,Z2418⟩,⟨Z3386,Z6884,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,Z6919,(R u65 Z21 65)⟩,⟨Z908,(R Z4719 u127 127),Z908,Z908⟩,⟨Z1729,(R Z5535 u93 93),Z1729,Z1729⟩,⟨(R u64 Z2474 64),Z6104,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z296,Z3670,Z7262,Z296⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5055 u120 120) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1895,Z5656,Z1895,Z1895⟩,⟨Z2680,Z6312,Z2680,Z2680⟩⟩,⟨⟨(R u76 Z525 76),Z3866,Z7747,(R u76 Z525 76)⟩,⟨Z1337,Z5318,Z1337,Z1337⟩,⟨Z2036,Z5779,Z2036,Z2036⟩,⟨Z2897,Z6498,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4420 u93 93) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1541 126),(R Z5427 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2280 108),(R Z5865 u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3209 126),Z6718,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z6965,(R u1 Z41 1)⟩,⟨(R Z969 u67 67),Z4948,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1794 99),(R Z5570 u93 93),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u121 Z2538 121),Z6162,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3716,Z7353,(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z5218,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1923,Z5689,Z1923,Z1923⟩,⟨Z2735,Z6362,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z583 76),Z4212,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1375,Z5345,Z1375,Z1375⟩,⟨Z2071,(R Z5801 u127 127),Z2071,Z2071⟩,⟨(R u121 Z2955 121),Z6550,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),Z4515,(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1584,Z5444,Z1584,Z1584⟩,⟨(R (R Z2320 u46 46) u61 61),Z5972,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6780,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3569,Z7054,Z141⟩,⟨(R u84 Z1012 84),Z4979,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1839 u35 35) u44 44),Z5601,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨Z2598,Z6202,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z418 65),Z3782,Z7491,(R u65 Z418 65)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z5264,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z1961,(R Z5705 u120 120),Z1961,Z1961⟩,⟨(R u126 Z2816 126),Z6408,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z620 u15 15),Z4275,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1398,Z5384,Z1398,Z1398⟩,⟨(R u121 Z2125 121),(R Z5829 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),Z6606,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z811,Z4584,Z811,Z811⟩,⟨(R u64 Z1626 64),Z5483,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 Z2390 126),Z6010,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,Z6842,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3608,Z7132,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1047 u23 23),Z5027,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1857,(R Z5635 u120 120),Z1857,Z1857⟩,⟨(R u99 Z2649 99),Z6252,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨Z473,Z3823,Z7594,Z473⟩,⟨(R u57 Z1254 57),(R Z5300 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u7 Z1987 7),Z5748,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,Z6454,Z2863,Z2863⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4364,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u76 Z1432 76),Z5408,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u108 Z2222 108),(R Z5849 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3071,Z6680,Z3071,Z3071⟩⟩,⟨⟨Z873,(R Z4664 u120 120),Z873,Z873⟩,⟨(R u1 Z1669 1),(R Z5502 u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2428,Z6052,Z2428,Z2428⟩,⟨Z3413,Z6888,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3475,Z6932,(R u65 Z29 65)⟩,⟨Z932,(R (R Z4727 u120 120) u127 127),Z932,Z932⟩,⟨Z1743,(R Z5552 u93 93),Z1743,Z1743⟩,⟨(R u108 Z2491 108),Z6118,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),Z3679,Z7297,(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23)⟩,⟨Z1105,Z5202,Z1105,Z1105⟩,⟨Z1900,(R Z5662 u127 127),Z1900,Z1900⟩,⟨Z2694,Z6328,Z2694,Z2694⟩⟩,⟨⟨Z538,Z3881,Z7761,Z538⟩,⟨Z1343,Z5323,Z1343,Z1343⟩,⟨Z2044,(R Z5783 u120 120),Z2044,Z2044⟩,⟨(R u57 Z2940 57),Z6514,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4460 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1546 126),Z5431,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5869 u120 120),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u64 Z3221 64),Z6726,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,Z6982,(R u1 Z45 1)⟩,⟨(R u84 Z1000 84),Z4955,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u99 Z1805 99),(R (R Z5578 u93 93) u120 120),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u121 Z2547 121),Z6174,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3735,Z7360,(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),(R Z5222 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1931,Z5693,Z1931,Z1931⟩,⟨(R (R Z2744 u54 54) u61 61),Z6370,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4227,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1381,Z5350,Z1381,Z1381⟩,⟨(R Z2079 u120 120),(R Z5808 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2959 121),Z6562,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z788,Z4539,Z788,Z788⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5461 u120 120),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2336,Z5980,Z2336,Z2336⟩,⟨Z3320,Z6787,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z3581,Z7060,(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1016 84),Z4989,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1844 u44 44),(R Z5614 u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2610,Z6224,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z427 65),Z3789,Z7526,(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),Z5283,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1966,(R Z5714 u120 120),Z1966,Z1966⟩,⟨Z2826,Z6416,Z2826,Z2826⟩⟩,⟨⟨Z629,(R Z4303 u120 120),Z629,Z629⟩,⟨(R Z1416 u20 20),Z5393,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5834 u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z6620,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4612 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1637,Z5488,Z1637,Z1637⟩,⟨Z2396,Z6022,Z2396,Z2396⟩,⟨Z3373,Z6847,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z267,Z3613,Z7147,Z267⟩,⟨(R Z1071 u93 93),(R Z5039 u120 120),(R Z1071 u93 93),(R Z1071 u93 93)⟩,⟨(R u108 Z1862 108),(R Z5640 u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u99 Z2658 99),Z6272,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u76 Z480 76),Z3830,Z7633,(R u76 Z480 76)⟩,⟨(R u121 Z1276 121),(R Z5304 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2007 71),Z5754,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2874 u120 120),Z6464,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z684,(R Z4375 u93 93),Z684,Z684⟩,⟨(R u76 Z1436 76),(R Z5412 u120 120),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u99 Z2230 99),Z5853,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u108 Z3117 108),Z6688,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z885 u20 20),(R Z4672 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5506 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2438,Z6064,Z2438,Z2438⟩,⟨Z3425,Z6892,Z3425,Z3425⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44681 ok44681)
