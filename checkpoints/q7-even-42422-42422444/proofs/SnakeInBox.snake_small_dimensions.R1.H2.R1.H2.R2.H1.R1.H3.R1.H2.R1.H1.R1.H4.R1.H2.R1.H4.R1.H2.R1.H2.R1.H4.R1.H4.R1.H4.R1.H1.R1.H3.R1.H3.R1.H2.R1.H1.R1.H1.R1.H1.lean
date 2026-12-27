import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s38196 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 738667311682322444) (lf 90117)) (node (lf 1297089471455674384) (lf 8855274910680699322396) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 46734412161093) (lf 900819989488533558) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338137) (lf 16442818572) (lf 6510338137) (lf 6510338137))) (node (node (lf 614411) (lf 3457387) (lf 972858890352525332) (lf 614411)) (node (lf 837765199679471754) (lf 136351522422836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 972888033719779464) (lf 9150666026733141884986) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030076604459) (lf 137999715434528) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812127763) (lf 819749699509993516) (lf 11811553312) (lf 1812127763)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 8265105231896812109908) (lf 14698602707) (lf 14698602707)) (node (lf 2007253) (lf 1130511270958104632) (lf 2007253) (lf 2007253))) (node (node (lf 118759605043336) (lf 119856096428122) (lf 7305766433879904206896) (lf 118759605043336)) (node (lf 16711622837) (lf 1080958477025542188) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930391) (lf 9150621011627589025888) (lf 136904298930391) (lf 136904298930391)) (node (lf 3285391) (lf 9127067656) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 3522875) (lf 882782499758440460) (lf 1204359)) (node (lf 1351717) (lf 9150539909450900865052) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 981884782781349942) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 1103486372243030036) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293082253) (lf 3539321) (lf 8781478923887937257494) (lf 95118293082253)) (node (lf 97318390243469) (lf 123157785346106) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410282221763) (lf 9150548940839411433544) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929871) (lf 1130504672546062372) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10537312403) (lf 98965107228724) (lf 792723701350400036) (lf 10537312403)) (node (lf 1387139475112755220) (lf 7822230229749414133804) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510599237829) (lf 1035944470984310868) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781975) (lf 138001863475268) (lf 16577781975) (lf 16577781975))) (node (node (lf 120409073901723) (lf 126452897923174) (lf 12348883000) (lf 120409073901723)) (node (lf 1548475) (lf 900818889976905780) (lf 1548475) (lf 1548475)) (node (lf 52232909905947) (lf 1117019159479009382) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 118756383326216) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3375437) (lf 6789095454835348815892) (lf 2483134469)) (node (lf 1026919682631049348) (lf 1026906485403975708) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98531217821732469624815622) (lf 9150485882748046737466) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 137998775877654) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647199) (lf 900805696709787676) (lf 828746997589868570) (lf 647199)) (node (lf 3154468903) (lf 116561923440716) (lf 3154468903) (lf 3154468903)) (node (lf 121509793800333) (lf 1080973869248757832) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913457) (lf 1130504672680280102) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230220957683957892) (lf 1008908580441292858) (lf 828753597881057318) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 9150485875051465343020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 8855464093750886432854) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905573990584) (lf 16443490398) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 121506572230805) (lf 119857237147676) (lf 122058944790596) (lf 121506572230805)) (node (lf 11732696719070832476190) (lf 8265123228703135580212) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9224371956382669815962) (lf 1103473177297993736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277083) (lf 5682272791614206427148) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3473755) (lf 81370840039444) (lf 319495)) (node (lf 58827026571307) (lf 125355869110316) (lf 58827026571307) (lf 58827026571307)) (node (lf 8486466157489704943750) (lf 8486484160886587736122) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720846502) (lf 134700509429786) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695919) (lf 14228185172) (lf 93468823470106) (lf 1695919)) (node (lf 8781505959783715651750) (lf 123159664394326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972619) (lf 8412724216084984234060) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 1130512369530224682) (lf 2007267) (lf 2007267))) (node (node (lf 7896026205551422750854) (lf 981896878281670732) (lf 7010591503803715354666) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 9150566939844758159404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1035947768177016922) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 6124949611188743929864) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112411) (lf 6862999529118679597084) (lf 14496366680) (lf 4228112411)) (node (lf 12617973936) (lf 1035926878798266420) (lf 12617973936) (lf 12617973936)) (node (lf 69825498701911) (lf 1130534357481406472) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 738667307118886924) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548871) (lf 3359031) (lf 7453250294686092181516) (lf 548871)) (node (lf 2885984291) (lf 8855337961075482624028) (lf 2885984291) (lf 2885984291)) (node (lf 112713432342723) (lf 9150503894947532996662) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709958095064) (lf 1130534357749841932) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1663115) (lf 3482023) (lf 8191048005539336503318) (lf 1663115)) (node (lf 24741897609229) (lf 117659958689846) (lf 24741897609229) (lf 24741897609229)) (node (lf 118760746287240) (lf 8486421118188385828936) (lf 118760746287240) (lf 118760746287240)) (node (lf 1630361895557480490) (lf 138001057775648) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161191059) (lf 94567328989228) (lf 13153894432) (lf 14161191059)) (node (lf 12148170915) (lf 15435907174) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 8265123246295321624660) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 134702523285560) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 1026943867054456839) (lf 118759067680816) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 8412535051706494795828) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711885015) (lf 123153758896224) (lf 16711885015) (lf 16711885015)) (node (lf 3178761) (lf 93467615510536) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3350935) (lf 111060070252556) (lf 1335435)) (node (lf 99517413499043) (lf 963856090620674076) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172896167502018) (lf 9150593966940080570422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 1103490770289606676) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 3359103) (lf 8781505945485701529622) (lf 112710479093893)) (node (lf 130303739076749) (lf 12483280954) (lf 130303739076749) (lf 130303739076749)) (node (lf 981896882577490058) (lf 8412724213885960978504) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438324327) (lf 1130512369127571492) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117108525670547) (lf 954863185889493046) (lf 107763145932836) (lf 117108525670547)) (node (lf 103915996881045) (lf 9150395803058917769260) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 1080980467258097748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 16845946950) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539944263818) (lf 1117024658312331376) (lf 8781650079365475319864) (lf 8043618172539944263818)) (node (lf 1548469) (lf 8486421107193269551156) (lf 1548469) (lf 1548469)) (node (lf 1558297154224209946) (lf 1117019159881777254) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195157) (lf 8781623031379431981064) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3539277) (lf 84672327663636) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 1116978477548781596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497987) (lf 918836585679126586) (lf 118210990497987) (lf 118210990497987)) (node (lf 61029942616103) (lf 1130500273559961622) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187975) (lf 85771235967004) (lf 10335027226) (lf 1187975)) (node (lf 7449468967) (lf 131955086458956) (lf 7449468967) (lf 7449468967)) (node (lf 1062962225558880396) (lf 1080973870188331080) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507124990128) (lf 1130514568285077542) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10256632915856606773254) (lf 1116994971498381370) (lf 107763280150566) (lf 10256632915856606773254)) (node (lf 105015777091735) (lf 8486421102795223040044) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415303) (lf 1117010363385987158) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056413) (lf 16443621486) (lf 2056413) (lf 2056413))) (node (node (lf 846763051944411276) (lf 10469851164) (lf 909835983359918150) (lf 846763051944411276)) (node (lf 12819325087) (lf 8412724202890844700724) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 1130500272620437512) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 82472767504396) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1368199) (lf 3375461) (lf 90169885884436) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 136350985551916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 40136939708425) (lf 981886981804605498) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 1130496975293464602) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731789) (lf 14630871130) (lf 828747000811290650) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 123159932829786) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040845519) (lf 9150593979034708475980) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 1130525563669954602) (lf 2023651) (lf 2023651))) (node (node (lf 12416376969) (lf 963886877818667092) (lf 828755796904312874) (lf 12416376969)) (node (lf 66524279136309) (lf 8855446056262632734764) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348809) (lf 1117012562409242714) (lf 53332287348809) (lf 53332287348809)) (node (lf 1040481) (lf 666607513789169672) (lf 1040481) (lf 1040481))) (node (node (lf 6375858207) (lf 8264952078723155656732) (lf 1071975465952804952) (lf 6375858207)) (node (lf 5033746499) (lf 1080962875072053300) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195727) (lf 1103466580496564236) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260715) (lf 855760899175350284) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548883) (lf 3227961) (lf 96766418878476) (lf 548883)) (node (lf 12013838499) (lf 8265060165114212745244) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 954863185017077814) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101296856) (lf 137998641659924) (lf 15101296856) (lf 15101296856))) (node (node (lf 42333143932933) (lf 3473779) (lf 1071939182068498454) (lf 42333143932933)) (node (lf 1351104630041640972) (lf 126456051843126) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979639883) (lf 8265096218100487585864) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177901) (lf 138002265882656) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013756563) (lf 918833289358835764) (lf 13556596768) (lf 12013756563)) (node (lf 12282388627) (lf 16107044970) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 8412724220483030745172) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 1130514569895690302) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590831888008332066826) (lf 1080987063388209159) (lf 8781505964177399201848) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 8264979113515059462196) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 1035953265735155812) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 8781478916191355863048) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3227975) (lf 9396092940) (lf 1597603)) (node (lf 125906229502117) (lf 8412724189696705167388) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 1035927978309894198) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727339044) (lf 16845537300) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 7526974222789667537028) (lf 3473791) (lf 8191246163922941165590) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 119860189937736) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 182524098199564) (lf 1008916276150272072) (lf 182524098199564) (lf 182524098199564)) (node (lf 132507192058063) (lf 1103500666968145956) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295474325) (lf 1008906381418037302) (lf 108862657576996) (lf 14295474325)) (node (lf 9002857885867424645268) (lf 9150404810258172526636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 981902373625217110) (lf 1761367) (lf 1761367)) (node (lf 8120901689) (lf 16443326538) (lf 8120901689) (lf 8120901689))) (node (node (lf 18143888236565) (lf 94568469331996) (lf 118760007204926) (lf 18143888236565)) (node (lf 12685058205) (lf 8265096207105371308084) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439179) (lf 1117024657439916144) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211543) (lf 6789068428839538032652) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 765693303332274196) (lf 13221601413)) (node (lf 127005875298467) (lf 1116978477951549468) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023060679) (lf 9150539925943575281722) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214755541699262988326) (lf 1130512368188047382) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302667) (lf 12080734260) (lf 6493992588950267789338) (lf 1302667)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 954875279644983372) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1130522264866586662) (lf 974931) (lf 974931))) (node (node (lf 84023517546408279781031942) (lf 981894679258415176) (lf 909818391173873702) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 9150539918246993887276) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 1117010363788755030) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007229) (lf 1103512765085892696) (lf 2007229) (lf 2007229))) (node (node (lf 8117414155484147122316) (lf 8043555121041219354652) (lf 13288407110) (lf 8117414155484147122316)) (node (lf 12819341497) (lf 9150593965840568942644) (lf 12819341497) (lf 12819341497)) (node (lf 14832804045) (lf 1130511267736879112) (lf 14832804045) (lf 14832804045)) (node (lf 3244321) (lf 6272586616372495335436) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740205138888510980100) (lf 3506533) (lf 792714905257377812) (lf 9740205138888510980100)) (node (lf 96218878664867) (lf 112162266251316) (lf 96218878664867) (lf 96218878664867)) (node (lf 57730333745221) (lf 9150611983537613340730) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642343) (lf 1130511268944838682) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 15435874315) (lf 111061009776666) (lf 3288604689)) (node (lf 16174686383) (lf 136354072559706) (lf 16174686383) (lf 16174686383)) (node (lf 6107603027) (lf 9150611993433217990732) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 1130514568956166192) (lf 2056403) (lf 2056403))) (node (node (lf 14563844233) (lf 981902375571374166) (lf 7453367404769078444074) (lf 14563844233)) (node (lf 12416639157) (lf 9150611975841031946284) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769429) (lf 1117012562812010586) (lf 66526963769429) (lf 66526963769429)) (node (lf 1729451534196801632) (lf 6272568599774962565128) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 12819095703) (lf 9150395794262824747036) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 8043618185729653817398) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099727) (lf 1130493675819008012) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522861) (lf 972854491231813644) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 8781478918390379118604) (lf 1138821)) (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 112713432342661) (lf 8265123229802647207990) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778806339) (lf 1130494775867523092) (lf 6778806339) (lf 6778806339))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 7453250300183650320406) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 12214845494) (lf 130304007577771) (lf 130304007577771)) (node (lf 99740291233317385855918090) (lf 954873080621727816) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080994217999302828) (lf 138004682096672) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 46732801122323) (lf 1026919680147488820) (lf 118754235842592) (lf 46732801122323)) (node (lf 29140480991253) (lf 16107159664) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531272257522401300) (lf 9150593983432754987092) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986667575) (lf 1130534361105285182) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194837147) (lf 1117015862219309152) (lf 8191246182614638837816) (lf 120407194837147)) (node (lf 9224227824150620029082) (lf 7822320306140008218676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711950553) (lf 125352782151780) (lf 16711950553) (lf 16711950553)) (node (lf 3260685) (lf 7969885227341442498568) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 82473304375316) (lf 1409359877)) (node (lf 1026919682631049378) (lf 1008892086894460956) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 47834058006599) (lf 9150666024534118629430) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497435301) (lf 134700107366420) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 253969) (lf 774704907143184412) (lf 10067181590) (lf 253969)) (node (lf 3288719403) (lf 13422641224) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871749) (lf 1035937872572366920) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317645164718) (lf 1130534359360454692) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516339626117) (lf 100064887291958) (lf 7010528451209908797478) (lf 99516339626117)) (node (lf 34638441930775) (lf 9150422824656682041388) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641470535) (lf 1008923971389489238) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905708437720) (lf 138002266128458) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1279039888305635348) (lf 109961632350236) (lf 8781650082664010203198) (lf 1279039888305635348)) (node (lf 69823216705591) (lf 954862085505450036) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675210) (lf 1130485978969063432) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326231) (lf 81373255860236) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 891794094777696276) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 116559775957036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7896134315035445444742) (lf 963872581952913466) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805726941383) (lf 1130525562327777302) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433735) (lf 12483354682) (lf 6494019610548032061466) (lf 1433735)) (node (lf 16040452267) (lf 131955623329876) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 963882478899740748) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 1130500274902138922) (lf 679987) (lf 679987))) (node (node (lf 14429708439) (lf 1117002667811340360) (lf 972868785957175334) (lf 14429708439)) (node (lf 135801968320663) (lf 9150548925446248644652) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 9150593986731289870426) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1126034063100707004) (lf 5460866824533992112136) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 2214846487) (lf 774704904928591900) (lf 13556842570) (lf 2214846487)) (node (lf 104466222612656) (lf 9150611980239078457396) (lf 104466222612656) (lf 104466222612656)) (node (lf 1826911) (lf 16845438984) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 7231817308207136849932) (lf 3309861) (lf 3309861)))) (node (node (node (lf 900799099506311300) (lf 3342697) (lf 111060607123476) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 125356405981236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502125765) (lf 1035930177333149754) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454227529) (lf 1130522264061280282) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 96766755176584) (lf 16644104312) (lf 1071941381092343834) (lf 96766755176584)) (node (lf 16174686353) (lf 15033253984) (lf 16174686353) (lf 16174686353)) (node (lf 14430150867) (lf 112158642618444) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 1130525564072607792) (lf 1728691) (lf 1728691))) (node (node (lf 118757323341960) (lf 117656804900950) (lf 118758665027626) (lf 118757323341960)) (node (lf 16711622839) (lf 1035922480751755308) (lf 16711622839) (lf 16711622839)) (node (lf 119311441764553) (lf 9150612004428334268512) (lf 119311441764553) (lf 119311441764553)) (node (lf 3219847) (lf 693629111553441800) (lf 3219847) (lf 3219847))) (node (node (lf 1297054836638056464) (lf 8855256896282189807644) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14161633475) (lf 9150422830154240180278) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708908190) (lf 1130507969470382092) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260721) (lf 7231862344203410636812) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 8781388846397831544844) (lf 155653)) (node (lf 1297089471455658000) (lf 9150422815860589019164) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 55530505183301) (lf 8265060179407863906358) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018337) (lf 16845471756) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155211) (lf 3506539) (lf 693636808134836246) (lf 1155211)) (node (lf 1417261) (lf 12080627764) (lf 1417261) (lf 1417261)) (node (lf 110514207752328) (lf 1080966173606936634) (lf 110514207752328) (lf 110514207752328)) (node (lf 1630363545429098570) (lf 137999849668640) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10134659219) (lf 900814492802809900) (lf 999900278654697504) (lf 10134659219)) (node (lf 3959873587) (lf 131956697071716) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 963886875604074580) (lf 14430134467) (lf 14430134467)) (node (lf 2007221) (lf 16845832248) (lf 2007221) (lf 2007221))) (node (node (lf 1269787) (lf 1080983766665396314) (lf 104465416306736) (lf 1269787)) (node (lf 2039993) (lf 1116987274044571692) (lf 2039993) (lf 2039993)) (node (lf 15101272279) (lf 1035951068054077536) (lf 15101272279) (lf 15101272279)) (node (lf 3318163) (lf 74773770272776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3211583) (lf 8781532961585907662860) (lf 1335431)) (node (lf 55528894341157) (lf 954848891365916700) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 8412724203990356328502) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 1130507970007253012) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479126669) (lf 3187075) (lf 104463671476246) (lf 112710479126669)) (node (lf 130304007577765) (lf 126456320278586) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043708269824413548682) (lf 963880279876485192) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929839) (lf 1130507971080994852) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12147925139) (lf 837769590141796359) (lf 7231952429390097743908) (lf 12147925139)) (node (lf 101716973740197) (lf 8264952087519248678956) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 1117009263874359380) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 1130534361507938372) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073868947) (lf 131950724382826) (lf 130854232637496) (lf 120409073868947)) (node (lf 12685107381) (lf 7822338320538517733428) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 126452293779558) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 122054918258696) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630683653) (lf 3440973) (lf 7010456383720266088468) (lf 4630683653)) (node (lf 1368103) (lf 1035913683316555804) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 900822188511789114) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099008066820014244) (lf 1130493676490096662) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 647215) (lf 918820095219302428) (lf 855768595756744730) (lf 647215)) (node (lf 4228243499) (lf 123158993305676) (lf 4228243499) (lf 4228243499)) (node (lf 130305886822541) (lf 1117002666804592712) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192107185) (lf 1130507971215212582) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 102263910383674) (lf 8191210143922015158310) (lf 1237015)) (node (lf 101717107957927) (lf 900814491930394668) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 1026938371241181270) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056411) (lf 16846143582) (lf 2056411) (lf 2056411))) (node (node (lf 103914386186381) (lf 123155772080156) (lf 13154189380) (lf 103914386186381)) (node (lf 11732696719070564040734) (lf 8486484157588052852788) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101305051) (lf 1130494775062216712) (lf 15101305051) (lf 15101305051)) (node (lf 3293467) (lf 675616912067182604) (lf 3293467) (lf 3293467)))) (node (node (node (lf 581639) (lf 3490139) (lf 1071938082556870676) (lf 581639)) (node (lf 58827831877675) (lf 126455380754476) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646665) (lf 981886980462428218) (lf 1646665) (lf 1646665)) (node (lf 1071983720075411622) (lf 137999044313114) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7600842271574581133446) (lf 14228217940) (lf 7969759136447480545306) (lf 7600842271574581133446)) (node (lf 1450033) (lf 131955757547606) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 8486511192379956658252) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 1130514568553513002) (lf 2007251) (lf 2007251))) (node (node (lf 10134659209) (lf 1008918476045942860) (lf 7231952432688632627242) (lf 10134659209)) (node (lf 9076653869361651826838) (lf 981879285223211052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 8855473103149164445786) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884494345342271550) (lf 76974940848136) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6375596059) (lf 7527082315773431414812) (lf 130856380121176) (lf 6375596059)) (node (lf 1597507) (lf 1116991671688314932) (lf 1597507) (lf 1597507)) (node (lf 52232909938767) (lf 1103463281961631756) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162411) (lf 747674506507845644) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 93467883945996) (lf 155659)) (node (lf 2886000675) (lf 9150485866255372320796) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853827) (lf 918834387998048310) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709958095064) (lf 1130485979774369812) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1155085) (lf 3359091) (lf 8781343815899115896854) (lf 1155085)) (node (lf 26941055082509) (lf 119858981978166) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 9150503904843137646664) (lf 1663051) (lf 1663051)) (node (lf 13355938164155175485482) (lf 138001460477984) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 107759119400992) (lf 10403111059)) (node (lf 12148170899) (lf 131956831289446) (lf 12148170899) (lf 12148170899)) (node (lf 8043744303020015894674) (lf 8855419056655101018196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 1130534360702631992) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738740763) (lf 1026943869403299936) (lf 11812012080) (lf 50031738740763)) (node (lf 1414164371814629402) (lf 8486322028001467220020) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709622493385) (lf 9150666047623862812768) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211529) (lf 765686710423339016) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3547567) (lf 7969903243938975268876) (lf 1597579)) (node (lf 125905692565667) (lf 8486484144393913319452) (lf 125905692565667) (lf 125905692565667)) (node (lf 7822338331541218279556) (lf 1008906380545622070) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139264581) (lf 1130512368053829652) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 112711552835717) (lf 3383707) (lf 107762206408726) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 112163608428616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 981897982089117834) (lf 1008916274808094792) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076833871) (lf 1130514568150859812) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 117110136283283) (lf 963870385144250422) (lf 8191237164420267802660) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 810742499382820908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9002984002601856041108) (lf 1117009264277127252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147481) (lf 1103500669249847366) (lf 8121147481) (lf 8121147481))) (node (node (lf 8043618171440365453450) (lf 131950724497520) (lf 1071957873766760504) (lf 8043618171440365453450)) (node (lf 1548461) (lf 918833287144243252) (lf 1548461) (lf 1548461)) (node (lf 1558295504352788506) (lf 1117024657037197418) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227925) (lf 999873891047030792) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 7969687075554907602964) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 85770363551772) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127007083520195) (lf 9150503897146556252218) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273252903) (lf 1130504671606538262) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302673) (lf 1116978478823964700) (lf 972862187813208090) (lf 1302673)) (node (lf 7449600047) (lf 136353133035596) (lf 7449600047) (lf 7449600047)) (node (lf 1062970472097464460) (lf 1117002667207360584) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175186096) (lf 16443031590) (lf 16175186096) (lf 16175186096))) (node (node (lf 10256777031044682629126) (lf 102263910547514) (lf 7453376409769309945894) (lf 10256777031044682629126)) (node (lf 135802102669479) (lf 9150503889449974857772) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 117656200757334) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056381) (lf 16846274670) (lf 2056381) (lf 2056381))) (node (node (lf 990878240020267148) (lf 131951865233436) (lf 8781560015069509140550) (lf 990878240020267148)) (node (lf 12819292335) (lf 8486511179185817124916) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 1130504670667014152) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 675616916899020812) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1630343) (lf 3391845) (lf 93468420816916) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 11543756844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745223) (lf 8855446063959214129210) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243941) (lf 1130500273828397082) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 15033491552) (lf 107762474844186) (lf 3288473613)) (node (lf 1369155862660497424) (lf 126458467762266) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1071978770998051014) (lf 1008918475173527628) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023635) (lf 1130534359763107882) (lf 2023635) (lf 2023635))) (node (node (lf 14563860617) (lf 1008922874092453972) (lf 7453340383171314171946) (lf 14563860617)) (node (lf 171527639580724) (lf 9150593961442522431532) (lf 171527639580724) (lf 171527639580724)) (node (lf 66526963769431) (lf 119855224012890) (lf 66526963769431) (lf 66526963769431)) (node (lf 991345) (lf 81372987424776) (lf 991345) (lf 991345))) (node (node (lf 10671579287) (lf 8412526031313100505116) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 1116991672091082804) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195679) (lf 1130488178260787212) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 882782497342226444) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548899) (lf 3277113) (lf 8191147079233580695564) (lf 548899)) (node (lf 15235063971) (lf 8412634117704157593628) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 8043744286519220420662) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 1103472078591655956) (lf 1859683) (lf 1859683))) (node (node (lf 42334217805837) (lf 3506547) (lf 7231862349700968775702) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 12214681654) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 58829979607107) (lf 954873079279550536) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676941) (lf 2007072) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161240211) (lf 954862086109429812) (lf 14496235552) (lf 14161240211)) (node (lf 12550824099) (lf 16643981418) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522516036) (lf 8486511196778003169364) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800631) (lf 16443228222) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590957989897477251082) (lf 1080987064931844192) (lf 107764488110136) (lf 85232590957989897477251082)) (node (lf 105015911211163) (lf 9150422829054728552500) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 9150621013826612281444) (lf 16711885013) (lf 16711885013)) (node (lf 3178765) (lf 107761266884616) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 972854492306014220) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 1008892085552283676) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167501956) (lf 1080963973644107830) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603336999258325028) (lf 1103500665894404116) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046280383705464964) (lf 3178881) (lf 111060741341206) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 123158724870216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1495237412451287052) (lf 1026930673317609544) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058031) (lf 1103503965503078436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147925125) (lf 100064887128118) (lf 8191264186018032074788) (lf 12147925125)) (node (lf 1499191) (lf 819749698637578284) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 9150566962934502342742) (lf 52232775721031) (lf 52232775721031)) (node (lf 66527500640313) (lf 16845979722) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143888236557) (lf 98966515908636) (lf 12751536190) (lf 18143888236557)) (node (lf 12684992669) (lf 8412670159695316156468) (lf 12684992669) (lf 12684992669)) (node (lf 121510733373595) (lf 1130480481410842632) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227927) (lf 7010429357724455305228) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 828743699054985236) (lf 11074183301)) (node (lf 127005875364007) (lf 98967589650476) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211393151171) (lf 954865384040333370) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143526599) (lf 1130514567211335702) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433739) (lf 12214919222) (lf 6272640667264605274138) (lf 1433739)) (node (lf 16040468655) (lf 125358553464916) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 8265105227498765598796) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 1130525563401519142) (lf 974899) (lf 974899))) (node (node (lf 12282159251) (lf 1008916276754251848) (lf 8781559997477323096102) (lf 12282159251)) (node (lf 105015642742935) (lf 954857687458938924) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 8412724223781565628506) (lf 135804653068439) (lf 135804653068439)) (node (lf 1941725) (lf 134705073422430) (lf 1941725) (lf 1941725))) (node (node (lf 990895282651824268) (lf 8264916049926136627228) (lf 130855172161606) (lf 990895282651824268)) (node (lf 12819341489) (lf 1008905281033994292) (lf 12819341489) (lf 12819341489)) (node (lf 14832803997) (lf 1130512367248523272) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 6493947545257412608012) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205138888510980100) (lf 3539301) (lf 101165002326036) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 117659824472116) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166948361) (lf 1035930175990972474) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243913) (lf 1130512368456482842) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9731940489) (lf 15436177510) (lf 118757591285786) (lf 9731940489)) (node (lf 11879686289) (lf 14630764634) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1026932873683042380) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 16443113520) (lf 2056371) (lf 2056371))) (node (node (lf 14564139157) (lf 1008923973335646294) (lf 8781532978078582079530) (lf 14564139157)) (node (lf 12416639157) (lf 1026915281496997932) (lf 12416639157) (lf 12416639157)) (node (lf 66526426865737) (lf 8486529217773582450784) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 7305586267904576503816) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 810733703289798684) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 8486340043499488362550) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926708973774) (lf 1130494775330652172) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178801) (lf 1071933684510359564) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 104463000387596) (lf 1204357)) (node (lf 12013887651) (lf 918820094346887196) (lf 12013887651) (lf 12013887651)) (node (lf 125908377215173) (lf 8486484158687564480566) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181492323) (lf 1130496974890811412) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000834017453136398098442) (lf 3408249) (lf 93468555034646) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 109963645616186) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385788735498) (lf 8265105225299742343240) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1130494776941264932) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 98965107064884) (lf 130849266532384) (lf 46732801187861)) (node (lf 1387139475112869924) (lf 16644030584) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311307530437) (lf 1008922873220038740) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 16443277380) (lf 16712130791) (lf 16712130791))) (node (node (lf 102814874558611) (lf 123154363039840) (lf 8781541992974418231352) (lf 102814874558611)) (node (lf 9224227824150619963546) (lf 8412616116499787612212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885001) (lf 9150666049822886068324) (lf 16711885001) (lf 16711885001)) (node (lf 3293453) (lf 891787499989942280) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 675621314945531924) (lf 2483101701)) (node (lf 1026915284114751620) (lf 1026906484061798428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687899719) (lf 1080963974583681078) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820260036) (lf 137998642249748) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 385041) (lf 819740903148535836) (lf 972859989864153110) (lf 385041)) (node (lf 3288719399) (lf 131954818023496) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 8855473093253559795784) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436039342) (lf 1130496976098770982) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 117108525670533) (lf 900822189384204346) (lf 7453250308979743342630) (lf 117108525670533)) (node (lf 31339772698647) (lf 837764097147093036) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 8855446079352376918102) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437688) (lf 1130534361910591562) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1279038238836817932) (lf 112160655638556) (lf 108864805060676) (lf 1279038238836817932)) (node (lf 69823216705583) (lf 8265105214304626065460) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956933029675162) (lf 1130488177992351752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162395) (lf 7969660049559096819724) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3359067) (lf 9932374036) (lf 1105927)) (node (lf 1035927981531652230) (lf 117659287601196) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486430125394151096454) (lf 9150548933142830039098) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941351) (lf 134700241584150) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 12483387450) (lf 6789167515727921758234) (lf 1695879)) (node (lf 12819226791) (lf 136353669906516) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 8265123241897275113548) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 1130504672948715562) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14429905047) (lf 1117002668079775816) (lf 1071947978162110502) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 963864886713696300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 1008926171754922074) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523735135) (lf 5534653800828964536328) (lf 8523735135) (lf 8523735135))) (node (node (lf 4228128799) (lf 9150359765465805717532) (lf 972888577166475338) (lf 4228128799)) (node (lf 12752224440) (lf 1026919679543509044) (lf 12752224440) (lf 12752224440)) (node (lf 53332690034775) (lf 1130522262853320712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 7305604284502109274124) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106507) (lf 3359083) (lf 118757188632596) (lf 106507)) (node (lf 783720904639398026) (lf 126455917625396) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 110514274869385) (lf 1080966172667363386) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500738633) (lf 1130525562596212762) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1204243) (lf 16644137080) (lf 765702099425329184) (lf 1204243)) (node (lf 1080961229026328720) (lf 131956428636256) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698586323) (lf 9150666036628746534988) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 134701986414640) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118759605059732) (lf 117657073336406) (lf 11409358890) (lf 118759605059732)) (node (lf 16711622839) (lf 1116987273641803820) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043093) (lf 1026943868799320160) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227907) (lf 6272586614173472079880) (lf 3227907) (lf 3227907))) (node (node (lf 10625756950164884652048) (lf 9150404801462079504412) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 837769594705231926) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926440472734) (lf 1130511268005314572) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309873) (lf 90169349013516) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 6789167508031340363788) (lf 286725)) (node (lf 1335331) (lf 837755301054070812) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 8412634131997808754742) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338081) (lf 1103503963892465676) (lf 6510338081) (lf 6510338081))) (node (node (lf 1269899) (lf 3539307) (lf 7010456384819777716246) (lf 1269899)) (node (lf 26941055131685) (lf 102266795671606) (lf 26941055131685) (lf 26941055131685)) (node (lf 972888033719779464) (lf 1116994970625966138) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1630363545429098538) (lf 138000118136864) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10403094675) (lf 981879282806915079) (lf 1071957873766367264) (lf 10403094675)) (node (lf 12282405043) (lf 136354743648356) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 9150548947436481200212) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 1130522266074546232) (lf 2023543) (lf 2023543))) (node (node (lf 32437539397651) (lf 119855828156506) (lf 882802290967740464) (lf 32437539397651)) (node (lf 1531963) (lf 7527091336166825705524) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 1080987063388291168) (lf 136903762043081) (lf 136903762043081)) (node (lf 3416479) (lf 91268592222216) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3244351) (lf 108861046964236) (lf 1597575)) (node (lf 10773348923200854310916) (lf 8855401011470265925660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311429) (lf 1008906379203444790) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 1103489670777962516) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 3219847) (lf 8191210135125922136086) (lf 112711552868493)) (node (lf 130304007577741) (lf 12483117114) (lf 130304007577741) (lf 130304007577741)) (node (lf 927853687049044106) (lf 9150566955237920948296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826572574823) (lf 1103489671851704356) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14295408787) (lf 837769595577647158) (lf 7305793448880598712356) (lf 14295408787)) (node (lf 99517816152213) (lf 8412526040109193527340) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 116556689129556) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 1130514570432561222) (lf 16577650871) (lf 16577650871))) (node (node (lf 6862900449933387776138) (lf 136348770959466) (lf 972878681561825336) (lf 6862900449933387776138)) (node (lf 12685107373) (lf 8265060178308352278580) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224275530) (lf 9150666050922397696102) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293455) (lf 9127657480) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 7231817312605183361044) (lf 9463472261)) (node (lf 30239724199971) (lf 8855473069064303984668) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821735768159698950) (lf 7896125300132025040954) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1130494776001740822) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 981870490002604060) (lf 882790193923620890) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 125358016593996) (lf 7449468971) (lf 7449468971)) (node (lf 1062970472097464516) (lf 109959619362888) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175186156) (lf 1130511269750145062) (lf 16175186156) (lf 16175186156))) (node (node (lf 47832446984211) (lf 1080966174479351866) (lf 855775195645329446) (lf 47832446984211)) (node (lf 101717107957911) (lf 8265060173910305767468) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653084887) (lf 9150621006130030886998) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056379) (lf 2007144) (lf 2056379) (lf 2056379))) (node (node (lf 121506572230797) (lf 125354795368476) (lf 130855037943876) (lf 121506572230797)) (node (lf 12819325111) (lf 9150566944242804670516) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 1130496974085505032) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 6051207673089068548108) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122439) (lf 3318163) (lf 7231862348601457147924) (lf 1122439)) (node (lf 58827831894059) (lf 11543593004) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933166964805) (lf 8855419042361449857082) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108012517094375590) (lf 1130493676758532122) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187857) (lf 14362402902) (lf 8191120065332397817882) (lf 1187857)) (node (lf 1369121227842879504) (lf 136353804124246) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14966972615) (lf 1008918473831350348) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 16845717546) (lf 2007219) (lf 2007219))) (node (node (lf 12416376981) (lf 1117004867103031372) (lf 101166478721066) (lf 12416376981)) (node (lf 9076653868811560468630) (lf 8412724198492798189612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 1035947769519194202) (lf 48934106603593) (lf 48934106603593)) (node (lf 1040505) (lf 630578721601978376) (lf 1040505) (lf 1040505))) (node (node (lf 4228112407) (lf 7822230220953321111580) (lf 14899019870) (lf 4228112407)) (node (lf 4765294659) (lf 98964503085108) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451415) (lf 1130484879725854732) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 765688905285763084) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286731) (lf 3178809) (lf 7969759128750899150860) (lf 286731)) (node (lf 11208532131) (lf 900805695837372444) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 8265096208204882935862) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101313244) (lf 1103466581033435156) (lf 15101313244) (lf 15101313244))) (node (node (lf 24740152582149) (lf 3391859) (lf 855766396733489174) (lf 24740152582149)) (node (lf 1351106279510458404) (lf 123157516910646) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 50032947060803) (lf 918844283602698312) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177957) (lf 138001863180320) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013723795) (lf 94566456066059) (lf 13288128544) (lf 12013723795)) (node (lf 12550856883) (lf 136354877866086) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 9150566961834990714964) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 1130511271360757822) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738707987) (lf 1035951068658057312) (lf 8191210153817619808312) (lf 50031738707987)) (node (lf 1414162721943142426) (lf 9150404814656219037748) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101272277) (lf 1080987064327864416) (lf 15101272277) (lf 15101272277)) (node (lf 3227913) (lf 96766150443016) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3162439) (lf 118756651761676) (lf 1335443)) (node (lf 125906229436579) (lf 9150566931048665137180) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 1026920779055136822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 1130514567077117972) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552966797) (lf 3408255) (lf 882787997316579350) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 116561655005256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 8855446071655795523656) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 16443015204) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10537312389) (lf 981884783653765174) (lf 882795693897973796) (lf 10537312389)) (node (lf 9002857885867424759956) (lf 8043600165833586163756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 8265123247394833252438) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121032793) (lf 1130525565549002822) (lf 8121032793) (lf 8121032793))) (node (node (lf 8043618172539877081226) (lf 136348502573176) (lf 108864402407486) (lf 8043618172539877081226)) (node (lf 1548445) (lf 9150503893848021368884) (lf 1548445) (lf 1548445)) (node (lf 122610379350227) (lf 131949851967594) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293461) (lf 1071931485487693832) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 8191048004439824875540) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 9150666010240467468316) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118211393167559) (lf 918836587021303866) (lf 118211393167559) (lf 118211393167559)) (node (lf 61029808136231) (lf 1130507970141470742) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 85771236130844) (lf 1071941381091754010) (lf 1433745)) (node (lf 11879702699) (lf 13691240524) (lf 11879702699) (lf 11879702699)) (node (lf 8707854107422429315212) (lf 8265096220299510841420) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175169712) (lf 16845684774) (lf 16175169712) (lf 16175169712))) (node (node (lf 10256777044238822162438) (lf 918844284475113544) (lf 108862791794726) (lf 10256777044238822162438)) (node (lf 105015642841255) (lf 918828890439909420) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631495) (lf 9150666042126304673878) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007277) (lf 1130525566756962392) (lf 2007277) (lf 2007277))) (node (node (lf 990895282651873428) (lf 136349911810076) (lf 118760544075846) (lf 990895282651873428)) (node (lf 12819292319) (lf 1008905279691817012) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 1103486371437723656) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 6051225687487578062860) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122313) (lf 3424613) (lf 7969759133148945661972) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 100067638165556) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933166964745) (lf 9150593969139103825978) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755045) (lf 1130504671874973722) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731785) (lf 15033524320) (lf 882790196339834906) (lf 2214731785)) (node (lf 11879702701) (lf 14630600794) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 8486529206778466173004) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 1130507971886301232) (lf 2023603) (lf 2023603))) (node (node (lf 14564139159) (lf 1117009264881107028) (lf 104465013653546) (lf 14564139159)) (node (lf 1405189058262908980) (lf 1008900882987483180) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 66526426882121) (lf 9150666044325327929434) (lf 66526426882121) (lf 66526426882121)) (node (lf 991329) (lf 5682272789415183171592) (lf 991329) (lf 991329))) (node (node (lf 12819095707) (lf 8486313007608072929308) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 7379535399074901999670) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 137998104789004) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440941) (lf 891789696731185164) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326265) (lf 792710507210866700) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 8486421093999130017820) (lf 11476983971) (lf 11476983971)) (node (lf 117111747322053) (lf 8265105215404137693238) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 1130493676355878932) (lf 6913040483) (lf 6913040483))) (node (node (lf 80999653353768227677749252) (lf 3539315) (lf 747680008495218710) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 131953610063926) (lf 97318390292645) (lf 97318390292645)) (node (lf 99739700883462732043010058) (lf 8855392028460266979400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 2056224) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 963869285364187188) (lf 852000) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1032298) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522515988) (lf 1008922871877861460) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986798679) (lf 16845881406) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897410068490) (lf 1080987065200279648) (lf 8781532985775163473976) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 837768495193604148) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904298930377) (lf 1080989262411546724) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195149) (lf 882780300735184904) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3293511) (lf 1071933684510949388) (lf 1089541)) (node (lf 125906229436549) (lf 8855446047466539712540) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 1116992771199942710) (lf 1630279) (lf 1630279)) (node (lf 1603338648727093284) (lf 1103503964429336596) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 7527046286980976582794) (lf 1105931) (lf 118757322850326) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 125357748158536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 182524098150412) (lf 9150611991234194735176) (lf 182524098150412) (lf 182524098150412)) (node (lf 131957436235982) (lf 1130525563267301412) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14295408773) (lf 1116992772475125814) (lf 11006705700) (lf 14295408773)) (node (lf 31339772796967) (lf 8043618180232095678508) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232775720983) (lf 981902374967394390) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543862660726840) (lf 1130522267282505802) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15944730714125) (lf 100066027552796) (lf 130854635290686) (lf 15944730714125)) (node (lf 1564735) (lf 954862084163272756) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1130484879457419272) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 7231790286609372577804) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 855765297221861396) (lf 13221666949)) (node (lf 819750800901554310) (lf 100067101294636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023044291) (lf 8043744288718243676218) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 16442900502) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 12214951990) (lf 8191102050933888303130) (lf 1695883)) (node (lf 11745452199) (lf 126458065109076) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 8412679180088710447180) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 1130534359494672422) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 1008916277022687304) (lf 11140923430) (lf 14429642899)) (node (lf 135802505322663) (lf 8043744281021662281772) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 1008926170412744794) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1941693) (lf 1130534363252768862) (lf 1941693) (lf 1941693))) (node (node (lf 1302559) (lf 8412490002516081475612) (lf 972886378143219782) (lf 1302559)) (node (lf 12819308721) (lf 8486529193584326639668) (lf 12819308721) (lf 12819308721)) (node (lf 14832738461) (lf 1130514566271811592) (lf 14832738461) (lf 14832738461)) (node (lf 3293473) (lf 6789095450437302304780) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1188989885118226438) (lf 3424615) (lf 104463537258516) (lf 1188989885118226438)) (node (lf 102815948431523) (lf 119858847760436) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259970569) (lf 8855473085556978401338) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 1130514567479771162) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456909) (lf 1138794) (lf 10335617050) (lf 11879456909)) (node (lf 16174686381) (lf 125359358771296) (lf 16174686381) (lf 16174686381)) (node (lf 6107586627) (lf 9150621000632472748108) (lf 6107586627) (lf 6107586627)) (node (lf 1859795) (lf 16845766704) (lf 1859795) (lf 1859795))) (node (node (lf 14564139145) (lf 1008923973604081750) (lf 108863060230186) (lf 14564139145)) (node (lf 136901614297269) (lf 8855473077860397006892) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769417) (lf 1026943867457142880) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 82472499068936) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 7527091322972686172188) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 837769593363054646) (lf 14161600707) (lf 14161600707)) (node (lf 8265145767599913156766) (lf 1130496974353940492) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211569) (lf 6125057699778824273932) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 107761535320076) (lf 1335429)) (node (lf 15235113123) (lf 8265096193911231774748) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853765) (lf 981884781439172662) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 1103478675661520916) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 96767089967126) (lf 81000834017453136196747268)) (node (lf 103915460059277) (lf 117660227125306) (lf 103915460059277) (lf 103915460059277)) (node (lf 113813212455107) (lf 963880278534307912) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856929895) (lf 1130496975964553252) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10182836931262867980292) (lf 1080962875944468532) (lf 7231871364596804927524) (lf 10182836931262867980292)) (node (lf 1387139475112869908) (lf 7379508371979579588652) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510330785989) (lf 9150611997831264501844) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130775) (lf 16845930564) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407060603027) (lf 123154631475296) (lf 8191264197013148352568) (lf 120407060603027)) (node (lf 9224218816401005428890) (lf 900818888634728500) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9150593986187843240136) (lf 1080989263351119972) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3162383) (lf 111059801817096) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 6125012668180596998164) (lf 4630585349)) (node (lf 1026919682161262724) (lf 8855464061865049227292) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98530627489893313900199942) (lf 1116992771602710582) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260004) (lf 1130534358286712852) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 647185) (lf 819740903416971292) (lf 747682203089240090) (lf 647185)) (node (lf 4228259887) (lf 136352864600136) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849485) (lf 9150620998433449492552) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407076245678) (lf 1103478676869480486) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117110136348821) (lf 918836587893719098) (lf 7969759143044550311974) (lf 117110136348821)) (node (lf 34638307581975) (lf 7527172396562072010796) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 9150593984532266614870) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521802424) (lf 16443441240) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1279039888305586188) (lf 116558702215196) (lf 111063828348996) (lf 1279039888305586188)) (node (lf 11732412989545260630046) (lf 9150548929844295155764) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224371956933029609626) (lf 137997836353544) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195163) (lf 8191020978444014092300) (lf 3195163) (lf 3195163)))) (node (node (node (lf 73735) (lf 3391835) (lf 972858889278324756) (lf 73735)) (node (lf 8486322024707295297670) (lf 119858310889516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 963872583295090746) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 137998776467478) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 13422911560) (lf 7010528444612839030810) (lf 1433759)) (node (lf 16040452263) (lf 14228111444) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 9150566957436944203852) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 1130507971483648042) (lf 2023669) (lf 2023669))) (node (node (lf 118209782145171) (lf 109960223506504) (lf 7305703380186586021930) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 8265123224305089069100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 9150612001129799385178) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523735103) (lf 5682227753418909384712) (lf 8523735103) (lf 8523735103))) (node (node (lf 6375612447) (lf 774704906270769180) (lf 1071967769371410506) (lf 6375612447)) (node (lf 12752224432) (lf 1035926877456089140) (lf 12752224432) (lf 12752224432)) (node (lf 69825498701915) (lf 1130525561388253192) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 84671790792716) (lf 3227943) (lf 3227943)))) (node (node (node (lf 221195) (lf 3391851) (lf 9932963860) (lf 221195)) (node (lf 837765199746654346) (lf 12080463924) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119310502109321) (lf 1116994970223198266) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 1130534358689366042) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1543675923) (lf 1106046) (lf 11140382752) (lf 1543675923)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 1080976069211586636) (lf 14295916739) (lf 14295916739)) (node (lf 2040053) (lf 1130534360165761072) (lf 2040053) (lf 2040053))) (node (node (lf 972878684649324680) (lf 1008926172627337306) (lf 972870984980430890) (lf 972878684649324680)) (node (lf 1515701) (lf 94566456573996) (lf 1515701) (lf 1515701)) (node (lf 14564384981) (lf 1035951066711900256) (lf 14564384981) (lf 14564384981)) (node (lf 3252619) (lf 747672307484590088) (lf 3252619) (lf 3252619))) (node (node (lf 1297089471455674396) (lf 819740902544556060) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 8338874188302428700867) (lf 7527172402059630149686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1004422578034032798) (lf 1130512367516958732) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375413) (lf 7969732107153134878732) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 7010528436916257636364) (lf 548869)) (node (lf 2617548835) (lf 7527172387765978988572) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 8486421108292781178934) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212121) (lf 1130525561656688652) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1400971) (lf 3285391) (lf 84672461881366) (lf 1400971)) (node (lf 26941055131661) (lf 116560447045686) (lf 26941055131661) (lf 26941055131661)) (node (lf 118760746303624) (lf 8265060189303468556360) (lf 118760746303624) (lf 118760746303624)) (node (lf 1630363545428901930) (lf 138000520839200) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013707411) (lf 1035922481624170540) (lf 12751192096) (lf 12013707411)) (node (lf 12550840499) (lf 15301853284) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 963886876946251860) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 1130525564609478712) (lf 8523817079) (lf 8523817079))) (node (node (lf 50029725442067) (lf 119856096591962) (lf 108863462883376) (lf 50029725442067)) (node (lf 34638576050203) (lf 8264961099116549947444) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384969) (lf 1117015860944126048) (lf 14564384969) (lf 14564384969)) (node (lf 3383707) (lf 747672311913824264) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3277119) (lf 891789699013197836) (lf 1204363)) (node (lf 10773348927598900822020) (lf 9150548916650155622428) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377182341) (lf 8855446061760190873654) (lf 125908377182341) (lf 125908377182341)) (node (lf 1035953273856082082) (lf 1130511268542185492) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 95118293049477) (lf 3416479) (lf 855766399552307222) (lf 95118293049477)) (node (lf 103915460010125) (lf 136351925076026) (lf 103915460010125) (lf 103915460010125)) (node (lf 981897982156300426) (lf 981894678385999944) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129856897103) (lf 1130511269615927332) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 99516339626131) (lf 918834388870463542) (lf 7453367401470543560740) (lf 99516339626131)) (node (lf 101716973625493) (lf 8486313016404165951532) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 9150666041026793046100) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1117028512710705334) (lf 16443293766) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8043492070650799079562) (lf 9329164394) (lf 8781623057767711047736) (lf 8043492070650799079562)) (node (lf 12685107357) (lf 8412634130898297126964) (lf 12685107357) (lf 12685107357)) (node (lf 1558297154224275482) (lf 1080990362862747750) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178773) (lf 130851011411976) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 7305604288900155785236) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 1035913684658733084) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113812943986883) (lf 8486421110491804434490) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029942616135) (lf 1130496975025029142) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187979) (lf 1008892087766876188) (lf 891797393312579610) (lf 1187979)) (node (lf 4228243495) (lf 13691076684) (lf 4228243495) (lf 4228243495)) (node (lf 990904631520952460) (lf 9150666034429723279432) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507124990128) (lf 1130512369261789222) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 47832447049751) (lf 1116994971229945914) (lf 8781505954281794551846) (lf 47832447049751)) (node (lf 105015777091751) (lf 8412634126500250615852) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 1035945570495938646) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056429) (lf 2056296) (lf 2056429) (lf 2056429))) (node (node (lf 121506572181645) (lf 126454307012636) (lf 111063962566726) (lf 121506572181645)) (node (lf 12819325103) (lf 981883683269722164) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 1103478674856214536) (lf 14832853197) (lf 14832853197)) (node (lf 3473693) (lf 6272568601973985820684) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1237127) (lf 3514795) (lf 7305649324896429572116) (lf 1237127)) (node (lf 58827831861283) (lf 131952938975276) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729259987013) (lf 9150566947541339553850) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720617126) (lf 1130494776270176282) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1140957193) (lf 14362435670) (lf 8191183115727181119514) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 14362329174) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714439) (lf 8855446073854818779212) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 1130522265135022122) (lf 2056439) (lf 2056439))) (node (node (lf 14563860629) (lf 112159515197516) (lf 8191183124523274141738) (lf 14563860629)) (node (lf 1515577) (lf 1008900881645305900) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 1080983764853407834) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040497) (lf 5682263782215928414216) (lf 1040497) (lf 1040497))) (node (node (lf 6375596055) (lf 7896017197248293535772) (lf 15972810856) (lf 6375596055)) (node (lf 5033730115) (lf 9150666023434607001652) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195735) (lf 1130485979237498892) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244331) (lf 828739301008474124) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286739) (lf 3211577) (lf 765688909446594572) (lf 286739)) (node (lf 11476967587) (lf 7896125283639350624284) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 9150539923744552026166) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101313240) (lf 1130488178797658132) (lf 15101313240) (lf 15101313240))) (node (node (lf 42333143965709) (lf 3424627) (lf 10066591766) (lf 42333143965709)) (node (lf 1351106279510458380) (lf 125356540198966) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829979623499) (lf 7896161336625625464904) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177933) (lf 138001997414432) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161207443) (lf 94567329153068) (lf 108858631045152) (lf 14161207443)) (node (lf 12282388643) (lf 15436071014) (lf 12282388643) (lf 12282388643)) (node (lf 48933972369477) (lf 981901275455766612) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800679) (lf 1130512370872401982) (lf 8523800679) (lf 8523800679))) (node (node (lf 85231410240267290920763402) (lf 123154631311456) (lf 855785091249979448) (lf 85231410240267290920763402)) (node (lf 103916399583387) (lf 819754096684089396) (lf 103916399583387) (lf 103916399583387)) (node (lf 136903762026697) (lf 1117015861346893920) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260681) (lf 101164197019656) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3211591) (lf 122055186694156) (lf 1597587)) (node (lf 99517413499013) (lf 981870489130188828) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 1035927976967716918) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603338648727339076) (lf 16442884116) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 6346382602072256233604) (lf 3441023) (lf 108861718052886) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 117661166649416) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 182524098199620) (lf 9150593976835685220424) (lf 182524098199620) (lf 182524098199620)) (node (lf 69826438324271) (lf 16845668388) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147990677) (lf 1008906381149601846) (lf 8781532974780047196196) (lf 12147990677)) (node (lf 9002857884217955877012) (lf 8264961094718503436332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 8412697199984778100822) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121032761) (lf 1130534361642156102) (lf 8121032761) (lf 8121032761))) (node (node (lf 1286173) (lf 136348771008632) (lf 111063425695806) (lf 1286173)) (node (lf 12685058221) (lf 918833288486420532) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350171) (lf 136347898544234) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162391) (lf 6272559594774731063308) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 8781343814799604269076) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1080949680932519964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486189767) (lf 8855392020763685584954) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798918) (lf 1130511268676403222) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695889) (lf 11543085067) (lf 6272631660065350516762) (lf 1695889)) (node (lf 11879702695) (lf 117661971955796) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097415308) (lf 9150539935839179931724) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974947) (lf 1103500667102363686) (lf 974947) (lf 974947))) (node (node (lf 10256777044239291965446) (lf 963880280480464968) (lf 8191246172719034187814) (lf 10256777044239291965446)) (node (lf 105015642841239) (lf 8265096202707324796972) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068487) (lf 1080981566769725526) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007261) (lf 134704670769240) (lf 2007261) (lf 2007261))) (node (node (lf 990895282651873420) (lf 10470015004) (lf 122059079008326) (lf 990895282651873420)) (node (lf 860289795624386718) (lf 8855446060660679245876) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101304989) (lf 1130507969201946632) (lf 15101304989) (lf 15101304989)) (node (lf 3211553) (lf 6125012663782550487052) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188959098322862084) (lf 3457381) (lf 96766955749396) (lf 1188959098322862084)) (node (lf 90068884532267569981440010) (lf 109963242962996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259986953) (lf 1008908579568877626) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 1130507970409906202) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473609) (lf 15301959780) (lf 108861986488346) (lf 3288473609)) (node (lf 132503030849709) (lf 131956025983066) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 1026932872340865100) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 1130512369932877872) (lf 2056419) (lf 2056419))) (node (node (lf 12416360585) (lf 116557561708628) (lf 8781505956480817807402) (lf 12416360585)) (node (lf 171531867463732) (lf 8486529189186280128556) (lf 171531867463732) (lf 171531867463732)) (node (lf 53332287332425) (lf 1080983765792981082) (lf 53332287332425) (lf 53332287332425)) (node (lf 925793) (lf 675614713043927048) (lf 925793) (lf 925793))) (node (node (lf 14966579355) (lf 810733701947621404) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 7527109351664846848054) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162911) (lf 1103472078054785036) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457325) (lf 9395503116) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 8191183108030599725068) (lf 1106053)) (node (lf 12013854883) (lf 918820093004709916) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 9150548930943806783542) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 1103473178103300116) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 7010528442413815775254) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 136351656640566) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291179273090748661770) (lf 9150539933640156676168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 138003608223776) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 1008905281906409524) (lf 15972810784) (lf 1220629)) (node (lf 1482805) (lf 136355548954736) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 8855446078252865290324) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798647) (lf 1130525565012131902) (lf 7986798647) (lf 7986798647))) (node (node (lf 102815008792731) (lf 1117015861950873696) (lf 108863999754296) (lf 102815008792731)) (node (lf 9224227824150620029098) (lf 7527172400960118521908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272265) (lf 1117018059967381604) (lf 15101272265) (lf 15101272265)) (node (lf 3244301) (lf 108860778528776) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3342663) (lf 5682272796012252938260) (lf 872488965)) (node (lf 810742502000967812) (lf 9150593952646429409308) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47833655337027) (lf 100064014712886) (lf 47833655337027) (lf 47833655337027)) (node (lf 125909316706469) (lf 1130525562193559572) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046286980775231620) (lf 10470121500) (lf 122055857782806) (lf 7527046286980775231620)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 1026930674659786824) (lf 121509793849541) (lf 121509793849541)) (node (lf 131957436235950) (lf 134701181108260) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14295670933) (lf 100064618856502) (lf 8781623046772594769956) (lf 14295670933)) (node (lf 34638441930791) (lf 837764095804915756) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 8412724221582542372950) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775325369) (lf 1130525565817438282) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143888187405) (lf 102265050841116) (lf 972881980096708670) (lf 18143888187405)) (node (lf 34638576148527) (lf 9150539922645040398388) (lf 34638576148527) (lf 34638576148527)) (node (lf 120410684874907) (lf 1103464381204840456) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 7305577262904345001996) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 882786895388737556) (lf 13221798021)) (node (lf 1035923583015338118) (lf 109962706092076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 8265105217603160948794) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 16845553686) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302663) (lf 12482723847) (lf 747682207518474266) (lf 1302663)) (node (lf 12819226795) (lf 14227947604) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 9150548943038434689100) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 1103478677137915946) (lf 811059) (lf 811059))) (node (node (lf 12282224791) (lf 109960491778120) (lf 130853024677926) (lf 12282224791)) (node (lf 135802505322647) (lf 8412679162496524402732) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 8855446081551400173658) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1810621) (lf 138004682096744) (lf 1810621) (lf 1810621))) (node (node (lf 2214846491) (lf 8486276978811053899804) (lf 122059347443786) (lf 2214846491)) (node (lf 12685090993) (lf 1026919678201331764) (lf 12685090993) (lf 12685090993)) (node (lf 8265136760400524181660) (lf 16442785800) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195173) (lf 7010456379322219577356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13490069641) (lf 3457383) (lf 108861583835156) (lf 13490069641)) (node (lf 102816082649251) (lf 123157382692916) (lf 102816082649251) (lf 102816082649251)) (node (lf 57730333745161) (lf 9150620990736868098106) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642341) (lf 16845586458) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456905) (lf 16107266160) (lf 972862188887408666) (lf 11879456905)) (node (lf 132503030833297) (lf 126458870415456) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586579) (lf 1117004865827848268) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 1103500667773452336) (lf 1859763) (lf 1859763))) (node (node (lf 101165137297544) (lf 117657073172566) (lf 111062083518506) (lf 101165137297544)) (node (lf 1515703) (lf 9150620983040286703660) (lf 1515703) (lf 1515703)) (node (lf 123709622509781) (lf 8855464099248444571744) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195139) (lf 675614717875765256) (lf 3195139) (lf 3195139))) (node (node (lf 999903581552459926) (lf 8486322014807327686684) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15235342531) (lf 8855274924974350483510) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926708973726) (lf 1130500272888872972) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244337) (lf 6272631652368769122316) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 8191237151226128269324) (lf 1597573)) (node (lf 8338730055520019054755) (lf 8855392004271011168284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571875973) (lf 9150566945342316298294) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789635) (lf 1130500273425743892) (lf 15369789635) (lf 15369789635))) (node (node (lf 86321394720901) (lf 3473785) (lf 828744801788035094) (lf 86321394720901)) (node (lf 103915728511141) (lf 119859250413626) (lf 103915728511141) (lf 103915728511141)) (node (lf 120410416455883) (lf 8855401035659521736776) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574827) (lf 1130500274499485732) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10182981046450943836164) (lf 1116991672963498036) (lf 765702103586127908) (lf 10182981046450943836164)) (node (lf 1387137825643986964) (lf 7527082324569524437036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 117112149942421) (lf 1026937271729553492) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 1130525565414785092) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073885339) (lf 125352782102539) (lf 909828286778523704) (lf 120409073885339)) (node (lf 9224227823600260169882) (lf 9150485879449511854132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 1117018060370149476) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 909801898499457032) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 6272586620770541846548) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 9150611967044938924060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 8412616119798322495546) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099004218327990436) (lf 1130488178931875862) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 385035) (lf 837755301926486044) (lf 765696601867157530) (lf 385035)) (node (lf 7449485359) (lf 13422805064) (lf 7449485359) (lf 7449485359)) (node (lf 130305886871693) (lf 1035937873914544200) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 1130500274633703462) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 981886982677020730) (lf 765703203097755686) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 8412616112101741101100) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511405016791359471638) (lf 1008923972731666518) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1121531563521802424) (lf 16846094424) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 86322065875085) (lf 117658213859356) (lf 118760409858116) (lf 86322065875085)) (node (lf 11732696719070832541726) (lf 963869284760207412) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 9224362949183415074970) (lf 1130493675550572552) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244315) (lf 8781316788803793485836) (lf 3244315) (lf 3244315)))) (node (node (node (lf 188423) (lf 3440987) (lf 999880487445200916) (lf 188423)) (node (lf 1400875) (lf 123156845821996) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 8265123232001670463546) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108016365720846534) (lf 1130534358420930582) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695903) (lf 13691347020) (lf 7453250302382673575962) (lf 1695903)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 981896877409255500) (lf 13893198023) (lf 13893198023)) (node (lf 2056437) (lf 1130511270018580522) (lf 2056437) (lf 2056437))) (node (node (lf 118209782210711) (lf 109960491941960) (lf 792726999885283370) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 981879283881033772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1026940570264436826) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523604031) (lf 630578716770140168) (lf 8523604031) (lf 8523604031))) (node (node (lf 2080595991) (lf 6715425576528734748700) (lf 122060286967896) (lf 2080595991)) (node (lf 12752191664) (lf 9150620987438333214772) (lf 12752191664) (lf 12752191664)) (node (lf 53332690001999) (lf 137997836943368) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260711) (lf 7969687071156861091852) (lf 3260711) (lf 3260711)))) (node (node (node (lf 352267) (lf 3441003) (lf 130851816718356) (lf 352267)) (node (lf 837764100167843978) (lf 131953475846196) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 118760746303684) (lf 102263037968442) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282196226605860044900) (lf 134701180551200) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1812111379) (lf 1138814) (lf 11408850976) (lf 1812111379)) (node (lf 3691421747) (lf 15033417824) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 1117004866230616140) (lf 14295916691) (lf 14295916691)) (node (lf 2007269) (lf 1130507972423172152) (lf 2007269) (lf 2007269))) (node (node (lf 118759605059720) (lf 1035947770123173978) (lf 1071950177185366058) (lf 118759605059720)) (node (lf 16711622837) (lf 9150666019036560490540) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509769) (lf 8855473106447699329120) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260675) (lf 891787497707929608) (lf 3260675) (lf 3260675))) (node (node (lf 10625756950164884652048) (lf 8043618171436002656284) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 9150485880549023481910) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1130514566540247052) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 8191093036038052151308) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p38196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa429d8444a61f1d0c9875313805a0a02988c2d705014c3e2a885fca61b1d0c26b84db1de248cc777530b8d020fa42d1849aa55f02149575309a4663cb23bcc0fb02024af473440099e9600243bc8a929bef39cc9198e7496bf01bc00181488ff71fec062478182021e02551c05f02911de696d92b705b601a43a587490e8a1d0c1a383cf04aa034406f81d503ea07b40188205041a073c2558aa30ef23a1c7358df71d3e3b6477c8ef10366168c14489d08ef3017c97d8b5f26121de414282871be14c2615f8e911bfe39d479b80f10366137495f4b5f8e961d240e787431bea3a747348e851dc63ba414581b30b462742551c1f101a24adc5518e4680130b6c0348009041a2d7c5495307a60603123c0c78101894c1644b87b2a6071ecc980c8970f411e063c087a28ff71e9417487838f061fea97fc007087d4bf63408e52a5f701f403f8e68a5f303bc6ec52f78d522c9a97ac8a30f5d4afe02f92bea5e7017c01d80ed25d701bc06292aba5561e22004c0090e960f84753c2db00d22d7e1a382548f83221c3e04779858a01fc3a184d70d022d7c13587e50ef21e7c06280f11cc6168c74b4aa3805a4af4018874301be07d40f884ab1c92390c71f8e531cb20a1434085a316bd00263a58f4b25d60022549c74b07c124167538dbf08d23aa2405c74504c62aa43548aa28f0b299453586a914c5002601692bd006200743a5874705b6020c97982ad04861d143a183b525360f3c05980af01be07540fa81f1095a06bc25583e106ce00247248e471c8239647218e3f1ca60afc03f80f109ba168c1428905255900263a58747055a017c004880b0d021e14549480b858a01fc7788eab1d223cdc14280f109ba4ab23c2c7450e861a045328aa515da2c541818713067e202c3c288190716168c75a82851df100267428ed91cd23ba477180f1057e01f408084dd0b460022979c745042a0a02978c7df0f031e043da8148a5df0aec03092aca5db09541998148a5d70d1c1f052e983be0522973c03900dd48be172922f048d4b9645187daa5c70ddc1f052e1914a1ef296fc79525bb1de43e781f8a5b71d2c3a3874505620ad404382d725ad4b6615a92d7841e0a0296ac8a3105920fe452879e801306443de87c10ef21e043cf883f018a002424a52d38e964a3a45fc74b0e921d140418085039e232413188bea5a3038c26892cf83f20314966d2ab0f994b2e0b181cca5931d143a192c7810a06a271ece3d0366020c70452c58e961d14961c3cf05a20f82960c6f30dce019c034836125454afe08080c50f3a1e7c3d087750ef21df43e687bd0f6607ec0c885db02954af60f69286a577052403787af11461e2208ec1f9023a1f3c3d4c8a50f514ae6455888aa56f1d14120c0870481486e044921a90fb229c43e52b58fc203143c187a4a55f1d143a192ae84830b5c13e42398472007412052b3810a4aba958c20b048d4abe08581aca55b0b9406287f32557228c3ce4e3d835e06c40d98e3d1c124aa602680aea54f1d0c26c84d5254b3cbc9198f3aa5471d1406b80d9079d4a86534929f8eca29aa94ed2951d71296e3a186f10dce29ac52e85e50bba296c52f85830ab14a6e3a29299819603341e7529780d20b6c94ac20d04a94a460329290a52701a416d820d04ad4a463a5807902ea4a3e07b83e0a51b01ac1f59282a517007c0188236a5132e0c3b38b7ea50f1d143a19285810a06b2941c6f10dce116c22e84e50ab14a0638084150ba2149a934d269102d49fe10b82190df549f61d69246a4f7056c1b05279831206e23ffc8a70ffd49d63819274a4ef1c5421d853ca4eb0c1419652738e3e1bf41bc873ca4e3487c019526f874e04bc936480991562022936c6fd060e0e04196526b8e0213e42be85d3026214a2934c8ab0ff9499e3808307026e0cb2447c4f10a29216e44786da909f227442747878f0e216c2d2526587aa1b2a931c5cf24c31664308525f8b4e0e2c40fc86310ce207a92ec84b24b722ac42d52598dfa1ce292bc6db10be227444752558a7a212c42bc8ab10ad494e3ab8610a4a31d141cc839b062609ea3e2c7c510032274400524f87060f6a926c2f905e2038a925c4f30b4d491e2ea9246a493087416c827aa48f028c0e75245875a1d62921c2d504f549062e886930842131291fc565247b13bc289523b803600bc21552398422083c9165237873248b491ac087041e0b5c13d520787e6481a919c08909be0fcc25552319f423e942358f9685cf0b9c917c7db11461fca1cec745074a0e72916c745073948ae1d58758a453052c913c833244b221c3da522387460c1c195522181aa036c019521f8422084c37d45578e42155c03584df08b5487603584df08b1486e27084aaa4331c742f952178d8a1b34169921589d2038a909c5cd0995484637486f50ab11cfe38d873ea41f173426747418b2a1d02906c6fd0e81482e03280f700f1482609182290065481e04484df094515762ae86eb0aad48163a486108bef37542d18ddc8be717dc06f85f2a407140c28286f90dc60cac900c235045a00ca8ffc6970de21b8c8fec5d507661d628fdc5d50eb147e6247868690d7229c43551f78de21b8c34b91f58b9a1d628f9c6f90dd607ac0f6835ea3e3123c2d548a9915622a28f7c6f50dd6199432f82dd04a947b627e84ff006547ae2ed84f30b49) (ReplayFast.packedGroup 6 0x4fcc0a4814f184203ec2f093f0a7eb3a449198e8ea7e71f4c3da81d501a201743a187450292053c07d85db27e306ac0d781faa7df1d841e153ed8f46221c41353eb9d0a4f1c74053e781da3a52973c1d501a201743a18745029207e407d93e6817f02fc97352cd818a4b3410052e783da1d2c1ee92af25ce379c01b81ef1cb24dcc0f68e4d058e390407681d500ba03749f492eaa5cf4abc0f78e5926e607b472682c71c8203b40ea805d01ba4fa4062879d11461e249b392e71c154fa603f807b1c8e4f5c6f353738e86135426c8e532466394205fc1ed01ba034402e87430e8a0cf49b48e8b01da01bc3c4878b114622943ce87af0f2a4dcc05f82bb05823bb476e936d27ae0a041418df9005a02549f3c1af03554dce0f68e8b01da07bc78b81d500ba1d0c9b98e2301fa052c29d8f0f24663c4404084d501894dce0f68e8b01da07bc78b81d500ba4d9c6fc807b018a135426c9372a7cb3bb419e8e48a7c707540fc8e80a7c31d14168936ea7bf04040ef807f070e0cf40c793bd25af4c143df483f802a031441f87768fd721943f54e9f8e8a3a7c76c808725ad4f7616986bca7b74f6c73e53c7841e4f1a9edc3871dd54f6610782b0906f20a441b53d781061d1414b827ca7ab013c14d93d3841e08da9e8c79f01894f3e16986c4a79b07549649344a797021c9cb53c9881a48029e3c745010e0a5413f53c5a6b207e2753c20d1d4d4f0e3b28d9ca783083411b53798dde1b9c9bc53bf870e063a70fc05d01ce4efa6f2c037007238546f293371c3d4efe04a807126ae1e5a9dec10102914eee1c38268a7731db465853b78bb635ea9dac06927114ece03f8268a7631ac49d7c7470d894eb6943810503a54e46042874b0e921d0c3a2801b00a6013c9c853ab859a0a029cbc745272d4ea695786f30dce05dc52c835e9033229c40c53a780ba03b40ec81f902924e9698287d0a7471d946a553a18e921d0c9cf479b8fd621943cd539f8c2217ca9cec1691b754cde04180f505424cda9cdcbe327331d945f25397842a0b541405395859e09529c9d36b1b5d4aae06292ab00e14e460e981aaa71f1d2c0b783daa71b1d2c9c5c16507b54e261679294835302143a18745035a06a43a58749005a006c08282370542074a9c3c76917992176453885ca70b2c549c28383270d2136453884ca70b2c549c293878eca2c4a9c2cb150dbe1b9c39e85990ed22be29c1c30106394e06180838aa6ff1d9458a537d89563c429bdc2811db94de6330866509ce1aea9bbc76b1b594dd6180831aa6e74d2c78853719e22135c78c536d810a1d149b6536f83da0f3a9b6c27f04fa00b406e9286a6d71db46c452af83d64aba9b3c0850e861d149b35369810a1d0c3a28037007237e47119367820a06fc0d5536586060ee41c553639cd21a0473a45f78bee36ea9b0c74709d24d4e36686ba8f0b1e141718a92a5df0ae415d8ebaa55313a42fc4a5d8bca396252dc0f32661296608292bc8f0b0b8c3c2935305be1d2c3a48383269e07b40f881f514ba073409881730c1629645348a5b14be15c47a64a5da5de037c06580d114ba2dd495493610366296c74b536194b639ea954ca5b1c0d2dd606580d1255129763a487430e8e233c05780b5003e014425584c4919f233c52e8de5036237aa52ec1b70366383a467ce111cc606d46f647858e961d2436f86f10f0a0b7c5ba8a5d02ea05bc294837d07064d3c06581ed039a4cc497788cf01d603c46f6534f8e8a1fea467d2b7119e29641738a530236386a977c9dd0eca276a52ed2b70f0a2dd416f874514ba4af497d87fb25f207d40f892b705ce296c77442e785be0aec03092ef09a21af435d86450d7e0b9c98b4a65864e08da52ec02f004e1e1416f92f916ea0aec1218061256e1d0c52e8a65119e4ab426884910d7a1aec25586450d7e4ccc7714b758f0a0b7c3a281d50ff70ddc1e7478585c61fec3c2934f03aa1d0c9578a651e96090c95b86ef0dce1d1c405868114d61a7c354935f246619a43648b74a6bf3a440ec8e52a69f05a49a2534786024d3a3c2ca650ff63d2c95b878510154d169a28e3f03ae3902405c1d51d0a075c0ec8e69255e391a3c2c2bb048601843a186ef0dce1a043c28a6b0c8a19a434f923326651fee5358f4b0576090c03087430dde1b9c3c28a65119e19a434f86ad24661fec9a380f10d023a423f1c8a30fc51df63a18ee324663b823bac061057e03143d0877d0fba1e743ba87f3262e4bbc322880b162a1a94175535d810e0b5c3a2827d05064bba9adc1491c8d4d663e89357912e1e329aac06125cd4d4e0048ecca6a3017c062930302a14d3e18d92690715205e4558816a69b037c1e7534b8e864d269198f28a68f4adc0788e84a68b07640ef8e62986730dc61986a5185d4d0e764864d1e494d064528794a67f1d0c7338e750c9a48cc739533d9e524c3c7a152b98db64ae4434533b8eb635aa99cc6a50d3a35aa99bc04f015d4c0698087dca66b018498b530f89ca4c3a999cec91baa4c5c07782e6a663020c02280aea65f1a7c523532d8e8a31e434f8c72a6571d143a18d6318ea0624522532989ae136c79253278efa4c963d080c4a64703143ce87a10eea1df43c4883125ff4bfc0395321818a10fc3d0931f912e20c298ec7e110ca20d298dc06100c63b1a98cc20505014c5e1058248a62b)) (q (ReplayFast.packedGroup 6 0x92c73c814b01fa05cc7074e198e8a051407680bf03aa0374068805d1da21e243c688a3112e1ebc3e887f7040207e470c8e6b05760b94141828504fa39a270cc1af03ea075408081b10366052c1258ef91c0e38dc15d82e50f2b0a0c5ba424b8e86176c2f08af2828b051419d83d51e05051607680bf03aa4a740a2824b1cd639949e38e191cd105160ea929d01da017403e8101277a4e9c3d787b50366228c44387890f461f7c76881450f293b4602e8ec1807601ba0a2c0ed03aa05146f893c71bea386616092ba876f3c540ea83b71c3203b49fd4e19876e050c05f81f701da075406e805d1cce3b0c08093bd27c64e9c3d98df3035e06c444b8e19104a2dd49f48ebb05863a6e1c383bc876f050c05f81f701da075406e805d26d2399c761807d02020ce476093e31be60edc0d781b11c322dd414193e91d760b0c1c393f1266e3a6c0b9803b04123b4413487e70fca225c452878d0f661f3c038814b0ad208029f4c28300ba4f5c14d8ebf1d360af401d82e500de4d5c3fb43b7a7c637cc05f8e6701da075406e80d100ba1d140fc937b0fa60edc1c388871d761fe413e93d705060b9475f53e3817e399c03e80ed03aa0374068805d0e8a06cc0fc937b0fa60e1c4438ebb0f3209f4141803701294dee080807d25ce063a9b4c33d1e294c3606e80d10e8a0814105937aa5cf1d0c3df87bd112e22943d987cf02964a9e0fd85310bfe17ca72ec1730c212d7e01b8e5c849703b405f81d501be037402e820725762d7c16488651cfa1f84125529d81da0aec95d424b84964a5632286bc9cbb06cc04a4e119dd64f1c75c479583aa037c06e8e9f04160b04062824f261a191435e8efc828b03b40ea80df01ba017495d806f05760b04164800500763a7c12593d70c8a1af477540bfa7d2037c06e93cb028a1e5495380be8f2b01fc77240bf817e09869e58ee4817f4f9c05f8e5d03da075402e826100064da40a482c3260d09869f38145017e39740f681d501be037406b80d100ba1d0c3a28261035600b401780fb095605243da88870f4620cc06282c3058a095c7888f190c8a197498a8f0e88830b0c15c8eec84c307b40ea805d04c24f9c22080c505863c52220c0bf1cba075402e879d0f42228c44b87cd0f66052407e92e71bda4d9c7084261835e4e140f681d500ba1d2c3a4808b01ce074c220828304c20a24062879d11461f349f183db041a4e44532444181ce051405f8e5d03da075406f80d700ba025470f87970f2a118c44b88a50f661e7c0a780c50a6214ec16182c51e1e3c6432e845e828b07bc7a140bf9cba02fc0f781ed03aa037c06e80d701a201743a18333253a3b4c78b8e97279603b4774807f05864a5475a803b04124bcc0378789114620b43b994011e6e48cc2558f2d00620f8c1f6825d002a3c7c322814508d21102a00c0df01ba134c26b8f2d1eaa4ffe32e86bca7fb1a0479b529da53a4fa605f8ecca53b037c06e929d254f137426c92a7259f1af432e8f28a53b07b402e929d105a228c3c492cf00764fa49fe8e8aa7d34b3c01d929d105a228c3c493cb00ba4fa474293fd81da01ba9f7c2cb1dd54fa694e8831112e1e840ea805d00fe0b0c9f380c4a59f4a7441888970f420ccc0f681d500ba4a549678ea31d0201fc16180ed0189241606f80d100ba01b43a18eab246612ac75483e307da14ec482843ca59f4f2c94a8e9ca53b4a749e5833303da075406f80dd01ae034402e87430e8a09540168031035612ac0d78e911e223b8c076807f05864b3a9b9c7cd03f14a769e583331cba4e140f681d501024a743408edd1d0a0b2c94a92f1a5e63a7294ac0dd01ae4a5294ec3331cba037406b805d25e24dcc3229315253a197494a8ea8a53b0ccc06e80d725394dce06f80dd01ae097435e820d1d714bc604093cb1cba07b40ea80df01ba4dcc35e80812796017432293150cba3c3c74792f11dc14dce78c8e991dd64bc616192f29cbb02fc9c281ef03da4abc0ea805d1c8a39047268e59279603b49b98e4700fe0b0c062879d0f42228c44b878910624bc419993e91ca61a0472e8e5ea7d3037c06e80d701a201743a192330956394401883e307da09747278645263311a421f52f1a55e07bc72c937303da393405f8e452796391c1618e4101da075402e807f018a1e8c44388270f42225c418879d11461e2472e92f0a5ff191412b4e5d81be037402e86bd0cba19147288e5d08de4bfa978d3ef1cbd02fe0f781ed255e075406e805d017e4bc47208e4d1cb203b4163937327fa4fa406287a1112e1f7406e80d10e8a4ac412393191c8d4ff60f693f18e960f72978c06d25e24fc407692f91d0d4fc605f81d527e24fee16392baa7f3037406887452562091c9f9d3191d094aee02e8b5f10ca1f84123800f000a4aea978c0bf03de075406e80d100ba1d149f882c725e24fcc5af88650fc24ac412393191dd12d7e02e87910f6e2d7a978d3f1058e02fc0ea80dd00ba03b40738ded26ce4f5c7088e8501fa4bc495853f3a7e20b1c05f81d501be037402e93f3110e1e8c3ef8247049a003432280c50d7a4fde26e92a6a7e702fc9fb93f31d294c06980824ca7ef02fc95781ed0de61b9c12183650e862a2a9f8c0bf255e07b437986e704860d940f781d501a201743a1874526d23a2c78b80ed00de1e243c6878f1146225c44387af0fa2) (q (ReplayFast.packedGroup 6 0x3a147408209051209a273cc82d26fa02fc00093cb25f6075402e93e3018a1e8c443882703124fd40c381af0f3e22943f28777076a037c06b80d10e921b7c3a187470de207dc73c81b1036638c40818dfb02ce3a349fd8527081e12ac01984cb040a2dd400a828307d209a477153fb82061d2c36f86f3028205941954e8d81be032c0688743094e02c46ff85a31c0d37ee00093cb105a4f8c9be80bf25f6075406e80d700aa01341f28dfa9cf300049e5882d27c60ed49be80bf25f6075406f80dd01ae03443a18e991d0a3a5c1f28e791d1a0fb425553f580024f2c9f181d501ba035c10693f504a94fe605f800127964bec9be81d500ba20b49f180c50f46221c41387a1112e20c406e80d727f10f9602e80c50f46221c41387a1112e20c423483e527f310fc322825b27eb0ccc1de53f380024f2c05f9363a70a4d8c73e53ef8d02126a9f6c1d503f14fae00093cb1d0a02fc73481d51bea06cc0fc53e98e861d842d18a2ea7c70b0c9f752ff8f42225c41883e30062017423492ff087d4df64168c3f89b63d2a416c435088200049e580bf03aa037c068805d00da1d2436f87430dde1d1c3a2882d09b2134c7a18ee51cee3d1c79981f503e611bc25384ab1d2a3c5472b83ed070e120c31d8f1d099e4dec61f81af0c5a4cdc757482d905a3d1a9b4c531267704040a5482d81be075400093cb017e4bec06e86bd0c8a20b42378ee505864c8a416c0bf1cee20b47a34e89911a3a5a416c82d03ea3c52416c46f01be037435e864500ba4cec03a8789114620b421f83e91d114cee23780df01ba1af432281d51e2a07c472b810100ba14ec0a5922708854ca6340875d18fd004e16183870022004c0ca849304dd4c8e02e93229d13037c068805d0e863cdc91984ab1e5a0f8c1f68e88a63348cc79b53098a764d42135c00127963b7405f92fb01be034402e87430076082400a826b07c61a049be44418002037c06e874b08821aec00483dca5d74ca479784d31e754a7678b81f31c9911063a386cc876f1e74062414588820af476e40019d9a05147a1800101be03741db86bd0c8a02fc0ea80d100ba1d0c3a2929d1cc603b46fb92b5050200c410284ab0fee020473a52b5a5f639a410587f69bef1d0c26a84d91bed4a7674a807d0002037c06e83b70d7a19140ea80d100ba1d0c37786e70e8a03b4332843524664a74102800504160a043be84d525d54a763fb8ef989aa3cca000c00103e23b341638f14876f00040f883b716bf2d7c16482cb1d852d7e76a82c71e310ede7a593e7000207c40a280bf0e860edc7698f171cf62d7c77483871df2135c26d8f1fa6123cda77ccb5f1dd2082c05f8e7b00fa075406f80d100ba1d0c062879f0f42229444b87e5106209bc3408f37246612ac79683e307da1934744d3191e3d2d7e05f8e7b00fa075406f80dd01ae034402e87430e8a0a040188205041e12ac75a8f370076135c3fb80c50c8a19343ce8f2d11461fe21dbc00103e21d2c1ee84dd27ce02fc0ea80df01a201743a183b7270a399c5af92fb1cd24d8c0628681246612ac3d0933f1ce60f8c1f688971ce220c498c4b5f817e075406f80dd01ae034402e874505024f5c01882051bd601ec01b80c50fee1e74322864d114639cc3fcc7890ff10ede26e93e703aa017403e80c50f3a228c3c483b716be3b449f54b5f89ba4f9c0ea805d00fa03143d0889710620edc744879d11461e243c9800103e203740688745253a1d8477c85a31dc609f49eb828316be37fa94ec07d01ba03443a28edd04fa4f5c1418b5f1bf13be69f38ee5017e03743a587490e864f5c9e381cf145e06cc7688df09d13037c06e80d100ba1d0c3a2848b095600c41f183ed05023b7c75d8e9f0ef90ede26e93e703aa017403e80c50f46221c413800103e21d0c37786e7076e48cc3348e889d3f193498c4e89800207c426e81d500ba01f406287a3110e209c1db87451e2a1d841c38c7926963a1e3268ecc876f07543a18e87076e3c42743c761070e0f0273cc7430e8a39e47454e838d02318a73cce91070e1a042d18c628fef4ad412443b78b461a0499d414583e6000672b81d501ba01740008145076e0b1c19e87f71cf2039c70793f91bda1f749eb88971d0a209474d4e79867a0b1c0ea92ba9c331d0c26b84db27e9383e1da93f0914f4fb406247f7817e398a1dbc0011d160374000888d1d2e051406f83b705760b041648e871d0a3a6495b82f50d750ede05f8e6300fa075406f80dd01a201743a283b706763a241ea8e8701de229c74c86bd0d76191435f82eb0fee225c3ee8249262e4fca453ce8709ba4d743ba8e84911b07d474547f988b61ebe23180728d4f229c44686da876f01740ea93f90fc221943db93bc84970a0c13441459d0600061db8ecd03ea03b402e81451c32092c3e887d3112e221c3c687b30fba1e8c3fc806f03aa0174001814b0a6203b406f80dd01ae017403a846300023a7c77c82c1262e14ec322845f1ddd0006002800101da075406f80dd00ba0aec17580c504921afc35386bb1e95092e0a280ed03aa01740fc81af04961ebc3da88a3110e1e243f987a30fbe01bc01a8001000a00dc77a81d501be032c06e80d105760b9417580c504920a0c35f86a7015e1aec704424b83aa03b4100874b028a0f840fa80bf00ba383c080814b04963d0a707ce7b0c06) (ReplayFast.packedGroup 6 0x1e3600093cb030a379c0618187031206bc22080bf25f6075406f80d700ba06c40d98f4b09ae4d2c7298e2d1bfe3c9499b8b751d560a0c01d820904d21f9c44b877b0f1a1ecc00a80711d1a0f8c231853108b1379e3be84d71dd509b61e081f303ea00049e58dfb04da22369f192cc84db0f040fa81f31bf606240d78185088202fc00093cb25f6075406580d100ba1d0c062879d0f3e1e8445188a5112e1f343de87e510761ecc738824b2466379c74c888d1d22004c340849704da12b40498283016a37b26f3c187031206bc0f98441017e00049e592fb03aa1d0c0d881b31bce3a3429885f31c1717fc1004de79c16379c99b93fa849706bc74781b1036638ac6fe933716ea092c7544e71817e00049e592fb03aa0174062879d11461f342208e851c8e4fac71bd33725e137ee0d78185088202fc00093cb25f6075406f80dd27fe3a3c7288ee11e1e06cc16189059bfa4cdc9798ea88783061405f800127964bec0ea805d04d6393c4168f4b058a03143ce88a30f9a24141e081f91d2d0f0648280012796061413580bf078220b47a582c51c9e4bec0ea87430b4637ec9198e91257e394a6fdc185017e00049e592fb03aa3a3c95f8e50920b02fc00093cb25f6061472781d500ba09ac4168f4b058a03143cf88a50fca1d0c0d78189120a38dc7964905831206bc05f800127964bec22081851c9e075402e826b078220b47a582c5018a1e8444b87b310621e7c45287e50e86168c6fd92331d22394c0d881b31c5a37fc99b8b75050624126fdc187031207543a487451ca23a342ed85e50c1a31ba1e0c001030a393c9e5826b017e4bec0ea805d0e8607c41f28387058603146fd879f114a1ef43f2882d031e003c13783c11e5a3d5491993fc878302fc00093cb25f6075402e80c50f46221c41381850781393e06f80dd0e864b3c9fb8f2d28024c626fdc1af00024f2c0c2826b03e20f941618387017e4bec0ea805d0e8603143cf87a3114a221c3f28827105a37ec7968f551c6f3a5c91981b103663cdc71b8e070d022dd4141826c9bf70f9416183870783168c6fd8761078137ee3a192a4905b061400080df01ba4b3a1f2c7431e1e3c5c91985a31e2109ae3be85a31dd1061605f800127964bec0ea805d105a4df40c28e7d1cd237ec16280c4830b1d0c0c2874504d6318c634882d086a1bbc3738f4b0d52197c630426b830a3b041f281d500ba09ac72781f5111a4dec7264e4f9d824df441680bf00024f2c97d81d500ba3d2c72780c5058a3b7c0808e469c9f09ac73881011c9d09ae760937d105a061c13581f51dbe3ad20c2c1851d820f949be882d017e00049e592fb03aa017498593ed018a4bfc21a87430dce1bc42af8eb91e954fb676080bf00024f2c97d81d50f3e22943de81910202395a985c1851d820f949be882d017e00049e592fb03aa01740c68e71018a3b7c97fc1f5259b3b741628f189dbf00049e581d501be034402e87431e960b147238ee90a76168c7468ee30f6a12ac44383e307da20cc21e84691dbd4a9e94e92a71d1939c63d088970f661e7445187cd1d820f940ea81f91ce1393e760937d0002037c06e80d701a21d0c72c85a31ca612ac97f83ed1c9d3b061f2937d105a02fc00093cb25f6075402e814303e24a7476e8f19058a03143cf88a510763b049858f109d8302fc00093cb25f64df40ea805d07ca20b478c8edd058a031406f80dd01ae03443a184ab25fe0fb478641858312061413581f5105a09ac7a581f1086a00049e587430dce1bc42af8eb51d730b147238ee90a7634c43578d349d6b09ac0f88441000206bc1f2937d017e4f2c97d81d500ba03143ce87a11146225c3c487b31ce206cc7408e8d0a76381c99b92f31d693a0602e8de7266e3b047214e7183aa01747448e411c4f14ec0a5426b835e0f949be882d088202fc00093cb25f6075402e8edd1e323a2c16281b1036603147118df90f3e4cdc5ba88a51d460a0c3bb87e504d50f969be882d017e00049e592fb03aa01749f180c507ca37ea482c0bf00024f2c97d826904da082475c8eb50d0224126fdd37d105a000405f80df01ba035c068874327e612ac97f83ed1ce10f9605f800127964bec9be81d500ba20b49f180c50f3a228c3e683e50f2a0f9405f800127964bec9be81d500ba20b49f180c50f3e22943de8387031e004408093f908da3cfc72b816701fe38c23cad3ed1d090f9605f800127964bec9be81d500ba20b49f180c50f3e22943f287bd0196037406b80d1035e1e546fd88cf1cf20e1c1f28195001e03fc1348e27050601440574e799d0a06c470d4dfb8f2a06bc05f800127964bec9be81d500ba20b49f180c50f46221c413879f114a1f943de80cb01a239e41c393f5032a3a040078dfb04d20a0c0578e029cf309840004de5807601c23cac1af017e00049e592fb26fa075402e882d27c603143d18887104e1e7c45287e508820b8c0c493f51d0239e4002803b1bca3a746f8879504d139e673c85ff1d2a02fc00093cb25f64df40ea805d105a4f8c9664e7980024f2c05f92fb105a4f8c9be81d500ba03143cf88a50fca06243d088970f46221c41393f51d02061c0d787b30e8639e40f985f30a62500ca02814b1c8150160d88e8d1c15500e05f800127964bec0ea8e8d27f7391c6f38e4316ea092e104824a9d1b01740a54e818366)))) (q (q (ReplayFast.packedGroup 6 0x4fdc0f1807d00ba03143ce87a11146225c3c4883107ca0b446f389050c9a37b476243e58f2a3d2c02e83e51d863a7c7864c798e861b9c91986ef0cd21d141c3934b1e961d847438c7898b34f9c62c4de79e963b1c3ba8eee98b31e549fb807d03c6026c62c8f4b058a017406287a1112e1f743a1878d24663ca4162800100ba1d147668f15041619341e78333049d31663ca809b10730e1c41c8f4a948f0fb407a84ce90731d843a28aa881371d0c3c692330f2a4fdc0f1807d00021b9c3a286f101363d2c41c93cb04d63b7416d83cf1bce0ccc1a98e470abe3a14080853b274e4d440c48c590d5e317241cc79501363d2c3c6808927ee078c03e87431dca291c07082b705ae0b3425583e51d863bb41f6864d01de20e47864a479dca1e547a5878d1bce291c1648ecc948f1d0c0448745050200c425484ad04fa0a0c37392330dde19a49fb81e300fa01743a380c50f3a228c3c98b751c0612ec9eb80ad0d92291c6ff932b1c6f3b34711c64d1e5137fe34f86a5265a0624521409b84c21e340448743013603842558031056e1d1477282cd04fe37fc70cc0ef1de937fe3ca86e70e861e3491986ef0cd2022425583ed094e4fdc0f1807d00ba03143ce88a30f1237ec3b08a478e921d1c3a284cf0d9202b4523818918fe31e434e8c829bf701747978f231bdb00f423480728137379c130809a9bcf03bc0738ee51dea4f5c701409b8f2a0ed45af86e70e861e3491986ef0cd202249fb81e300fa01743a38745018a1e7445187931e961d84772827d05020a0c01884a9095a026c0c48c7f18f21a7464186c927ae380c5bac0370131026e256828300ba03143ce88a30f261b9c37786690e8e026c70193d7015a1b24523ca4f14961a7452347f980ba1d14043939705023b240118031040a083c1648eab018a00ec3ce87f7114619143fc93428fcf4d5c3f347958f2a3d0a549c1d71d2d241602e84d9264e017441887dd087e11a498b8ec48f2b1e5416982b701c2034c2d181e300fa01743a18f33246612ac1f68ef51e523c7407784d9007a11a4955483988d24c8a416c4691e391ebe92683d525811e5600087490e861d1c3c6808909c6129c25586bb004a0fb40718441099d1e362d18f328d471afc1754499850a1e12220c0f50d99063607a8a92830b1d1404382d9050200c43a184e3095502fe35e86450fed001e16c8ee480034f9c00080bf01be03743a18185000e39cc91993ff27e5001e0c68185017e00049e592fb03aa037c06e805d0e861d1400381f503e609bc41684410f1a48cc24c86a30f7a22943cf80c51c5a4dc41c38c6918c638643568e988d4706440c98101070e393224cc0dd01be00040c281f504de02fc9e592fb03aa01746f3879501891106416800703ea06340c287430e8a06bc24c84410d4648cc9b8838718d2318c3568f4a8d474d2c9754441835e126441680dd01be00040c2800703ea09bc0f9818d088202fc9e592fb03aa032c02e8743018a1e7c45287bd0fca20ec6fd824b24661a8c08081950ef30e1c78a46a39c9a394c00993ee84973c3c1c3824a893320b406e80df0002061400381f504de07cc9e58de71ce1001e0c68185017e00049e592fb03aa037c06e882d000e09bc0f88f4b058a3a1472387790932064496e87bc893300049e58007105a06147a582c51d0a11043be8e4f031a02fc97d80cb01a201743a181af1cf206cc6fa9337009a2dd474e80b1007612b40378789114620e424c86a30d5e0bd46b74007905a000422081851c9e063405f93cb25f6075402e8743018a1e7c45287bd107637b40f88f4b000e064400881011ca2391c91987ae800f02fc00093cb25f6075402e80c50f3e229441d818d08821d0c71189052466001c00881010f5f4fbc72940078e86241491984411c4602fc00093cb25f6075402e80c50f42225c3d9879f114a20ec3ce88a30f1206343d78e411d224fbc0a58531000d1ebe3a19233035e02fc00093cb25f6075402e80c50f42225c3d9879f114a20ec3ce88a30f12063422081b31d023a34298800727de37fc99b92f31d55001e06f80d700ba0f8c00387af08b124160d78185088202fc00093cb25f607547478e5103662412711c1af017e00049e592fb03aa3a1472381b31c6e37d26f6c79f114a20ec3f287bd25f607543a181f71bda064c0c880111dca0e1c7878f1924664fbc7884ded83aa032c0688743035e37b46fd8eb51e1e3a2c91981b103663c447118df90d02013424c84ad01613ad63a18745070e092c6348c63246638f63b093fc9bf73a6478c8e3d070e0a0c0ca800f04d137b69c68e7887830e1c3a2932884db39642d18e52831b061400081d501be03743a183c103ea07cc136826f031a37ec3c6923327fe4dc41c38e2d1c3237b2716ce5f09ae394a70cc05d26f51e360f981f5030a02fc00093cb25f6075402e8e8f1ca21e3408092e69bf74f2c77093ff1bcd09be13782c3058a3c3c9ff8f1884df4f2c76e8ee127fe4f8a0c6c26d078207cc0fa8185017e00049e592fb03aa037c06e805d0e8603143cf88a50f7a1f943c6923327fe1e540c6818f001e040413792fd1cbd06361e0826d0f2a1e8444b87b30f3a228c3e681f50bb207543a1818d070e4a9c74547958f3a228c3e6800127961e523c6ce511dc23c3c08093be84db0f040f9826d105a1e346f6ce191d31) (q (ReplayFast.packedGroup 6 0x1f43a2802d01f6040c140819503220e1c73c4007a7ce001a762c5830ab53ad60629303029537ee3a382df26a5026e3a38dfa800f1d0c04d8001000e17e475a85fc9d83060c3a281d7268a3a2c75cc353079d3ad63a48eab8b061842754c57f0c213a7e0eb8e948f031e0474cc3e307d23ccc743c74318f70224255478189b61d0c00085fd0a6201747438444800f026c0038b7487cb2c2c58886a91631001e003809b09d23d2c27286ef0dce1d1c78a83e50d92002476686690c9a2c24585869f161d0f9600080e10e8a001c04d8f15079e0ccc2748f4b09a201f402e8e9503ae0f949e583531dca395c162878087cb026c74a81d709d23d2c27084d100fa017476682c90c9a0f943fb820b1dc931d663a8c7f0d4a31ea63ac745265a31d2624c2bf05923afa623c745189231343548c469d030cf4738c68117e92dd62728f28800f4f9c003482d80d20b3c07142e19c061e5477240738dde1b9c5ba400785c24d2c41687430136000417084e10bf2001c3a384db1e9600f416e8e1126a500f6044874309c212ac1f683e3058601f402e8ecd1e3a082c01e846900e61e2445187730fb6005495880ff02020cdc7188e5702ca3c0a416c7430136000417084e10bfa14c404484ab07da0f8c00382c303c201f402e80c50f42225c418882d26953846044874309560fb401284a70e8e0b3c07180f5241d20b602e882d08790b861708f329c1f0b749ff42e18136001c1708e7109a20e1c26b84911c1e3d2c16e92ce9c1f1d1400084d1076a1bcc3738e0f1bca4bac7088ed5261e0cf41b28bf49bcb1bbc37382d30d7a37c433242e1800e0b0c0f0809b00fa000402e8743018a1e8444b87b305c23a041e08f25261e13946f28e529d030b8400382c300fa078402e80c50f42225c3d9809b0d463a7474082dd1d324d8274ec74300021a8c2fe853100ba4cec7084e99859e4b3a740c7430136000435185fd0a62001c161807d03c2017406287a1112e1ecc2ec8dfd1c9331e4721d33d1cad3846797930f1cbd31e60f0807d18f102fe02e80be8d4713942748f2e85c3001c170848d87823cca170c09b0e8e123417086a31e7613a46fdc2dd26a51a8e6fd82dd1e950b862468007058601f40f0805d018a1e8444b87dd0f3a228c3f9809b05c23cec7648ef109d24c5c32286a30d690b8600382c300fa078402e80c50f42225c418879f114a1f943de879d11461fcc12f83b5013600043a18013030a0b2c2fe82e10a62111432286b50d7e0bac77a448d891a0b3c7998dfb800e0b0c03e81e100ba03143d0889710621e7c45287e50f7a026c00982ca891b10d404d86ef0dce123479d84e916eb0b4c33286bc891b001c161807d03c2017406287a1112e20c43cf88a50fca1ef404d801305960b4c7a542cb800201743a181850bfa14c422286450d7a3d2a0c2c4e91e95001e0f0809b00fa001c1658ee5030a30fc9a542cb8e86000427085fd0a62022425583ed07c648cc1da805d1dca4e5c0c28b5f018a1e743d088a3112e1e244188dfb1e52017421e844508d219347624007800e0b2c26b8f328597098400382cb03c2026c77283e5091a026c0f082cb00fa017406287a1112e1ecc5ba8dfd800201743a18ec7261e13947228de5a6d217f25bac0870596017406287a1112e1ecc3ce88a30fe60ed400087430e8a2dd406c80e10bfa14c4794930f0a8637f46f28dff84fe0a0c1724de58f42225c3ee879d11461e2402e8031040a083c12482470c8a0cf49418e4308c637926fec05d27ca053c7244b75810e00043a487430e8a09f41418b750f3a228c3f982cb05ca3bba246c2cb00fa078402e80c50f42225c3ee879d11461e2421a848d1d924d0c124800500dd123603e8ecd07d2021c02e80c50f42225c41880010e861d1432684450a6217f40708281040a1fda1f2c08700fa0174062809b00021d1416693c70f2a09f41408283040a0f946f8848d1e4937c63a4874316eb13942fe8de70bf112363cf88a50eee1e74451879300fa01747548dfd007612321f2c07d00ba03143cf88a50eee1e7445187931be200ec5ba8ec91be60fa41f24b7580ba2dd26f8c79f114a1ddc3ce88a30f2601f402e8eab1be20fa401b83e587ca0252003c09b000e3d2a6f6c79d11461e247688e10800f098400084e903c237b46ff80071d024c3c7278ebb1c8e3a3e19e92ba9d033ca4738c4d31e6537fe15e82c71d7d001e0008ded09d2078403e805d018a1e8444b88310fba001c7388ee11bfe0b6494a4e718e8613a42fe853103c201f49878e4f1d7631e47234e4f8e8e0b649a94dff80ba1d147638ee1010e0b6414082050491001e3a1800109d217f4298805d1e660fa42228645000e1af26f6c74309d217f42fc87490dde1b9c16986bd0cca379e2a1861098f3040419e935098b33d5416284db00fa000402e8745018a1e8444b87b318b23b4c16d83cf06660d4c9de8e5898b30b1426d807d00ba082c5bac64d0fed026e04d8f42907319346394795859a4f5a246cb75012a12341f2c1870029026e9f3809b0f2a0f9441c8c5900123c5262cc79527ee01f40f1809b07ca20e47a582c500ba03143d088970f6600043a282cf1e2a0f3c1998353120b4ef472b43e581361e343ca8c5918f20f940778f1505a23bd21f2c7950f1a026c62c8c791e9602243a180e109560fb41f182b72466) (ReplayFast.packedGroup 6 0x15440f1805d00da1d0c37786e70e8a2a7c5798aed0d52098c340869f15d64ccc919866883c7051462c81939dca0b5c0c94195828a316405f80010e8a0b7c1e781950572078c199807d1d9a0d4c04d8e570d5e37f408081df2611078e62c8195057200040a2874505be0f3c199807d00ba4ac43f087db10ca228c3d287f3018a0bac0f186bf1bfa1aea0cac14505be31640c9c0010e8a0f3c199805d1dca021c9cb92b705023b341418205057648ba0a2cf150326051405f8007070e1d143a18c6918c61d1c36489051e95064e1308b74828b317c03e805d18b202fc5ba93cb028a03143cf88a50fca1ef41308f15017e001c03e87430e8a0e1c49f81950326003c07f81af04d20a0c14382851c62380c757809b00a6033c0574b7598be01f402e8b7516be03143ce879f114622943c487bd18c23c5462f807d000e0e1c0ca800318cb01740374c619d9a317c03e805d16ea2d7c62c80bf000e1d0c3a38ee50d923d2c630864526722232630c087018a1e7445187f30e8a1fdc1028dfe98bf078478a4b7596ea001c3a1874504de3c525bacc590e8a3b347728f15058e021c16c827d03c22dd262cc0bf1de931261c3833d17e12dd6141807d00ba4ab2549c7610c9a3592482c69f18c922363a18d6f1ace1aa46b1455198923d2a165d2ef05823afa137c387153d02fe00080bf059e09bc2688551259e4fdc7a584d70595154626884d309b20b2e3a18f431e6638442fc426f817e0b3c0008a93017e0b3c9e5807d000201743a282cb04de0f3c1998353111a4b3c7a585511dc9223603e805d1dca20ec2a8c2c5018a1e8444b87b300ba2412137c2cb017e0b3c9e5800700fa017444692cf04de03143d088970f663c542a88ee50e861d1471e488d96ea1abc772883b1e2a31843a18745070e1d84634483b9e961abe2738f28859702fc16793cb000e01f400087430e8a0b2c1e7833306a620ec3d78f4b18be04043578c590bfa098429882c526a120ee16580bf00020b3c3a283cf06a60ccc9e5800700fa017441d8f4b18be1abc62c84e11dca3ccc162888c8d5f10d437386f10bb2157c3574c5f859602fc00082cf0e8a0f3c1a98e56911b031462f8f1d0f3d1abe03e8743020214ec6988d350d5e4d4241dc43500fa1d243a186e70de213a46fe860d0abe3b9472b8c3f020214ec698826526a10b2e05f82cf2796001c03e800100ba1d0c6f68e2d111a03143cf87a1114a225c41d88311e2a37947a185f91c22098479983e918be0b2a6f2c07d017e4f2c1678ded1c5a001c3a187451bca38f61c38c690ec23d2a716c05d0d7a3b943228f151d323d1c161846f264137b605f93cb00fa01746f68dfd111a03143cf88a5107602fc003807d04c23d0c270818518be3cca6fec4e91e8537b678a80070e861d149418de584c202fa2a8d3cb000e00043a1874518c217f42fc8e9d1c2215441c38c630d0237c479245518a62017477085512676391a630c7430e8a3cb47748f5524660e1c7418f3698bf0fa49f74c5998b23ba261fc7430e8a31a462f85e118a92a4e0f08ec08f0307840f18f1680eb017403a40bf80021bcc3738745017e0b441e783d506c22a4c2688c1d00e64c3c3c04c1d9e964fdc26d933c95273b3474f80bf000e2a4c60e8c611e95307616887af80021d0c35d88e90f5d2a4e74f80bf15263d2c03e8ecd00020b443a283cf066630fa3eec79d0f42228c44b87890fba017460e4c618e8a0b4400083cf066601f461fc05d059203143ce87a11146225c3c487dd183b01bc00282469527000405f82d10e8a0f3c199800700fa060c02e874b0e921d0c27484e7130a3b3474a8f291e462a4c16082e1011606cc0e789c095274c04062498583c62a4a4bfc2c1256102fe78a800700021d0c37986e7017e13444bf8de5187e3ca4919930f06ca38b47a58ecd067a30843568c1c92ff13443a1878127ee3d5426d84d7263226123c0c4d10e8601cc9198ef91e8502fe0f0807d0002017405f897f1bca2d7c06287a1112e20c43d98f4b0f0237f405f897f03c201f402e80011bca2d7c06287a1112e20c47a587810e8617f429885d91c9125fe00387430dde1b9c3a280d501c2139427484e1030a2dd47668f330cd219346b08d650d021a7c7728d630ff30bd413e40bf9d9a078403e805d1cf202fc5af80c5000e1d0c3a2897f24663d2c3fc838718c638f463447f98e8648cc21a81e100fa3d0c630877d059a1fe2630c06b000e00043a18761130e318407182cd1dc931860c1874b0e9203d41708e95039e06cc9f4497f800e00043a186ef0dce1d1433489851bda19344bf8d6118c235941c387610d3e3ba47778d62817f000403982d30d7601ac7768ecd1dca0b1c10580be9cf30784003807d00ba1d0c3a28e7916be03143ce88a30f123d0c7a5876118d20e1c77293c71da23aba6f6c0070e861d147aa8ded25070e1c3af8c689cf30784003807d0002017427184e71e663d0c7668f2907d20b1c062879f0f42229444b87bd10623c8c98a843f088a395c23685311cf23cfa791c64b1e8d3c76452883a9e33021c16680e29e1b022425349858e861bbc37387451e5a3cbc33487611aca31a46b589850d3a0e1c6b78ee11ddf0b34776c745010e09f476fc2f701c537ce75d87951be537e66fc87951db939e606d86f30dce39e40b0816d06b939e60f080e101aa))) (q (ReplayFast.packedGroup 6 0x1d0c9198145000e017437786e71cce39cc73582bb094e3d2c33484db0c9a4ad4478935c8327051400380010de61b9c3a282d1079e0f541b092af1ced01b60a2819300021d1416d83cf068e1d1454f8001028a0f3c03693a883c71d0c3a28085000206b407d802d259206bc0a282db079e0d4c19993cb00d201741758aeb019e134403f92d1018a1e947204193828a1bcc373819303c64abc70c82cba7c20f541b041e381da001c7314193828a00043a186f30dce1d140c982b7079e0ccc54f8085255e4b240d68361035e00b407d83d505020b2c5754193828a00043a18745153e02140d6802d2622064c3d7938500ba01b43a287751e96078c26d84d70d561a84356877d1552098c9994775832613440a287af1bf5064e54f81450fb60b5c0c9807f01023b8a0c9d3850f5e051454f87db05ae0b7c0f18f4b00ba03143ce88a30f12064c34087751d911f6e3a18745010a00040d680fb005a4b240d792af028a01741e7828106662bac03f80c50f3a1e8445188970f9a1ecc0fc81491c811ebe0a28007270a000402e86f30dce1d1416883cf07aa0ccc1b092af1cea399c04087dd018a134424887af18391e9602e87a1112e1ecc97646af89c6026a253c0070002138c743802f250e39da1ddc7a51cbd078e7788ed90d023bf20c9c7430e8a021400081ad020a386c9aa8eba828b4fc478a814500021d243a1874703260eec9e582cf05d6078c04484a70956291c41643bb8326001c00087430e8a0eec3578089246612ac739802f03591abe1dd814516be064c9c2800100ba1d0c37986e70e8a1fdc04292af035a0bac1b280fb059a1abc2fe85310fb620d43408ec91ca6082c19e814d0f6a221c3ef824f0c923ce241ad2af1dc6391c0f288348fb7017472f8eeb1daa079419e87db0f6a221c3ef92b08d5f0b343a18745010a00040d680fb255e001c9c2805d01823d2c41a877d0d5e3b24729820b0ec20cf45fd814904c61ed4599888705de1f7c61d869d049d20d63a18745010a00040d680fb255e4e1402e808109ae1a0475d8e47067a05243da88870f4603140768e848fef001c9c2800100ba39cc73e8e671cea078c035808109ae4f1c3ca82cd1dda37c47328deb018239ec10380e70ec21fdc34e8b18877705145af8193000e000402e87430e8a0eec2fe85311076122c04484ab006200bc1f192871cfa399c99f84db088a20d443287e12756001c02e93171cd120ee0c9874300020eec2fe85310bf210d40a28b5f0dce1bc441d92af1d8920ee21a92eb000e017473e8e671cea078c32683e9278e11147328835040e21943f0824885d71d2c3a487430e8a0baa0f1c00726c5064e0a28007270a1d0c48280c103264f2c9f18aed10763b9434081e295db036c9e58a9f255e1d0c3a280d5000206b401680fb120a13449ca833327ce3d0c72b8ee50a7601fc9a84aeb9c8e4e9c7424a9f800e39da0c9c007120a030407080d5028a00043a1874516be0eec73b92af035a00b407d828126924f9c0c9490581c20354003938500021d0c3a2818509c239dc79981ad0d0200b41408ee487771b9c0a286ef086a19a400386f11e9639dc7668f430c9a4abc3b08e570abe14ec6a3419389a24e1402e819300fe03143d088970f661f6c3408ec90776394a3edc05d1cbe0eec76a419389a2038406a805d03263aec7238081067a0314981935a8f4b1a0472343bb867a05220caceeb0c9a3aea0a2cf1505a6001c000874b0e921d0c3a287a5032a4f9c00380010e861b9c3a286f101aa134427184e909ce03040a28e771bfa3ccc95781ad0102395c2af80fb0a7634d462a83bb1209051600384e90182139c26880db01aa4f9c169800100ba1d0c3a281451ce601fc16192af035a031472880fb0f42225c3d981490fb60cf4763490587724d423f9c2c71d75065678a93e705a6001c000874b0e921d0c3a281950f4b39dc175c085259206b4010810505cf0bac0714195800e13a406084e709a2036c06a8195058601fc000805d0e861d1406287a1112e1ecc17387db1cee37f495781ad0f4a395a3edc007000201743a187451ce64abc0d68e51005a03ec0a4833327291e9607d8e2685cf065403f82c3000e13a406084d100ba03143cf88a50eee139c27180d50f4a3b341738f328f4b01fc0039385000201743a187451ce63b1c79281ad0416124c07d8105002a00e4715419584c20652175c0f503a50b8696a8788832b0b4c000819500e61aec0358eed1dc9065617082d3000e035427184e909ce06540a2819301820b1c17342e181ce0b82173c08109a2001c02e80c50f42225c4188e771bfa3c8c95793151cad051600380010e861d1473981451dc1065600380010e861d1473381451d75064e00380010e861d1473a8ee3028b4c4c0d640c183ca07a472c92af1cf502fe7618f4b0e861bbc37386691e1e19346b04007a7ce001a01ec5970c11001e17580bf028a00f40c984d10182001c03e87430e8a3bd404d8ecd05ce2a7c1318aec8327064c77a403d85d606540a284d1017e001c00087430de61b9c3a28f1501360e1c766803d1e5248cc79984d51c864cf419e836517e100f605f814509a2026c26984d91e6600f47a14195832a0baa357c7431e3d0bae0a287431e96136c26b81e39e5248cc7994195828a02fc77284d11c9d051605f800718b205140ca8f4b0012) (q (ReplayFast.packedGroup 6 0x1849ef40bf849e1bbc37387470e8a1b143308ee5070e061437786e70cc21d1c36287490e8a3b5472f8f57067a2fcc05f8bf7098a19cc23d8bec800f3ccc00380df01ba1aec06887450ff21bcc373819306ca001c046818b035a3b941c38ecd01ba037c35e80cb01ae00043a4874304d60cf419b8db91c96011403c817508a24e7a135c7490e8e02fc2628051028a11ec90542698b2e18420d6c7490e8e132c7728387091a02fa0c5c18b0327001c06f80dd0d7603443a287f9000e07cc3a4860d1dca0e1c0c981f31e85064e2d18159187d02fe3a1874517ea2fc42478bee811b01f400381d501be4c6c03992eb16be02347888ec31e963c3c98683e90c9a064c7268101017e1a0476e8df9278e3a8c02080150eee22943cf882f018a4c540748e88817f064c72686f30dce0d9476180df00e63d2c787864d0002373c37786690e961d243a280bf18e630bc0c4833b14863bfc0cac16f0399064e76180df00e63d2c787864d0dce1bbc334874b0e921d0c0a1929d1d16168c05f86811dba37e43ca81b3039e28aa046cf33000e037c03986e70dde19a4379808d06ca064c0458795035a065413483c11be509a619e84d7070e391a0cac745032a0e1c738424f800237141c3826a835b1b9c37786690e8a3b5472f8f2f27b60cf41a38bf283271b9c37786691e963b343a387490996129c711824e831707dc003408d800e037c039874b03e6064c0c540079e2a02343a28007010e0b341408023003a1e5437986e7035a051407b826901c60d942498f330e8e1b143a484cb0d47395c7a584ab0d430cf476644ab849e30cc354869d1875124e07b844f00f109a600380870e8a0b341408023035a00b400e86f30dce03dc0b480e306ba05842268078835b023400386f30dde1b9c33481e306ca09a47648e531e764d0c19e81ac84d31d1c3a4879509961b9c37786691e9609a4246c4a71d9909a671b824f8e86306c617848f180d078e3a58145032705a41ed418b8dce1bbc33480010e86370c6f08dd30bee2a4c6ee408d800e062c273808c83171d1404382cd0502008c77686ba811b001c3738745010e0b3413e86ef05ea199435b40078dde1b9c3a28007011a4d8c0f081df0f023c447618edd1e96393498786810cd23c3c05f864d031631ca046c1931cde0794060808d1c7d064e0f081df0f023934046d30f00d9001e97d800703264d8c0f1848d1e2a1bcc373836500121d0c3a28387011a3b247298f3b00c2082c080833d17f62fd43b086a91e6e093c27285fd0fc214c443287b702a1023637986e706ca002421a838704d603dc25583870e861d14491892517e22fd424885a307761a0424981011daa3d54351820b0bfa14c463c81510f6a1ecc44388970efe1fa43df801504d2063c01a808d050606bc0578e08891b078c0c993630de61b9c003836500021bbc3788669091a373c7888ec31e1e3d2c726864d0d0202fc61785a306763c5c77f81750ab64e82246c6e703261bbc33481e326c61bcc00383650e8a0e1c2468ec91ca63cec9a1833d17e512360f1819326c61bcc373800706ca123226bc745067a394472f83bb107112361c3848d0957129c1e08ed4894f0cf472b448d8dce1bbc334874517ea2fcc3408ed51e5e0d1e3258f5684d700043a28dc31b723a046f041e383264d8c37986e7000e0d9476e8ebb1c8e3bac19e8195086a37c43a18ee904d61d8461041959dd61bbc3738ee10cd206540d6c75d1861064e73b80070326078c03584e71be206b2175cde70bf906b616986f30dce0d943a48747035a03dc071808309963c543a18745070e249449f8943127a09b4247833d1d91078e37986e706ca1d0c378806d0abe078c7888f0f1e2e393429d85a315bd078e0368073070e1bc4373855f0e92183416281e31e650b163a1874517e230fc769833d1cb1078e2d18dfc835b1bcc373836500021d0c3a28dc31b72373c2fb8c4883270b4c37986e706ca00043a487430e8e371476e8ee31d76391c03280f7067a064c27380e3010624cc49684cb091e249a0c9ce470e861b9c378806d1dc2157c774853b0b46304a003cee5000e3c549b1848d1e9506163408c74800f39dc772800700e64c3c7a1878d0ef20b4c03380010e861d1449f80e301ee37620a2c0011bb1002600482c305823b0a004c7f31db9001e772874909d2183427380010e960f6c9ce8001000e05a46ee40078002001c00086e70de20e1c0b681690aaa17dc61f400782d2373a000c74500020514003819305b60f3c1998353030a00249a281e309c20baa004c185032600240a24185828a064c000874505b60f3c1a3874b07c22a7c0a2819300021d1416d83cf06a60ccc9e582eb058a06140f14193828a00043a187450326022454f81ad005e12ac07084e1079e0ccc0f14193828a00043a18745153e02140d6802d26222a7c95781931e960b16003938510161a049af4193828a00040c9874505be0f3c19981e309d237ea0f1c7430e8a021400081ad01f64b240d792af000e078c9d381e71d2d078e72081dd1cb101b62748072800f051403693e7000e078c004c6af0011078e0a2806d27ce001c000874505b60f3c1a98333279602243a18a9f259206b40f182eb035e03ec2718aeb058a3d2a003c06d011200043a187450326001c0d6802f0956038426884e30aa21f6a003c06d0326) (ReplayFast.packedGroup 6 0x488a253c3f32439124e024920a892300046ee448d8002376a230c0011ba9111e0008dd287fb00046e843c18002372a1dec0011b910eee0008dc4868f00046e142cb800236fa162c0011b790a9e0008db884fb00046da426f800236ca136c0011b7509ae0008dce84c300046ef424f854e1d62037d3c500dd031614180c483c701f407f81b1031d075640181cb91121fba0e4c0ef26a906b61d582ac8353072c3ab81c8832b161438e873883174e940fc40c5862e08da05fc06b08c101b600386f30dce01b495782ca80db4e14003806d05a21d141e780df017e4adc17a86bb032a3d2c3a1818b000e0b443a2806d079e037c05f92b705ea1aec7a5874b0e921e540e781f107aa123c0628195188e12ac0d48e671c7e0cec73641a9831209820cac6ef0dce198205fd385000e0b443a2806d079e07d4951929b028a065402280bf035a4d8c0d48078817f001c03683d505a21d141e781f1028a065402281f525464a6c3a587490e861b9c378807903aa07340b8855903523d2c1dd80bf0d023aec76d8ee7067614d460941a9808a001c1688745079e037c068929b0e921d1c03986bb08f60bd40d441d587aa0b443a283cf03e2051406f929b0e864cc417a86bb1e960eec3408ebb1db60cec54541ad8b463d0a0cac00705a21d1403683cf03e2078c0fa81d501be06547338e631cf639a49b18deb058237dc35e80e903590656036874b0e92001c0e7819505a21d141e781f1028a07d406f87431dca1a047a586bb0c1a0bd412789ff04c62742127c6e70de2233c135824f02e21562135ce970366381a127c743187e098c5b18b5d0bc22d520cac00705a21d141e781f503e20f543a48747091e09b42d18e971da63c1c703833b0366132c4fa406d8e961d2436f86f30dce093c1b0814500da1e540e78163018a233c0b5873d032a09843a18a2f0eca28b2130c48f137501b60a286e70de6093c1b0826100da1d2c3a481cf02c6233c5258765149205ac939426181ee001c37386f306c24b043a5874904c24b2c9984261800e07c416880f70106038c022874b0e921bcc37786f10542058c03c821f039a054c01980b1088e10241fe406d800e1b9c379824f06c207c43a587490e861bbc3a381cf04c24c3c03686691e964d8c3408ebb1d0a37d477081b30c9a28ac24784cb1429098673b874b0e92001c0e7814505a21b9c379824f06c21d0c135826104de3a5a130c74b0e92073c3a1826104df168c4628163119d098606a8ee9017e0984703426b9d2a001c4c281450dce1bcc127836103e24b04135826e8317223434f818a84df001c37386f3049e0d840f882d12582051407b80e30e961d240e780810e861d1477286811e96139c13e931b02c6233c4ff826525a109ae16880f7130a02042d18ed31dd2381c03082c1036603a496842618d7606cc17a88bf1171093e1ea8006832b292c3b28a488293228c3dd40c58e921d1c26540078e96001c1ee400981fa0522003cf150e960f6c003800900d20ddc9ca802d250e07bc37392af0de24e140a281750ab205bc0ea80df0e8a1d2430680c51d22394c79a8f370c0614d460a8c57077234fa062d3cb018a4abc1678e571e86017c9678e31032a14ec07e9228817f02fc774419580be1af4322826b04de4b3c98a8f4281831d149d540099e2a001c0a280850e961d243a1874500121e5416680c0801300240ca93848353131405941959e66031677286811e9500261698007028a02143a587490e861d14004879501830a0401681ab271e074a004c007255e1bcc37383650e9600240ca83db1e66051437786f3043e03dc7728065255e060c9c280850e921d1c062804500f206a405984c508f61024039806d2442030407d8e570d42078c0a487b3112e20941de826314a906a616982f526f21ada062c749028a05d4308816f1dca01fc95781e3270a02143a587430dce1d1c3a286f10566132c13e81d3259206ac9e681ef01f615640d48263058a124424780c5189a297462241a98e861d140d48b63166a0ee45964195800e1d2c1ed8195028906a60f184910351078e02f80611c8906a613e874b0e92074c9e68e57018b03143d088970f661a840a441958092482c16986df0dde1d1c1be81a901be01cc35d847b05ea18ec11c40079cee1d2c00383dc8027083411d4007832a001c00980011b9e078c1274195849e06540008dd5000e004c0f14195800e093c009819503c71d1c36280f7059e4f2c034874b0e921d0c37387470de20bec1ed81e30566011403c837702d205d412d86110be6092e228855a832b4f2c0008de107823712009cf151e66001c135826f27964bec167824f09d21aec35e8645028a1d2c1ed82f504c20e1c1258013032a09f674a80e91c05065607b874b0e920652137c4d31e51004e0098e9484971d1446b4013858603dc0f08069018a1e743cf87a10f46228c4528897110e1f343de87e51062209c0098e9b06664e5400e802900f220b423181f9087e092a127cf151e66093c003426b89ce383a127d3cb0e861d147a18ee50b4609ba0f1c06906ee4e220d6c645256906560ca933083270194024807883171a746b240bf8d023d52046c0870e961d1c3a292d904f9001e9f88e771e2a3ccc04687490f2a1bcc37381e306ca001c377874709961b1433086a2811b1bcc37381e306ca001c05f808c830b))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6e14380950f364eca70fc08705ae038a70dc05f1d691f9e3f393b29c33082c9d94e1180ae00ca707c6231c131c8c37d4e0785e60eac34b80a50561380e0f5810b02c137fe2a18dfd89ca117a6dec4df1b7937ee0ec9307029d37e618283b1065937de16782fa9beb1c7c1ba86a08f8f024c25a87c7037537ce07a80b29be3098c34f916e9bdb0f1418683969bd7175405681d29bcf29fc540867714f1379616883ce9bc30e041964ddf8b9618426eec6150c61376e27785630a293766097832c9bab04dc6e9c37d065937462e587589b9f172c2934dcb8e3e1a8a6e4c5010b75371608281a49b8713ec9404dbf89f6149a6dec3f308b536ee3178db98fa621fa6dac68d0d99304e310822b0c7910ce60984b2885310a400f84329b67014425d8d6787da10aa6b2c7bf0635358e37b86409ac3179c3044d478f3e12ca698c5c509f614a263cc307245931d6426886b0c5e1b542894c7389f614b2634c37d0661318e0ad87250abd3186392835e98bf106c62cc4f90a55315e427851298ab1e8c3444c498dea18f431d805707de10aa623c4f90a5131161d48758987f0ea41964c3388421902618d269270530be392815b06bd30762b08608983717245fb4c138f2a2102603c72502b615f42ac4bf7833e16ea5fac62100652fce42f884f0a292fc6310861f00652fbe1778ede97db0e943ac4b758b1a18225afc1310a512d560e5881c966b1e94596c11b03752bb63de829095d70bd41ee4adf82e6073254fc2f50d912a4e180838c95171a8c1ea86c694cb083c13d4a5d8f6e291a52ac6170d11291e27885aa94570b5c1c9936e942b12c43e3c79f0f8d0036992800d049127fe00d823693a3171c2df447987d611e422c498580a202c24bfcf0d18f60fb4907493f81ce03bc80842e187d211bc170493d807e017c074892700124bd43c94927836e0252492c7030dfe08f2491c5cf03a50b8621f82e100b9241602280b091e317c428085b891af07ac08581a4919f033c06686ba918b0ce455148bf8b2e183a45cc111060e0692459c1e5067a2a8a455c5010b86179c2dc48a584720ec4451c23904760c24196489da3ae13648e346538ca6196437d48978c4e1bea44ac5d30eb10fde2ea80b287eb0fdc1fa86fa91270ec419548918b9a1312446c3f10855222e42f85a49113072c1464887860a0caa440c3ad07b521ee03381f101c521e61eb875890ef0e1c0f0818e90eb0f24071486fa5be0252436c1f51075219e2bc84f925012196081816090c7015c215485b87e210ba42cc037036601ba429c79f095d211e19d873e908b0d5c1a786fa90770b7c90a47ab8f561e5a3aed35903f50abe157875c90730c041c448358ba214a2418c03718c920ae27787de905318e43ac482787d610aa412c0310859208637e875890274e940a54811a47208da405c14b25ae0642403c33326a11fe627383eb08b51f7e3ba87fc855f1f7c3bf836a85570abc3aa82aa86c70cec1b147b58f6a1de23fbd2f50e7d1fbe04a87ef0f2d1e461f5842e85cb1e443c182e487e30fc41f786fa8553013c15484c30165093e154824e8fe720243fe47f1806e01ba3f7d35718c90d8e3ae87df244a1cfa1adc35b0dda0d8a126c24d263a10fa2abc5570ab11fa609992088fcb01fc9dd47e180f6387a3eec745246d00260ec80088fb7076474645f7800217da3a0c05314c901c637e874080bb0174038418f80fa063a123c061048d026603d8098813b01ec04e419180fa064221fc063087d025603d8094892f020424b443d80c610f2222c0630889110e031844284930184124424d80c209320a8c05f02a1052e02f814a829b017c0a6414f80be053a24ac0810929025e03d80968937020424d41958dfa06523ecc89d10b51f5e44e88748fa722744364015912e00523e5c89710211eae44b87aa876f228c1db476191461d823e4c82b10411efe41588068f7b20ac3f847bb90561f2a3dbc86710c51ed643388588f67219c42947af90ce211a3d2c8670f911e8e44488808f43222443b479f911221123cec88910dd1dd645587748f2b22ac43d478d905221e23c0c8650fb11dfe44388128efb221c3e94773914a1dca3bdc8a50fad1dc645987708db7225436d477991261b6a3bbc8910db51dd644586da802b1dec00a47738eee00523b0c773002901be076805d00dd1d76030897e8e7f040402f92e883c7075c0f1473d80d24e5239dc3a324d91ce61d192668d5f021c92446ad810e490a355c6fd0e7d128e04484a2816f020c05b40b3810602ca31ec6ff0c790cbe381832e84ab01a412a44a581121292254c08909510976034825c84b301a412c425780d2095a12dc06904b50a06043828084f3021c13c427b810e09ea13fc08704fd0e663a283988a531c0429445bb8e8616ea2dec7430b7916fe3a185be8b731d0c2dc445b80d6116a0b0c06702c102c604180b0815f020c05740b5810602d231dc6ff0c75190e37f86428c7f1bfc31f46418dfe1902297c7010a5d14ae380852a8a4f1c04293452d8e0214b203cc06500f10cb6381832c86631c0c198432b8e060caa351c6fd0e751a8637e873c873f1d141cf439b8e8a0e6a1cbc745072d069e04281a6834b02140d241ab810a06aa2e0c7430b811176035845c88bf01ac22f445980d61162036c48b00d9030604380c089af1c6c92c44ab8e06) (ReplayFast.packedGroup 6 0x35406980d10052021448085f512721c6c12e83cf1262259c4be83b912de0624466497da31a429419d914292cf439c844833b21a924e61e886a2926324c44be85e5133924c62ed85e1130d24b6069892b805209523b8c3b70ee124061e885310d4603540688089010a1bac2fd85c0917b22f44988769127122f6461893507a224b449988c7117a24ac48049338b0239b2495c9390312167c06a80d1010e021449585fd0bca43941318932925b0f440448085125a24762e189118b7e1bac474c5990d41230e4618e7091bf173470648c382da3b341e88e610eda39947638e8b0eca3a043808ec711be230c2e5899c91873b1c461875891bf1dac74088df130606244748263134523a67448087010a436c398858d21c5237e34788de91870ea446187650ed6020c04289a31c1a259c0498eaf1cf23f52461c76b010e021413188e912220da486d8189118638344c14911923a38344884e659cc23b1c74583d101a603440138019079e0f6c1d481411cc9237e46f8ec31d22098c4744ec381a6020c0148085012609547614df1877237c2474c0890106021c0499009091e23a2761cfd51f820cec7e74eaf8312261a74fc4071d3b1de474cc7b30a2539d634687589cdf17542654e638b0e15624d5d053208206cc7d84813902608021e8c38311f60f444d58e618eca243a706c68f1da526ae3b58917135537a62c5852692c318c44a5c79d1005245e1d58083010e0bd474c48d185fe0c721e8c38311f60f444a548c7875a39d245bc72104950f5e2e58577188d0f461c188fb0106021c0428ec707a20f5c45b8e611d863a042e888e911be06240498fd08fe71d9447f43d787a205b41c188fb1d8e034c014825504c6231c1ea893311920f5c3f98ec30b96245a3f9c083010a1fcc73148c787a21d5c06980d11cdd0f5e74885c3122d0f461c188fb1d8e0a0c76680291d3a25841e887411cc2231a1e8ce8907a20f5c4b08de90d1a234470688b691a30df4468496184c6245a461c8c3031225821ebc3d704c623d21ebc087010a43821e8c083010e02141eb8e9f07a23abc041808505120a147e943d187a222dc0c48ed51db2398274fc3a907a20f5c45b8283003200a411b8e9f0312383476a8ed9870e398a76acec31d0223a2468c8d1044623ba769c0890106132a764c6170c613a761c188fb1d8e3b247458e659cc2098c7324e6f879e0f72732c0d301a20f3c7328e629cc3021c74e8e61036606d48284e619d3a020c0438faf03623f92706c083010e3fdc0d990fa9bd3022404287590dc639bc2df88b711d2020c04281891bd238340db8e609d9b034c0688089079e001a764cec31d02035406886110c1a15dc2fe4e919d222322763c3ad1cea3a12762c48f0b493a0604480850b8a3a02761c02700320df40a04ec184c6123c8b59099067a44ea75fc5151d770c7475ac7bf10a93abe7e8828b21b13a7e0418087010a3f34867828721a13a0627d85be9cef0eb40418085039d1fce740833d206e420c0db8fc082db034c06887f302da39dc1e7802701a2058474f8e5911f53a8e2ec85a6933326643b489ae9d3f0e0c46581651cc53a060418085217a40f40db8fce9cef05b446d802701a2058473b85891d0139de46d80d1004e05840b68e769d331a441584e8d8f46207273bce771d0324d41dc89ae9cef0e0c73649298f3a18ba0b6ce9911b61fcc0b68e8d1cee0ed474089291ce20ee44878e9d04c63992494c0d1004e05840448085031224a274ec083010e02147e890bf036e40fa74cc16d1d323a6e3b589ab8eca26aa732c9330772269a494c96f1252399428085470b8125be4c383b9125924a604488ab0b8a24a41dc899d0ae225ba170c4d305c139de73b88bc9d1b1fcc7468e8a9d331d5c3a98083010e0bd41584e8d82da034406983cf1d193a5e06980c705f53a460c489809d1b398c740c7572715263e1be83da922f1db44c7416d804e034474681610b061fcc46388db01a23a340b3816d122e034c1e78e809d131db43b589949d03062474483db075239e673c88d4922f009c0688e8d02c2160c48b8e809ccb020c0438387201a06d48364e63810639947319055036a3fa2732c083010a3992746c6111d093a2e3b288cc9ccb39948614e89810602148608fd5036e4102742c76d11d93a0e24983e0988b1c0c6224e818eda25f273cc36911a139de1dc88cc918f1db44634e6f804e00643818701028139ae2ee85a6922f022404285010b7d1fce73788811cd6236c0a18083010a0ed41d68e750352045c09787f30eda24c23f9c7f30eda245a3f9c70d06060da418e87f3068124a64948571126139d604180850b9e073a738c765127139be041808502ca06a2735c02701a239ac0b08083010a06a40b288fb1cdb1c743504e6b810602140b381a89cd306dc0d88fdc92971d944a54e65a08606dc7eb4e63836206cc7d94e5f836a3fc272cc71d0b121a82729c2d5042a095a728c2cf1c95393e02880b295832b4c56084031559393610d821d0df5392e10682569c93040470d4e47894a31ec2e38dc89c8b020426a83b69c8703ac0788f5e9c83180c7d14e3f81ea0a5c0594e3d83da0e4c0d24e3789ce117a13cc2cd052a083c13c4e2d8eca38b265dc67b0cee32ea716c76b1b4d38ae3b587651991388e0338e2297ef14045fb4e278c2e18ca711c06b0ab9)) (q (ReplayFast.packedGroup 6 0x6dc04b420b80fe082c3b94f15807e025e07480969dd31c941b24ee7804a005c2e58f148f5703a43d54ee58dea14b2771c06500d63e5a770c5350ad215b42c489969dab01ac0328f9708ce3e92763c06b00d21c8433249718bb2036c06b806b00ce019401280210de21b9c3a182a71d0e4a1c2af853b0bee25c23aec75d18c91496333852502e63b8403590770cce05cc2924e41874e069a4b9c8550f7e0c82333c0651d8e3b547c745258a4a1764035860f12e6199c711c46d1dc525ce77785d91c4601ac03380651efe3e647208f730a6a25ca333c06b00ca48c2292c4631dca199c7738f1f1dd211a42368f250a4a46fa792c6671dce184278bc94b0c693ba677286671dce3c7c231806b1dd211cc78b91ba9e470b0499a4f1f9dce199c772806b00ca3e5c0328fa100ca118c2328f931e2f1844292c025002e149478ac5cd08553c461d281a49e1f1a443ac4eff80ca3bfc1de4f07804a005c38086ff085d126624c83ba9dff036c0348065004a3a1c77ec06d08c13b9e7728efd00ca3b9a77ecee500d605cc76a91969df3009400b842f0d2610aa333c6670b123bd64cb876513353bc619e91ac9ddf473423b91d09dcb01ac83b8ee19dc201947b5466780ca199c7728f6a801720cc98f9225264a002c0a54ee58bfe16247728eee88cf119c7c94eef8cce3bbc0328f8e9ddf199c03281731f413bb630e863c9dd71bd4374855a9dcf05cc7c74ee58aea3b663b489ac8ccf199c76c8ee51dce05cc23b8ee980d64732773c06b23a13b962368ed90cce05cc771c46f23c1199e3338ee188de41f276fc7ff0641199e03590768cc7199c37486629dbb1a5c9154edb88d2464a76ccec71dab11bc8d04ec780d6465a761c5310b391eae0db87aa9d7f3afc86381b51fd93afe0db81b11fb53ae634b80ad099d3a2e06d80251d1539260ef8e489d5f3abc7b48f5903663d9a757ceaf1ebe06d47bc4eaf836e06c47ae4e91844618d23d5c0970f56047a745c68f09493a26346863a9cf30eac4d0c2f507c126362e38c4492f31c7c1bc86a292a71a543ac492f80ce01940bf47df8fbe0c6a2c4c9530b1225e406d80d700d6019c2fd892f0bf125e606d80d70e3a17ea4a9c58923be019c85b806b12a614dc8e7495380ce1624035855d12f124de38f86a0925f14042ad45898706372c2c4892f0ed224da2c4c0d701b616242fd8e790d461c6c4bc8953087626324a9c59b12a525e64bc876912e526364d087691319254e4ae876912a539e6035806900ce4664858833b229d37ae1d98dea9ce30e8c3ac4e6d8b921d62732ceb52705398617a82369ac71a541188d630655383630e86648f6b1c543da92768fd71c941fa47e5874a0e623e1c5c903a51f06910845a8f370b6c75c4799819e033435e418f87da128a007d27f04a900161c38287000a063c001800f0f3500163e187c10fd61e643f28005012937e61d391fa8f370ae43cd4df18192031c1f680550065202e0ef81010362202a6f6c0f300f1359e1d981cf124604149424d658f461a0a63ac7a310c1269e3ca87fc934b0e846f649a389161a0a315c7fd0f7e1dd4450862b0e692666033806502f1261e30b861b19d9260e3a283a10eb1260627c89778e4a1bea4b7c40512cf185c31746d18da21b4c75f49658b9e18324a4c3731bf12516201867b0c5d25062028c74925b1d543a9891d839e073402680b29223187431d490f8cde185431788ff895e23de3d7887091eb18f431d80571acd23ce34f86171b761a0a477c5dd0b4923b63ca868291cf0ecc34b80ad05612376206841f0065235602880b680e3230c45e83d102da035406980d111ba235447983cf0d7a23fc03883b90d4a464419d90a880e3034c46180710052095406883cf010e021489f90d7070e451246ec91711ed232647b876b11f501c645e891707a223bc03886a311ee232447d4071917a245c47b88ef00e2232633888f280e323bc06988c307a205b406a80d111f62354479871d0ce6239c1e786bd11fe23741dc86a500e242a446488ec91df230c45e891707560f4406980d1121e1c6c1e788f711f60354069867711aa23bc47f88db077223d435d8e790d3e4642487c8bd122e23dc3b583d10d4623ea485c617121318c4483cd6510e524062cd920c91b7020c043869504620aca465c5930d41230e45e8917128a1dac4a488c30ede250245ec8bd11b5232606a80d10a6217842fd91b9067246a2461c59907a2483245ec3d1117a2404461892d11921664350890902da035406980d10e36241c35e83cf121e1aa41dc90a923220cec8a348c987a224b4463816d01a60344043890b1192098c1e788cd0772232a485c3d1125a24cc0b680d501a60344042890b0b3e06241e785fd12ce244413189770bca269a488c087010a436c869833721b9242e1e889111216098c0448085123a2602488c96f0b8602240428910921724b40b680d301a2021c1e788cba272425c19d91609187240446388bd11860f4406a80d301a2021c48588cb12ca237c4d483cf135e1aec6f889a492cb2594049898304c626924c1c16d01a603440418087200a3f1c19c83cf200d25f61d4832a9203230c4cc83d11cb2240249cd12321260cec88e4901920225d43b4897a920324e4480485983ae216249cc3ad07a2034c06883cf07b524c638d86a2920314c445e83d102da) (q (ReplayFast.packedGroup 6 0x12442fe853103be001c97c8807079d22d618388b491b70ebc46d4949825e25226f6c0451bd93c561c18e589d9b1d147664f118d221a3c7878f11019e02d40598ee1003e12a2788c6910d1e3c3c78684a51dc2007c05b4f0f9cbe3bc40594ef99e1a129427d83ed0a593bc600e801f1ddf09ec773c0e109493b8e0cf85bc9dc31d543a98ed5833e3b0e2dd86f924593a3e03e807f1525358e3a98d629cbf0334067827b00621292711c4e905b2038a2a1c4e50a8611e24cfc29109661ef4424490d80f601fc486899f1c17088c1484d638b16182265fc19f0a1932e6106825495db2bb44424999861a0d72482c2e307c1234e2bc8526918b161c2ae48b587460e5a437c2cf04b52196016801b047909661068258848f0cec123483b8df20d82405c04927811fbe4328180848f081c12347e389d21f6e0fa85f88f5b014c0a047aba33e46ac34091688f4f101c71347938f26397c865478b8b9614a23c0c7150e161c446d446ad8cf21ab23bec77d197e1a74662477d8d4a1a7c65c47738e46187432f46b78d6e48c23b0d22d052a1f7235bce231ddd1ad655a86ad8cfa2c12333c407080a2aaa2fac66b0cf219dc65e45dfa0423e54222c0370889149603280f31075062e08081b301d2062a290c0f31209146e107823a8a1b13ec2dd44c38c4a00ca25cc3cf074248b224ac2150d59111607387ee886f03b4632418b83b2062c46243f789c216d42fc43b7875e358a122c3810d4508964d889c5044626ca0e4c5cf07663c3a0e1c6b501c21ada0a3c2cf04ad047e02880ae8187032400b83f7015d025e2ea81d28003019c00080651eea177c000806708de42e202dc5d10a5900562788512801b0f5436640018f02149433385df0002051c06183b708c63c1c0328025002e0034217842d0a4216342be84ad002a025c7ce8f811ec6130c02d80f1023d016e07e806500b6047e43c8f8c80b707641f484d30102036c06b806500b60aec3b981c90a763c747d182250929025e03480651f09005600b8463004a10b4256842f0a1a03f40348065007e00543d58f7c802b005c2318025085a12b4032805b002a3e02006c0fd08c601a4032805b004a005c0e1807b007e3e747c28f8109a60fa40ec81b701d20054256842b0a1a16342c9811f001a1e9c97a8761048a002200ac03f00f603f40ec80e9002a025a112c59f0be9070e1db846301fa01a40328f9d1f0a3e047b184d307d207641128f8d0386052c3dc8837088a192c7d241c380ca0edc298853b1f46070c7478f070b1a3be443c422588c607640328f9d09a602040348f8501fa016c07882bb0ee60894298853b1f46382c0e1ce8f1e0e036c06b80c9002e17d42c4859d0a3610842df80b30386254a061c0db004a12942318147004a036c7438f070cce12dc25c88790ef900563cb9341260a07240a580c3086e00523bec14709760004032877d00f63d8a3bec00100ca3e040a384bb095a00040328f6303b2000429280fd0bbe01a4032805b036e03a478a934103923e1415d8f8c8ee707640788e1a887308dc32043b781b2035c9a7800683931ec40e493d08553171c0d3400d81fa386c1db85310f4e0032112c7d10f9a4c141db81c98872052a0a3c0011da900e6074886e801b202c08f40018bbe11bc292866700d2051c3be87e322aa0004076846f08d200e407e846300b6470c89a8c65040e1e243c5822525ea12ec3ed91d9086e02043b9400180b6003423184690f5a11bc00080c923860aa443c918a801b076407680fd03920aec3c4935725ea4b943ed843b087200323f1c46f206203b401c87e318c9202e286859c8fc706dc0ec80ed27891df62379114828f14942ef86670f02051c23791150bbe11bc3c0852501fa118c3be85211d1e1f8c0f387db0b123b0a3f1c025002e10ac25680390f624d0404b90308efb177c23785a388d2470a0a3c46908c6036c06b80250042051c2e185cd1dce173c30381a7094644248e090eb237a14ec2d1880a828f1634231846908de051c3d680010efa462a3d6cf071e351df643c8ef92385051e2c185ff007203f4034805b01de31943c4878f06ee1df446988b511ca051c21b843904021d841db824521f91e4e0db81b11fbd1e0629281171331005601f807b01fa076404b80e90f2e1e4c9828015076e091455142258192009400b842d01661f8c31482830f5a1e041124e8f804a005c2608f249c3346a48ce868122cd1f9e033817c83cf079c29d814a8fc703240128017016210ac0d787e68f5346ec23a91d08bbf177c035910c8ebb0e9c0e645df80d6019c3f187a90bbe076485745df9dc61494076803908c601ac0348067229a42bc8c380fd03920aec3c4875d25ea17fc3ed8ee1239a22d42ef47e78a1a047a3d4c7e31dc61494035806900ce465c8a690af01fa0f5477893a68bbf076407e80ed0072016c3c4878b0f1e4bd41db87a90efa1f6c08f81fb0a6214342ff85df0b1216723f1cee30a4a03b406b80c900d601a40338021002e06bc0db81b1229a42bc81290ef03b202bc0d28283070a1f8c99b8297226245d4768820705821f9a3f1c02101ae06941c2806700d642bc034914d230e3c440e48e8f0f1246b43f18e3d1c3245d2792c52108553c7e2e384ca9e2301ac01082bb058e0b048c08e3d22b9070e06b80c90042005c0e18f11015d1ed627787b4812f) (ReplayFast.packedGroup 6 0x28f452a88850f9231ac3b38c6f1ab6320c51c4c6b98d628d46ab8c8383122a4a52ec7690ede293c6b78c831b3a062452e8a54a08312dc7d78a9e896f1d141d284b719423da42e688211fe33fc43b387651a4d3fc6694876b1a553da67b487670ed2345a7b4cd290ede346a25bc3a50e8a097c6509233091612dc2e691f710423da401088f30dba1bfc82087670eca29346b6811b09e23fc482150418b9a41043b58d7114a2367c278811b14aa21fc4279043983a1452820ca4f1b6235bc6ce811b09e2295443f884f0a2a15842b385551a9d12de80284b7207f403481ed0110ece40de3b28d8aa02340346c6876b1b1d40363b4876f0eda36c225bc9732466122c41084b7201a40443b38d57146a13c408d8ff10a2a158478a8d3b0aca11fc656501189162bfc806c7690ede293c6b7811b1e6a3c546a7497392e6401e3b4876f1b5940168028bcf979e1d9c5e950058ed21dbc5f44ff190a2212c3d1925b0d0e3fb63ad85a49b83186c6e04fe9805a00bc14080e118f53dae06e80df1ed53f9600f823c9fb713bc3ec4025804a3f6a7efc5030065375654f84e318f60fb46ea4fdb81b631ea7ebc5cd10413f4e39085549f9f16047e3c71d0aa93f062e6860c9be3186c3878df09f631ecc4384faf89c60b647b54f9998ea16aa7c6c4e3153d3e067b9828101c231ec7bfc3fb07da18ea52eca5d110522ee16688ba9ee70874107863c9ed70a040188c7a9ed317349154f678a0a00ca7b1c5710ae632b27afc6f50dd215527acc41712213d5e1af8f5583d6042c0d34f4391361ffc426831d1e771b6428a4f35a3d649746ed4f2d8c3a3c4a2c2c71d0b0a1552789c71b0cbd3c1e2cd847e9aff1a7c3548d7e991f15ac2ba8c8e91df13c44774eff8a0a1bea72ac4f1148e49742894e2f8c2e38bc3174dfb8dba1d6262acc5510c1328617a86cc833b138c3644017833a005a138c7ef02fd06766fd849f0942022413880ad0766171c6f5819d039d09c601180d9050106761d9819d03323bfc13882cd1caa328277fc28101c6083c77ac2f30569395602982b49c7b2a4c93493749c5f36e43444dfb8b8e067c8ff85ba9be310643454dcd8876193a345c61b0d521a2a6e0c7d910fe1a226dbc11b1bb532ee202923e802f005c2e385bb0b8e1d0c371922a99430a0406c8032977b16543044b9186d223424f0c7bf11a126f621287978466190200bc797002d23ce47987670eca36aa479d3771b5d1e5e2e3860c888b0bfc20cc7d910fd0a762cc860882331d943b58be880431e5c3b3876b17d5005e00b829d0b8e1d0c47981190112127c2228021091626f420c49199af61d946bc45f598de1d94636441984be060c46b88b3123210642fa89e1147b35ec3b38d7693c3185c34488850f922a4c55045f59b121d946c344198bea10624dec7430b8e1bf491549739b121d9c6c2491997222f245e686170d1222143e4838d05fa0c0c5c383650e3e3cd2479c0170b8e1d0c1d287590dfa3ce437f86fd04ea068c1d28017053a171c24f84a10112122c26783ff12323cb40198df100ae0ad417b88f31386046c717491b80be37ea479cbc9179a2f4c5e78de711e5246637e8ef4922b05ec23e8176813325cc28c4017802e11142fa809892272ee43b28bb691770b64363441985ea1062459c21505aa0a023f0c765149d1e5e5f4876517cd10661d584188beb007400d828101ba0692222c0cd01960a0401681a48133171c3a1809902331bfc915409d8ade15c42b18ca08133127c14e85c7002e1d0c25683ab01121d6437e8099013a046436682cd050200b40a08e011c5e3a4c0db839594461d9451041198ed21dbc694409d8042235c1418419059a0a04016821502823804717803f0236046404e8797260a0e5220cc2b5041e08f21cacecb1e2622cc72a409981121d6404c82cd1c79026636e86e50042235c140802d042a05041b28e2f1c023a4c0db89f313c2277c1dc8f12802f0a742db85c7093e12843a1825f01120a0c1d281a3072a0e4c13a8759002e3cb4019803501ca1bfc37e84ad0506133c02a80570096106415a82f71dfe3d146f38e0101321e5c9828e2f088a26f40db8e92888b1bf47a286e10dba046c08c87e10bea198432f873d08b20ccc298815b029a11146db47e18dfe1bf435a8a3c8beb32ec2fa8a4c802f1b74245801700ce01a4035814106ca157c37e84cf07fe3c1c23189131c0238bc3f0811b0eda25b23f0c06900ce01943f088bb1b9a370419e8db692271bfc37e891312322ef448d89150c2e1a242778c5798ae21fa14ec49f052e0a740528e3c9e7334643b28d1a9e6f1d9451c4f3597a23cbe3b28bd29e5b09cc0d080e29c7b02241ee802185ae38f40f6802101c53c9636c831c9dff0b6435d4ee38e0e1c345c74bbd8ae2158c5de4d678b9e359a002c2bd0009243e201890e8a4b020c292420b80c2082a233c46f08cd26063808980997719b465d4927807e249a75cc68f0d991f8601b87e09bd3172c6f44df78b923b8a65fc5c5197d0fde0f783f69bb30ec46ec4dd58baa3ae2465c38311951e6e0f8879a97ef03dc6fb497187523752403c5c917ed002602f8008888f1d0c3a281ab005e4b1c06f8c7b03da001a06bc74500460364140802101ae4a1c97d806700ca0a9c136810100d6111c012874301b631ec23084d31dfe01a41a382bb12e2)))) (q (q (ReplayFast.packedGroup 6 0x122c7f48617044626941d0898310421b743708c0905fe0c7c40187a31c521a0c7178cf49fd31d146168cf09f673b0c2458ca100c62a2c59a811b07e63ecc3ab85c30b6216cc916830d0ee23efe0498b91160d1dc667f8cf319d61dc41118803100a1e743d98e271bb6101466c858519193ece761848b1942018c5458b351f66024c5c88b2d1b3d3ece5968cfe9d87328476185c314d61da452f4ec39942018c545848b166a1d141d0882114d130b61d08820965b1bf44c14849823612cc4218849109e1eec28b8b2d09da060c2dd4b358eda1d947b58acd01262e446bd85c316692e4611184071fd12cd608d89a5074230b47618b9103062cd44024f6b8eca046c5b98b4d134a185c2038b331722200c402879d0f663daa545cca115163cde77784a51e5f138c3624f0f8b86260a777c031003e418a714c61b0d521a0a545c0631942122c7148eef0eae170c2d9839b245a1bb473d90932132185c20390a5012612cc42087950d061a6c5454eef9c521d141d088211501397e04984b29c6b1db47974e2f8d36197a714cca10916378c30b876516562ebc04984070966210470bc79520861a0a6f1c76517b5267e78783a7033e073a148c6e30eb1018e03182910e8a378c4cf83a1144628843b488210b8628726f1c765133e288a148c06319423bbc82a825f09160b1c6f182911a4a348c37e89830b861da468a429184be1d142458e1714aa22143de83a11c5220842e18b4f04460a440498cd10ed233325a7cb530ed22d3a714cb51199e388611180930521385e68e8d1f0dfa1da44c185c31a21378e2458ca104be3bbc82a8063058e278e5db8bb90dfa260c3b485c317610b1e16389e315db1d9469249e38eca33445a98aed1a3d0b1e3b28bb880c73284777905504be1d1424583a100c6267c16389e31492292c41085c314a71da451949e3933e0e843a289e314a620842e18d7914aa21fc3e98a111b7308943d34a1194361da45084d7994821da45184a53943228fc6dc89da93c70e843a289f113e620842e1876913d10b1e4cf806319423bbc82a849507e60b1c3b28a4a933f17241dfc19f13061b8c2dd42c784be122c16383bf0b861724357c76d1e6d0efe4c186e30b76067c3b289dd143636e452042c784be0b1c2e489e313d638bc33689ed0cc61c843578664858f260c37186dd0dc216ec0cf89eb1c5e19b433289ec80c70e846508eef20aa3bc47878e5f092a097c1f98745091606bc0a083bf14a6046c0318d790b8616cc163890d19ca101c6a3876916ce088c049899e9a8f2df43af80931a8e200a672cce50ed233e26bcc3a10e8a20844c18b7b215233da3afcb7d0ebe30da50ac7bf063d018e08d825f0d7e122c03185c30b6624341638a5510fe220c40087af1316101c257498b8ee21da4601875f16891dc65a68c0b0ebf088c302c2ff063d1366674876919fd0b1e044848b03720b1c3b4898b16ca024c7de875f0eb63ecc7df83c70792138c07142c7a12e2dcc0498fbd0c0a28540de41dd9b3e1da46bc41b999c21da4679406384be260c85886e31c52385c71a8de314aa16ec03184d900f622140c183930f7606e4710860501d207743af82c70ee142c61d087451042260c5b88cf12153024c6f14a5394a62f945f188210b864e1a529c48b14a620842e1909314aa220c3d79099080e12cc04990a596561da45915099975e1da45d2509397b61da45e44a5396522f648448bac877f3c3c24a825f07e6122c529811b077e1db43b28b7d19f2424c6c4490d87420c341e28398877f046c12f876d0eca425c52a887f110a20043e987bb0f7a2e4448683bf0b862db467588a784461e9a1dfc38513061b8c7148e171c6a378c2dd806309b2060c1c981b91c42077407483bf058e229a84bcb731af633cc849c5c30126378c4c14a53a732294c3b28baf17b642260498407086629526dcc617080e29541118db90c652bb6111809315da2952777c02d005e3bba836c7af0965415677890550062418e1fd83ed087141562528f732441414e02780b0a0a3252c18f504f90e221cc3df87b3063e1b6428b50438d361b12820c7b30a313fa63d38faf91ee12ca79ccf390ed21db46954f818ed2361a60ec87f109e307428c4f6b8c5e1cb428c4e7d94a21da451b4e7b97d61da45e84e73a09e418c0d98fbe98af14240d185ba93cf101c91e49e393c627ac4f3840714aa13bc2b38c569c5f278c4f584071c5d399e390865e9bab1d141868e0e87e70fcc26f84a48d1729543458bda897b005c6ea84bc9c0f138c35e4dd5802e171c5f686ff1ba912f61d2874505ea0ab4158819d097a093c63d86e5005e0e741cb81ed034d37562e3849f074a1d14044922b05ea381c37186e5055a0ac42dd8397015606841e380e3004608f2697c3ab15d52fb63a28bec9a1719d45804c83811247b4293852907da04a40194a9586d22a52635c5e11a5d313e33b8679198529761f685930a4d12de2ba856d1a71005e00b84b70baa0ecc0568a5d1ed63fa494281ce94bb0ecc2ea87450eb21bf46ea900d12ca40f225bd233096e22cc7d78f6b258e410452e8f691fe2173462787671446343c62981890756208437386ef1ce6399c73e86690c9a3482627cff11a52287c6278d0b03120eac4108e7b0eb639f252ec4b720823f0412f848b200a25cc7c08a5c903f207c1c64a5d94ba) (q (ReplayFast.packedGroup 6 0x1d94347875319ea1364714887f0c12200442785611ac906e608d83f3091606e43b28cf113aa301417f871313be261c26b871b0ac21a8c28a836713c221524c3c9871e6e33b24efc4ed09de3f3c66a49dd8d1e2b324ebc11b209e389a4d9d04110e11a1e03186910d1e1a2c219868713661d945ef869114d126ce4ef80628d0f1a3c1f9868d0d22122c34389b313d6275c53689dc93d7101c34887530916046c4ef876513d6101c34889ed10fe38a453149ed9002213c28c85170ac21b649068367063927ae59a8c1d16ed277e3488a6a93ab0c344d283c50e3e0de424a835c93671a3c3488b49169a38a443f87650ed21f4c5a58b45177a351c59e46878d1e1a343488b4716e627545b7811b1c5221fc42787650ed22dc45b28bbd167e100491f85190a2e2d5c2b084ed1f8d10ce03186910d1e1a2c4d9848b00c61a44788868d0d1e0fcc3458b1d08661a1c4ef89eb080e185c19980930966210c42087d30f2a1e9c52a8683050a1a6c3318a830eb6407c80983ed0862007439e49eb89161a1c3478baf0eca2f7c5d649df97b61d945ef8bd88d0f1a34348868713be27ac4f989ed14db38a443f87d31b7127ae2038093096621043ca8a831c5229ea4efc6870d1e2ebc5d48e2910fe220c3e987af213241b45de8d47172d1a1e347868d174e2f6c5ea89eb1c52024c44187af173510ce2198a6d00c61a44347875318ae3a2c3a685b78e461d14044890d134a16dc7788e4d1baa00ca219cb1d00c61a44347868b0d1a122c3438b8517122e2c5c789df080e10cc7144b1d80c61a44347868d09162c9458f8b2b080e2c743b28b2917bf1c6c593c3830d452c76348868d164a185c6908b270d0621fc3e9862f0cde19b458e8b29177a4292345c753133e3b82343c0630d22122c186868b121a26941e2819f04be1254343887f11061f4c3d78dcd211241b45f0876517bd422638f837906b941b630d906d080e18bc259866d012627c2836c68f20c72ebc3b28bac9b9b1a3c3468ba717b627ac0498b9b89661d94849840117b22ef45cd468b8d1e1a3448689a5033e097c3458ba917aa42244f64433812610ca345c6a90d162ebc5ed89f31106101c049906c977b1d4c5de4c2d85fe1c5c3ba4bf58c361aa46e643bf8c8618f42128bf480c70efc03185c70c1a1d146168f38a0ab0bfc18d504392960c821dfc0630b8e0efc7d9c6ff13053cee9e786cc9e6f10647144f0fa7ba1b3276ac3a70b8e067c2dd86f50df21f7432084bb039d3ace37b87dc932f1c8c1b043bf80c6171c4cb83bf0c1a2cb473ec6af1cf9265e03185c7132e3acc59685c71b5e1da43068d869d671d943b6860d1b11359679d831e932f32840318d650b8e3acc30685c7093e022459685c713061b8c2dd81a11e1e1da44cb8ed49e1f26b476ad24d1d7138be71783209d67046c2e3848b0eca1db470286171d663b0e11186c50d361a0c43f88010fa60c8439786309d67171c3068b6c9c0b18346bd4d658b8e35942e38745074220843068e7a9acb1d943b6860d17a5351e337896e9a434bdc5954cd397a61aa45e548f7896623dc31949e9880e024c4244585863e1a6c6b28802848721fc400831e80c7018c30287450b0a090c51187650ed228847d98a1c848716141218d250e8a1d943b48d23074220842e18d1493c7158423f424399423cdc2c2806307e632843a2848b0486278c4f48769134a0e8466986171a42088c6a380931c0a20842e185b3181a48b417f86ed1d661fb443f82930d060b8c34d86c89d67200418d8e2f86ce1a8a702c745074234843b48d47012626943028c0f1e720bfc2e18759120a1a0c3ad8e051d66385e02780b6920b21fc44288010f7a0c6c14983671209351e6678ec3199934865a88ec3169d334e68e8ec31a2127a62c2848b19420fcc031824313c61d146688d2b16a6347c0498223074220842d9922d0dda27a464c84031f5e389a4f4c59b24b10cfe4e9829284871d143948f390eca26941d085c317722d4c68f8c110eb2185c11182ff0e1a0da437286dd0dc20c6c1cb88030ffa0ed43ce87a310120cfc31886830486192434d86691a41274e17186ca8b0b018c302858513a6292c3b28a490dfa1da47878a3293a7328479b8ca100c618142c289e90e8a122c66989d30742351c717861704461e9c70b88689c5f35e47618a3e9a8f28447618a1893a71d144ed89dd0ed23ecc4e94cd38c0a1d944d289dd143629044fe822305fe0da4612c9070f4d2e463b289f093d327cc3a2876513e21da47d989e88c0b17241d38ed48b0b328479b8ca100c61614669811b0e8a122c7178b912086024c6a38769134a0e8482a8223080e212425985c3108630944008604a0ab365c7618d749a8f046c6a350438e8a2df45bd876916ce3ece1d08ec38b8620825c8cce5172233da717c11b0eca33e46a3cd99134a101c6a34cd397ca1d943b48be3179a2e4637e8f0e8b0b328479b858496ef2e0c3b48b6a966b2e0c7148b7695173bb433186cb0ee64ed22d8c2211dd91616545811b00c60fcc650848b166a3b0c7d987691c5e1d5c2e185b10b6648b417e830d0b0a024c5c88af48b0b1da467481b91806262c30b82230e26200c3fe87750f3a13bc7138cd3080a16146434e2f9942018c5458fb31d86122c59a811b0e8a38bc0498b91074220847f4c60d03b938be03183f30e8a) (ReplayFast.packedGroup 6 0xb1c00b858511fd005e01e82c7067e005c2199233120a3f044ea89651e1a12a44f789d91476285c271819d0062007c1fd83ed0446101c39e823f1e264494897911d0c9a290a163c03d002e0cfc37e8433121e0b1c529490f8dfa292c163c8ef058d241601e833f0dfa2fb43af82c692032f5c5d58bdd121e2e7225ecd9919f2368c4878cc4867f10cc00b833f097a1d944b28a48897b2594525433f8a66005e00b86fd097a0cfc2e68982897b005c37e8433007a122c19f88ef097a23fc6bc86170d8a1a6c341887f1106213c3db89010ed2270a480ca39145e24048f581951451240651c8a2f141a13c42b784050a2523be3a28df88f2b2d0c5bc890f16991d7e2ea84bc80c7496c3ca8062844b2f6c5d78be1121e2e8200bc433007a089437f80171dde12a44c18fc10baa39f2112c433007a005c3af8fc10ebe3c3425480e10062007c1f6827b047e23bc4828901134a259411289fb143228b451f87a705fe1c4c2788617257124063a28cff1b3e2e0c4808a50920b1d944b289ce92030e9c2e7840704463a943ac48ef92ca239e5c889f28ebf39f41d382c70baa1d7a424c769195d1d7e3a287590c0208e43458b7703ba088c756468b8eca1a1e3b68afe8c0338d473d401785ea00f40ce80171e19161637f8bed0b9a1a1a00bc4bd002e239a219c03d0d1623fc2194533a7261d947c044338d1610cc01e853313aa16143b48af91f820b1a2c2c48b1ad636645f284f102361d7c3fe880524b61ecc2d285150a2e18042038d891f8233e2299c03d08661a2c0d7939b023616143b2876916f6365c6c38fc11e1a12a42998cf68b0b10cc01e868b2736046c0d78d9916fa36bc3b68d891f823c342548cf90a67033c017801f07da101c04980b502823ed2219c03d0d1623fc01e88ef0d163f04424843312021da408d81af2466122c48289d50eee08e457a86170446161427886c50d36138c3418c7b10fe220c017801f1002213c3db8141063e38bc28a85a520ce0bfc38e85331829161660c86c505fe16123bbc76916ba2cbc5b284f105fe1c4c30b87770fb21e8c42f8fed0d0524163b4811b16ee07746ac8617044613c44eb83ff080a32bc362869b0d0621fc42789e30a29240601e81af11de1a2c7e088490866046c4808905130e088c36284e318f600c4017801f047e05048344987891635ec6af8f351e2a350a482c48b16c62db479a8f1516b5240608d9233091635c45bb81dd1b1e088c79a89d71aa20ffc2028ccb0b0e11fa477c68b109210cc08d81af007a3c3425480e1019e037c2718031005e007c05a827b034e05041d0922d0dca260c73985d70c1e23bc3ad905f1f7a06cc82648ef8b322c6a424c433007a1a2c4248fc111de23fe7778f2f18f523be3b6876516da046c2458d7b0c2e3b0a424c76509163c3425480e100623bbc13d8f6b1f7e2b32345c1af007a12f4343cf8d1e1910ce0d7803d053a0cfc25e86c50e8a122c34d84e318f60fe41fd8eef0866185c341887f11061edc7e08e7b0dfa27543438769170e2f0438984f10b4a1f642f282fd17761c7437d4687978e2f4c8f58f15177d10ce1d0874508663f5c84944339cf62f642e68fb2867f00f4163cf2f1e190a763b28a8283733cec70340639c522f0c4778bca807b06e4031803d1a4a1d943b48d23053a345201ec0630d221a3c34581b9007a288c3b2876914420a7450e403d8866018c34881b90ea6122c163833f0c2e1a1c1118849012623dc201803d13aa24043b488ff053a324247fc093177a23b4606880305fe23fa480c0931932304417f88ed100623fe18d8367120123b60e587a305261a0c171869b0d9500f664b803d1e7121263478cd1199e1da414e8ccc8d0f1a445a7829d16a10cfe3468d1f1a3a1da414e8d10858f10cc0dc80630d1e1a34348875509161d946688d1f16a6024c30b8223058e269460882ff06d2241418d868310061a6c0e5833e858f097c163443380c61a44347868b03721a34788848b16422e8c5da89e517722ecc04986170eca2edc3b48bb1177a10a45cc84030966407c420875b11d9090e12f8a548373018c347869109161a2c0dc824314961d945248769053a28ca121c68f0ea6090c219868713d233e46728765053a33da343c68f0d1a1d4c6778d9901261d943b488491b2e35d42008bbd196510ce3488b7d0eca1da45bd829d16cd090e5f287650ed22f8c14e8bcc8373122c21986870372090c111840711fe1e9a415c3831201090e03186910d1e1a2c3468243148235e43b2829d147d12c675d8518853b1d4c14e4243837210cc34380630d221d4c24580931092100412187650ed212c44ea8bdf0d1a20ac5de8ab490571a346118d7319520bfc389861b1c52065443f8fdb1a6d12c634687531fd1090e031875308661a1c0dc848b01262124200811b0d1a32dc1218d9f177a06546bd8d431bb621443cf84b08487018c3a9868d0eda38120dcc6870866018c348868f0d160fcc34681b91426286c30b82230eca284450c8bbd13aa281c4fa840505fe1c4c71388690eea13b42778fcf141d06e6219868700c61a44347868d1d161d4c3a6848b023627740dc86170446275c202824317be1d9462b84d9191616dc604860905fe1c4c2bf831f1056335a121c68f0d22261c4ea898b177a2ff464482ff048638a24c5c76919c6262c4d38e28930f))) (q (ReplayFast.packedGroup 6 0x1a4c7ac49e58dfe1a4c477499f8b262792302c5c90c0a267c3498ed493df0fb425448ed89f223b24f6c9ed0cee19f465949ed9b2a19ec66049eb8e0e1c3461b49078da6241a4ebc04d015d005e00b875b13ad27a6394853293cb04c429749e3802e17145ba89d7802e275c4f0c59313bf0e0c90649d7804a14ca482c69117d9163e2b585751939009601280170b1e242478684a901be138c018802f120a1d5c2e981a70eee0b5c37688ca920b163c00b80251212241425445dd8bba31aa482c3f914b9163e00b84fb0b8a00944eb83f314ba129427189870b1e164c482458f8b1e34c4906816f090d27761118a5e91db15ec7e342d9859e1b1a012c0170eb6180416c89d71e1a138c3bb82d913ae12a41f683f9002e23b401249d99ab21da46b8402585b2275c254801f007a00c411f8f0d019e02cc01281dd09b239f45bb809304463fea4ebc909002d269e39186250df523fe02680f5015d1eee2f285dd1a79009601280170eb618023afc495072d0cfe30b8e290cda36ea16bd22d07320b5c13d402585b2005c3ad8909095200c478680e109c61ddc13d89a507da0fe400f890f004a1eec2e98c830a5a158408b87650eda0cfc6758d5b16da30ac11182ff06d21c3418d875f080618ac65884f30af234fa3ddc909121e3c342718777095200c4070827b07f600bc06f83a12466069c486922d05fa1bb447f87650eda0cfc6c18b6d1856185c33682230f7525161b48a8e92131c0434785d1130523b62e98883826214b23ddc36912111d6e2e58b748c9f179469b45b78ada34da16cc5b71502005c65f82d91cfa1c042e289830d1a1a3c47642d98b6e005c2e2870113061a4416c864f1ac62dda327c7010b8a260c348868f0d1a24142c68b7685b3005c2db85c50e02260c3488f110d1a1a3c27d85bb128a1eec30b83f30306122c11188831ac61364049864f1c521a0c3b4869b0eb636047ff82d9047e083433148838446185c38085c513061a3c346848b120a220c04988f70ed2100c2c68cae9107163426c47bb8b8a1c044c1868f0d1a1eec6b181dc8f7724142c681dc8c9f221444187bb0f5e193a4a2c5c509f6122c5c18cff1b3e088c049861711ee0ffc20185270b22332a2dbc017197e16dc4a2898b8eca27ca4a2c5b7002e171438089830d1a122c6f187650c2e1a3c3488baf1656024c4a28ba11ac618024a2c4031f5e25122dbc0170b6e171438089830d1e1a3465f88ed0d5d16de00b85c50e02260c347868d0eca16dc476cd630b1a24122dbc4fb0b8a16ec38089830d1e1a3474586910306315c245833f0c2e262c2db876d19d62db4615809304460bfc1b4831b11da200a4c5c6170e02260c34786910eda33ac5b68d830126088c33688f71bba0ffc438852d0f4a045c0dd49058b8a13ec2938d3107da015421648b18d1a24423ebc7210df51d7e8218e268c9f024c25981bb07fe045c29645a19b1e38a46c045398b2214a216cc5c509f6015c029852c807b1a347774017802e2b5c2d085390d1e00f4012923301120b643628f3b09c631ec01883fb12090b6634786c509c61af463d802f05b1168629c868f0b421bf43af8bec8a73168400b803d2466122c78684a901c2037c2718031005e0fe41fd83ed1e26261c783877704f63cbc3a98add0ed218346888d13192219bc1d0861b0d521c3c714887f0f461f5c4588ad10c9e25947e781a7073648b41da82fd0ec61f6429c8ace930f1a3436245a1802e00f42d086ff0d1a260c48785cd1e71243e3468f0d0952138c54f8eee8b43005c2d08fc11e710b661d080dd078e0b641cb839b0dca23bc0d3490584f6269436682f90e7a24143768664920b0e84071890184f61e561e483968b43005c01e8f0d0952038406784e3006200bc00f8777047e09ec05989130b4234ac68e8ccf16a2088c79c89651442024c7ff875b2005168627189a51226033c3bb80b3047e037c3b28f391a1e347c6688b531822259430b822305fe0da438681a714460c6c04987fd1f9a3ffc2d087748eef1a4454f4771897a259a2c2c40512de12f674c8870888b1d5c2e781a72459097620389d6844b13bc6994063838a0aca00bc0170ea6183400b8691007a1a3c78680e1095200c400f868d047e0fb41fd84e32466122c2c28f1300c6089422284bd19ca1da44ea840716ce35f412e8223223a44bc3269124897b1da46ba44459e0e2402112cf070979018e01e80170d1e12a41fd8f0d09c648cc2c28f130d220384018827b003e1a3411f83ed1e22122c11280630ed211144ea8f070eee088c3b88407225e1d6c895477199c6321c3548405225d11163b48d531ae62754278861b0e1e38a42228c2280c7018c43487692126429484c8cd3080e1e9c8b982892045089634784a907f63c3427192331e261ca43488031003e1a3411f83ed07f23c443aa87530916089448289d51e0e1e541118771080e44a23b8c771022e046c0e98a1a920b261c08b811b03a62902112cf070449161629980170d2200f43478f0d01c212a4018827b0d1a161430087650ed226940ee84d916ee35646148617080e088c27882ff0e2610ca47fc2550cd1161678680e1095200c413d801f047e0fb4300833f134a161467f8b83080e088c89445858c2e1db45b68d5b19d630ac11184f1080e0bfc3868433a572389a19fcd9f058f1db46bd4017807a) (q (ReplayFast.packedGroup 6 0x17ea25fc4bf039d2d96111890a969f05940e64a3398ea1a0a4f2c5171f62259a4ecc22320a9090e2478407002a395442881830f46090c91640bf87ea02fa4cdc407002a03667d886348193032406c81c1860e0c4a0cdcd5b0eca2762064c19b01922b44519819f030620ac4ea819b13ca1bfc1d383831e2a0f841ed8e0305a2266c346898303822d3c351499b870625cc4d6899b09e2217c42782fb01ee05dc0bf8b27822e158428a4a339056279406483a714652c762ac855b09ca17e2519ca3314db1bb4593499b935a266c58e876719cd26b66ad87671aad2046183837f14d9106620091be833703243b48add0336279420c80d90dfe0e9c4ea882b135a1a344c1881103823c545b24b7598162c946004b6f8ed242645f28b2517412d964d6868d1c060e0c35183e1169f05dc37484930c7926b63b7876919fa35bc8038b25199116c616e800e89b318ec02b8236833703240cd926f1e71066e5a7876f0eda1da44f2926f09b236c44ec89ad033616c25abc48f1e692d3e1d38307033e1f74097832e9693033c2fd44198832036478a85c90e8a0e9c410819f13c624b62fd80cf125928b6281920086270df46ec419b874e0c1c4148a47145a1a341898e89033618f25a3c4e11e19066e0cd93c8968b140c37d4a8f89160ffc2624a6d8fba0caa523c139046a0cba519ca3305ae1f7400e8031085618fa514c8dd0c75284e20f863e902328cc3468a13102218f24cec69d1b05266e6758b1d1ab5036606c903f0b920e9c3a2843890a713842524605822e0732259c401247d10660cf85c90c0a16f206cc60101b2276418ec7650eda356a06cc9e508320c7406c43138d1a29b45098313062a237206cc0c9074e3ce429984d909e2123c57e8769201a26b44d7868d151e30f417f84b307fe107c20680d9145248b40c18a470e2f214c43044b38d1a22c45a287171b510c763b687650192279420c83a71e7214cc808899b133a2db467584f10d1a243c2478a8f18560bfc3868369168a0ffc20f840d063a12cc51480d90ace1cb4309861b072e34fc8cf863d1b063a9c2d0c7210b412d16509863b0306184c92b91f0951f0e9c1e28a8f13492cfe2288486967b1ac49264b35841e1f02595c61d0c7d28761bb8c2e9107114473348418d1a3bb2344c68d0c8516862288664883318044f28b2b08321db44ec85a10b6313c43b4876d0a66332c2b78401143a2c8428945a18eda136220ccb2b13ca2c7c06485b1185227d46ac8d8705fe1062259c7750fb21ff4420887f063612cc1448688883333a42478caf08020e9c6c787130ece362c3468b35013a10644588eed0e42015c6248883046d10666c084190b412cd6346848f0a26395442881830f4616844588eed1023015c40845b18eca16c46ad431d874e005472a885110aa060c3cf87bf146612cc18e831b0116045c11081d10ea618f22d8c4f10eca14cc6158cb114a6404417f870d06d215cc00a868d109621543ba87bf0c360c6c2d88d829657032479c4b2589e2123c2b784010a2612bc590c79f10a12c7e1bb8b1e94bb056c7744a4794ba291c67f848f1b5d2c7e1e283a707b52c7627891f0953f0074018842a951f3dcc3e083dc94db28cc3ee863c94c71bfc30e8e0894bb13c47354a5399d610046584a2d8c42187c5164a438822190251dc369151928ce37b862105ad27d66ac84f11a31278e06889f48ad3278c09dc4e10bf502762b4809d191e04ea06ccf7301b1285e514839684ef008c10f827701c515a65198a170ad1036606c8a2c9467340468c856d1921285e2b385731935284622c86629053021401482d68ad332bc2b28d3c827734142b48c96819303249378745074e174c0648a1702764012064c0c90ba60e9c37f874514860c1c09e8829065d03262e983a713ca28cc183813d0a5a284419784fd09fe0322519c13b0ba628cc3a283a7142e4012519c13b147628cc09e802081b3036413d4a3393ca174c1d3852d14221be427e84ff14860cbc064d201046a03245194a438276008451dc5d30dfe1a344c14a338166074a517c3990736021c5144a2d874e28a4019819b05ad28a6189831500652846042808303a1267e0e980f302f1265607080cf05f51f06166827a8833186c20c45458e161c3460a44398dfe39d209dc3170ba60e9c3e084fb1d0232fc0cf85bf09c227d42fd89931422149c29685450276220c16b86f70872404418b87c109f6174c0cf85bf197e13844c9852d02760e9c74089f50bf6149c2a2888305ae1bdc21c8a110ece1da481b44398d1a10e24c9c42107da12923e0c5d3074e1bfc3a287c11326265473a9010932b1f044c985d3074e1bfc3a287670ed21d943ac868d1b15264e2f985d31422109c20985f309f217642e992190b1215ec2948129110600cc91080d10bf1220e37f87450626188437d47c19106174c1d386ff0e8a1d6434689730f82278480847c18dfe0e9c3a285d30eb21a344f287670ed21d946ab8993132a362c673848f133e1f0469d85e523ad287667f848f095d267e2e9899e943304c40e94a178d1a2082476c3c506ee26623e0c4270836104c2e986ff0e8a13e4476857b188e04a43e0871d00660c4c37d47c18c4218743e04a138c763acc3214a1189f215ec2934a0f8cca1984503c4e708b127d606e81f524a1220e2e989e509520fe41f6888293e7) (ReplayFast.packedGroup 6 0x97c4d28c0f172e0c4c5db48298152173c1d3875d85ae48b43ae81cf003a38fc72e83e0897b13bc11184bc81b70e9c41480a90b9e28f401188890d1e18340cb85fd01b6138426580a90d1e028e2e7860d032e028c90b4197874e065c4f1488991e62dec5c4813b11121d9c6a648898c2e02a42e783a70e2217947f8876716fe0c4c01082230c0a30e44d2890d078a097c0c183dd0b4e0b8c44488608c0b2e5c17f885f0ef2169c3d981830c0a14525c4c023170f1d9c6b64b858b2e12225bdc0a90b9e35446958db109de1dc41348cca96ef0d9c1954b678e221c4c60b40258d1e484c01284e112fd2d761bf83da935b1c6c4d64a3da4c602a23b8c4050cf21dc24d6c59524b124662ca86109213033c2fe4023874e067c1cc83c707920e9c41480a9033e0b5c923802301c6127c2f48df68a8b1014645413b89e213cc68240c998ea47c2054c13b019228f4054891884ef022c0e9413b815214cc4d68b670ba6185c51e8277061a0bf437c80a916ba1d9481e8b6d18562424111836919d62dbc1ff84030a4e32c42bc813b0a892dbe5d4831a96cf2d744d68a3d04ee0c3437282fd01521d9479c901116da30ac2b4822306d230946754b5d84ee0c1c054860096af088c8288e26965f49341f04b238d0631d42d4427784ee02a4299427784ee49ac4d687650c2e28f413b8b2316ae2cbc5b64b5781522694486825f030640f469f819b121213cc675848f18aa47c2597cb2f044626b430b8a3d04ee2c8c05485458a8a1d9469f819b185613cc3c34907920e18c24eac7210df6130e31184c28fdb1a3c20a84c484ef02a413b85328ebf0ddc1ed4277935a2cbc51e80a9074e185c3f682770eca3ce40cd872b16da2d5c27882230f0e1d7c61542778fda26b451e82770eca2d5a3f6c617135a2cbc51e80a9074e2d743b28f39207a066c3f6856909e2275461588118e1a20425aec617135a2cbc51e80a9033e09dc486813b0a8a13b43b28f39102230aa5abcd1b0ace34fa597cb2f0eca2d5a591c2771645269e4d3803296af28f41898bd2881f103c2964b2f947a02a41898bd0964f00c411d475f878a1c943af4277874e20a40cf87dd05ae48b424a8276964713ec09d4a3d8eda26b605489ad15f927561e289d484ef0e9c0cf922d043a00c41cc83c90b92201c28085f10b7e09dc93e84a493ab1b743af49ad81521da458d497388a211fa457c68f099d1e9e20389b30f4d229e2818e0e909f101c3d38fb10029204617f83690eea3a743158899063618b439a47df8cda2bda3c3c2ff06d21f7a3afc3770ebd15a634788ee81533c545c280a913aa03241d387450f0e35d46118d371af628f468884ef171633849378bc90ad2354c24785e50b4a217c5cb861b17be35ca3c3c0a901920e9c3a287690ede350c6cc8d1f1b3a2e2c67987870ad2357c592882b196d1e1e6cc83a7060e0dfc408832d033e045c5ab8d5e81532e1478a80a888673ad428b40a996de275406480a924de2e6c2f9884f086633945b38d151a722f346aa8407044617944158429047244aa219c9d516de02a49378b9b109e229c2198c03165e2e1c60a8c0d091e101c11185e509e61e1c713443393aa2dbc054926f1736229c30b884f0be622bc00b80c90e2620ac11c897305fe27744d684f1174610ca4d6cccd1a02123c5d5497388522c8c5d28bb1174e2ed2453c61716ba34b46848c191782229c38c84ef1711213e69f8d891ab62f4c68d84f3109d22be5e789731ed226b430b84f1109e1d9c6738d3b184e123c445484f8c2e34fc5b68c2b19d61c6411182ff25721e9a3f6cb991b1102a65b789d5074e1d142ea8b7b12e63da430b884f135a13c4937900507060f6c1f083b505c602a43b38b691a76309c11187190bca2e5c3f6885f115e0a342d286810ec502a669f8b6d185602a438c822305fe1fb436d82930f7e022c18f811703a5213e3a283a70baa2dec7b4897316de067c5bb927d09da1bac37a86f910520e643ee922d05ae0f2412f849504ee127c6fb84e509d219a44968b7910fe213c1c186a1164e07325b7cb8516dd2dd61118a6a96df3c543b489d5074e1d149378bbd171615a45e5882b16de2f5430b8bc316ea0bfc5c84bc38ed2304417f8bc297ab1da458a4b918ed2185c5e18b9119b22c946514b9189e2185c3b487190ac62e4474e848f080a32325b7c76916de2ee25e5ccdf178e34d46108d6b1a1e101c17f87190ac613bc30b8e9c97871da46838cd1091e2e425dec76f0ed240148038d4f1a5230ec17f86170e32158c2778e9d080a20ac6644bbb9f621e9a5dac4f1080e123c713886924b616942ec8017080e123c11c912697671ecc00a4bab8bca44ca5d4c94b1c4d2e9e1118a76911717944454ba3880e10146434b9d9f62389a5c8c71909e62e423c3c78710d112f625e87a697371bf406485c913061a6478a8568914f2f044538cda8ebf0c343af899891172e5c4454b999ab633ac1218d1a815330ac69f8b9917a5025e0548096933b101474e492d9afe26746c64569874e067c09d86f907320f2437e85c913061d142b48b8b125a37da5c2c5d317092e662798b9785fe1c643ec4b91a4ae47aa5c2c8cb0dd62e125c5c5d516f52e2617f92b8970b04c42c9852896f71a3c4104b798c2e1a1209dc5c9033e0e9c60d85bf13c604ea5bbc19f074e274460d849f13c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175473c8df307c10636027804306ce0eb46f6868d0dfe1d643a1818d1cf20f8411b8031041a259490d8efc831b1bfc34683ad0eb2013c021836703fe063473c80b283ff1bfc34683ad0eb2013c02183671bda02b411b8031041a2f2c0ff848d013a22043798a3d02fe07c496241ff8de60eb42ce8a3d07b60f849628efd01be07d472340438d1a010c08085d50d1206fe02881858856187c31e41018d1a3bb41d68ded01061afc0d786ff0eb21bbc06b83c1059619046d9800707aa0ef416292f9030a0734136816503ae0a9c08081bf0bfe07fc3e787d525c21e0c0c885f704d60a0c05082ad05d221b4729855084d7090424c41bf8dce1bc40b9848d013a4a342ad41859b66001c95e8bcb247602b413f849880870eb46f6868d0dfe06142e78875037e0f0472e8042830b013c6f6868d030a06fc2ea842b0062082e6508236837f36cc1d6868d0dfe1d641e0800d000d06169ea83ad1bda1a3437f88b10416071c0df875907820eec3a186e70de209b41d681af06ee05cc5a78259091a0a9c1a3809d030a2c742ac81f504d5082e4588ded0086175410582b98d1a328213ec2df0eed082e3468bc280874f5402783ad0d1a1afc37f87590e860ff41e083bb04fa010c5e68237050602b417a890f077a001c23082b91d4e0f9c1a381cd25f24af417480fb04161fd25e6c3ad039a2f2e018802d0e864a1495e80df17933a1c0034bc787f2128a5e1c04f01662f0607a8b88945b1bfc11286ff173628b2484c7450d1a1bfc1d3887501511e0606589088b4f1e042d347b58c361ed2093c3b1024d2ef60ad8a3d18c22ed616d825697670b7c35e4bb189ca116a5cecb9d17052ebe2b0855d013908961828976827704ec1128d0c833306642dd4bab8ed22aca2b7cabd15b615bc57e4127a4022e440934ba98e462e9e5c386fa824f049c1964ba587d62e425d1cb9304c62f8a5cecdaf04c632125cdc7251dfd2e6631e86f706552e5e2c6861097230c241858032970f0c3c5c34b898f321b225c3c311006514ee7bb853b1f352dee16e825696cf45f48db838721ed2d8e2f08d3296c33624675848f1ab52d5e63e86a918ed2bb6392850506221bea094c5d323da00cc094852894ab05c40d44a3d8e4a49ea4f5cc5326ea2ee24f1c0ad1cdd25b6097833092b3318c2ce49218b9e208247bc10702121bea445d2850351222607180a11acd057e2f7815f0abd21d62e7875890bf0f1c43a484f8b9e48aa414ccc10ece3312403d21312fe127490d47b78f6e15cc2b38c9c8f6f324c2b68d028f0f1c8433047798ac218423aeca6511691c3e78b831a8d331c1c3858d4e8c57067c2df45a78e1e3512289c22314d112fe1f5845c8487185c34141978cf619dc55d40db891e335a011c0230152173c308858d01510096000895880472c7c0cb81c10046009406d8aed13d61d945f28b7d186e35ac11182ff06d213c431540238152173c1d3874500461be4372875d0eb1065e01280db01471ca447940258152036c2e783a70e8a1d9425f80250df20bf43728307061a1d642b4875d0d32028c5998c21171e201c60540a38ef213c428987b6804b12fc06d8765163e02a42e783a70626008c34c8025166630845c782430446302c2d3868f07fe10144b284c51802065c3c340258152231c2e783a70ef2090c278851312422ebc34780a300491e1e2708ea90bf91de65b18bc70a26088c1b482ff16de13bc2028d351d52329a34cc617177230445a98d0f04460da417f8b650e1a1e1c33d84f319323aa468344bf81b61dac3b284bf163e30ea25fc0db0e523fc43b587650152173c1d387450ef21be437283070eb22fa434c8513097e20462788d6e8ef3036c3948ff10ed61d94189802317d21de46b747b789e2185c5c787b7175d008e0cf80231051201e111884e8f6f1c3474f462b863620143158bb28ef313c4289c617102109de391866081b702a42e783a70e8a036c37c82fd0dca0c1c1868a3d0a2615a43ac82770eba1de458985cf0c2e2bc427887b71d5215142d38e9d04462e0c3898b308a8b101c2a247b789e2185c3db85a71d3a088c5b38b828f6f173c203840504d2322a3bccbad17c62e345e28beb080e185c27887131d391d762e7819f0b7e3a2c3ae42778152173c1d38b5112da348c6678bb7181e34ac11186170eba343424787791d52325c2018b5711ee045c13b47799a0a04ec445475d918e173c1d3819f183617ac2f48861165d144e06d8a3d0dca02a42e783a70e8a217c18387791fe223cc05488070b9e3aa4289860509e21d7420287710b4e088c5bf451397c62f9c5e28513173d1de618686e505fa1be405485cf074e1d143ac8ff1097e23cc05485cf074e185c5bd8b67170e04ec3ba877910961edc28a8117039a060c7518964897f0e9c0cf84bf0b7d217e34c8758900f179c40340db81b602a42e78eaa8ebb332c3b38cc68c0b2e1c6b845a7973a0052289c4f10ee112f62e7861081b7036c51e885f0eba12f46a48cf71b5e35a427784070bca144c425925b0b4e060c41444bd8152173c1d3861711120c4c3028243080e2d8469984bd178918161d38cdd19ae2eb409d85e50e22181460483c50ebd22266b8824319fd218656f86108ebb02a406d83a70b9e067c3ae485f81b628f46828d23199e185c4148183033e343409d848f23e2217c43087a314aa) (ReplayFast.packedGroup 6 0x343a689cd3d1a2606d48604d558d26190a6a3c5d30a59234e27c88d29a8b1d443a781cc9a7b06dc6894d37841a0d4c16d8254981714dc6054d3384be060c1c3839b18a134b62e8852e9a5334a48a891c90c9a4772694cd292296191c8a94d298c9619248e54d219a4206d40d88fea9a433f640db90c49a3334647db4d1b9f76412c0d9905c9a3341640d990469a273f9c0d88fd48ce319c45828b170cd62c32688cb050a262a02338cd11160619c45804d118cda19dc585492b9256038a193c3a9064e0f82687c2df0d753436015842c9a130eb40e74d058eca2b9a681d35918c934060ed908499eb111c1364cef87d2134c21f4ced87ae172c2c681810c1605e4294837703e6043c0b04ce58d221a3c5a080931915338e0d28cdf8036337a03ec07f00fa3f4266fc02f085933762e58b9699b71d9c5284cd5809208f411b8cd38d2a18ea10ac21505aa0952666c23900260c141b883a900a60cb2660c3ed10a506b634881ac997f1d543664cb78bd21822468c11b11a132ce0ad817e920f1b3c4834caf99222e1c51e4ca98af6496264ec251046d326e5c8803302460cb2649c3a3065d0dd61ba8dca9923188c22a866493eb0dcc18289f518d5323e09b85910a550fee37a85bb0b7e0fec42949778e0625da644c3cd07bd321e1d48c74990714142ad4c7786ee0f7a63ac371110d2de630b879d0f462de4318498d8e862632636c05705d131ae1b98bbc98c7134c1f4843c8a1b17142864c6181de0172472c8eb0eda23925afc5d316bd14e62e981310a713156277853c929f253c2f0895c91cb23ac4728c5498af106c74448e591ca178447e4c558b123b62619ced911d530862c88c20984f01a40338c258dee1ba41b04c2386021dd25bccb790442097c1564c2188361c7a60ec68d0836244260dcf0d0d1e25fa60cc23d047630561d78c13860a30361b9832c97c71c745f1420b8bb2082a4b6c3b112d924662e689188c57172431547ed8ba21fb24dec69713792f2e3498c328a4b07d4292492781d2249a474c69518250ae61d182b88e3f17146df44c98e8a2f2a02fc71f06f623a2005c05f0015131e2648753098d302e0ec80c2980b01f47244909921202a2601c45117fb161c2434be785e60bb40714be58d2a2fb25f1c58124b12f8608d938297bf0ebc3ac4bdd80aa10aa3e2d2790f8a4e0a3c5c58d0f152f6e78786c497b30ad415982ed05012f5e14a83d507352f560508ef497a7037406f86ba899b020c04484cc97a305742ad8bb10ab12f3e0ae8360979b2e1c5cd4bc382a60d825d3c6eb0dda04525bbc0f301652dae30f84130c752d8e6a88ccb0aca34aa5b0c3eb0c7500160758004830b061432147078b063baa2d3c7070b4d196e32d86fa92470eb44914b4f89e2145a5a2c7230cc9296652c82b0964b1c8c8f68ba689ff13ec27f9284895312a40034aeb9ee60a0252cc6b305011eee3dd8b631ab1294e06f8f0d000d291e31087d494231c945a242ef85660ad41778280824f08d409349ff846e27d61068a3c92ef0c14707428d84c60a3226cc3bd09b209ba484c745074e21d244ec41309fa14b2445c7211dfd1fd6042808724591f56346863c8f331e6436542e981120ba21fbc5f907ee0e660fa839885971d0c5c3874084d70ef4003826b05951e1633a8b0e8e8314044bb413d8f0e2842080c759275a073a006c00d0d1a1bfc1d681010b9e21d40e781d3027a29645754101875a003434686ff0202174c3ac87410d1a174c09e44d9a56e1e1414383ba827b1bfc1d687590dde260c06b84d90c8104061d6800d0d1a1bfc080813d13061d6426c874185ea4b6c1ee4569841e09fa26cc3ad039e074c5e58a590e820f6a26ac6f70422136215cc307065904f615c84d50b92003409e83ad062604bc1be830b03520f6c24cc1ed250904f626a85d50b9204042b4812d046e4f4c01884a9085622c409e84990eda31bc68d8b6d16c23624529826322e11e0e1318e3c8ad317242ea84d5020200340d48551250a032c06f819303d607bc06e81790b3a1a3462486c50d7a22c4390805708560fac2af4551805a27fa26ac2b90151036e69980db1a910f9e02b863a82030eb4006868d0dfe04044c187590dde190406bc0d7039e074c0428bcb020a296402a800705d30fb4019414b8952187c1f68640827b1da43b28d8718da2dac5e889f519d236046ac826306020f9a080c00d0202261c3468eed0baa172431e86430d9a187c91d82f108561af406f805511150406346800d075a010c05440c381fa052a021c2f5056900361d6800d00861a3437f85d3027a1d6437886f30a5a291c1978421046211040594043808600340808231009e0eb434686ff01861d64379831281870eb404185d5018602cc06680cb019e03d459783dd06e20f3a080c043001a0eb417483ad0d1a1bfc3ac81010de62dda174c1c718d1010e0e0800d8086003473c89088417135444e400d80861a3437f8983038a0eb42b4820b001a0ba224ccd2b1b1e36bc6658cff164a35c21f3c48f1be10ba6346839907ba1bdc17a80f51c9e1902105c0430d1a1bfc4c181c5075a013c91c820a831b2a0c3b28a808087010c6f686ff0d1a0eb42e981450eb1010e1d6868d00860d9c0c682e90baa39e41f080f51c9e190a174c68d031a0eb40ffc6ff0eb21bbc31e418d80860d9c1d6804f031a)) (q (ReplayFast.packedGroup 6 0x3efe016801b04753ef634791f4926f166c49b4ca18d2232827ddc3af17220cba317c4070c5d3ede211805a98d30ea46344a138c3a284a609c3a9190e014c6094fb5860a0dcc6174fb1876607327d7c15b0b063e041288c871f36140c22a855a9f370dcc7c68f9980a601240be4f8d8066048c60c4f81860a0dcc51e4b9b868609447538d6b173638421c3d18f22d20e1c8744f7388a23832516c3050c3a28b44204e4187da31ea143ce41072d0a16143901520020a148074d5987420f6a2d2c11b0b49254e37f89528e2f123c38b8d5885cb01a4172438d8602088c1c682631c1606d418f4c478afa311a7b5c11b1cca14627b4c7430b8e2f7e3818bde9eb310546964f41883614ac37a8e889e6f1a543204f3584c6356a4f3c56713cd3c5e0c18a929e271d9457f4f1183ea17ea787c6f70dd20d72144c3ad07b90a1e143915f05124482143c28b050e447a783c1ed03513bfe16793b5041a394417d8ccd1162015c11b8ef58752304a649c30719253b56066825485cb0834708405d85ca0172166c2cd1da93bc693f82569ddf494c1f047e780ca1f9a774cc7b094a171c2dd4ee586fa15420a8c151244e318a32dc6550cb53b4676886109dc3083c14a827a9da31d4c36640ef81de3b4276cc7b9106e110a76ac29505f505860f88160821f01a41a886fb07e2043c8f6850a887f0fa421f40f980ee03e2762c06501ee038a708c3f11c2130c661893809a2746fc2348fa09357344c4d54ec38a92150437d4b6d8eda2db275fc7250ab106662e481989d7713cc5194eb38dfe1c0c106823c9d53076429b814e94f7014437f870114f53a9602a814094f70fb453d4535810639f4159443d8a6a0b9a008ce531ca20aca005ce1b0016004421e45af83de16bc9634bf389aa08e22d2c4f117e61692751c769139d3a7e08881a492bf062492f495592aa1da44af418ba1ea46cc8d090b9222a062c8184e9d81ee3a66025807897af23d421449af8fe626ba4bac4f90fad0f461d5808506ee2f5c1e8496b8b9e09a24b4c9690ace15c44ba496992d215ac4b54e9381aa034c35e4d1b89de159c28a439b8112021c042839b073e1d5c37c85be899b1a4c266494384c602240418087010a024c8048fd1091e06244a147938f26346a745c58b0c2113362e884210999234e20d88d29cfb0064014823c9467123c51985a493531a3c36247f587421fd248bc917135139ee34b91fc9cd71a345ed4a6d8dda1bdc32f47a988de1ea24d7c9af11f50aae04180870562020c00c808700521a5411e82aa935f25e44d783d1126201c24d7c0d101a625e404380851cd629b425c41d583aa0a324d4c9a90ece26ba68ccebf1a3139d61d582b09ce7170c2df41fb836607ea737c523085d39ae04380851ca9399e0438085074a0e6a72ac3a1073531e60438085074631e2724c5010b810efe34983be9c8f4cdc75c4e3f8d2618ea71ec12502aa15f40be4bcb8ba210847728bca9c5f00cc0d18a2e8f2f1a5421387969c530acc704c0f5016108ae310822b17952f9637f8be49c0f1d4c3624e058ea20f826fcc36707c137de20389669bc71d945d04bb79bc62eda6f8c6e50ea21d3404380830fea0ac445e4be98eca2fa26f1c4071759376e226855a9bb303bc779414d81fa05326e6c76515b927764ee8af49b3f1bf44e64d458dae0c6a616c60315a10b9e1738f4498071c0c37f8049047a083c11c87510e9a37b424982b0967b1d9464c4ad5a57218ba569c7671a552ace103824985760922301ce930c063d0253dc4bb086124ae30a8c2c91c7079406148e18236282a3efc7671b3d0b9e2b0874f0dfa0b9c6e68ae50ae2184457042e78ac2238417385730ae21f7c47086ff0dfa1c0c4718ab30236379c53c892b0cda29ea559c6ff138a19dc33689cb1256271a4cfc11b1385238e537811b13711f7e3a786110dfe2acc57a88e30fbd0b9e2b088e1022e1bfc37e8703150223ec58288f9023627345698671161a19bc55e899f05ce1b743a686e3019e113490b855485cf1bf447c88fb0e9a3cec3a682e70d992b4e37e856111c21c0c540811b139a23e447d81170dfe238c55e86ad15a62c5a471c1170e9e1b8436e87510dc611442ad85550cbe19940ac88e285cf1d3c3a882e692571d3436286e11d8e300c35880771255267e36e86e302b2267c2ac492b8dc21b7437184510ab6197c332815b02b224aa569c74f0ea21d340e98ded02f205643628b3d0d991b1e35986c692571acc49548e389d20b7447181d301e6121a4cfc74f0ea2267c3a68d4503de485a471c06702b624aa470c6ff0dc21b7437e87010e9a1b8c4708ad311c62b6c33b867b0cda2b645568ad508a2156c32f855503e613a435980e30d9a03dc2434dcd8e022b3a6dfc74f0c2136ee391836496472c8c24791f90daa3e62591c48f16450e36180826307190cf68a0909f067a463a44ac7010766225210bc2db252e095410b897c9b7323dc0194825803a20926d9c04d016d365634a82311dd9361e34a863c979b2f34019439983de0e625e3c501178d09ae3a58747055a09aa6c1c1df03ae3dba6c0c4f91aff1c940ad855a9af31c043a185c50eb135ce2e185cf034d2dde0228b769ad72f241f68006980f13e46034d6787ae172c2bb8d6580aa149a6b1c4ef24a9356e1dc8303071135662798ec49a7b056c0be4d0f89d2) (q (ReplayFast.packedGroup 6 0x3d1c0a1804900ca110e10682e906223acc60c817b0c6e105c1a586fb0a1227ba0c5c20d00923db47d5814308860c440828f4702de048c0909083047a2ed420b85210315110e7a38065041a31b47d58f6d0666445423e847b08c601247598d411cce02140698e4b0c8a47448ec84d3088620cc9128ea90e7e43da221c443087e14dc8ed4d419eda01240b78065041a3eac0a1872306aa394c12b80d301ba23740198013047a10246a0812f0a4237140c550838212048c531823c9f57058c85c4f6da76a4a5c0b783de9d3f051c5da83de9ccf384446e83250479388e10680491831054629b81509b070eac1f04d77a4ea1d5431d4d41841a01240328e67074a22d450b8397047a00bc30f830d0d2a28a476a44c189822612680cd771a8217846ce465b8876346229dc53b1f5507866c18f7903b23db20efc1e103be07640f290c283c3196c0eb81e12119196e6809082873f0e7c84881d721150e7e0ef81d921990a1e143839e80d301a4019825704aa1424531418f89c62dec0c785090cb535ee0438e22872307b41c88e9e8c9f193c6bd50ad87420e5a84bd09724213b5676a8078a14f0cec8534db980ca011c6dc46098c1240fa81dd03b0a2242b286acb751505434e5df85671771434652887671499433e3b38d50a197478c3609188a18f07c41ed41eb83d606a23e1c1a903a6172424c41eb8f8607aa862c6fb065a04247084da98ea61842352c6a51b5143062e686cd099603d408f462f880e26cc31750bf83de1384943802f1d0d42f637686f70cc1047e265811f098903262798189019142de3aa8841053e1b32858c75704d142a62c68526a14b16447ac434587d60d1284cc4f90afa149c6c090a5180d041e2c3815b02f642640168505020e092c5de50a587d62ec2623c4f9188e15f46c0812507d6149a686c0191a19427e511857314190506017801f028142660ad817b1966011c0a0509797623baa5cac3eb1b0128a64748a2884132e54502811b18a5081e1048207227920c691d8ea481cf039c4184dcf89f2373a732ce65111d424e2bb8d60a11344043609116a10b1bdc77845578a02155a836c6f7062228a21a2c3450ab5155e2ab85b89b932c6c3b48afc8aaf14046e488d70aad41a628c8eb52009419e75a831ea0bf179c306505d8eda41463b58d3a821b04340b0504d958216fa67dc76f19f5412e3b687651a7d1c5e2ed87169ae31eec6b84125824a04d401941fb83ae07ea7e3c6731f8d092e390824a92eb1c044ba426b8e8a09aa65bc5c3196d2f561d68bd481af1d1406b40238c52008a002c1e1000940de2c8903685b71b8416d4edd8b9a3b7249bc37b126d3da634b8f68881f174420744d9a5b61362448c68f112106b617a81ac9b0315f46c04dbf8b2e36fa648c7211921317e2bc8c5e80871a44021407d80f601f26b3c4f91acd07ae0f592b287ef13841fb504787562f62177c69105dd035e3a580d6888b170c22242258e0608923a0c7430e81010e1d5804282bf1c940af50438b9a09a2685c67b1a150676347819c945f0e845174d1380a649c20fdc0e903f50d660ad8359021d2a2e1e98758859316d490d424d8592093241dc6eb107511b634686b1089e2a2a232d0431a2611b42328f92a08747348dd84731f2d0b6e37486f70dde3f4212dc2db04b532a638e8ca8912b1a4444a48ef81521a5c477504184ae3944310863ca07b0be46da47e38d220bd43f180429e5b1c6c7968e0d1dda0b7465c475f875a1d7a81bc135083a14aa35dc61d1c1a197c16e86ba843f094410f4929925232ea5f6c69717d9408e348922a9ba31c046e849299252214280fc6c5202b13a45ed4da18b9a1842354c11b0a3118c6318894b20091a963528da50d5236aa352c69f0d4a36826d4cda91b621a746d750138e42156a126c4db0c9a0932808c373193604cc93a500f8c4a0a02806c5d10a4d39be02a8e6ea00f15443d647d78c3a1f5a802c301063d3bc61af836105b63bc21bfc3a906fe1a8619586ed0d41032624780c90d05400e5bb8176985f0f141868c2ea00304bc0c04f9987722ce24ffc15b25163e645c389fe9fff27d46434e5d844621ac3ff8d459a8a18c272cc37b1cb11fee78786608fc708e411e869127b11c1e27481f50fc6342404283ad03a61c1c6878b2f1cba13a416f87e303ea34241d687071a1e021459792a9033e1fea35dc4e90d753fee58b8fed8eca2c62763c7671635309e394903e8e0f1f8c68481f50e0e309c954470780d6019c0fa84e9184e17f43838ec71fd5309e035806903ea0b7c274819f079e0ddc6138b4517653fae2748bb28fc717242e787e280df07640374fe98d861d62720c6f706220c3c46e8e888e1f0c043874b5d87522d726aac4171aa92e962708e40958b01ac5d24ac1834a06ac0f785b88ccf199c5608ac49fcf0fd422c4ac19582199c2008ab48ccf199c5604099823602627efc4cf0b8e31ec2634fdb86fa25f27ecc37d0571279620389e49d1b04247ef49a18bda183a342c3af06fa26821c4c6851d1a0e224d3c30512ee269a71ec4490e4a13e4380841d08f62e1c1308e3d147a49fc0194fd787561a446bc4fd5820a069a058c04d01613f461fa845c9f9f097c4d28c6e8497161c1254d8f8f76363a580cb010cd619cc55a4b01956e19e45804fc78cde2c0a0ccc5eb03313b7636e86e71db9) (ReplayFast.packedGroup 6 0x2f32084c7671b350026002820d0092019401c8009060a095406982dd14da112c5c840fd824a14aa075cbb504b2051c63b40db8eca1dac67e40c38e86030a062d1ed191d030e37d803f8a1200fa034c24b0a063d9a01fc507006500e6024823d0c3a3352005c3f912ed0026062832d0eaa2442002c20d00ca00fc4d7800504b224dc5bd81470d9619c446e80490c6e3acc5da825701c2063c06e80c308fa00246b58aed126e1b2c005810901d640fa005c37712290026082814c800b083403289af0216237420b80050a42048423e80c300123a9c0bd4009841a01944d7810b11ba03f4024840d082e001429081210186002c01c81af08f603fc0888237053603ec129863900d20ccc322846303be2a8c3d887b925c220dc06d8cef221a002483b40dba1e246bc43b9176800b083403289af0216237407d804901fa11ec07f82530c72103420b80690caa0ccc32280c308fa118c75980db02de3a9c0a4803903be00140a1907a81b70834032803f135e042c02480fd08f603fc1298639081a105c0348b870caa24dc39180c300ee11f4759835f10da231406d8db902f5050e83b907909a6050a0a4cd410e92035c223414390662a8a08ec5670ae22b8201cc0c3007240e2088c3a92021042e032804908f600fc4d780fd01fe195449b8723018611f4759820d002608f460c83af064a0dcc7cd90c508120fb41f7901301b71d0c7948f031e7e395c79985370e66036a07fc723041a1dcc32f8013047a188c1d7901081fb03f49da9297041a012411e837d07bd03f623d820d00ca095416e89af0c6e105c46e865f018601dc106804901fa048c09082370162078a07ec00b174d030e4d7820d0092019469b816302d2030c9da83de81d722fc73985fc818b0834009823d075e0cb2061cc1902a6237205ec6ab126e096201cc20d022e002c01c80bd135e11ec02480650186421c84e90a303be423c08580ff036203c45bb829b03f2426c3e792e110ed02f669b818a8073045c4d7847b08c60834024806501ee39449da82cf1dfe0a8c062864518321dcc141840d082e23740348153216642bc7e484d3087e20bc9a08927211d001600480650092083423d89af0016030c03b847d08c603f400293b5059e3bfc151833318321dcc206806903be444c886815122210016005847d08f6012403290c91d2a444c88691071fde44040da853701d60af40028c0521fe134c10a8443222100260328049041a11ec4d7800b018601dc322847d08c6077c01c81111cd204740048143017a07e20a1c0fd08c608349da82cf1dfe0a8c1998c19050610343b9893d00d240940a89028823b002c024810a82230124005807700ca083423d89af0186031414485208187105c204823d1f1a00cc5c891ef022900260ef87d100124c1415f80c2817b02f407891870a6e3b64605400981fa1f443e7930525c20024605833321de085443b91748073077c8d890b521e603f40d88039205a03148c480f103f21f443e7930525c2002443b8333042a45e201cc20d0071042e10690871f92423c0eb80388017118c01f8111021640e423d907708fa41ec29b811d1c620124759820d00ca050c10a93b504aa4a5c835906f056e0b7483a807f20fe079426d800b01e2416a0a1cc190c6e350208ec20d04b22ed45bd833320ea41fc0f2864709b63b640a74111841a01944d78049032208f446e8111022618dc08e8149021611f47598142857f428c29b91ac83c70834024823d0c7208549da8e7482873a540bd86fb1d4e0d2c9da8142832304740a4810b007e11f423d820d009201941188c19276a095412c91ef05ba092c365908f22264434844853715c50526405810b08fa052208ec10b08fa0474405814986fa05ea08ec10b135e11f40248065029204741da814d9d66083460c817b0c6e18e420b906d11ba0d2c08986fb0e8627bc003411d82920ccc085811d03160a0c8519183127a0a8480d411d82920ccc085847d08f6118c171811d029a062c85191ad236246bc07e81d902a1047608e91b503173a9c48a411d85c626bc23e847b041a019415f8e230ee623747298bb501f604720a4d3b5252e050e1d583dc823b428c8c191ad236a45b48d881d901e2136c03f85371c35042e4d7847b041a01240328169021500fe23d820d009201940c58143217205a401f90f5010a042e08588dd002608f41d79275065a095412c82dd14d900fe02491151a6e46cc0ed907d1d6608340d880392062020c079803f02921f340fc80f1231603161508efe807f06c407f81db1e8e21dc0c881e322f6167c1c282d51ca608548078358807306c407f80e9007e0474062803885d313a42fe418f87da105c252414d87da0124032820d05d2022475982dd09c632e404d8b87031e105c711406980d2138c7434143831611f423d8463041a050c0a68255252e096416e910f0c8a41f48f091b323ce14dc47184db1db105360c5847d08f6118c0248eb3041a0194199907d23c247447a38537029a30643dc840d0c72105c41b8c6323b20224174906d031e1dcc773825680d3022427184a320da01a26a0c40d010a23740898ba8906714dc76c414383b2062c23e847b041a41f48f091d101fa14dc0a18215276a09548bd918b056e0b7403f80f11c36136c8f3414388c611ec8e8847d23c214dc0c5907d18161ee441b8c6323b2)))) (q (q (ReplayFast.packedGroup 6 0x45f846b58002285a355c00117cd1a9e0008c9a8597000416541278002049a33ec00110bd04a600081288caf00045c8465580022e1a2fac001165d0efe00083be8be7000446e45b180023c622d1c0011c3d16260008bee8a8b0004436453780024932296c001242d14ae00087e88a3f000490045098002480a071c00101c500ce00080328a0f00048f642dd8e060b7226dc1c90045134e34b8bde896b1ecc68d44af8d36090a251c703060a3f9a235c3ad1715050e0a18ec888871a5c05682b28287050c439443f8cda2ada207cc970a8a32d2205c8e1192d09de128827687f311a48a4406f807601ba1acc2310d2a2e62101c69303fb173462240b9875a0f82033c203017207f2000c06700023c544724025880a1854494400180020d9c012806791f21d9447e406581260a4a012c599125d000603280250eda23ac1ac8065004a1d94000895c80cb3c541c183f900ce01942cd817e87f30e0c033806507f216640bf43f9800223ac4a7858880d70ea46e9402580d600942cb8c3280d701ac01243978b8618421c2c5c518e50dee1d980ad0d2e0ad21acc59700d701ac032848686731a445ef433786720cdc84a434ba14e451216ec3a31f790b562e58e8a858f21a443988170f7a1efc1c642bf89e6257a15ecabd160a19bc58642879f4a168c8e841e586fa04dc63480b70b2207e41d4927512e215f40f241f98752263a0f2c10d07c205b62498176818b1bdc37686f30df219942d88a6c816f25c437b86ed0de61be41d4813706fa49d463487390e0214ac3f380b7018e034c0b6800f00e205f4332847b032502de09b8c6912e21be429580570a5217441be873916be0c2c698878b016e1bb446583a903ca0314019841303f20a1c61342b780ae228a143c0571cf208ea0fccc690616015c56281ab03f22bf212cc0e1079d07e602b822104762b2c1ff8287196a329412c81f8850f0a1c51f8d5d031243cc877846b21e90a1e1ff825903f21dbc6508d6c84b3328408741f98c6a21c43d784af091e14ca05bccdd12e21be409b82590a5a1714295857d00b6351c0fc837d0e721bb44658c69050e08d41db80b70eda312c5018c5b18ce2ce42ed80930be640ba143c9710df204dc12c852d0b8a14ac2be805b191e07e437688cb06fa1ce43b68c711882312c62d8c6708061c5c63e425983f20df439c89710dda232c12c828719421dbc64042878eda07e212cc13718d2015c0fc837d0e720ea493a88c312e20c2c0f28259050e2364019428792e21bb4465837d0e72104c3b68c7084b304dc634805707fe07e41be8739075249d446189710dda232c110830b0df207943b68b39128e00cc20782591896280c04984b510861f4c7138c7c84b30ea409b837d24ea174c93581cd03a6380c80141f986fa1ce44b886ed119617d2062d0371936102c06241e5861225c2089c1130399078e2c88f4083bf1c0447b851f1a2506d6310820d0c7906c618087ff26ea1a9c11086130fa9065e3b282c68323277453b418f831e3f7482481b72191063e0c781b50366416a0c7cfb903623fba0c5c75303a505464f68d97189e36aa0a7c3cd07b505360ad817a828f170c2e5850a82871ef4146410f821e065c35a8b02821f2c5c3568abc81ff362c7b18d1681d70ddc10a40bd8c1e40fa04dc1a901524a1201fc42f08561a4c776403980ca01241068eb3000a01e476a80c7019a033c7258723007e195c01c83eb170e11645cd92d3021500e639180c70092019401c809b060a0dcc194901125a60fd201fc049000a08342498ed5007e0c9c77a409b86e635dc60c403f800a01241068ed512f200fa03fc6a90236419a01fc0650092083475980051daa01e406380cd1c9603fc32a8493019e026c11e8039017a1c8c01f888d06860d341ef403f80fe0194024820d1d66001476a8079018e033472580ff0caa124c067809b047a00e405e8723021e08dc01f8ded08222e1c0198db91752030c0858deb022603ac0ba8793137103ae0bd87811f82167203fc049041a001424982371b060194024820d1d66001476a8079018e033472580ff0caa124c067809b047a00e405e8723021e18e411b8283007e0ccc6f6816f1d4e0d0c0ba8e110df622340898deb0fca1e4c03f80eb139619f44e640eba1764464819893d210102f62098b2480ff42dc52c403f800a124c0248079019e03fc04d80cd1c9619541068ed50e46031c75980650ac203ac11b823d007218e4087807f017a00fc0618ba906860c445b586ab02f63a94427809c817b0194024820d1d66001476a8079018e15840668e4b0e4603fc32a8493019e026c0758039021e01fc11e8639046e032c0a183f10df636e48f6817b06f602f20a1c56106860c345c383110d5605ec5b587ad11120272087c35102b6030c08740eb8ac21c8c0638065060a0dcc061810b0df61aac07540ff841a01240028ed500f2033472580c700ca03fa075d1ed017b02743c0860e80130a1c9424005801205bc1068e9f001201240a1801302de39e40248009041a001401c812302de03ac05e80651192051a0a4d103202e06cc87341478066112c23f4143841a00144588009007208c45fb816f06520f82075c171001102061d2839680ff1c942ad8eeb0de21be40854009841a03ac002820d00120df401c407b80fe01ec0409008822347b4296410b9422) (q (ReplayFast.packedGroup 6 0x10ac6b5929719212e6e346841118f643025cbc68d2516218c86085cd20be31ea165cb9106d20b2a5c8ca830ed229da5c5c765153112d65f0811b096a20125c3c4c30cc12dee1d4837d079217d25b9c703135e031422a865696cb05cc1ed4b49882238fa336ce530cd92cfe027805303a52ce63df8f24941f187470683eb141d29662828a58965f108471f4b258e523fc255dc5cf248904de18281371819274e919847e926f165c6d448f586a605da1f7ceed0ea62cac30883ef0c19057e0af88378ed63fb2405c695106d1eb606e86bb81960bea336c257059e0ab208ec11d126d0016002863e87df150c35d42cb8eca0b2a07fc57501fd0bde2bf8b3e82bf0bdc336868d02be304c77a8c87045a048c55d4351851a072c428434d95e62c545668b0f15ce273c554861b01910bde336868b02be202c73580df06ee274a165ca8315ba273c7b58aa883ef170c0be415f8d1633740af417d8bd618320afc7290cda0034345815f05961e14336868d189222c430e8d95247620c443188f51b6a19b445883eb0ee61ac442087231c1a00e437f8dd5135e0bdc14f858902fa0d342a28e0f0e9218320bec7231c1a001c531895306860d442e181ab02fa181c0fb42cb85ea3ae20afc7290cda0034345815f0f0a1bfc4d787231162210402b82cb005e10441f783eb07da4a2c46a8e0d0ee61eb401c86b10e96001c26c83d516070f342fa42cb9162210402b861d0e461a3437f89af141e218c32a825113523ae486080c30d624cdc60d415f8e5219b4006868b0f0a1c9434689af0c3a25c436682cb08aa140c0af85368597210434686cd266e22c402b87250c3a25c437f89af10c60b2c4bf90c0957726bc2f986cb0c750b6612b8b7b05b12a8e2c38dda94db0ddc1e6815706b5094e39186b304a619824afc47b00723832405c68d1222107c2368841135e202c81e8ca112be08dc1e68157036a36ea3ccc0af266e1e6252cc72517a1218e3468e8910c618f245dd053056109ee45d827a945b1bdc5164a418dfe26bc365878b1d1128b63748a2c94673f7c79784c6945f124c6da4a2d86c20d7c0da8bb4945318840924a198c3e425a3c2c7650f0a2afa50bc61b1465268e4d4868f1346430226dc74509b5122646a8b77091106e64d4868f03724302242c0390909268e34d89a29423170c3ac49ff8062007c11d49ed8d8a1d4c2dc49d384d2274c45f84e91c0d212600d80b28cdb212433689dd8eca2c1a4eac3ad1431193e3278d528a1b143427089768cdb1d943368b0e887f342c21f8d0b15692126424837713aa0f344e986b10d8a1d4c34582690cf527561bb868b07b642c433d49d3935e14dc65f83e08b1f163c65549cb870a338c28649a7935e26a475c86b10a6d263e1828371190e33341ae497789f6171482681050b7d25c635884570cbd257e4d785370d8e038a4aeca4116e6024c679494f81962d223f1c3ab0fc519ee3b2867a928f1c043a184fb0df524f677e84d88a0f1c042838732800b00142414937959e15ac568492f87560aca40dc74d0d9904fe09f881a925335cc30648cb855a232c158467b8cf62afa493c01b014e1f0a33dc67b160d23966b285289113359c2bb842d1b9d113e358844f0cc52186358887a909314ac33b8fec907304140d5481d861a0f147ab890c903704ac01947fb878a35621efc3cb04a61ec41ef47d98f0222fa3d8c72305a20b4c3fd46b586222f0a295c76b278512be2f48964888709445a2440b89de046c833851486e70ebc1828c1506e614ac19543898a061ec219cc67d0d6909f645188e519962ffc13e88491882332c65a8cdd14160c0c1dc8c9706722e7c20583891682110c18f87fd102e20e41318cc287130e241b38e7887131f6465285c307561d0c34887590dc60ce45cf8303077223443fe881726ca20e40c1825f0b7e06b42458221095e330a19cc7d9194a170c3a183030772311419c8ce51682330c13186171ab60e2440e869b0396274c14747d986061c4c0c484f126ca206c3ec8617198509f64728ccb1092228c4728cb504fa21c4493427d9996310447c837d173e0d9c2e783ad17fe0ee413e88890306218213ec7431a5e0724371819904fa0f3a493c8e5192e310447c837d173e0d9c65289291cca249c2b08da1081d24a647288a3199632d462088f906fa2e7c1b385cf075a2ffc1dc8117039a060c4448d2f093228ac43281ac924f13c4219938291fb1a3c4c648f9817222046f281f512c923ae3b293b891cb1d9455f48e38ac212f2470c3b3015a17540e744d38b9a134a46ec76518012366181881f84c6207a465c04f04792326726827e895f0c6c40187a3095e1dda40fc48f09e6062440f85aa912b225405448c386022d92451cabb0ed62af2444cc4108864d1a43bd2851a11110e43b8b9e86470ecc22142b786460ada43bc223168121c62e98b9683bf069c7ea8fbf192502d607a80b4800300040ef411180020442436c0011af5030e00080c28217000408540fd800203f2034c00100d1217e0008c46909f0004689412580020492421c001145d20de0008a28906700044ff482f800238f2405c0011c811fa60008fae8fcf000451647d380023eea3e6c0011f191ee60008e8c8987000426147b1800227523d7c001195d1eb600089a68f1700047084739800231b2399c00117511c5e0008e2e8d97) (ReplayFast.packedGroup 6 0x3322070c0e126991ed65ae825983ea0964788430393f228245128a451402287c18187b496df020c04484c694331a9450c49ab86fa224c0fc46bb85720cc43d49337135502de35d8593016d1aee78a837d075224c490686a30b321bb4196817116ca0f84168862f10fa1aec547c35905f6033c22f889d82fa468243eccc50ed232aa35dc37d241a16644988f15004b009433c86731b2100963b78d391a2a35f40128d748cd7101406c8cba8c5f36143b48dac899b0f841ed8de505a21aea210c66b0c2a18ba07fcf6301fe3252115c74316dd04465e584cd08421744349889d099e013c088822b015e033c63d9240848721ac43e8967151e090a56bce0f09861cca521c5e7115614045b9432f875e0cbc46d8231076e0cac0998ad6917317443808bec8fa7021c04182b2865f08c434b832f0fa61bdc52147d38462236c19787d30dee26f23c3c8b90f0d2e3e2be84f9201914d634880870a692dee4b5800c96e70fcc7e945c58b8a234a5b7c6950dfe39b25a4c7431cd92d0e5a9856716b52cf668f85671a852cbe45f83970f012b5630b8ad4870b10841c2490b8442242a56bc4110cad0efe4f3851f077d143e2878966958f0c6c3698734916b18744ba4215a52e085445a4a198386469a3d8c5d317c9189630e8a18887f0b3c3d842bd887e0af21dfc9e7077d07760cb81dc84ef189413b40d78e92035a4f3c61f169104361a7810c81831d2c3a382b501820aca022c74b0e92011402381d28fd31c843f447cd8f9a08f23d7c7250f5d274e1da8d328e2f0b3c820439b87361c5a09cc30518d5049e093813892ef02ac02a84ce8a1b25dc25280df1b8a14324e5c0550861269e06f89ca93271ca43b28ff10ace353a07fc72901fd25ce3b2897192e2328c2b38c9892e315b42b98d06926f45f48d282af22b123de2e78923020a3422089c7530e8e1bec47b81128b17162c25e48dd8262174c7d8486390c620da45dc1f51bc922561508df2912705fc44981608b4b123c2d248938302040c0bf464f8e8a22522eec41b0d1116fe4478d1b1a6916f62ee864e834306842df85bd0df20e622dfc1a10b7d06b61d58691117606b21acc3af06b1218e650813e818b1b94062483985f203e2397c5f31d1104fe09f872f0d1609a43a987eda03e22fa3ccc04f0f311ea61c881ed0f0f371419647858d1a1bfc922475da18e0f6c0fa855e8e5f026409f896b0d151cb66158571182104e61d88893066204e432b444f83ea07c42ae4099827e1d943b68aff013224dc3664099827e1d943b68aff01320ea40af89af0e5a4ed4227853706fa0f6c0fa88be8e5b04fc04c837d07521c0c0af89af12fa0cc4062844b0266195a33dc6d50c650ce61d0833889131d945c74099827e122460e88b110820ffc11080988b231c847b940998eca1cbc39689cf1506026456e448989124a7a20ac4150fda370c4e944898cf61e1c3b2876d0e5e1cb411c8a83160e088c09f875d0b220b542448ac30f0a270a3aec13f05fe276411188050f661ea456389c90eba2b5a3d4cb6f07fe1ea42cb897315ba2b344f38ae68f532b4456189c302361e9a3c3c15f17151e160498ffc8ebb101c354467b827e1d9425dc76d20862bfa258c11b096104fe09f878488cf25dc69842cb891e40aa12ac765187504fe41b8ca1027d06d63d484671f2d05f67c7846f232d04fe0be868b0cf6057c0da85cb0d1a2dac42088b1135e08b46228255027e1b9c1eb8a0e836b21040be87010d1a172c4c1856911621ca4006861d165e057c0da86c50d62264c16584ba8d6713641ee44bb82be2e2c3b28a83139e2aa458a8acd15e629ac25d8ae685971c042e5898309f6154428c41b58e021a342e589831162109c5b58841135e187439083d70eb6424c0da8971000220e42f786b30de612e46b541b590821a3430e8787036a08da154c58d1b4107f60c1808b1a1105f641b82cb19422cf433d88411162015c39489af001a1a3430e817d05521b1435886b314ca2dec45a417d82be19ec346884102fa08b412a82cb11621ca40068b73141e1b9c62288dd11d607f42e1876519462d0c6628a0d1886329c46c8c8c8d8f2eac55f417d859619ec420861d2516218c0be85610ae236843b28cb082fb19ec30e868d10824a2c43188b10d8a1ac41ff8729001a2e7c2e689a702fa2e6a165c2cb1b9912ee17f881e85bb1ca479c42cb8cf621041108729001a057c2b98b73059636543b28ae71532273c54182ff08150b2e33d868d05960e843a28b73108222c402b8729001a18740af8a2f055208b4183825505ae283c25d86c705ba48ec0d384d581ba0f243ae44bb96e60b2c33d88410c3a1ca400688b100ae0aa43468a2f0dfe260c4c685c30856167425d42a98d1a1bfc4c183a10aa24f4c26a928b0fba42b443183c9055125fe180840a8a33170c82642cb8ae62dcc33d8841044222c41ff868d02be0b2c1168255141e1bb46da82e306fa30fc08b851910a2072c3b28a6b162a0a3455446c78b3a1adc32c86c489770fac35b4255a76a1b1c12a42cb82be19ec3468729001a22c41ff88411716187494582cb10c643044d489a70b9a12ec358817d12fd2dce6508b72973f1ca43b2876d0e5e18043578f6b18dd2e5e3b2876d18552dce33d861d0e4225c442088b100ae1ca44d7800d0dfe057c3458b97045a2dcc0618b9b111a))) (q (ReplayFast.packedGroup 6 0x1bdc2558887059a04cc072862906b218fc5cc88bd158a1a4c46a813d06ce25f437687030de612ac37c88c906ce0ea41f0836712fa0c241d48887018a1cf405d40e581da0d9c06183a9066204cc072813d80f20ea494740e581da030c16683a906ce221c255827d0662045c08789ab0ac2052456d40c3859a03b41b383a90e0604f41ac822d046a089c2ff83e103f23a0c99b82d107f248d417d83250246031c06580cf01ca1b2c1038e510d721a940618f4b02ce1fbc3078611108a16b43c040c387520d9c1fc87030d4a080425c8727018508061b383a9062e0ccc3fd836d0f0e20343e5877f073e4bd43e8878f040208540738ff2840f0b340768367027a0d641d483e103f20b4417d80c71d060fe409183bf046a045c171822d040e224c2b08b1715b62b9414789cc840f0ea406386a70d961c8c10388cf0cbe1d1c5b04227859a40fa103c3590e4610fc1bf82fb119e1dca09ec2cd021e03b41b383a9062e078409e820707c207e472882d107f23b8408b8053044e26ac19986a5038645fc157915a844f3b8499b82cd021e03b4113823b05f600c4067842f08b20a360da88a2844f1584130831709a610a411381b5094e38dc1464227998e325c65e8cb50842322a103c0ed06ce0ea41f080ed06ce0b340f0809d0b3a0c5c7288227066624dc14a8b3483c30ea4741413d81da0d9c1d4813d07c105260a48b04827b0b34087826101da0d9c1d4933703c24ed411381f913560b441fc8ee1064a014c091813d09a610a4103413d84760bec0188213019e233c09e42078ac209841108703062e08a415184d32456170c1978207036a129c32c828d8a7a0a32197c3c70cca06d44ad84c2844f0d9c1d484a283c3043c13083671dea304c21f872302463b844d281e103f2089c0bf832f0f3609dc1bf8662844f0984182870318261c8c42d8ef5024608842b0816706c20944009837f0546134c91585c3036a081e64b8cb5194a266c64541e1813a16748f040bb862e0dbc3bf878f0f961f44407877b06ce25f425583a9040e17fc0fc87a9021a078405d80e700763f347fa8ff706c63f12103c09d0b3a1a940e191371f52081c01d82268947167413844358662011c9478078878f0fd49108fe686ff0c1438184a307ea4882138c17f218e09c2166c3a901da0d9c1bf86a30dda0cac19680531262070c906830302462d941f0933705a20f1c36382cd0d3a3b8421a469d8d3a1ce2166c1b5094e117c06782cd08690f1e18b83c70d8d1a761f6822d085d0f1e29e84bf078e00dc260453d8d3a14f21bfc3a91d060dfa061c0c31fa910de39f82a687f30cb40868176850f0fe48a6424787520f820dac1b5050d02ee1b7880d0efe4b943c7843718ca039c05d8fe11f86091c7f1469f88d242ba260c36f0efe1e3c21b80e71fdd07860f0836f101a4bd410a84c101d2080234ec78f0efe0dba340c05500ae0cc229ec0e7206211d480e437f86fe05c419844c19eb63d844238f5c886b3e9c7ce86811f110f1e81882fd88de4092146cf9f1f161a047d642159ede3df44238f788407465c76d8f8e82fb432c8f04149880a26cc4b740ed81da0c0c0a488a303f20ea41be83e1065e0c0c0be8215051a2b4c2b28d51144e1a7c35d8f0b0266080c7048cd720320bf40498b58851b0df41d483e103f20c0c0be8215065e0b8c78291a704061a7c5698a511aa21aec08b82fd051d08567f8828d0aca433a0bec1f907520df41f0832f060629346a68d271b621aec27785650e22045c0918f0514321454428884b0f3a072c40b885702fa08546cd432f9a1e183a0a4c0ed0606228c07681490ac20c0c1468cdb0ac20c0c0fc83a906fa0f8417186bb022e05c41e0820315a60bf4867828f89de145442881cb051e12ac110876719fe01945c1428f8a2a21440e5876719fe2e0c5ce8093051d0a367f8828d0ee21f7a146c4ef219d05262b0830303f20ed41d4837d07c2331c5268d4d1a4e1aec2778117024605c428a83c110a2212c3ce81cb0f4222a440b88571b621c440a4817d1b36085434d8d0f0ec618342f285c31ad908561d4837d07c236c43888d2709de0b8c17e8b7f051a30e410a8f35086a320429e830709561f7426a85d912510a3664387fb04420a34640421596fe0df461c8f35190212ac10a866285fb0df41d483b70d2a08c419782f312a6130454f84ab208d05f6202817d1c4e0bf41108fda829335346d88711198e1a940e18da51f222fd421d847502910c0e1d4837d07c2017c2cc86a1092626aa076c0ed207d05f630b899c8293465425f919a81db03b41be920c81db25e41be893101da052451a8767147105265ae81c301da0df41d481490e760c1c25583c702e2059c1f08761266e28ac0be8303220a3e44850901903b21fc20a4c56106fa05248d183038d3a4cba0a4ca250606178452740ed86fa24c40e18149125a0df41d486a30dda3f6c196817102ce0f848828f9121424cdc07681d92032080401b8d0282930df41d481490e760c1c255817116ca0f841e3876114561dbc0bec3a907c227e454781c302fa129c44e417d8f5605f470c8d010cde1da46d3417d9bfe05f20a4c14916ba070c1be83a901c2117c35186ed065a05c48d0817d0efa468a0a4c7b506fa0ea412286ed1fb60cb40b88b6507c21ea4070933708be46840a4817d1992178464f49f98ed2) (q (ReplayFast.packedGroup 6 0x1ec44e8003059e04fc53487c71595000e0f3868b000505b60da8e89156a2ae455687a71555039e1be80ed004a0bd4138800f01be379415c82f10612014c183821703ca0ea424584e302461a74073816d09723f542d98439036a199c55a8ab9156e2afc19f8abc82db0bd491a40e78e42130c334400f81da0bd413882f905e20df41d480e3218e003c05dc16d0661003e1be83a907b602ec07682f105f20bd413880e303ca02d401283a90e0619f40fa81ed07e639242eb84391fd209f421482fd0a9215040998123001e2e1c15e8148817703b417882f905ea09c407181e506fa00941d483db0cfa07d40f680bb1c92175c21c80af815e09f205dc3a906fa009417a82f104e20be40718bc70eba1bb419580530e4221bc86380b5062e19f40f6827902461a7414380bb04060a3c19d80e705990e4606f85f11faa1d821c4c68115890a9e0eb81d904da4abc153437f821e0982167c9c70cea2732007c2cf001d0dbe1f587f908b61b144ca436b8c22183c2f78d7286c717bc2f685368427084c76143358d6e209c17ec33505fa11dc2388f9286b31514364434d9a323abc2348d211f720d340d9904486ab222c1c48032869b415c2349058866b0bf48e184731f490c9e017842e80fb149c3a98640804b00941be807d07523a0c1984025825e0092184cc8709560f3a181c37d20010bf68df8fa108ea478203ec025025e01f2012c1e500490b064f7800725b64a6c829428fa1561a7c7ba427198f222f2122d2931ca20f62113c2d105f5085699b83e08417172c915407380e632320a4c6670109039641b80c39d8e2c5a057c429036902660da827c80e71d94645402587520df40a4837d004a0ea4381807d024601cc0998c8712fa12ac3768309048a1bdc3ea827d0de61be473c83e107b609c417c873d072216740578fbd0852199c0da84a70a32021415e90bd0d3602645828ae5139a2c4c5538acb15e2185c0644085a21643b481088591f2901ce039807d86fa0ea41fc83da80e70c94091805306fa00941d487031cf20c9c1ed8073241a05fc13887fb00fa021404e80c3176613a430740c3a41a02747038610810b0d5c9068317091a030c15e822d148101f61ab835305e20be40428da100fa1ac4105887b0c221adc2e1824680fb1984377807c810b0d5c1a9809d091a01f4358820b10f61adc4aa407d8cc609dc1e34073804a0c9c1d4837d1cf20c9409181170442059c042830305821b0c11387dd00e6009418182e306fa39e41474073804a0c9c99b83a906fa0f6c73c9235010a0c0c091816705821b0c113807d064a1f740398e370d361c0c10a8053062e22740da869d1dfa4304622888d0c0e170c3938bdb0666134417e813f000603947c242fd913a079c001876506990b06012808506fa39e4039830300a6381c362860d0d1a37fc05b81b5050d01ce012812306fa39e419383a907b6021410a830302ce0b8c1928053022e088438182c10d86089c3ee820b00e60a3a105c4a7140e196477e83f480e70094193933707520df41ed8e79246a0214181812302ce014c10a870305821b0c113807d064a1f743588317113a06d403980b70c6e1a747de8c45168a181c2e1820b0132000c7c280e515ca27345348aa715e22c4c5658335103d082e44e91e50416079c0018765162a2a6455489cf15ce29ac57988d915990b063318e070d8a183434684e5047600c422c421585f20c940298703276a39440098355079a1a34458869d218222345ee93b1005620b2042c1670b3a1b1c012832706fa24c472886a30dd60bc499b82f907520f6c73c92350246014c10a808503da038c7ea84d10582129c71b8dfd13d90b0639486bf062e22740da80b70d3a18a44c3807b0a8a000c0f38f8506de20543c6867f0c963e5a0f3cf871f163e0c7b28f770a760b04074833b1235000e260836f000600dc40692f505fa47947e581e7204d0d4657b8769161d0856012837d126225e41d483db1cf20c9402987dd042a03845d981b5130e02da197d37f16250b3619d80e4855f014c90f86fb109e187c11d428f9572295c5578aad15362af41a88d1a850f2afc3b28abc848f255c4a6893b120623044a18950844f0df41d483db02fe089c2ce40e7855e0dac3bf878f01ce402a113c44703da35cc622421581c2117a09ec3a9029100961be8025075210d409e802482a31edc6a48d230aca330a05dc2871f09009605d802507520df46fa8270817702ec4794025804a3f6c376837d01761a8c479402581762ae405d802511e502de593842e804b00941d4837d042a1a0405d83170e5202dc2cc897912621a8c25f86eb0dda37840918b650d3a0f8426682d105f613543ee862f129e069c2dc859f0b8e10ac1f181510ce62c220a8d1e523b2082c24d883d0f960dba012c215017608c42148151004a20a20a8c59d02a20984269402586fa08c405d85991262009210ac2150176028a10ac0bb042a23cc1be80bb0752166449886a30dda37845b283e105a20bec43e80cf08be06d210ac221017608c410a8cc31a92348c6cb81510cd50856118837d01761664498887d004b0094317420786fa3bd41828ccd02ce0d82100c4cf1e1907863b587651701052621a813d86fa0782076c37d048d03961b582af101a3dc43fb8f7a81870ccc91a8353126d02ee41b80ed06ce0ea4061833112fa) (ReplayFast.packedGroup 6 0x1dd42788bdb09ce13a465b8f5f1a6909563b5825507122c94198876b17d21dac3b28dad0ed6309c3f088630eca1c3446887bf11421cd42b0811b100a1ecc68d82ff07760efc6d38d6f0c3613c436d43bf8ac2170c6b08d4e87772cac1ff83b71022290c6a7437f8ed60dfa1dbc11b086623421d8c76d147629da1cfc3311c690e4666e8c26871333743454385853a0da45c5437f952a29fa1b7c11b13f90dae5908e5e867f1db43b5905d0ada32b200ac0150d5229d219ac76b01fd0a0639286fb0ab60d2400340b1827a02c406682808663321c196c30b06570c1c7ed43258ae60052185c76505fa1a1a181cccf01262d4217ec37d0752000c1f082cf83f222ec45f42cd8ed22bd210cc6771631034e10c86cb01a6095a15bc0290056189a157c3fb209a069406f84a4854715f462c4295939a2b2c0498a68851f1dac673427d99e235742478d968267048c099803283bf0c1c1d1922d0f2a077a138d21f112d09be1d88313025e0df4634830b07c20f6c3e1804f809e2252130c189164504461c28110845f048c10bc22d042d08a608e8afd15ca158c56d42178d961cba109ca4d0ede28da105ccfb19d1049e093840e836706cc6cb420784c6123c6e0410380661ee408185588407352c2b38d248403037448041998332038a0f3c565144106ce638826316e105b64f78cc1134e3be205fc3f5244202fa0accb57190904f671482ac824f049c09e8d1c8293160c2f38556827f28146268093167504f6200840519e1049e2018405199d032e2dd85c10ea63cbc77440c58e86284205bd3b71abd02be22583f1090a199204cd20708fd01ee3dd8d8f1ae2176c6a8400386fa000a023c0472415000e09e8002804b0fd42ad4003804a2524001402580060df403d8025046225b2012c0251e2a000c0e0807b00060df401281e5025e0c0c0bb8deb0a9602ba03dc00303820df41d483e104e2000c1be807b024e007c01783a9077e04bc4b68177112a07aa03dc003062601ec012830701323c5413e409987520c9415b86ed060e03141be86a3013101ee001837d12d9000e1be80250752000c499807b0de60cac06580b706fa01ec0018025126605b2065c2311cf20dfa05bc3a906fa01ec379832b0e861b9c3788025042a02dc91983db0eba4b1203dc07b00060df40128583196501ee1be83a907c201ec17a827105f20bc4001837d004a0ea41ed858302fe268443d407b86fa0ea41f0837d004a000c499807b019608c411784d30e060a5417682a3188a082c2e1813f057209f42c18334827f0c941d4800306fa0f6c012858302fe05647aa84b881970df41d483e100060df401280cb0b060602065c07b04e2000c1be802507521c0c192805303f20b4417d80cb027e14242c1812302fe183c2a982ae827f146c7df858306d612e203dc37d07520f84001813f09a60df44be83a9066212ac012893305da0bcc05881f90f5201ec0a483b711b6160c1c4844f061105260878429029104fe1be83a90956133203dc5771bbd000e0128f1500f60df4001813f1cf205b63a283a90de60cac2b483bb042a09bc67a82c5036609840af8a4913b6098c501413f80f60ea41be80030de60cac19687430de200941bf8231042a07947da815b02463ffc26c83cd02fe3a5c4ca85f912b2115428f412b8e921d0c3a380071ad6080203dc3a906fa000c379832b065a009409f82151d9a1d0c37386f1016e48cc03d84e102561aca09fc0251e2a0ea41be80030de60cac09f8745099904fe118837e816f001c23084d9276a01b2001c0251e2a02dc643813f046208a400180250e4a0c14609870303ca216c5b789f5060a1c0c45387cc827f009405b8c8713ea02dc0128c13190e40fc09c89af0fcd04e60098f80816f02dc07640e786fa0f8205dc68b1b9102de81f80b700060df41d482f504e202ec6de813906620cb499b80e6827302ec81f82f500061a3c05b88ff1b7a0dbc26340e78712131a05dd03f05ea09c405b837d004a0ea422b8537218e02ec81f837d07520bd413880b7004a115c29b90c70e42000c38188ff01ce014c19281390476084c0bf40e7804a115422b82f504e21a3c1d4897d07123f7a062c0c505f902de1be83a907c20794073903f06fa00941d480b705720cb437c86ed025603841ed412b8eba14da05bc1e5207e000c073812306fa1a3c4c682f505f204ac0299337077e02da09cc3250e06142409182ae816f1a3c4ff851b016e1b140da84c704fa138c19c412b804a0ea4255833112fa1be4376807b07b61d7407085f881cf00640158c79117a236c21780988007009478a800280f701ec2af40c586fa00942a581768007000c81f407b82ce1552007c4550189000e0128f1506fa009438180ed05ea000c6438ef518260c14392800f111a01ec3928c8719663ffc3f3820680f700a411d88b10271003e39283050e0613e4095921f055e08ec06a868d116a2f6a001c37d07520f6c00780df01da009417a827105e20df41d48de506120ae4029800309be139c22981230d4e147c91c81df1c0e23c2001c37d01da009400780df1bca0ae41788309060e0ea41c8837d01da009417a8271001e037c6f282b907520794178830901ce048c08b8221060e085c26880b50e060c5c2758fe90d621d8453285d70306140415786e90006059c35b828680072ebc0b683ff050e))))) (q (q (q (ReplayFast.packedGroup 6 0x4dd458f8c4c849b3b2467c421f84822a0c5ba815f043e0b743b684070e1e2c7c637421f84822a0c5ba815f049a397444d821f10e61efc18d86d311c61cd2126c15f16a6101c3878b1f16750906541815f0482334450d81490ae6159c646803d19b109060af8b750412200c3ce821f8c6a101c56e4209a6ea0c8410481ff86ee1fea0d2c765002a2c1a083c863020d04a6530867714cd041e345832d002a33743b28add14d62c1c5668a991506101c083894b1d21044e2038634820f29ac58389d9150503fe16f83dc81fb160c30540b18dd21ad4365409d82ba3bc203ec6ff09f202742be815b0836095403e404d809a02c2069c4b70b1d02762be809c817f13e42be80fc813713cc61140738dd21bdc37f835d04aa054c0694015802a004403983ad013618745958a131dda1c8c6c38753017e02a43af8241043e39dc20686ff0caa044c2f940bf8e4621041f7409b8022026c03985dd0e52162c81f409b80e600444b58729207e01cc00a8377002225ac1d684630666218c37f868d0faa328481e8689148e03fc5a482d9069a052c37786f70dd2187c727841f079a1ad40ad809b0be6488405f816712d22ecc8ea91e922b2476c1f4824c80e701cc1fa807300221ca408385dd207d041e00a81290022069419883d5020e0f4c03983c5079a309c34687d50d12291c16c834d03fe1bd4374861f083e1ad446b85d7244217ec06542558dea1bbc84241a580e60f6202cc9a5121a394c02c412980e61ca40948841207d04a60398729002a0ddc81f80ff8d1a1f5452382d91e1d02d63b58992814f2cbc17d407380220efc41b403d86ee041a008c03d0ac20054394827f00220eb425e80730d2a0bcc3218e9904aa1ec42138413034a020c094802d014d01ce01e856100221ca400684bd002a095c19a401184fe00f400a83310e5201cc34a83ab05e6190c4c28e9901fe0c7405a81a500220f146c383771e1d091e2338d310e3e0fb4286409d89f2301c6c0815b17621894209807c80e703fc613803d01fe00542b0809d10820ddc3468073078e0ddc84c82470eae053a07fccdd013b00f42b080150e520a3404e815b0c4a1dac3ea80fe851b00f400a827f12e60ddc023425786ee04c40bf8b770301091e6c083e307e6119a0dfd25325c5029e0538d86834b1a541768aeb056505fe2e989d482d72124142414d8b9e0eb448e403d8e5200f40068836816b1a541d582b3010e187479b87230dfe1e5c20983f10caa411c459894702963bf4726851d073d00f61c8803c808f056c0a68583008e05fa01ec389007901ce1d083c5134a24346bc849500b33d541ad403d84fe005401e869507560bb40df82b30022361c57586e911d900f602c8729207e0fe402c803d07f609fc05a80150dfe1ca43468a4705e2190412b86ef0dee1ba46128bbd1fa2235c2ce86af0f26058c23288ea80b3005413f83fb007a01cc1e683cb00b21ca431f8e97132a187c762845b051901ce1ed87550c85016601e83fb06620fe413f80b5002a1bfc3468a4705e2190412b86f50dee1ba430f824714da1ad41b0845d034a0abc039816702d60162039c7290c1e17643b2840f0f26058c23280731932329c66285a51741103e5068a1b0832288a1fdc3fb0e5240fc01e83fb066220c413f80150e520be474c818102ee056c2ce43fb906e00f454f833110620fe413f80b5002a0bc412b83fb0eae0f4c1ad88d70c1a18446ff85470eca2c3c4e78abf0cb62b9a1fdc0150eca1bfc34680c5029a1f5430986c50d36273c5548ae7162a2b340648af287f309fc00a89a50f822a7c310863e87eb210461343f18e8a09d42834391908220da10fc30f043d09fe6da839104fd0f8e27c857d0e4a056c58e41bf837e190a13fc27f07b336d4613434d945a18f2142c5cf11ee21da13fc015050a09fc321424782b6160c312405980b200cc1238765069a233213fc01504fe0f3e1d692e284ff005413f83771b0509fe00a827f050b1d54971427f802a218c3b28a9f0dfe48ec1e7827f11aa0a1453543cf861a0e844c1890d040235ca157c0c50b860e84157414d8b0605321e3c76507771db4475856d1a7d0e7e545887906b909562b0825501390c762b0809d10620ddc69e425586ee32ca01ec377002b005401e8b96802b00f400a8729040f328481f4015807a0054103872904aa309a103c03d184e0e7c17f83bb007a0054054870d10821db418e8ad115f22b0c52f8aa115ee13c4103439f807a0e7a1ddc03d002a17243a18785184d00f601e883684570ecc11540a78d2a188436580a7208d00f600a83ad007909562ee800c807b1a3437f88750dde1f5200acb8b002a0cc41b4829c802b00541c48dcc802b00f42b88573002a09543b28c01077e3c4a0a4c11b077500f601e801504aa2104431814907fe1a221ddc6d11e861cd20a4c14911361cd43698709096227da0a4c84d0d5226d201ec331091200561dd83311c6a0cc41dd898b06620eec38682550d1a218c37f83c70e6a226c42683bf14e229bc259840114e600543a185c31156260c915803d02910f1e1988573077e378a1ddc3bb0e1a218c1e3873511361ffc46886ae878f15c478943bb84aa0e2443183bb0eca1c3439a889b0ffe23444e743bb87760efc3b2909e877f210434687ec8777159c2b082ff0e1a23443fe876510821a343ea86c50c26) (ReplayFast.packedGroup 6 0x17d42a285e9135205aa0acc1590337337401e4159818605640cd826905b21d5c3588b0307b5066e28981ff19ba066c0a8c151057d066e764887306c2067410c819b18a1086630b863104320c220ceca27033a288215fcc7d149235244bf8d2282b3030c2898629047207fc66e836904d222fc3ab85c30bb20f6c09d83b5058e169c15f86171d9221a44548c2302b21d8a15fcc7d149235246b48301057d0da60dc8127085244b21a6c34d13990d863e487bf0f7a282c5a08cc3071a31021aec04706b725e46e4434d94d22a9c1c68b12866b47cc27f405980b21c8c40e433192f240fa196c11b15b50c265a8811b13b50a4e3b48adc83fb0c243b7876715fd022e1d685cf00424a241928223060207f4802811712460734045818305262d541c541fd90061ff40e58817052607f49c04325990a1d9c640431d86222f3a18dc75507c10b1e5c18daf14a22fac10c8c84829f0eb40a7428d977609ba126c5c30bd2183210cc2230431067627785650b09066e3358c5a812f0eb404b40d98d1e038c0ce811e808f0b1c0af862906ce011c77a8c870752304c00181e5022e088428d8ccd134a3e0406c83e12086165c17183970e621d94126819b16a509362df88510f3a18d4203824c8337314c0a18d2481b3011c6438ef503ca0364398815f0442045c394876d03363ce444788510f3a0a3206cc047058e18a46438ccd1f023bd40af872901b223f481f40d98442045c0f287650e521db479c8d3f19d6346c20380d8808f011c1b38629058e1a2c11c82412086337401e815f0635011e163815f06ce0eb43458cdd07c225ac023831b8eca2a0c5ba8abf15ba19ac573430b82b6092c0348251107502be39180ae8333173c14281010dc60662184c2c116310b1e65088368487359c2e587af04a2217a0e0c6b50065037606e80df0d79055e0ab817682930f144cc412f8292008c09781c081af02b434b84d301ae483a097c6290292008c1d6812f06fa25b404b8deb1149008e43183850045078696183da806300c4427402380461a2a050c6e71bf5025e0968096804705240508023015a1a5c4b288070baa02b468486970b6a484a011c14911c6008c0f0802302310786184889b1cba0782011c149014236847e08561058e090c184889b10d61ffc72e802306163b249ba8b3686171d945ba43098eca1cd4386831d16650b1e0568d2f0e0e1dda121c149014236842b08ee30e6a226c4358fc10d1e231c2ea83ad004629f447c824312ce2b7c34d83ff03de1b241638890806300c47f240a1814220da0efc1ef12c905ae0a6816b2509028634581df05ea052414480930c520eb429a85cf167e1f8c05087770a8a25920efc6290472024a0a4c1490eca077c25d800282931d94159886302910aa6821903e82931d9434381490006410c0ef41498eca1a1c0ef82a906120c6c394830b1e721d9419281490d5d0c2e71a83099b9a0c2418d8765139e1d940ef830b02930bfc386861711a2052440187fd0f3a143c3ba431b83be0c6c34b832d0ba21c049c2922a865b1d9453e936b03be1d942e68d2514961de40a4432593fa1cb40a48c10863727a40ef82a906350c761118906863727a43b281df061230dc5be870d0b9a397444d87790e690c2e608821f20863002184c1df0b9a1d94771877917721cd444d894120862e8217ec3ab0d2e069617a81a4858f138429b41df8c52077a160c76915f5077e0ef868a8413101419241df8412090441b8685000607e413482fd246a170c0ef428f8eda0a3a104c2090482036c650823884330b1c76442098412090410c823884131d94159876506121a1c1208209106e08e41d585cb05ea3f5c3488dd10de20b048544209848208841048adc8613090411c872919420082026c04d17b10bc62f28eba84df101c28b4241906e00544ee826f01260d9c1208e7902be1d945ba913484830904137403d8b0600f40238eee85d714844c28480859f0b3c07342dd928a29e2137c09306ce09bc1c242d99c0e09a2159ca8306d22a62137c4ab061507060e0826e855f00bc52c429d8e8648cc00384e50fb61d240fa82ea83171d540c5427f905e36020d6c2f50359095e1d9892684ab074c0828498843f15cc0a4410785fe0c045424093802a024c08382198eca0862083c68b043e1d94049876b020e2c6210fc7650126087c12a8aa9106e273c1d58691008637447eb852119ea062457942558b961c044828836843f09543b2821f159a273c56e8b15023637dc4f28b3910e5082618b84070c6a21cc3df905504120dbc190425581261d9400a876b194236720ccc8c7095e066210fc21f0e5240fc04986850539087e14e80930756087a10ccca104322c1a10fc00306fa07e4073859705a20c240fa860e834b1ddc34d8b78820f173c46386911a5e18345ea85450eed024e00a8107190e057c0d28765043e09545ba8093169a397444d876d19d6172c12688730f7e0c6c19086d3022e1cd4134825681271d940d28255020e321c10f815f0e5209fc5b6876d207e024c3278c6f11863622049c255034a041c0af876516ea09fc5b6876d1472024c15788730f7a1efc70593751f9d0abe3948b75051b3b24299427f820e321c0d2876519ba087a12bc5cb0ac214a427e852f085a012c6764255820e0906643829c843f057c5418b750482087c12688730f7e)) (q (ReplayFast.packedGroup 6 0x1f8a0e0c6ff0c821d1c37d41bf8dea1bdc08a41b3867a0cdc1a5419b8eae18320ccc3091651060659f823680b30f141bb80588257007c0a2802b8e8a37b403c80cf253204aa007c02b001e0d520b5c59913bd05661bc87fa82af3e6459841518ed22b9a0a5cb0d157a273432d8ae48293257c488410980ae01445ec40b180f604bc05885bd1a8503e63b38c3881b3185432840c98a9e153490f40b792e22d8a058c5bd016d02be00d8326814f3f1c5808b0a80e708040d382d680bf2a6c5558aaf157226e40648ab0808f27244db89c1136226ec76089b4800b00141b38dcb0fe623ea01ec0d11d020f8a002c005007a0d9c10c400580be1c8c01e830506ce321c609800307523bd44a48123098600146508253042e08ec009898f042a090a002c03d1826017c77a81230986000c6438723008e08b42f9851f089600147064047807a0d9c02f8931008e077400183a9015e029a02fc03d1292042406c803d01f2017c11a822f007a01cc08480d901f20ca402f8367016240fc053c59703f20f841e580a68213000c01e40f9990e00f206cc03d06ce0c1461f40b1875e08c4443407386ea00f202fc03d008e0d9c6438c1300060ea41ba81e500be410c1f081f90b2e09141688e09079a0f143d4839704f21f6445f80e309ca151427080730d0a02c43b2895d1b32357c6798b3d059502c651f8c711aba09f40d9818921bd01ce2958d9304fa34a202fc03d008e0dd40ee403d82d6017c01e8367075633741f08e7907b603640ff82f3076a042434a80730b2e410c4b5860f09ca0bac4748bd9044220dc01090d1064a05447f84073807a0eac084869502d61bfc062836707b60f341f082f305da07fc2ff833300e606bc0cc8abb030237b415082c502964ea40338efd04da1f441a99305086d01ce01e83ab02121a540b5836707b60f8466e82d900e61c8c30e80b11dda18ec2498a0f106223d2058c3ab07c20bcc0ff85cd02ae254c03c814480e71a5437f83ab07c20bcc1ed8cdd0e2e052403988e9016201e46c382a101f231244188bd702ee24f442240f99dba03e2084c16b06ce00f473c805f008e0422039c8e90d2a0564321863b176a08cc039418187661a5c05685d50201042658389dd0211056634a863b0c3e056207cc4110116109407c416b807a0d9c73c833082b31a5431d86430dd208cc0e0414991d20eac34a82330c8618f433680510dd205245ec41578d2a007411980ab208d03e601981530d6a2ed41af409d8e4a195404e803281b30eac1ed83e1079a1aaa03ecd8108920492036c725063900f615f836705b20afc1b3803d033a25ac82180f8807b01b43b2803c80db036401e816b002a0afc394815916f60d9c3468cdd200e0af4945845d0aa21bfc5358abf15ba01f40c084931ca2055c0bb806d0a6e0934285819b0eae0f6c42286370369066e17c82fa83032e240df407d95ce273c03e8acc82d70afc06c8159057a00f43948b7b0371056641b803c81b300f402389dc80fb12cc200836a807b0b3415f8979007a2dec061403d857e0b341b3803d033601f42cb825107be056203ec2cd007a0af41a6403d859a0afc1b380d90e4a01f401e40d9857e0d9c1a6819d069a0afc166868d01b233740b590071062190a0b5c34d06ce0afc166868d02d606fc06c830b14da25e417d818103263a64321418199ba0c2c53685c30eae0f6c3a485370d1a1bfc0c081770c0e0d5c1a78fd1121e13ac34d8c49108a184c5728b1b15962bc41788b1286171a3438b42fb8c1a1a3429641bfa5c631dc3ab830a81b30b341a6868d057e0d9c2e68fc1037e296c0b5811f01b2275c27081570a6d05ae166834d0d1a05aa0dfcfc10d1a484c270816b01b214dc38b8a6c81b317346448c77079603620b5c2f9171103e62cb816b01f206fc17d83cb21620f6a0dfc597037d03e62cb80cd014e03e21a6c97901850c2e1ac860c85b3160c25e819a859b011c1b38dcb160909865e289f116522eb45c98a7d174609820b5ca5b02d5094681e846d108222c430e855104a617cc071825114d90b1e3468c5703c62dac51442bf86b63c4c3b6835a857b1c8c4588841141e015c64e407d80fa15f4419427785b612fc31d41fb8c7618f402b810a81cf0b34583408b8822109432a4047811618a407380290032011c4bc8c87122e08ea073c08b0c520d740738c870fd227d2073c08b06ba0d9c07381fb015f0dcc31183af110e0c1438180030b2e18443a480ae83f7039c1ae808b0c521c0c6438c13000627fc7df85970c22130c3a481470e65039e045894906ba17fc4bc8317008e18a41b38333190e000c1d480e703f20db42cb81ff266e1ea43e583970fa21f6445f854504ee1a1433886a5223640d40fd90f884ef0ea4001859701ce07e4168819d014d090e13b89971072218210cc00318260c2c7ff408b92f2011c47d808a82d736cc0c0408b808e25e40458a8082b31844053875725c5022e4bc804706ce022c73c80c282a3046c80287fd102e4e040c4824d0c09022e1ae8979008e18a41b3808b02b205ac0ce82bd02a2090c01e419d8b2e09a445f90b11da2381c1ed82f90a89054628981ff0c5233740a88617033a268c093863310d221cc40b87bd0f7e0d320cec87f110a20043de87c9069905ae4bc80470185022e0ff80b90b9e22041d6814f05c60ed4045860d05f2) (q (ReplayFast.packedGroup 6 0x261c0008781001e004406580a10bb21a34174854503de03740a68841116202941ff8e5519ba011c0c98149135a42c41ed837d06ee1c1409d836704c201ac5018c51076e2fe2035c301163606c445687630772055c60b8c351812307c40f89fa808f000417481ef01ba02845a380110f021514003814d19ba1a343668841116207cc37f80470eae181c1ed837d17e6154494581470ca6094a023c8410d1a1bfc6228879200e05da007c68d001e1b3470384e91e76028400a80a50b9e385c30385cb0eae218c0008011168e0be429b854503de07cc72a83db06ce1d94035837d06ee32e4023406ba0662d9c09f4047a1a6011c56e8ae7096a2aa2007c0a1000200445a3868d001e037c0f781f503e6001c3468c450dfe260c0508015014a218c5ed86cd0c22187445888790a86015c3b28237041a110c0d982b3070e2fea007c7810a590006008836301422d1c03580011d561a343ab83dd1fd61b22000c7211162187442085ef01421a3429686cd01ea03dc0aa82f7001e0f5c5b58000801f015c30e86ff0856312454f928b044a003a035c5ed0bde16246da4011814203545f1806b001a031c04381ad002101ae34686c500d60bdc7494011803200a40018237002223ea06ac0d501a217f20bec0031cc1032e34d8986814336847e088df0b9a1a3437f80a117c624644c3824d1d72279c79d838109d21cdc22c86bd1c1a3bb4488817d1d4e0d0c09085511ad60b92050cb7b1f82173434686ff019621040d080c50eb2028437886ef0de602340e08ba5034d0686065884103721d2c2e686ff2045032e7e088df0b9a1a340d084cb100e13840fb80ca83431a3499b86cc82430a7c0468952823f048454c40818dfe1f5a00ec081003a1a3c3a185c703423ecc11c40a5841e09ea044d0d5160d00762e3868f003a02943a181a1002e128416480891305029634785c70996020400e80a50882047a0d3c68f09962f0408f40a5833e2424044c7510dca48b200ec5c70d1e0224052801c83431c0c73840a58e860e3c2da87590e06005a00ec68f0112128424f80870b8e029400e85eb019714dc75c401d810202242e3868f0942029413d821d003a125424f86cd17b6032c2d08f111085032e10e821b003a171c3a180cb0b6217ec07a8975007e22ba065c3a1073102963a180cb002e1b8c73840898d1e02242e3898281131a3c78f86e30c56274404083930b8e1a3c08f80f50ea20f72040c68f0b8e0e940e8808903420bd404082b5055a029443686c88103022434785c7074a1d0c3ac84391ed20744040829b1e3d020617a86e5074a14d434782b1010202941ac408983a20e9434785c70e8616d424f80890eb20e9437282f507321f9491685a3014a069a044c1d10942127c2da8089074a1a3c016801b062a0e6c1cc922d0b46162405282b50b8e1d0c21c8f6910c907460e885c70e860e9434782910b7107467b48016834f0e9434782b1056a22bc13a873881f300145c68005187a03e40028c3d0ed230a40018005126a0d9c0ce419586ee0b620bec61d0c7611e479641559162210430e86e70486257c12841338baa0ecc05681d1064504863b48a8c822b20ac00140c994d22c4c5538d110f062a02061c0c300d621043468bdb089a2ff2061c1951aaa005406140718d2a24ba035c19500d6355400a8071018502f63aa831b044e0f6a038c06b0d121f5423d841f08fa3bac03881550d9501c60358d55002a065447d406b8072164405e8e93017a01c403580390b2201240ca86cb1016085c744847b08fa032408a819d0242372443191a082430ec46e441158d1a05a480a855c81930ddc41940bd930e01c603880390b22065405e847b0192218c01c81bf1c59041685683c9034d032601c86a5161a03ec0df40bd807216440e140718072164405e8049007200a406483ab04620aac66a83d10dee28f43fa8070819300a411b8c791f0201c205ec6ff032a012403586cb0c761d1c3a9858708fe112401980c90c1101ae37f80bd00d618e420d819508fa11ec282802f004e00b40aa8d7f118a320c376811502de04140908133200e0eac1ed83e10ec222ea08ac47b08fa055464186ed0dce23142828077005e009c024811502fa0df42a8903f03de12f491585ed0b5e038c1398338837f45548f3864d23a105f60aa847d02f503ee8ab864b23a501ae0178027005a012465085510cae04cc03540bd807202f40368049032a03ec2a88ca102fa218c1bf91a082fb012407d85511942030a07dc02f004e00b432b8133187d02f62c3815504f2113401c85911cd6141405e855904f2113407d802f004e00b401c8591009206542988ee50462335405f816f037e1aac0be886323c237342b8827d207607648c2851120e109f6885851120c1076607881d9102505f60e186a520fe09f40be8b1684fb2b6c28891c4817b09e40ca86e90a9e3a2405e4279805a0554775837d19a906fe06881ef037e00ca136c3ab12a5097e29081c916ed094e02b8487085509466da84930fa90936346898709d224c45ed40319cfa00c2122ce3b1c721d620eac1d526e9008e002802305b907460e8825f1e2d023637789bd0d2a18ec20b808d019b37b40a2408d8e96051403c8e9d019a02341584243800e24f494b8ea7047700141e0422f8eda24b2116c2a70589085613480028403173c1d68043167e) (ReplayFast.packedGroup 6 0x13e4380824b089209c43a1874900622f22012c02d1cb213e40ad8025005e092c0138ca10ce1009e01284f902b600bc12587010e4a0064016802906ee09fa012c0270afa49ac0ad80190e4a0eac27c870118b2149c09a87530e921f4c09e80251c9a0492017c0271b0215f40ad802d104a337c68683eb024a00cc0258178804f15f40ad84f910ce1a5c5c788350846009a014c02901060adc06086fa804f0eac3e9802d00321c9427c85230ab63afc1f584e5176210b40138743179236843ed402789f21c040138ad6805b00640168981005e056c2be8624805f00bc00c802d1302188427c872518be106c2bc8de90b8a059458e80d100f900be00c802d1302188427c8080805b15f43a488d30dde1e5c04687430032001427c87010a4e27bc003802d005e0a041a484571d7e00c630887da805f0f049698078805b1d2484c40198dee0064669926b00320c44187830d060a1bcc39283ab09f21c042be8b8f0546149c018875300990066182819500320c3c188803d172a00ca00cc311061e0c3437b83ab09f21e5c6b3802d00aa015c20e80510212006417787530af6074c0b682411582063c109402d875613e434b80ab1f6e014c5ec4019803e00641d584f911ca1d4c08480be804f00bc00d8027005a1c940918125013a00fc91d80af00d201b40b980c7020501b62828311005a0014750808080d3006c013802d011602342a8403f824614140ae83110036009c01687251cc6161c551803f00d201b452e8865124a18e431b81050e8248143ed406982ba009c016801b00d20c445da8a1c807f161c1bb803e813b0ddc04e40c782ba1c946418505062202bc157829d14c50276110809d007d02060408bbc807f0c440ae802f003600b401381250e4a320c5de8451007d0276188802d004e00bc282801b000a161c73781710dfe0f04040809c81171bfc0458637021502de38a87191521017e0a88ae080b30eb492740438a8a0f7200ac01519ba003200ac04300be003405b80590ace15b4431812f000a07fc00a87651932410c12082211d9221cc3df89ea816f005400680b7025e07fc00190430482088407682e300b2159c431876518a602d40a182f5168502de021805e80b3010c02f800d00b2000c8218561048208840978ef5022e4e8c3b28d0719b20a341cb84f11a6901669d1804300b2017e3b28b3c80b300344318729025e00140ff876518ba02dc869830120860532021c00d000202d200ac7650405003608e800d025e065c742904b0ad61dac3b28015058e363200ad04b0ada017a006c76507761d943b5876d0ac2003420a8d8c801b1ca429981490eda29dc002800d022e04c412082210642200c3ce88631d920054394876d029229dc002800d022e04c412082210642200c3ce88631d9201643fe88170ed615841238aa11d1e031c0218e85058d010e4c48a310086354a063ca351aae26440214059818e33844b182c6802b01646108196801b15840a5801502921584431876d0e5629dc550830102ae3d646968111106a034c1ff800d028d055e00a876d1542055c0be81490eca09041dd81e3047105f60a4876d14ee0c043b585611a621ca419f8d3b146a36146ab8b69214a207c06341578eda1d943b58d8d02ab0ddc73c414d9216090200ac56116be174c1bb83ad0029052e4d283c5029602a40bf829718ed052e69880588293079408e41478b6e2ad209fd3831541018e1d9875300c504ee53e88631d91048649f8e42820b18ec37f8aed0e4a07ec01986f9068904060028379078103de38d873704ee227206fc767011d037604780d58b361da434689790006158454c8a8305fe0e0c2c986a319422b7437386e91d121f5404382212516102c215846b139d023e58c808f0581032e0a48eec814f118c05340c7851e082a062c377185d029636f84470e8e1d2c3a484c903020a8408081ed0e864e4411e812114a500962818024814305bc7414091846a085a047cffb1e2a166426b8ae316162c6466e8ad909de49842e685c315922bbc2f28b1107ca285a039c743025612a2035c28700d61664363406b93be0a1a02fce2b000223aa023c21f15a1010e24781890f8a30c49c181db10061ff440287a324b6205c3d291f10b522a4c0dd86d509ea13dc13282670122023c34184dd107d005619a81cc801f17345f6400d89da2b52000c0010b8609a4000868d0142003c00685c3002a1bfc0628043005e007c5b5904d030a0e8c482928a808700042e1868d0142003c00685b90bd22f6c42088b100ae3374215400d8d1a3dfc00640158dfe1a3400083ad0189003e27d8c48801b00042e180a110a61832000c0a1001e1a34035858d000218ec0438a9f00190006007806b0c420004006c58d01421a340c2817d0d99000631086f700d61664346801b002a190c119800d008600041d087dc800301ac2cc8015001a00040cd861d0d1a003c035858305b602843778613008e1bfc3ac8e07036a1a6c02f404383560e84039400d801e003200ac06b0b32003c006806b0b3218740508057002a014430f800f0b1a2f7400d858305b6188437b868d008609ec0a581050355021e1f3863c80d700043074047801e0004050868d0dfe011c31e86890dde1bdc374804b0eb62232023c00f145d00460ba860a801f22fc000c00f0022000400782e90eed00460fa8d2e801f)))) (q (q (ReplayFast.packedGroup 6 0x1aa01ac9df0b320154574402593de026200ac68d1aaa27cc20b89e70f3228ca008c76515e500263a780110ac2184400480890e9a1b2400a86ff0dc21bf43808f450ce2220c11440158012022437f86fd0e9a1b240534011801202243a686c900ea00247a880891dee3d3c360808e80130024021803500ba1d343a8816f02ea05a43a782451e9e396c21e8f52801300d402e874d00961bfc381823902de05d404481690072005400886e10dba1bf438086e30d9a36fc3388adb1bce22dc33284e708f6002403b8deb1b3e046c114803a8013010c044874d0dfe1c0c025803504721d440248925004a1d3c26280090a41010e01a805d0e9a1d4402586ff0e0608e40248925011200940b480f31cfa00e400a86dd0dca15141b280428013012c01a804900ba2494107874d0ea21bfc381823902de1d3c0e68089004a03cc4328e7d0dca1b8c2dc8bd301c60b7c0044077806a012c01c86dd0dc20fcc332404b80ba00d40ba804b013a3d3c008805d01121bfc3a886fd0e9a1c0c05580af1d6201dc68880eb055902be025809d85ce14c43a78611013902ae0258015002200d423d8f3d1e363ab437f86fd0e0214443168d1c80970174025803a80ef3b3c7a786e10dba1bf47958665015d00ee01a81750075012e2b080150022017401a874f0dfe1b743a886fd0e9a1b8c0b4816f1c260914582862d1c4a11ec308855b0139005601a80890ea21d3402580151bda0ad2025cc030069005601a8ded006a01740b7816902ea01ac008874f0ea21bf438081d3002a012c03b8e7f1bde3ac40db81e705cd01de00886ff0dfa1c0c688404b8112384c70e828b1f71005603580350dfe1b7437e87010e061b8c5b88b51033210147198e250aca012c3c8855b16b1004600880ab0029010e01a807701121d446f88042802b218c00a806b016a017401a81751e9d02d62b682e6802b017401a874f0e0202d4035817502de38cc3088014816b0044055c03501121d4403b89af008501d603a805c807705bc719401180ba00d40ba805d017e02ac008803b016a3cf43808511185902d605f8701006a1b743718e3302d2398c08e403b8e023cf43018ad1016a00ec71240bf82de00d205ac70115a2159c01a80890dba1d34371847b0d9a155482840ab80221c0402e806b002a3cf403ac1750069004602e80350e9e004202ec0891c09015e6828ae4806b00d4044881a8077159c17340358156022437f86fd016a191401a8ffb0076371c76b8ebd1bb23c8c972878900ea1ab477d403b8dfa3fec01a80b50c8a02ac04486ff0ea21d34381803b0472232c1028dd71bb23b2c12492e50f1202fc03a40358e0603049ea820f124a015c01a86ff04720a0c0558089018e04846eb874d0e9e133c37f87011d963c6c15d866708c60172063c0891de503060448ef30077375c0558ecb016a1bf47fd8ead0076191437f8ab325ca1e2463080bf8d5a3d1205ac6ff0dfa19c47a240ab81121bfc3a886fd0e9a1c0c05a86711ca602ac75b82ad106e3442055c0890dfe1d443a68703041a02aa05acf4501123bcc3228dd7016a1b047a4865d1e4e11bc0358483017e015c75940bf8112376437f87510dfa1d343818ead00760b847988a7b1c020ad414581291a2102d637e8ffa815f192c58640ab919608e2045cadb080e2b2a044c0890dfe1bf404582f5014d022e37f870304723d1437f86fd0e06218c045409d8dfa1c04114408981121d3c13486fd013a2bf2044c08902be00141bb8f08813b1da404e40a7821e3d1204ec6fd1635023603e8d108117344475640898e9e09a409786ff0dfa0772028c74500a202a200ac5730029021e2e68ed28107022c0df40818542024a03fc3ad04aa342200fc2d301fd007665080010d1a277c4bc85611e2a0e0c4f0882b0d46000c00f86e70dd2021c3ea863b27a608842a883ff085611ac0418e0302c23954044801d020e01fc040408393c23284415800307061a8c37487d50aa21a3431d86e7010e007c215846b1d4a36d4041817680e70f041ea8072803f007c9458b6b13ce0612045c0fb0c92191c8a6401d80021afc0458a76802f00741fb801681170374539408980022b4435f80dd159d020e2498e9d0c8502064e180d5137d01f63b2808880531d9462940158aea2b42006c729001a40fc00683771d361dac0af800519ba005434c80b50e69005610c8194801b0554345800d0b060034345800106ee36846598241007201247c08a3d042208fa006c76d02be00143b280151a7e1c2c0068734802b0554002815f00fa1d9400a87350e162d6c4bd8029177e000c1b8819c8053088c014407d80021d946a1870b0e6a2cf42b682d5156901b667b8b4b04c6312a034c39303d501563b48af280a30e9c490404d99420eac35189310dd246841f082f3009a20ac0c98d87014e01aa026c93123421a8c650882b0e3a277c047806b16021a5407b402380462a5a01fc32d150100f62e78d0903be0a12019c0ad124500c608b8132805f0014097402d990e304c09c402982be001439a8ac70d9e2582013c13f14ed00969ec82b4803300940168019075636042be8c07026e1394013802908aa00bc3a18bc90fb63684444402f9b02115439284f90e02487c73e88650f1602fa014cc071b021394380909908b61d243f54027980e3604272857d02b6009401680190e4a) (q (ReplayFast.packedGroup 6 0x2d3c428879f012a397a04dc08b0135022666e8088812b123c1974089995202ea035d1931f1e01ac8cb4037806e0222023cc79008d00fe01b80a9017e01f201bc00f040d004666e8011012a00dc01f8095022e3bd47ec859701da07e41be8de503e205ea04dc09b01f9025666e8011000605ac01fc03f00790046008926301c900461d681171246259400883e10512231c25e8095013e15149324095875a045c491800f0b9e07344b280110512028404e80b3019e02c42b081ef000202ac04a807d0b02028a058c3ad022e248c00785cf039a259400883e10512028404e80b306ee4a62050c1ef00021d1c943936d217e3efc13585250d9100462e783ad039a07bc463853709d24ebc2e783ad039a12f42b081ef118e14dc00882f90002003c491809d0166006c05080ab0b3201f2025c3e1009603d415280bc80bb000405d4039a0c6000403e803900b901ae234806a815f11d403540ad887601aa053c67900d502962cf85d68147167c2fe40a18b3e4a12008c5e90021026e2f380108133068c0084095833e0042049c5c90021022e2e18010810f1d0c0084023800a008a040c221190e023203fd04f169e18cc42a86d71429002e00580b480fb002c582407b801615ba036c00b00d900fe005803e80eb002c07c407380160322033c00b06050186005829480bb002c5db405b8016049a02ac00b13a5011e005891e8087002c62d40418016335a01ec00b139900c60058c0e805f002c695402b80162a9a014c00b159500960058b58803f002c594401980162b6a00bc66f00d5004e2e6805c801b001c04c400b8eda002c78989dd000220da005c02f00260794097815f001a226c435800b048208843ff801e802704bc00b800d113621ac0af800b0026044c11082408027004c00580da802f2c94009cca10025002e009812f02be002c18b802b00d600643a283a5061a0094014809d002e010c023402980321d1401e4025802622e400cc0190b8e004c34b874300e90066005812f001a226c42e88190ffe226419984ad0026004401480310032009427986170c321d94525818924962a4c9c085ab0bc607a416183c3092e3c74411401980821d94097801300322b9a020c12f001a226c426802b00d600441048dcc805304bc009802900322a745528041022e04bc014800b02be003444d886b12ce0ffc30b8edf00c240343b6858d15410106097815f001a226c435804100aa00a402d8aa50c2e04bc0098019153a018637884ed00160c5c097800d11361ffc44c80130e161dd418c876d015e009a02ac12f02be003444d886b1d921d9463f404187fe259c5524029825e003444d884d005601ac0088209005100f600980af184d00ae015812f001a227c0af80130e52410c17e853280571ca4154400b8056004c097869700160dcc0438e84801704bc0af800d113621ac009802b075e31d41108ec901460ebc63a89491c8e000c34b8409115e131c3a4849d00162f6a015c12f001a227c0af80130d2e29f401581a5023100ae1d580138eca00ac5be802b025e003444d886b02be18a4345803d0006321c77a82211bba18d41ff8da30026058c5c2403d825e00ac0af8005001a226c72e8a7c805704bc006889b10d6057c3148ec90442321c03e40258e16026a00fcd450275001e00783ad0e8a1d1c3a187490022007c003837b055a0f3c1ee83e101c228ac3ed8f0d039a05bc2fb4007828a1d241d68007039a237400f802b0e8e1d0c37786e70e8a1bc4007816f1bda058c0b883db105618f401288bb1cc602c41148f4c804b0eb400f802b1bda1d2400381cd02de20ac0b888dd02c6003c3a186e70de200140a78f05163a08a2003c3ad003e00ac05682ed0dde1d1c378800f26ce4abc01e8ded105614e431e8007000a0ddc750891501163c02003c7430e8a4dbc1ed800702ea009201ed2af26ce1d0c37386f1007a05dc248836706ee0e0c04080731cc601ea015c7490e8e1d145ec84c9039d007e3a486f3075a0c4c00f82a1014a073a00fc7490e861d1400783ad035e0f3c1ee80e1252e01fc3ed80ad05363c3400f82c5045a0ef41a3849108c24be497780611c8a4dca00fc7490e861d141d683dd00fe0a6c00783cf07c20e0c59f86f306261b9c3a3802b02de0734264936f270a232c00f8ca101963d2c11786a4807b1d0c3a28b47000e0f5411d88ba806f16544ef400f90e225ac01e800f0cce00f44b58871001e10a400192630b9e17fc14183ad035e029c087910b1e42019c03a87d10f9e4d5c9a08055124640840748095008200dc89680a11f2901567908ded00aa0a947ca912d01de461201ec96b0b9e1a54136822b00ba033401e408b8442024c0458b04814f029c1008ded07f903062b2806a816b02d458280bf897a158405580e4816b0d9c00288f8801f035c00740af8d2e173403a4031a6ea4e0c11080308013002412f40ab8012136a053c009039102760048fbc8133002473d40898012242203bc00910f101d6004922a80bb00244c140558012093a025c0090eb1012600488ee80270c146098c8706e2004c4cb40478e521db430080470d5d00ce3fa88bc801f00242e783ab0d2e003c0198e7b015a23844bb84c9047a2f62022c9df0202011494840438d22278a01cc403007100ee202806a801f00240074035880e19ec1374011802200d4578403985aa) (ReplayFast.packedGroup 5 0x4298816b004625e402c83ad07c2328417c80a9003a24c412d8003047200ac00f811f04b2199c2148177025a02cc00481cf010a004c49c80930bb60642015c001075a01644bc8ca10046277c6f681711e0e062c02881e0803300041c189df0e8e04ac9488018805305ac00040258002000c0b58b90804720ac0004021803a07f200fc9e10001006600083d3165a208407088bb0012021c74385f680273e8c05791c080171174035400983da0782001c1150003000466e80ba800302ec0728001004200fc00983a10e8a02740018009001605044e58b84801700841d080e50e8a0274000803f0006328411c808d00fa004400c802900c2101c7dc88d520c9002607280110002002c01083a10e8a027401f8ca1001205bc00f4021804203942e783ad0002000c650800b06ce008c0e6818300e5008e010800b02e612f2010c0e50002000c650808d0026410c03e832f031a006401e825d0051004e0728001000632840058239011a0044009868f0b9a008470a809d00ee32fa010c1731b41004e07280010006328411c808d0022016c21490651b6601847fc400b8016000c0728ca100ba08e2005c0e50046017405d80e51942000c046807d0016004c0158019031a004483480210afe00ea011c00b0032000c0728ca10ac2008c05d80110041008e00080c300f500860c6801300560c0403e808d004200a46d080ba8017000c0c680e51942006402b80bb0002004403e808d0016008c2b080c104d2368404580350051002e0008ca1254202e401f800b05c600ac0ea832e804713bc0c6803d0a2a102c42a82ff0f7e008c190400381760df41d4800301ca3284000802f004a00b4167402581ca0df401783a90006009419982ce805f00040018ca1060e12ac15c80530a363efc26a844504d1009618b807500060ea41678003208603946508001190e27fc609851b065e0df4040801900fa10c4017802500860104131840722c500be19780e5000201f400884ef051a03941be8ca100da4592013c5151d6a009a00ac0a701cd004e009803701521d4c755401381ca02ec00a868f0025005607280bb018a00541d0809b00520004950801100fa0224111802f05fe00c401ac40700fd00be03e8223002217fc044853100420c7c1ca802f0062019c40187fd100a1c4c0e588090f4a388403281bd03760b8c0eb80f100aa061c6fc881306810086203831f209e20143d98034803f01847dc401581ca007c1d18307008e000c00a80bb042a0cac7df87dd09aa35ca00ac3a3060e1d1404480010872005405280c30fba0264048401f8e8a022400f88e712260e8401086010022027404d90630072))) (q (ReplayFast.packedGroup 4 0x2b3c544811b000a056454e9383100a1ecc28a8001004a277c2b086d909620ffc839800110563c5400780070006007c4ef814102e2002a007c931000100360088007004a007c4cf8ad0801348f46db803b1389001e000800d0046001c1d683e1009e00a400780090926006400293b5003e24c4009882706a2070c041401380021a8c37483ad00460034014800f000a002400f802b011e334c33380152385003e000804d0059001e0008013001200b41d683e1000e0f6c78a800f052e012c0e281c702ee07c4086839d0036054c0f0401b800225e40b0400f8002277c1d683db005a004c0178167004600340d7800f00e2007c214801a801f00b400f83ad002600640048023001a003c1f081af05320a0c0c280e7011e10a433380a70bbd00be0e981a902ee01a4031401380020eb41f0802d05e6008c1ed89df02e237b403c801303a6095c1c980628037199c00d402d800200b44bc8000805b0eb4004816b005702a4266401b9f264424855806f22510066000801b075a0f6c78a812d02ee1f0c0ac8160801b00044bc8001075a00341f080090f5a05ac02481e0801300041d6802300121754235804500b2025c00c83e0801300240008f1502d6017a009cded14a9002600083ad12f2328435186ed006605ac02c83e105a20be405480e110f6) (q (ReplayFast.packedGroup 3 0x273c4e385e1015a3152004c0011096215c42887a109de001400187191056003c4ef85610ed22c3c056853f06761dbc047801d160e005c06c40058002000c00f816b001e00944ef856115ee00345688aff09de1454425892b15ea007406f40038002007c0b589df0ac2000c0058009001a2b4454684ef000a056401340098002002c415800f000e00944ef8561003e00245438a99152226d405b85e1015a358c6db4009800200240ac8005000e00940088769139e2f845544011803e0a4a004c001000e007c41588050f6600441498001004a277c2b08008802300040b580208017000400f8f15000e00944ef8561137e) (ReplayFast.packedGroup 1 0x41c180011e2a05ac02f801f000a0a4c0028007004a000c6db8ea28007000400280030e3220ac0078007004a277c2b0884b10aa215c3df800911a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38196 : (runProg 6 (evenMask 217) (s38196,get4 s38196 0) p38196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h40 h64 h76 h80 h84 h96 h104 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s38196 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R Z6957 u116 116),(R u1 Z4 1)⟩,⟨(R (R Z783 u12 12) u32 32),Z4976,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1723,(R Z5453 u127 127),Z1723,Z1723⟩,⟨(R u64 Z2460 64),(R (R Z6082 u40 40) u104 104),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,(R Z7168 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u117 117),(R (R Z5086 u20 20) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1866 u104 104),Z5584,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2735,(R Z6296 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z398 1),Z4196,(R (R (R Z7439 u40 40) u80 80) u104 104),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R (R Z5178 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z5754,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6540,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4636 u117 117),Z7698,(R (R u76 Z598 76) u80 80)⟩,⟨(R u76 Z1436 76),(R Z5311 u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2274,Z5845,Z2274,Z2274⟩,⟨Z3324,(R (R (R Z6788 u40 40) u80 80) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3596,(R Z7014 u116 116),(R u65 Z25 65)⟩,⟨Z864,Z5019,Z864,Z864⟩,⟨Z1755,(R Z5487 u127 127),Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z6134,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z287,Z3864,Z7256,Z287⟩,⟨Z1114,(R (R Z5108 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1902,Z5678,Z1902,Z1902⟩,⟨Z2828,Z6364,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z467 76),(R Z4310 u127 127),(R Z7520 u116 116),(R u76 Z467 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5198,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2173,(R Z5782 u127 127),Z2173,Z2173⟩,⟨(R u121 Z3058 121),(R Z6624 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z641,(R Z4706 u127 127),(R (R (R Z7761 u40 40) u104 104) u116 116),Z641⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5362 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2308,(R Z5864 u117 117),Z2308,Z2308⟩,⟨Z3385,(R (R Z6874 u40 40) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,Z7058,(R u1 Z41 1)⟩,⟨(R Z916 u84 84),(R Z5046 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1789,Z5530,Z1789,Z1789⟩,⟨Z2611,(R Z6176 u80 80),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z315 7),Z4076,(R Z7297 u80 80),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R (R Z5138 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1968,(R Z5702 u117 117),Z1968,Z1968⟩,⟨Z2885,Z6412,Z2885,Z2885⟩⟩,⟨⟨Z491,Z4396,(R Z7595 u116 116),Z491⟩,⟨Z1364,Z5256,Z1364,Z1364⟩,⟨Z2217,Z5804,Z2217,Z2217⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z6678 u40 40) u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z685,(R (R Z4913 u20 20) u84 84),(R (R Z7809 u40 40) u104 104),Z685⟩,⟨(R Z1577 u32 32),Z5390,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2347,Z5978,Z2347,Z2347⟩,⟨Z3446,Z6901,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3738,(R (R Z7080 u80 80) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1027,(R (R Z5067 u20 20) u84 84),Z1027,Z1027⟩,⟨Z1817,Z5561,Z1817,Z1817⟩,⟨(R Z2661 u116 116),(R Z6234 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4150 u20 20) u84 84),(R (R Z7338 u40 40) u104 104),(R u71 Z332 71)⟩,⟨Z1177,(R (R Z5158 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u71 Z2018 71),Z5732,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6468,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z545,Z4524,Z7643,Z545⟩,⟨Z1391,Z5290,Z1391,Z1391⟩,⟨Z2242,(R Z5828 u117 117),Z2242,Z2242⟩,⟨Z3231,Z6718,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z719 7),Z4938,(R (R (R Z7844 u40 40) u104 104) u116 116),(R u7 Z719 7)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z5411 u127 127),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2407,Z6028,Z2407,Z2407⟩,⟨Z3505,(R Z6932 u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,Z6976,(R u1 Z11 1)⟩,⟨(R u1 Z817 1),Z4999,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1739,Z5462,Z1739,Z1739⟩,⟨(R (R Z2501 u104 104) u128 128),Z6100,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3830,Z7185,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z5093 u20 20) u84 84),Z1082,Z1082⟩,⟨(R (R Z1870 u104 104) u116 116),Z5658,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6312 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4240 u117 117),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z5761,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),(R Z6562 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,Z4649,(R (R Z7723 u40 40) u104 104),Z609⟩,⟨(R (R Z1469 u30 30) u61 61),Z5321,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u76 Z2278 76),(R (R Z5849 u117 117) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3351,(R (R Z6824 u40 40) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R (R Z7022 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z895,(R Z5028 u127 127),Z895,Z895⟩,⟨Z1759,Z5492,Z1759,Z1759⟩,⟨Z2560,Z6142,Z2560,Z2560⟩⟩,⟨⟨Z291,Z3880,Z7264,Z291⟩,⟨Z1121,(R (R (R Z5114 u20 20) u84 84) u127 127),Z1121,Z1121⟩,⟨(R Z1922 u117 117),Z5687,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2836,Z6376,Z2836,Z2836⟩⟩,⟨⟨Z473,Z4332,(R (R Z7541 u40 40) u104 104),Z473⟩,⟨Z1331,Z5206,Z1331,Z1331⟩,⟨Z2185,(R Z5787 u127 127),Z2185,Z2185⟩,⟨Z3071,(R (R Z6636 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z649,Z4724,Z7767,Z649⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5368,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5868 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3413,Z6880,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,(R (R Z7063 u40 40) u104 104),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R Z5052 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1793,(R Z5538 u117 117),Z1793,Z1793⟩,⟨Z2620,Z6192,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z319 71),(R Z4108 u117 117),(R (R (R Z7302 u40 40) u80 80) u104 104),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R (R Z5145 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1973 u104 104),(R Z5706 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6428,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),Z4416,(R (R Z7607 u40 40) u104 104),(R Z514 u12 12)⟩,⟨Z1373,Z5263,Z1373,Z1373⟩,⟨Z2223,(R Z5812 u117 117),Z2223,Z2223⟩,⟨(R u126 Z3198 126),(R (R Z6686 u40 40) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z699 u80 80),(R (R (R Z4917 u20 20) u84 84) u117 117),(R Z7821 u116 116),(R Z699 u80 80)⟩,⟨(R u96 Z1582 96),Z5397,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2384 126),Z5988,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3456,(R (R Z6912 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R (R Z7090 u40 40) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R (R Z5071 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1822,(R Z5565 u127 127),Z1822,Z1822⟩,⟨Z2665,Z6248,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4160 u20 20) u84 84),(R Z7360 u116 116),(R u7 Z336 7)⟩,⟨(R Z1206 u32 32),(R (R Z5165 u20 20) u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u71 Z2023 71),Z5736,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z6484,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4556,(R Z7650 u116 116),(R u76 Z580 76)⟩,⟨Z1398,Z5295,Z1398,Z1398⟩,⟨Z2247,(R Z5833 u117 117),Z2247,Z2247⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6733 u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4945,(R Z7851 u116 116),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5416 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2429,Z6038,Z2429,Z2429⟩,⟨Z3522,(R Z6937 u80 80),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3583,(R (R Z6987 u40 40) u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z5005,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z5472 u127 127),Z1744,Z1744⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6112 u80 80),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z265,Z3839,(R Z7201 u80 80),Z265⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5097 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1885,Z5665,Z1885,Z1885⟩,⟨(R u126 Z2813 126),(R Z6328 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4272,(R (R (R Z7474 u40 40) u80 80) u104 104),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z5768,Z2151,Z2151⟩,⟨(R u57 Z3030 57),Z6580,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z621,Z4661,Z7740,Z621⟩,⟨Z1485,Z5333,Z1485,Z1485⟩,⟨(R u76 Z2283 76),(R Z5853 u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3357,Z6847,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R (R (R Z7029 u40 40) u104 104) u116 116),(R u65 Z33 65)⟩,⟨Z908,Z5036,Z908,Z908⟩,⟨Z1763,(R Z5502 u127 127),Z1763,Z1763⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6152 u40 40) u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z295,Z3884,Z7275,Z295⟩,⟨Z1126,(R (R Z5130 u20 20) u84 84),Z1126,Z1126⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5692 u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2857,Z6386,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z479 76),Z4344,(R (R Z7547 u40 40) u104 104),(R u76 Z479 76)⟩,⟨Z1340,Z5220,Z1340,Z1340⟩,⟨Z2189,(R Z5792 u117 117),Z2189,Z2189⟩,⟨(R u64 Z3090 64),(R (R Z6654 u40 40) u104 104),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z653,(R (R Z4904 u20 20) u84 84),(R (R Z7787 u40 40) u104 104),Z653⟩,⟨(R u126 Z1545 126),Z5375,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2326,(R Z5872 u127 127),Z2326,Z2326⟩,⟨Z3424,Z6891,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R Z7070 u80 80),(R u65 Z68 65)⟩,⟨Z958,(R Z5056 u127 127),Z958,Z958⟩,⟨Z1799,Z5549,Z1799,Z1799⟩,⟨Z2637,Z6208,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4128 u20 20) u84 84),Z7309,(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R (R Z5150 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,(R Z5716 u127 127),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6436,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z519,Z4484,(R Z7621 u116 116),Z519⟩,⟨Z1381,Z5275,Z1381,Z1381⟩,⟨Z2233,(R Z5816 u127 127),Z2233,Z2233⟩,⟨(R u126 Z3206 126),Z6698,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z703,Z4929,(R (R (R Z7825 u40 40) u104 104) u116 116),Z703⟩,⟨(R u96 Z1633 96),Z5401,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u126 Z2391 126),Z6000,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3471,Z6920,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3782,(R Z7126 u116 116),(R Z163 u12 12)⟩,⟨Z1050,(R (R Z5077 u20 20) u84 84),Z1050,Z1050⟩,⟨Z1832,Z5575,Z1832,Z1832⟩,⟨Z2671,Z6264,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4171 u20 20) u84 84),(R (R Z7383 u40 40) u104 104),(R u7 Z342 7)⟩,⟨(R u96 Z1217 96),(R (R Z5170 u20 20) u84 84),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2089 57),Z5741,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2959 121),Z6512,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4590,Z7661,(R u76 Z587 76)⟩,⟨(R u96 Z1421 96),Z5301,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2254,(R Z5837 u127 127),Z2254,Z2254⟩,⟨(R u64 (R Z3289 u32 32) 64),Z6752,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4950,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z5423,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2438,Z6048,Z2438,Z2438⟩,⟨Z3534,(R Z6942 u80 80),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7000,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1751,Z5481,Z1751,Z1751⟩,⟨(R u57 Z2515 57),Z6120,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z270,Z3858,Z7232,Z270⟩,⟨Z1106,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1106,Z1106⟩,⟨Z1895,(R Z5671 u127 127),Z1895,Z1895⟩,⟨(R Z2821 u117 117),(R Z6348 u80 80),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z450,Z4290,(R (R Z7484 u80 80) u116 116),Z450⟩,⟨Z1296,(R (R (R Z5191 u20 20) u84 84) u127 127),Z1296,Z1296⟩,⟨(R (R Z2162 u46 46) u58 58),Z5772,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z6600,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z629,Z4668,Z7751,Z629⟩,⟨Z1496,Z5353,Z1496,Z1496⟩,⟨(R u76 Z2287 76),(R (R Z5859 u117 117) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3376,Z6865,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R (R Z7048 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R Z912 u84 84),(R Z5041 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1770,Z5506,Z1770,Z1770⟩,⟨Z2605,(R Z6162 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z304 7),Z4056,(R (R (R Z7285 u40 40) u104 104) u116 116),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1956,(R Z5698 u117 117),Z1956,Z1956⟩,⟨(R Z2874 u117 117),Z6400,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z483,(R Z4368 u127 127),Z7569,Z483⟩,⟨Z1347,Z5233,Z1347,Z1347⟩,⟨Z2200,(R Z5798 u117 117),Z2200,Z2200⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6668 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4909 u20 20) u84 84),Z7795,(R (R Z675 u30 30) u46 46)⟩,⟨Z1566,(R Z5381 u127 127),Z1566,Z1566⟩,⟨Z2342,Z5964,Z2342,Z2342⟩,⟨Z3430,(R (R Z6896 u40 40) u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z87,Z3722,(R Z7075 u80 80),Z87⟩,⟨(R Z967 u84 84),(R (R Z5063 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1813,(R Z5555 u117 117),Z1813,Z1813⟩,⟨Z2656,Z6224,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4134 u20 20) u84 84),Z7332,(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R Z5154 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),(R Z5724 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z6452,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4506,(R Z7628 u116 116),(R u76 Z526 76)⟩,⟨Z1387,Z5283,Z1387,Z1387⟩,⟨Z2238,Z5821,Z2238,Z2238⟩,⟨(R (R u126 Z3210 126) u128 128),Z6713,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4933 u117 117),(R (R (R Z7835 u40 40) u104 104) u116 116),(R u7 Z710 7)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5406,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2401,(R (R Z6012 u40 40) u104 104),Z2401,Z2401⟩,⟨Z3495,Z6924,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3800,(R (R Z7158 u40 40) u104 104),(R Z190 u84 84)⟩,⟨Z1070,(R (R Z5082 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1846,(R Z5580 u127 127),Z1846,Z1846⟩,⟨Z2678,Z6280,Z2678,Z2678⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4182 u20 20) u84 84),(R Z7397 u116 116),(R (R Z386 u80 80) u104 104)⟩,⟨(R u96 Z1228 96),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2112 121),(R (R Z5749 u117 117) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),Z6524,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4618 u127 127),(R (R Z7678 u40 40) u104 104),(R (R u76 Z594 76) u80 80)⟩,⟨(R u96 Z1427 96),(R Z5306 u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2270,Z5841,Z2270,Z2270⟩,⟨Z3320,(R Z6764 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4963,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1703 65),Z5429,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2451 u127 127),Z6068,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3548,Z6951,Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,Z6958,(R u1 Z5 1)⟩,⟨(R (R Z784 u12 12) u32 32),Z4977,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1724,Z5457,Z1724,Z1724⟩,⟨Z2461,(R (R Z6084 u40 40) u104 104),Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3808,(R Z7173 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R (R Z5087 u20 20) u84 84) u127 127),Z1076,Z1076⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5585 u127 127),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6300 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4208,(R Z7450 u80 80),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R Z5180 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z5757 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6552 u40 40) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z599,Z4640,(R (R Z7700 u40 40) u104 104),Z599⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5312 u127 127),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u76 Z2275 76),(R Z5846 u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3326,(R (R Z6791 u80 80) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3608,Z7015,(R u65 Z26 65)⟩,⟨Z882,(R Z5020 u127 127),Z882,Z882⟩,⟨Z1756,Z5488,Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6136,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z288,Z3866,(R (R Z7260 u40 40) u104 104),Z288⟩,⟨Z1115,(R (R Z5110 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1919,(R Z5679 u127 127),Z1919,Z1919⟩,⟨Z2829,Z6368,Z2829,Z2829⟩⟩,⟨⟨(R u76 Z469 76),Z4313,Z7523,(R u76 Z469 76)⟩,⟨Z1316,Z5201,Z1316,Z1316⟩,⟨Z2177,(R Z5784 u117 117),Z2177,Z2177⟩,⟨(R u121 Z3059 121),Z6628,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z644,(R Z4712 u117 117),(R (R Z7762 u40 40) u104 104),Z644⟩,⟨(R u126 Z1533 126),Z5363,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2310,(R (R Z5865 u117 117) u127 127),Z2310,Z2310⟩,⟨Z3386,(R (R Z6875 u40 40) u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3674,Z7059,(R u1 Z44 1)⟩,⟨Z917,(R Z5047 u117 117),Z917,Z917⟩,⟨Z1790,(R Z5531 u127 127),Z1790,Z1790⟩,⟨(R Z2612 u116 116),Z6180,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4080,(R Z7298 u80 80),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R (R Z5141 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1969,(R Z5703 u117 117),Z1969,Z1969⟩,⟨Z2908,Z6416,Z2908,Z2908⟩⟩,⟨⟨Z493,(R Z4408 u117 117),Z7602,Z493⟩,⟨Z1369,(R Z5257 u127 127),Z1369,Z1369⟩,⟨Z2220,(R Z5806 u127 127),Z2220,Z2220⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6680 u40 40) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z686,(R (R Z4914 u20 20) u84 84),(R (R (R Z7810 u40 40) u104 104) u116 116),Z686⟩,⟨(R Z1578 u32 32),Z5392,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2377 126),Z5980,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3447,(R Z6902 u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R Z7081 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R (R Z5068 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1818,(R Z5562 u117 117),Z1818,Z1818⟩,⟨(R Z2662 u116 116),(R Z6236 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4152 u20 20) u84 84),Z7339,(R u71 Z333 71)⟩,⟨Z1182,(R (R Z5162 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z5733,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z6472,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4528,Z7644,(R u76 Z574 76)⟩,⟨Z1392,(R Z5291 u127 127),Z1392,Z1392⟩,⟨Z2243,Z5829,Z2243,Z2243⟩,⟨(R Z3237 u61 61),(R (R Z6726 u40 40) u104 104),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u7 Z720 7),Z4941,(R (R Z7845 u40 40) u104 104),(R u7 Z720 7)⟩,⟨Z1659,(R Z5413 u117 117),Z1659,Z1659⟩,⟨Z2412,Z6030,Z2412,Z2412⟩,⟨Z3517,(R Z6933 u80 80),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R (R Z6977 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z5000,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1740,(R Z5463 u127 127),Z1740,Z1740⟩,⟨(R (R Z2503 u80 80) u128 128),Z6104,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨Z247,Z3833,Z7187,Z247⟩,⟨Z1088,(R (R Z5094 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨(R Z2745 u61 61),(R Z6316 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4248,(R (R Z7466 u80 80) u116 116),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R (R Z5184 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2131,Z5765,Z2131,Z2131⟩,⟨(R u57 Z3021 57),Z6568,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z615,Z4650,(R (R (R Z7725 u40 40) u104 104) u116 116),Z615⟩,⟨(R (R Z1470 u30 30) u61 61),Z5322,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2279,Z5850,Z2279,Z2279⟩,⟨Z3352,(R Z6827 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z7023,(R u65 Z30 65)⟩,⟨Z897,Z5031,Z897,Z897⟩,⟨Z1760,(R Z5493 u127 127),Z1760,Z1760⟩,⟨Z2563,Z6144,Z2563,Z2563⟩⟩,⟨⟨Z292,Z3881,(R (R Z7267 u40 40) u104 104),Z292⟩,⟨Z1123,(R (R Z5127 u20 20) u84 84),Z1123,Z1123⟩,⟨(R Z1923 u117 117),(R Z5689 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2837,Z6380,Z2837,Z2837⟩⟩,⟨⟨Z476,Z4336,Z7543,Z476⟩,⟨Z1336,(R Z5207 u127 127),Z1336,Z1336⟩,⟨Z2186,(R Z5788 u127 127),Z2186,Z2186⟩,⟨(R u64 Z3077 64),Z6638,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨Z650,(R Z4728 u127 127),(R Z7768 u116 116),Z650⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5369 u117 117),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5869 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3415,(R Z6881 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,Z7064,(R u65 Z65 65)⟩,⟨(R Z941 u20 20),(R (R Z5053 u117 117) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1794,Z5540,Z1794,Z1794⟩,⟨Z2623,Z6196,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z320 71),Z4116,(R Z7303 u80 80),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R (R Z5146 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1974 u104 104),(R Z5707 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z6430 u40 40) u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4420 u127 127),Z7612,(R Z515 u12 12)⟩,⟨Z1376,Z5266,Z1376,Z1376⟩,⟨Z2224,(R (R Z5813 u117 117) u127 127),Z2224,Z2224⟩,⟨(R u126 Z3199 126),(R (R Z6688 u40 40) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4918 u20 20) u84 84),Z7822,(R Z700 u80 80)⟩,⟨(R u96 Z1584 96),Z5398,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u126 Z2386 126),Z5992,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,(R Z6915 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R (R Z7113 u40 40) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1046,Z1046⟩,⟨Z1826,Z5569,Z1826,Z1826⟩,⟨Z2667,Z6252,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4162 u20 20) u84 84),(R (R Z7372 u40 40) u104 104),(R u7 Z337 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5167 u20 20) u84 84),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2024 u104 104),(R Z5737 u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2956 121),Z6492,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4564,Z7654,(R u76 Z581 76)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),Z5296,(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨Z2248,(R (R Z5834 u117 117) u127 127),Z2248,Z2248⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R Z6743 u40 40) u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4946,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R Z5417 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2431,Z6040,Z2431,Z2431⟩,⟨Z3524,(R Z6938 u80 80),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3585,Z6989,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z5006,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z5473,Z1746,Z1746⟩,⟨Z2507,Z6114,Z2507,Z2507⟩⟩,⟨⟨Z267,Z3840,Z7207,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1888,(R Z5668 u117 117),Z1888,Z1888⟩,⟨(R u126 Z2815 126),(R (R (R Z6330 u40 40) u80 80) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4274,(R (R (R Z7479 u40 40) u80 80) u104 104),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5769,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),(R (R Z6582 u40 40) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z623,Z4662,(R (R Z7743 u40 40) u104 104),Z623⟩,⟨Z1487,Z5338,Z1487,Z1487⟩,⟨(R u76 Z2284 76),Z5855,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3372,(R (R Z6858 u40 40) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R Z7032 u116 116),(R u65 Z34 65)⟩,⟨Z909,(R Z5038 u117 117),Z909,Z909⟩,⟨Z1764,(R Z5503 u117 117),Z1764,Z1764⟩,⟨(R (R Z2585 u54 54) u58 58),Z6154,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3887,(R (R Z7278 u40 40) u104 104),Z296⟩,⟨Z1127,(R (R Z5131 u20 20) u84 84),Z1127,Z1127⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5694 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2858,Z6390,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z480 76),(R Z4356 u117 117),Z7554,(R u76 Z480 76)⟩,⟨Z1341,(R Z5221 u127 127),Z1341,Z1341⟩,⟨Z2194,Z5794,Z2194,Z2194⟩,⟨Z3091,(R (R Z6656 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z654,(R (R Z4905 u20 20) u84 84),(R (R (R Z7789 u40 40) u104 104) u116 116),Z654⟩,⟨(R u126 Z1546 126),Z5376,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2330,Z5956,Z2330,Z2330⟩,⟨Z3425,Z6892,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R Z7072 u80 80),(R u65 Z69 65)⟩,⟨Z961,(R (R Z5057 u20 20) u84 84),Z961,Z961⟩,⟨Z1802,(R Z5550 u127 127),Z1802,Z1802⟩,⟨Z2651,Z6212,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4130 u20 20) u84 84),Z7320,(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z5151 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z5718,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z6440,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4486,Z7622,(R u76 Z522 76)⟩,⟨Z1384,(R Z5276 u127 127),Z1384,Z1384⟩,⟨Z2234,Z5817,Z2234,Z2234⟩,⟨(R u126 Z3207 126),(R Z6702 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z704 u80 80),Z4930,(R (R Z7826 u40 40) u104 104),(R Z704 u80 80)⟩,⟨(R u96 Z1634 96),(R Z5402 u127 127),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u126 Z2393 126),Z6004,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3472,Z6921,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3783,(R (R Z7132 u40 40) u104 104),(R Z164 u20 20)⟩,⟨Z1051,(R (R Z5079 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1833,(R Z5577 u117 117),Z1833,Z1833⟩,⟨Z2672,Z6268,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4172 u20 20) u84 84),(R (R Z7388 u40 40) u104 104),(R u71 Z361 71)⟩,⟨(R u96 Z1222 96),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),(R Z5742 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2960 121),(R (R Z6514 u40 40) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4594,Z7666,(R u76 Z588 76)⟩,⟨(R u76 Z1423 76),(R Z5302 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2256,Z5838,Z2256,Z2256⟩,⟨Z3317,Z6757,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),(R Z4951 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z5426,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2448 u127 127),Z6052,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3545,(R Z6945 u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R (R Z7004 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5011 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1752,Z5483,Z1752,Z1752⟩,⟨(R u57 Z2518 57),Z6124,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z271,Z3859,(R (R Z7233 u40 40) u104 104),Z271⟩,⟨Z1108,(R (R Z5103 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1897,Z5673,Z1897,Z1897⟩,⟨Z2825,Z6352,Z2825,Z2825⟩⟩,⟨⟨Z459,(R Z4298 u117 117),(R (R Z7488 u80 80) u116 116),Z459⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5192 u20 20) u84 84) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2164,(R Z5773 u127 127),Z2164,Z2164⟩,⟨(R u121 Z3046 121),(R (R Z6610 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z631,(R Z4670 u127 127),Z7753,Z631⟩,⟨Z1497,Z5357,Z1497,Z1497⟩,⟨(R u76 Z2288 76),Z5860,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3378,(R Z6867 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R Z7051 u116 116),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R Z5043 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1773,(R Z5507 u127 127),Z1773,Z1773⟩,⟨(R Z2607 u116 116),(R Z6164 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4062,(R Z7288 u116 116),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R (R Z5135 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,Z5699,Z1957,Z1957⟩,⟨(R (R Z2875 u117 117) u127 127),Z6404,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z484,Z4376,Z7572,Z484⟩,⟨Z1349,(R Z5234 u127 127),Z1349,Z1349⟩,⟨Z2207,Z5799,Z2207,Z2207⟩,⟨(R (R Z3119 u116 116) u128 128),Z6672,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4910 u20 20) u84 84),(R (R Z7798 u40 40) u104 104),(R (R Z677 u30 30) u46 46)⟩,⟨Z1568,Z5383,Z1568,Z1568⟩,⟨Z2344,Z5968,Z2344,Z2344⟩,⟨Z3441,Z6897,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R (R (R Z7077 u40 40) u80 80) u104 104),Z88⟩,⟨(R Z968 u84 84),(R (R Z5064 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1814,Z5557,Z1814,Z1814⟩,⟨Z2657,(R Z6226 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4136 u20 20) u84 84),Z7333,(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R (R Z5155 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z5725,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6456,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z529 76),Z4508,(R Z7632 u116 116),(R u76 Z529 76)⟩,⟨Z1388,(R Z5284 u127 127),Z1388,Z1388⟩,⟨Z2239,(R Z5822 u127 127),Z2239,Z2239⟩,⟨(R u64 Z3219 64),Z6714,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4935,(R Z7838 u116 116),(R u7 Z713 7)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5407 u127 127),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2402,Z6016,Z2402,Z2402⟩,⟨Z3498,Z6925,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3801,(R (R Z7163 u40 40) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5083 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1848,(R Z5581 u117 117),Z1848,Z1848⟩,⟨Z2680,Z6284,Z2680,Z2680⟩⟩,⟨⟨Z387,(R (R Z4184 u20 20) u84 84),(R Z7399 u80 80),Z387⟩,⟨(R Z1231 u84 84),(R (R Z5175 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2115 121),Z5750,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2964 121),(R Z6526 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4620 u127 127),(R (R (R Z7680 u40 40) u104 104) u116 116),(R (R u76 Z595 76) u80 80)⟩,⟨(R u76 Z1430 76),(R Z5308 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2271,(R Z5842 u127 127),Z2271,Z2271⟩,⟨Z3321,Z6767,Z3321,Z3321⟩⟩,⟨⟨(R Z780 u12 12),Z4964,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5430 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2452 u127 127),Z6072,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3550,(R (R Z6954 u40 40) u104 104),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,Z6972,(R u1 Z6 1)⟩,⟨Z811,(R Z4978 u127 127),Z811,Z811⟩,⟨Z1726,Z5458,Z1726,Z1726⟩,⟨(R u64 Z2464 64),Z6090,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3809,Z7179,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R (R Z5088 u20 20) u84 84),Z1077,Z1077⟩,⟨(R Z1868 u116 116),(R Z5586 u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6304 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4221,(R Z7452 u80 80),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R (R Z5181 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z5759,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,Z6556,Z3018,Z3018⟩⟩,⟨⟨Z605,(R Z4646 u127 127),(R Z7710 u116 116),Z605⟩,⟨Z1447,Z5316,Z1447,Z1447⟩,⟨Z2276,(R Z5847 u117 117),Z2276,Z2276⟩,⟨Z3331,(R (R Z6813 u40 40) u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3609,(R (R Z7017 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),Z5026,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1757,(R Z5490 u117 117),Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6138,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z3868,Z7262,Z289⟩,⟨Z1118,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1118,Z1118⟩,⟨(R Z1920 u117 117),Z5685,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2830,Z6370,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z470 76),Z4316,Z7539,(R u76 Z470 76)⟩,⟨Z1322,Z5202,Z1322,Z1322⟩,⟨Z2180,(R (R Z5785 u117 117) u127 127),Z2180,Z2180⟩,⟨(R u121 Z3060 121),Z6632,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z646,(R Z4716 u117 117),(R Z7764 u116 116),Z646⟩,⟨(R u126 Z1535 126),Z5366,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5866,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3388,(R (R (R Z6876 u40 40) u104 104) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,Z7060,(R u65 Z62 65)⟩,⟨Z928,Z5048,Z928,Z928⟩,⟨Z1791,Z5533,Z1791,Z1791⟩,⟨Z2613,Z6184,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),Z4092,(R Z7299 u80 80),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R (R Z5142 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1971 u104 104),(R (R Z5704 u117 117) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6420,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z509,Z4412,(R Z7603 u116 116),Z509⟩,⟨Z1370,Z5261,Z1370,Z1370⟩,⟨Z2221,Z5809,Z2221,Z2221⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R (R Z6682 u40 40) u104 104) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z687,(R (R Z4915 u20 20) u84 84),(R (R Z7811 u40 40) u104 104),Z687⟩,⟨(R u96 Z1580 96),Z5395,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2380 126),Z5984,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,Z6903,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,Z7087,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1038,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1038,Z1038⟩,⟨Z1820,Z5563,Z1820,Z1820⟩,⟨(R Z2663 u116 116),Z6240,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z334,(R (R Z4154 u20 20) u84 84),Z7340,Z334⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5163 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u71 Z2021 71),(R Z5734 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),(R (R Z6476 u40 40) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4548,(R (R Z7647 u40 40) u104 104),(R u76 Z575 76)⟩,⟨Z1393,Z5292,Z1393,Z1393⟩,⟨Z2244,(R Z5831 u127 127),Z2244,Z2244⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6729 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4942,(R (R (R Z7846 u40 40) u104 104) u116 116),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R (R Z5414 u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2413,Z6032,Z2413,Z2413⟩,⟨Z3519,(R Z6934 u80 80),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3581,Z6978,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5001 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,Z5466,Z1741,Z1741⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6106,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z259,Z3835,(R Z7193 u80 80),Z259⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5095 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1876,(R Z5662 u127 127),Z1876,Z1876⟩,⟨(R u126 Z2809 126),(R Z6320 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4251 u127 127),(R (R (R Z7469 u40 40) u80 80) u104 104),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R (R Z5185 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,Z5766,Z2136,Z2136⟩,⟨(R u57 Z3022 57),Z6572,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z618,Z4654,Z7738,Z618⟩,⟨(R (R Z1472 u30 30) u61 61),Z5325,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u76 Z2281 76),(R Z5851 u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3353,(R (R Z6834 u40 40) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R (R Z7027 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z899,Z5034,Z899,Z899⟩,⟨Z1761,(R Z5498 u127 127),Z1761,Z1761⟩,⟨Z2576,Z6148,Z2576,Z2576⟩⟩,⟨⟨Z293,Z3882,(R Z7270 u116 116),Z293⟩,⟨Z1124,(R (R Z5128 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1924,Z5690,Z1924,Z1924⟩,⟨Z2839,(R (R Z6382 u40 40) u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u76 Z477 76),Z4340,(R Z7544 u116 116),(R u76 Z477 76)⟩,⟨Z1337,Z5214,Z1337,Z1337⟩,⟨Z2187,Z5789,Z2187,Z2187⟩,⟨(R u64 Z3088 64),Z6644,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z651,(R Z4730 u127 127),(R (R Z7777 u40 40) u104 104),Z651⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5371,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2322,(R (R Z5870 u117 117) u127 127),Z2322,Z2322⟩,⟨Z3418,(R Z6883 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,Z7065,(R u65 Z66 65)⟩,⟨(R Z942 u20 20),Z5054,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1796,(R Z5541 u127 127),Z1796,Z1796⟩,⟨Z2632,Z6200,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),(R Z4120 u127 127),(R Z7306 u80 80),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1975,Z5710,Z1975,Z1975⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z6432 u40 40) u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z517 u12 12),Z4472,(R (R Z7613 u40 40) u104 104),(R Z517 u12 12)⟩,⟨Z1378,(R Z5267 u127 127),Z1378,Z1378⟩,⟨Z2226,Z5814,Z2226,Z2226⟩,⟨(R u126 Z3204 126),Z6692,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4919 u20 20) u84 84),(R (R Z7823 u40 40) u104 104),(R Z701 u80 80)⟩,⟨(R u96 Z1585 96),(R Z5399 u117 117),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2388 126),Z5994,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,Z6918,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z141,Z3778,Z7114,Z141⟩,⟨Z1047,(R (R Z5073 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1827,Z5570,Z1827,Z1827⟩,⟨Z2668,Z6256,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4164 u20 20) u84 84),(R Z7375 u116 116),(R u7 Z339 7)⟩,⟨(R u96 Z1210 96),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2083,Z5738,Z2083,Z2083⟩,⟨(R u121 Z2957 121),Z6500,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4582,(R (R Z7655 u40 40) u104 104),(R u76 Z582 76)⟩,⟨(R (R Z1417 u12 12) u32 32),(R Z5297 u127 127),(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨Z2250,Z5835,Z2250,Z2250⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6748,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4947,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z5419,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,(R Z6044 u80 80),Z2432,Z2432⟩,⟨Z3530,(R Z6939 u80 80),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3587,(R Z6990 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5007,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1749,Z5474,Z1749,Z1749⟩,⟨(R u57 Z2509 57),Z6116,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z268,Z3841,(R Z7225 u116 116),Z268⟩,⟨Z1103,(R (R Z5099 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1893,Z5669,Z1893,Z1893⟩,⟨(R u126 Z2816 126),(R (R (R Z6332 u40 40) u80 80) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z436,Z4278,(R (R (R (R Z7481 u40 40) u80 80) u104 104) u116 116),Z436⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5770 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),(R (R Z6584 u40 40) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z625,Z4664,Z7747,Z625⟩,⟨Z1490,(R Z5339 u127 127),Z1490,Z1490⟩,⟨Z2285,(R Z5857 u117 117),Z2285,Z2285⟩,⟨Z3373,(R Z6861 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3649,(R Z7036 u116 116),Z35⟩,⟨Z910,Z5039,Z910,Z910⟩,⟨Z1765,(R Z5504 u117 117),Z1765,Z1765⟩,⟨(R (R Z2586 u54 54) u58 58),Z6158,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z297,(R (R Z3903 u20 20) u84 84),(R (R Z7283 u40 40) u104 104),Z297⟩,⟨Z1128,(R (R Z5132 u20 20) u84 84),Z1128,Z1128⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5696,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6392,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z481 76),Z4364,(R (R (R Z7559 u40 40) u104 104) u116 116),(R u76 Z481 76)⟩,⟨Z1343,Z5227,Z1343,Z1343⟩,⟨Z2196,(R Z5795 u127 127),Z2196,Z2196⟩,⟨(R Z3095 u58 58),Z6660,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z657,(R (R Z4906 u20 20) u84 84),(R (R Z7790 u40 40) u104 104),Z657⟩,⟨Z1553,(R Z5378 u117 117),Z1553,Z1553⟩,⟨Z2336,Z5960,Z2336,Z2336⟩,⟨Z3427,Z6893,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R Z7073 u80 80),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R (R Z5058 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1805,Z5551,Z1805,Z1805⟩,⟨Z2652,(R (R Z6214 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4132 u20 20) u84 84),Z7329,(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R Z5152 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z5719,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6448,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4488,(R (R (R Z7625 u40 40) u104 104) u116 116),(R u76 Z523 76)⟩,⟨Z1385,Z5277,Z1385,Z1385⟩,⟨Z2236,(R Z5819 u117 117),Z2236,Z2236⟩,⟨(R u126 Z3208 126),Z6708,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z705,Z4931,(R Z7828 u116 116),Z705⟩,⟨(R u96 Z1637 96),Z5403,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u126 Z2394 126),Z6008,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3473,Z6922,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3787,(R (R Z7140 u40 40) u104 104),(R (R Z166 u12 12) u20 20)⟩,⟨Z1054,(R (R Z5080 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1834,Z5578,Z1834,Z1834⟩,⟨Z2674,Z6272,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R (R Z7390 u40 40) u104 104) u116 116),(R u71 Z363 71)⟩,⟨(R u96 Z1223 96),(R (R Z5172 u20 20) u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2100 57),Z5745,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2961 121),(R (R Z6516 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4596,(R (R Z7668 u40 40) u104 104),(R u76 Z592 76)⟩,⟨Z1424,Z5304,Z1424,Z1424⟩,⟨Z2259,(R Z5839 u117 117),Z2259,Z2259⟩,⟨Z3318,(R (R Z6759 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),Z4955,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),(R Z5427 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2449,Z6056,Z2449,Z2449⟩,⟨Z3546,Z6946,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R (R Z7011 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z5014,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1753,(R Z5484 u117 117),Z1753,Z1753⟩,⟨(R u121 Z2535 121),Z6126,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z272,Z3861,(R (R Z7243 u40 40) u104 104),Z272⟩,⟨Z1110,(R (R Z5106 u20 20) u84 84),Z1110,Z1110⟩,⟨Z1898,(R Z5676 u117 117),Z1898,Z1898⟩,⟨Z2826,Z6356,Z2826,Z2826⟩⟩,⟨⟨(R Z461 u12 12),Z4304,Z7493,(R Z461 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5196,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2167,Z5777,Z2167,Z2167⟩,⟨(R u121 Z3047 121),(R (R Z6612 u40 40) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z632,(R Z4672 u127 127),Z7756,Z632⟩,⟨Z1498,(R Z5359 u117 117),Z1498,Z1498⟩,⟨Z2289,(R Z5861 u127 127),Z2289,Z2289⟩,⟨Z3382,(R (R Z6869 u40 40) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,Z7055,(R u1 Z39 1)⟩,⟨(R Z914 u84 84),Z5044,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1787,(R Z5508 u127 127),Z1787,Z1787⟩,⟨(R Z2608 u116 116),Z6168,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4064,(R Z7294 u80 80),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R Z5136 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1959,Z5700,Z1959,Z1959⟩,⟨(R (R Z2877 u117 117) u127 127),Z6406,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z485,Z4380,Z7574,Z485⟩,⟨Z1358,Z5247,Z1358,Z1358⟩,⟨Z2210,Z5800,Z2210,Z2210⟩,⟨(R Z3120 u128 128),(R (R Z6674 u40 40) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4911 u20 20) u84 84),(R (R Z7803 u40 40) u104 104),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1574 u32 32),Z5388,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2345,(R Z5972 u80 80),Z2345,Z2345⟩,⟨Z3443,Z6898,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R Z7078 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R (R Z5065 u20 20) u84 84),Z969,Z969⟩,⟨Z1815,(R Z5558 u127 127),Z1815,Z1815⟩,⟨Z2658,(R Z6228 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4144 u20 20) u84 84),Z7334,(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),Z5730,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z6460,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z535,(R Z4510 u127 127),Z7636,Z535⟩,⟨Z1389,Z5285,Z1389,Z1389⟩,⟨Z2240,Z5826,Z2240,Z2240⟩,⟨(R u64 Z3220 64),Z6715,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4936 u127 127),(R Z7842 u116 116),(R u7 Z714 7)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z5408 u117 117),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2404,Z6020,Z2404,Z2404⟩,⟨Z3501,(R (R Z6927 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3803,(R (R (R Z7165 u40 40) u104 104) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u117 117),(R (R (R Z5084 u20 20) u84 84) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1859,(R Z5582 u117 117),Z1859,Z1859⟩,⟨Z2683,Z6292,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4186 u20 20) u84 84) u127 127),(R (R (R Z7418 u40 40) u80 80) u104 104),(R u1 Z389 1)⟩,⟨Z1235,(R (R Z5176 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R Z5751 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6532,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4624,(R Z7683 u116 116),(R u76 Z596 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R (R Z5309 u117 117) u127 127),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u76 Z2272 76),(R Z5843 u117 117),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3322,(R Z6780 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z4965 u127 127),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1706,Z5443,Z1706,Z1706⟩,⟨(R Z2453 u127 127),Z6076,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3563,Z6955,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,Z6973,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4991,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z5459,Z1729,Z1729⟩,⟨Z2481,Z6092,Z2481,Z2481⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3823,(R (R Z7183 u40 40) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R (R Z5092 u20 20) u84 84),Z1079,Z1079⟩,⟨(R (R Z1869 u104 104) u116 116),Z5656,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6308 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4236,(R (R (R Z7456 u40 40) u80 80) u104 104),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R Z5760 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),Z6560,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z606,(R Z4648 u127 127),(R (R Z7713 u40 40) u104 104),Z606⟩,⟨Z1461,Z5320,Z1461,Z1461⟩,⟨(R u76 Z2277 76),(R Z5848 u117 117),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3341,(R Z6816 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3610,(R Z7020 u116 116),(R u65 Z28 65)⟩,⟨(R Z888 u20 20),Z5027,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1758,Z5491,Z1758,Z1758⟩,⟨(R Z2556 u117 117),Z6140,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z290,Z3875,(R Z7263 u116 116),Z290⟩,⟨Z1119,(R (R Z5113 u20 20) u84 84),Z1119,Z1119⟩,⟨(R Z1921 u117 117),(R Z5686 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2831,Z6372,Z2831,Z2831⟩⟩,⟨⟨Z472,Z4328,Z7540,Z472⟩,⟨Z1328,Z5203,Z1328,Z1328⟩,⟨Z2183,Z5786,Z2183,Z2183⟩,⟨(R Z3069 u127 127),(R (R Z6634 u40 40) u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z647,(R (R Z4720 u117 117) u127 127),Z7765,Z647⟩,⟨(R u126 Z1536 126),Z5367,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5867 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3412,(R (R Z6877 u40 40) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,Z7061,(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R Z5050 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1792,Z5537,Z1792,Z1792⟩,⟨Z2619,Z6188,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z318 71),Z4096,(R Z7300 u80 80),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1972 u104 104),Z5705,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6424,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z512,Z4414,Z7604,Z512⟩,⟨Z1372,Z5262,Z1372,Z1372⟩,⟨Z2222,(R Z5810 u127 127),Z2222,Z2222⟩,⟨(R u126 Z3197 126),(R (R (R Z6684 u40 40) u104 104) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z696,(R (R Z4916 u20 20) u84 84),(R (R Z7818 u40 40) u104 104),Z696⟩,⟨(R u96 Z1581 96),(R Z5396 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2382 126),Z5986,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3455,Z6905,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,Z7088,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,(R (R Z5070 u20 20) u84 84),Z1041,Z1041⟩,⟨Z1821,Z5564,Z1821,Z1821⟩,⟨(R Z2664 u116 116),Z6244,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4156 u20 20) u84 84),Z7359,(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),(R (R (R Z5164 u20 20) u84 84) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2022 71),Z5735,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2954 121),Z6480,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4552 u127 127),Z7649,(R u76 Z576 76)⟩,⟨Z1394,(R Z5294 u117 117),Z1394,Z1394⟩,⟨Z2245,(R Z5832 u117 117),Z2245,Z2245⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6732,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4943,(R (R (R Z7848 u40 40) u104 104) u116 116),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5415,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2428,Z6036,Z2428,Z2428⟩,⟨Z3521,(R Z6936 u80 80),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3582,(R Z6980 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z5003,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,Z5471,Z1743,Z1743⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6108,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z262,Z3837,(R (R (R Z7197 u40 40) u80 80) u104 104),Z262⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5096 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1879,Z5663,Z1879,Z1879⟩,⟨(R u126 Z2812 126),(R Z6324 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4252 u127 127),(R (R Z7472 u80 80) u116 116),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2138,(R Z5767 u127 127),Z2138,Z2138⟩,⟨(R u57 Z3029 57),Z6576,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z620,(R Z4660 u117 117),(R Z7739 u116 116),Z620⟩,⟨Z1481,(R Z5326 u127 127),Z1481,Z1481⟩,⟨Z2282,(R Z5852 u127 127),Z2282,Z2282⟩,⟨Z3355,(R (R Z6843 u40 40) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R (R Z7028 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z907,(R Z5035 u127 127),Z907,Z907⟩,⟨Z1762,(R Z5499 u117 117),Z1762,Z1762⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6150 u40 40) u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z294,Z3883,(R (R Z7273 u40 40) u104 104),Z294⟩,⟨Z1125,(R (R Z5129 u20 20) u84 84),Z1125,Z1125⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5691,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2840,(R (R Z6384 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z478 76),Z4342,Z7545,(R u76 Z478 76)⟩,⟨Z1339,Z5215,Z1339,Z1339⟩,⟨Z2188,Z5790,Z2188,Z2188⟩,⟨(R u64 Z3089 64),Z6652,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z652,(R Z4732 u127 127),(R (R Z7782 u40 40) u104 104),Z652⟩,⟨(R u126 Z1544 126),(R Z5372 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2325,(R (R Z5871 u117 117) u127 127),Z2325,Z2325⟩,⟨Z3422,Z6889,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,Z7067,(R u65 Z67 65)⟩,⟨Z943,(R Z5055 u127 127),Z943,Z943⟩,⟨Z1797,Z5548,Z1797,Z1797⟩,⟨Z2634,Z6204,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4123 u20 20) u84 84),Z7308,(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R (R Z5148 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1976 u104 104),Z5715,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2939 57),Z6434,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4478,Z7615,(R Z518 u12 12)⟩,⟨Z1379,Z5270,Z1379,Z1379⟩,⟨Z2232,(R Z5815 u127 127),Z2232,Z2232⟩,⟨(R u126 Z3205 126),(R Z6694 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z4920 u20 20) u84 84) u127 127),(R (R Z7824 u40 40) u104 104),(R Z702 u80 80)⟩,⟨(R Z1605 u127 127),Z5400,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2390 126),Z5996,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3470,Z6919,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3780,(R (R Z7123 u40 40) u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨Z1049,(R (R Z5076 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1828,(R Z5571 u127 127),Z1828,Z1828⟩,⟨Z2669,Z6260,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4168 u20 20) u84 84),(R (R Z7378 u40 40) u104 104),(R u7 Z340 7)⟩,⟨Z1212,(R (R Z5169 u20 20) u84 84),Z1212,Z1212⟩,⟨(R u57 Z2086 57),(R Z5739 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2958 121),Z6508,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4588 u127 127),Z7659,(R u76 Z586 76)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),Z5298,(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨Z2253,(R Z5836 u127 127),Z2253,Z2253⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6749 u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4948 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z5420,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2434,Z6046,Z2434,Z2434⟩,⟨Z3531,(R (R (R Z6941 u40 40) u80 80) u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z6998,(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z5008 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,Z5479,Z1750,Z1750⟩,⟨(R u57 Z2512 57),Z6118,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z269,Z3854,Z7229,Z269⟩,⟨Z1105,(R (R Z5100 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1894,Z5670,Z1894,Z1894⟩,⟨(R u126 Z2818 126),(R Z6340 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z440,Z4288,(R (R (R Z7482 u40 40) u80 80) u104 104),Z440⟩,⟨Z1288,(R (R Z5190 u20 20) u84 84),Z1288,Z1288⟩,⟨(R (R Z2161 u46 46) u58 58),Z5771,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6592,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z628,Z4666,(R (R Z7749 u40 40) u104 104),Z628⟩,⟨Z1495,Z5352,Z1495,Z1495⟩,⟨(R u76 Z2286 76),(R Z5858 u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3375,(R (R Z6864 u40 40) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7037,(R u1 Z36 1)⟩,⟨(R Z911 u84 84),Z5040,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1767,(R (R Z5505 u117 117) u127 127),Z1767,Z1767⟩,⟨Z2596,Z6160,Z2596,Z2596⟩⟩,⟨⟨Z298,(R (R Z4052 u20 20) u84 84),(R (R Z7284 u40 40) u104 104),Z298⟩,⟨Z1129,(R (R Z5133 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1955,(R Z5697 u127 127),Z1955,Z1955⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6394 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4366 u127 127),Z7563,(R u76 Z482 76)⟩,⟨Z1346,(R Z5231 u117 117),Z1346,Z1346⟩,⟨Z2198,Z5796,Z2198,Z2198⟩,⟨Z3107,Z6664,Z3107,Z3107⟩⟩,⟨⟨Z663,(R (R Z4907 u20 20) u84 84),(R Z7792 u116 116),Z663⟩,⟨Z1564,Z5380,Z1564,Z1564⟩,⟨Z2339,Z5962,Z2339,Z2339⟩,⟨Z3428,Z6894,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R Z7074 u80 80),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R (R Z5061 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1808,Z5552,Z1808,Z1808⟩,⟨Z2655,(R (R Z6216 u40 40) u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4133 u20 20) u84 84),(R Z7330 u116 116),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z5723,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z6450,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4500 u117 117),(R (R Z7626 u40 40) u104 104),(R u76 Z525 76)⟩,⟨Z1386,Z5279,Z1386,Z1386⟩,⟨Z2237,Z5820,Z2237,Z2237⟩,⟨(R u126 Z3209 126),(R Z6712 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4932,(R (R Z7834 u40 40) u104 104),(R u7 Z707 7)⟩,⟨(R u96 Z1643 96),(R Z5404 u117 117),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2396,(R (R Z6010 u40 40) u104 104),Z2396,Z2396⟩,⟨Z3489,Z6923,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3789,(R (R Z7153 u40 40) u104 104),(R u76 Z185 76)⟩,⟨Z1060,(R (R Z5081 u20 20) u84 84),Z1060,Z1060⟩,⟨Z1838,Z5579,Z1838,Z1838⟩,⟨Z2677,(R (R Z6276 u40 40) u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4180 u20 20) u84 84),(R Z7393 u116 116),(R u71 Z366 71)⟩,⟨Z1224,(R (R Z5173 u20 20) u84 84),Z1224,Z1224⟩,⟨(R u57 Z2102 57),(R Z5748 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2962 121),Z6518,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4608 u117 117),(R (R Z7673 u40 40) u104 104),(R (R u76 Z593 76) u80 80)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5305,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2269,Z5840,Z2269,Z2269⟩,⟨Z3319,(R Z6762 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z754 u80 80),Z4961,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1701 65),Z5428,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2450 u127 127),Z6060,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3547,Z6947,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,Z7013,(R u65 Z23 65)⟩,⟨Z859,Z5018,Z859,Z859⟩,⟨Z1754,Z5486,Z1754,Z1754⟩,⟨(R u121 Z2541 121),Z6128,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z284,Z3862,(R Z7255 u116 116),Z284⟩,⟨Z1113,(R (R Z5107 u20 20) u84 84),Z1113,Z1113⟩,⟨Z1899,Z5677,Z1899,Z1899⟩,⟨Z2827,Z6360,Z2827,Z2827⟩⟩,⟨⟨(R Z462 u12 12),Z4308,(R Z7510 u116 116),(R Z462 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5197,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2171,(R Z5778 u127 127),Z2171,Z2171⟩,⟨(R u121 Z3048 121),Z6620,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z635,(R Z4691 u127 127),(R Z7757 u116 116),Z635⟩,⟨Z1499,Z5361,Z1499,Z1499⟩,⟨Z2295,(R Z5862 u127 127),Z2295,Z2295⟩,⟨Z3384,(R Z6872 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,Z7056,(R u1 Z40 1)⟩,⟨Z915,Z5045,Z915,Z915⟩,⟨Z1788,Z5526,Z1788,Z1788⟩,⟨(R Z2610 u116 116),Z6172,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4068,(R Z7295 u80 80),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1960,(R Z5701 u127 127),Z1960,Z1960⟩,⟨Z2878,Z6408,Z2878,Z2878⟩⟩,⟨⟨Z486,Z4392,(R Z7576 u116 116),Z486⟩,⟨Z1363,Z5252,Z1363,Z1363⟩,⟨Z2213,(R Z5801 u127 127),Z2213,Z2213⟩,⟨(R Z3121 u116 116),(R (R Z6676 u40 40) u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z683,(R (R Z4912 u20 20) u84 84),(R (R Z7808 u40 40) u104 104),Z683⟩,⟨(R Z1576 u32 32),(R Z5389 u127 127),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2346,Z5976,Z2346,Z2346⟩,⟨Z3445,Z6900,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,(R Z7079 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R (R Z5066 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1816,Z5559,Z1816,Z1816⟩,⟨(R Z2660 u116 116),Z6232,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4148 u20 20) u84 84),Z7337,(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R (R Z5157 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R Z5731 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2950 121),Z6464,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z538,(R Z4512 u127 127),(R Z7641 u116 116),Z538⟩,⟨Z1390,(R Z5288 u117 117),Z1390,Z1390⟩,⟨Z2241,(R Z5827 u127 127),Z2241,Z2241⟩,⟨(R u64 Z3221 64),(R Z6716 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4937,(R (R Z7843 u40 40) u104 104),(R u7 Z716 7)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5410,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2406,(R Z6024 u116 116),Z2406,Z2406⟩,⟨Z3503,Z6928,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3805,(R (R Z7166 u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5085 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5583 u117 117) u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2688 u20 20),(R Z6294 u80 80),(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4188 u20 20) u84 84) u127 127),(R (R (R Z7429 u40 40) u80 80) u104 104),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),(R Z5752 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6536,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4630,(R Z7687 u116 116),(R (R u76 Z597 76) u80 80)⟩,⟨(R u96 Z1433 96),Z5310,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2273,Z5844,Z2273,Z2273⟩,⟨Z3323,(R Z6786 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z782 u32 32),Z4971,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1712,Z5452,Z1712,Z1712⟩,⟨Z2454,Z6080,Z2454,Z2454⟩,⟨Z3564,Z6956,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38196 ok38196)
