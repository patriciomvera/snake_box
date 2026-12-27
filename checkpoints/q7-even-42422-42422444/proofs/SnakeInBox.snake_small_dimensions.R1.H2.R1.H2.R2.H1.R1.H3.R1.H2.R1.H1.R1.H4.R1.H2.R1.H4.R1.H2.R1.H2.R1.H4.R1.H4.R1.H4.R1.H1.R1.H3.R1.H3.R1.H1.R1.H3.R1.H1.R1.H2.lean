import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s22858 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98962489540660) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 1130525562596212762) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713499443340) (lf 8560036937906308562980) (lf 112713499443340) (lf 112713499443340)) (lf 3440955)) (node (node (lf 352267) (lf 1026922976333267002) (lf 352267) (lf 352267)) (node (lf 846771849111306380) (lf 16845881406) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15504023779) (lf 8781695118660283990078) (lf 15504023779) (lf 15504023779)) (lf 126453166161960)) (node (node (lf 810733704834072708) (lf 112157300195400) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642742935) (lf 8560036922513145774088) (lf 105015642742935) (lf 105015642742935)) (lf 69826572574823) (lf 819740898920677404)) (node (node (lf 8117288054694580748428) (lf 1130494775062216712) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13624713411) (lf 8191093040436098662420) (lf 13624713411) (lf 13624713411)) (lf 794689) (lf 112155286896680))) (node (node (node (lf 1335431) (lf 7527109351664846848054) (lf 1335431) (lf 1335431)) (node (lf 126456052375686) (lf 1130494776941264932) (lf 126456052375686) (lf 126456052375686)) (node (lf 16040845519) (lf 6789194543922755797030) (lf 16040845519) (lf 16040845519)) (lf 3440973)) (node (node (lf 6346382602072256233604) (lf 8855419042361449857082) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 16846225512) (lf 62126769446957) (lf 62126769446957)) (lf 127558718603428) (lf 102258876825611)) (node (node (lf 12416376969) (lf 1026932871938179148) (lf 12416376969) (lf 12416376969)) (node (lf 1531963) (lf 107761266884616) (lf 1531963) (lf 1531963)) (lf 132507192074417) (lf 85770363207708)) (node (node (lf 10805829787) (lf 1130494775330652172) (lf 10805829787) (lf 10805829787)) (node (lf 125357547602052) (lf 8191048005539336503318) (lf 125357547602052) (lf 125357547602052)) (lf 3178765) (lf 126450683084840))) (node (node (node (lf 4630618117) (lf 1035927976698970166) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061833) (lf 1130512369261789222) (lf 31339370061833) (lf 31339370061833)) (node (lf 52232909840411) (lf 108862791794726) (lf 52232909840411) (lf 52232909840411)) (lf 3375461)) (node (node (lf 1140957193) (lf 112156629106752) (lf 1140957193) (lf 1140957193)) (node (lf 12550840499) (lf 6493929528659879837704) (lf 12550840499) (lf 12550840499)) (lf 128108608413863) (lf 119856096297032)) (node (node (lf 50029725442067) (lf 131948912312406) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685107357) (lf 7010456379322219577356) (lf 12685107357) (lf 12685107357)) (lf 1859795) (lf 1080949680932519964)) (node (node (lf 10625756967207516225552) (lf 1130504671472320532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035941177349128326) (lf 108861718052886) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3195163) (lf 819749698637578284))) (node (node (node (lf 581639) (lf 1026920777310273590) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 1130507971886301232) (lf 1417261) (lf 1417261)) (node (lf 1826911) (lf 104465953177656) (lf 1826911) (lf 1826911)) (lf 3391859)) (node (node (lf 10134659219) (lf 119855223881792) (lf 10134659219) (lf 10134659219)) (node (lf 846777897163571364) (lf 6125057697579801018376) (lf 846777897163571364) (lf 846777897163571364)) (lf 57731139051561) (lf 810733698323644444)) (node (node (lf 8043618172539877081226) (lf 125352782102624) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819316918) (lf 8560117989505461846028) (lf 12819316918) (lf 12819316918)) (lf 16510681272) (lf 981884780365135912)) (node (node (lf 29140078370853) (lf 1130512368188047382) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410416455883) (lf 6125057710773940551712) (lf 120410416455883) (lf 120410416455883)) (lf 3162411) (lf 1026915279752134700)))) (node (node (node (node (lf 548871) (lf 98962489655348) (lf 548871) (lf 548871)) (node (lf 30239724216359) (lf 1130494776672829472) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 7010591500505180471332) (lf 1695823) (lf 1695823)) (lf 3277119)) (node (node (lf 1400971) (lf 102263037624378) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 16845930564) (lf 4228259887) (lf 4228259887)) (node (lf 15504007331) (lf 127556637229126) (lf 15504007331) (lf 15504007331)) (lf 1026915282369413164)) (node (node (lf 10256777031044682629126) (lf 119853210615880) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 6789194527430081380360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 69826438324303) (lf 837755296893321244)) (node (node (lf 8117414157133615890572) (lf 1130507969201946632) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161600707) (lf 8560036929110215540756) (lf 14161600707) (lf 14161600707)) (lf 3219847) (lf 126450682888232))) (node (node (node (lf 1597579) (lf 837769592691966006) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 1130507971080994852) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107619411) (lf 7010591501604692099110) (lf 6107619411) (lf 6107619411)) (lf 3375445)) (node (node (lf 385035) (lf 1035930175990972474) (lf 385035) (lf 385035)) (node (lf 91882494582086001678942224) (lf 1130534363923857512) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 57731273482311) (lf 1026922978950807610)) (node (node (lf 12416458901) (lf 112158642618444) (lf 12416458901) (lf 12416458901)) (node (lf 1414164371814563866) (lf 8560181037701221892104) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 132507124957360) (lf 85768350122012)) (node (node (lf 10671579287) (lf 1130512367516958732) (lf 10671579287) (lf 10671579287)) (node (lf 47833655337027) (lf 7305658333195195957270) (lf 47833655337027) (lf 47833655337027)) (lf 3293453) (lf 125352782102568))) (node (node (node (lf 10000343173) (lf 100062001168438) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1130534359494672422) (lf 1400875) (lf 1400875)) (node (lf 122610379350171) (lf 8560289140584953397286) (lf 122610379350171) (lf 122610379350171)) (lf 3539301)) (node (node (lf 3288473609) (lf 131948912214080) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 8559964864919107715080) (lf 12282388643) (lf 12282388643)) (lf 9076870068535266394278) (lf 1035947770123173978)) (node (node (lf 85232590831888008332066826) (lf 131949851967574) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 87970325725196) (lf 1564735) (lf 1564735)) (lf 8523800679) (lf 94564442800168)) (node (node (lf 1335331) (lf 16845537300) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 6789122479731647971354) (lf 57729259970569) (lf 57729259970569)) (lf 3440925) (lf 94562832351276))) (node (node (node (lf 1630343) (lf 100064014630966) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 1130525564072607792) (lf 26941055082509) (lf 26941055082509)) (node (lf 69825364451415) (lf 108863999754296) (lf 69825364451415) (lf 69825364451415)) (lf 3449251)) (node (node (lf 10403111059) (lf 131948912312384) (lf 10403111059) (lf 10403111059)) (node (lf 846777897163456660) (lf 7305649318299359805448) (lf 846777897163456660) (lf 846777897163456660)) (lf 16175145191) (lf 85770363011100)) (node (node (lf 15944730714125) (lf 1035953267077333092) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356228145) (lf 127552744914956) (lf 35738356228145) (lf 35738356228145)) (lf 2056381) (lf 102258876825640)) (node (node (lf 55528894341157) (lf 1130534358420930582) (lf 55528894341157) (lf 55528894341157)) (node (lf 981896882577490058) (lf 8560036935707285307424) (lf 981896882577490058) (lf 981896882577490058)) (lf 3178801) (lf 819754094670823476)))) (node (node (node (node (lf 548899) (lf 98963160825908) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1130507970812559392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 7231979450987862016036) (lf 6375989319) (lf 6375989319)) (lf 3227975)) (node (node (lf 80999653353768227677749252) (lf 102263037689914) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1130525565549002822) (lf 7449468971) (lf 7449468971)) (lf 1603338648727339044) (lf 1035926879670681652)) (node (node (lf 12282224791) (lf 8456503368) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558581) (lf 7305739390291907379208) (lf 35737953558581) (lf 35737953558581)) (lf 16108085478) (lf 837755301054070812)) (node (node (lf 4228128799) (lf 1130525561388253192) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 8560145015501272629268) (lf 1613893) (lf 1613893)) (lf 3318163) (lf 125351037141032))) (node (node (node (lf 7158066364012550996100) (lf 837769594705231926) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 16845668388) (lf 31338833174537) (lf 31338833174537)) (node (lf 186922681647172) (lf 8560118003799113007142) (lf 186922681647172) (lf 186922681647172)) (lf 3490133)) (node (node (lf 1695889) (lf 1080966173606936634) (lf 1695889) (lf 1695889)) (node (lf 11879678096) (lf 6493884492663606050824) (lf 11879678096) (lf 11879678096)) (lf 61029808136231) (lf 119856096297024)) (node (node (lf 1515669) (lf 126452293746772) (lf 1515669) (lf 1515669)) (node (lf 105015911211163) (lf 8560289124092278980616) (lf 105015911211163) (lf 105015911211163)) (lf 679987) (lf 85769021292572)) (node (node (lf 14966579351) (lf 1130534357749841932) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 101165136543766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3260687) (lf 8456585256))) (node (node (node (lf 11074117765) (lf 100064014532662) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 1130511270018580522) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9224371956933029675162) (lf 7231979454286396899370) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359083)) (node (node (lf 11879456909) (lf 126450683002944) (lf 11879456909) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 7453178234893030866952) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 9076870067985174806694) (lf 9060728928)) (node (node (lf 120409073885339) (lf 1026940570264436826) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216705591) (lf 8560027917512914272268) (lf 69823216705591) (lf 69823216705591)) (lf 7986798647) (lf 94566456066088)) (node (node (lf 11208532131) (lf 1130491477466808342) (lf 11208532131) (lf 11208532131)) (node (lf 50032947060803) (lf 7010510430214329516058) (lf 50032947060803) (lf 50032947060803)) (lf 3211553) (lf 94564442964012))) (node (node (node (lf 9740061023700435124228) (lf 1035927978309894198) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 1130512370469748792) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967062686) (lf 127555697705016) (lf 14967062686) (lf 14967062686)) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 1080989262411497536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 6272640657369000624136) (lf 31339772698647) (lf 31339772698647)) (lf 1630363545429098570) (lf 8412490002516081475612)) (node (node (lf 88521223397525) (lf 1080990362862747750) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592305) (lf 7010456383720266088468) (lf 4362592305) (lf 4362592305)) (lf 8523735103) (lf 102263037575208)) (node (node (lf 99517413499013) (lf 1130496975293464602) (lf 99517413499013) (lf 99517413499013)) (node (lf 182524098199620) (lf 7231979448788838760480) (lf 182524098199620) (lf 182524098199620)) (lf 3424565) (lf 918833285130879028)))) (node (node (node (node (lf 1335429) (lf 98964503085108) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 16845635616) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972619) (lf 8560289139485441769508) (lf 14966972619) (lf 14966972619)) (lf 3457353)) (node (node (lf 112710479126669) (lf 102263037804602) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 1130525565817438282) (lf 1450033) (lf 1450033)) (lf 128108474425509) (lf 981884783653765174)) (node (node (lf 12416376981) (lf 112157300260940) (lf 12416376981) (lf 12416376981)) (node (lf 12416639157) (lf 104462731952136) (lf 12416639157) (lf 12416639157)) (lf 16040902862) (lf 1026906483658850332)) (node (node (lf 6375596059) (lf 1130485979237498892) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 127553281785876) (lf 55531042086981) (lf 55531042086981)) (lf 3211529) (lf 131948912230440))) (node (node (node (lf 2483101701) (lf 100061330014262) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 1130496976098770982) (lf 26940786647049) (lf 26940786647049)) (node (lf 47834326425623) (lf 8191210143922015158310) (lf 47834326425623) (lf 47834326425623)) (lf 3490139)) (node (node (lf 1695879) (lf 126450682888256) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 8559919828922833928200) (lf 3691421747) (lf 3691421747)) (lf 108203214782563297027211302) (lf 126453166161984)) (node (node (lf 1515657) (lf 119853881704534) (lf 1515657) (lf 1515657)) (node (lf 9224218816401005428890) (lf 6124994649384040972300) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2023635) (lf 1035913683316555804)) (node (node (lf 53330676293661) (lf 1130493676355878932) (lf 53330676293661) (lf 53330676293661)) (node (lf 113263053914246) (lf 104463671476246) (lf 113263053914246) (lf 113263053914246)) (lf 3162391) (lf 810742499382820908))) (node (node (node (lf 13221798021) (lf 100064014549046) (lf 13221798021) (lf 13221798021)) (node (lf 94569476931722) (lf 1130525563669954602) (lf 94569476931722) (lf 94569476931722)) (node (lf 14832853197) (lf 7231979457584931782704) (lf 14832853197) (lf 14832853197)) (lf 3285391)) (node (node (lf 1204243) (lf 1026940568519524416) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 6125039683181291503624) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 57731273498665) (lf 126453166194790)) (node (node (lf 6862900449933387776138) (lf 119855224012890) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251527134608588390430) (lf 8560036924712169029644) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 16577781943) (lf 837769590141796392)) (node (node (lf 12013854883) (lf 1130500273559961622) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 7010591495007622332442) (lf 58829979607107) (lf 58829979607107)) (lf 3211559) (lf 94566456295468))) (node (node (node (lf 79174032212100) (lf 102260219052090) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915728511117) (lf 1130531062167699512) (lf 103915728511117) (lf 103915728511117)) (node (lf 1859683) (lf 8781541996272953114686) (lf 1859683) (lf 1859683)) (lf 102263909990440)) (node (node (lf 99516339626131) (lf 126452293746752) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 7305658325498614562824) (lf 105015777091751) (lf 105015777091751)) (lf 1957999) (lf 8412526031313100505116)) (node (node (lf 121506572230797) (lf 1130485978969063432) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 87970862596116) (lf 1597507) (lf 1597507)) (lf 1040481) (lf 126450682822696)) (node (node (lf 810742502000967812) (lf 1130511268944838682) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713566560397) (lf 8560289137286418513952) (lf 112713566560397) (lf 112713566560397)) (lf 3359031) (lf 1035926877187342388))))) (node (node (node (node (node (lf 286725) (lf 918833288486420532) (lf 286725) (lf 286725)) (node (lf 1026919682631049348) (lf 1130531060154433562) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 120960038027404) (lf 6789167521225479897124) (lf 120960038027404) (lf 120960038027404)) (lf 3473723)) (node (node (lf 614411) (lf 1035930175722225722) (lf 614411) (lf 614411)) (node (lf 846773498580074636) (lf 1130525565012131902) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15369789635) (lf 108864805060676) (lf 15369789635) (lf 15369789635)) (lf 9329164328)) (node (node (lf 1237015) (lf 119852807929928) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8781397851398063046664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 69826572574799) (lf 819740899860201500)) (node (node (lf 8117414157133615939732) (lf 1130496974085505032) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161584323) (lf 8560027921910960783380) (lf 14161584323) (lf 14161584323)) (lf 3162371) (lf 5637734440))) (node (node (node (lf 1597575) (lf 837769591886659638) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 1130496975964553252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 7305703377987562766374) (lf 1728595) (lf 1728595)) (lf 3457357)) (node (node (lf 7526974222789667537028) (lf 981886981804605498) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416572945) (lf 16846274670) (lf 35737416572945) (lf 35737416572945)) (lf 125909249589412) (lf 102263910039610)) (node (node (lf 1237129) (lf 112158642536524) (lf 1237129) (lf 1237129)) (node (lf 34638576050203) (lf 8191237149027105013768) (lf 34638576050203) (lf 34638576050203)) (lf 16175186152) (lf 85768350007324)) (node (node (lf 10805829783) (lf 1130496974353940492) (lf 10805829783) (lf 10805829783)) (node (lf 125358017388676) (lf 6789122477532624715798) (lf 125358017388676) (lf 125358017388676)) (lf 3195149) (lf 7114326056))) (node (node (node (lf 2483200005) (lf 100062672191542) (lf 2483200005) (lf 2483200005)) (node (lf 57728186064937) (lf 1130514568285077542) (lf 57728186064937) (lf 57728186064937)) (node (lf 1558297154224275530) (lf 8191246172719034187814) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424613)) (node (node (lf 2214731789) (lf 1026932871938015296) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 7305586267904576503816) (lf 12148170915) (lf 12148170915)) (lf 127008828350631) (lf 126453166161992)) (node (node (lf 50031738724379) (lf 8456503382) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 84671790792716) (lf 12685058221) (lf 12685058221)) (lf 1859763) (lf 94562295316520)) (node (node (lf 10805829789) (lf 1130507970007253012) (lf 10805829789) (lf 10805829789)) (node (lf 57729259987013) (lf 8560181045397803286550) (lf 57729259987013) (lf 57729259987013)) (lf 3244315) (lf 837764092986343468))) (node (node (node (lf 1122439) (lf 1035927976699232310) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 1130512369932877872) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332690034775) (lf 8191210153817619808312) (lf 53332690034775) (lf 53332690034775)) (lf 3424627)) (node (node (lf 10403094675) (lf 125351037239360) (lf 10403094675) (lf 10403094675)) (node (lf 846777897163571348) (lf 6272631650169745866760) (lf 846777897163571348) (lf 846777897163571348)) (lf 62129453998121) (lf 819740897712603164)) (node (node (lf 1286173) (lf 126452293746784) (lf 1286173) (lf 1286173)) (node (lf 12819316894) (lf 7231979437793722482700) (lf 12819316894) (lf 12819316894)) (lf 2056411) (lf 100062001020968)) (node (node (lf 55528357437477) (lf 1130514567211335702) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410282221763) (lf 8560027928508030550048) (lf 120410282221763) (lf 120410282221763)) (lf 3195179) (lf 94566456492076)))) (node (node (node (node (lf 286731) (lf 981883683269722164) (lf 286731) (lf 286731)) (node (lf 56628003282983) (lf 1130496975696117792) (lf 56628003282983) (lf 56628003282983)) (node (lf 5302214727) (lf 7305739405685070168100) (lf 5302214727) (lf 5302214727)) (lf 3547567)) (node (node (lf 1663115) (lf 102260353335354) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 1130525565414785092) (lf 7449485359) (lf 7449485359)) (lf 1035953273856082082) (lf 1035922481624170540)) (node (node (lf 10256777044239291965446) (lf 119853881704520) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651826838) (lf 7231916385199915925512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 69826438324271) (lf 7527109337371195686940)) (node (node (lf 1302559) (lf 1130512367248523272) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 7010555462912068419604) (lf 15235342531) (lf 15235342531)) (lf 3252619) (lf 112155823800360))) (node (node (node (lf 1335443) (lf 8412553067204515938358) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 1130511269615927332) (lf 31339370061863) (lf 31339370061863)) (node (lf 14698569923) (lf 7305739406784581795878) (lf 14698569923) (lf 14698569923)) (lf 3391829)) (node (node (lf 81605370723245044590002182) (lf 8855473085556978401338) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 5534653800828964536328) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 61029942616135) (lf 1035930178205564986)) (node (node (lf 1319061) (lf 119855223881812) (lf 1319061) (lf 1319061)) (node (lf 1414162721943142426) (lf 8781541966586139164680) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16175136944) (lf 981870489130188828)) (node (node (lf 12819095707) (lf 1130514566540247052) (lf 12819095707) (lf 12819095707)) (node (lf 47834058006599) (lf 8191102048734865047574) (lf 47834058006599) (lf 47834058006599)) (lf 3162383) (lf 126450951569448))) (node (node (node (lf 11074084997) (lf 100064014434358) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 1130500274902138922) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510733439179) (lf 6789194546121779052586) (lf 121510733439179) (lf 121510733439179)) (lf 3359079)) (node (node (lf 3288604689) (lf 8456405056) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 6051225685288554807304) (lf 12282388627) (lf 12282388627)) (lf 8781695141208057757862) (lf 119855828156506)) (node (node (lf 85232590957989897477251082) (lf 1035947767908532314) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 8560009903114404757516) (lf 35738356244535) (lf 35738356244535)) (lf 8523800663) (lf 1035922479140667432)) (node (node (lf 2617548835) (lf 1130525562193559572) (lf 2617548835) (lf 2617548835)) (node (lf 1477237857281687620) (lf 7010483408616565243930) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 3490077) (lf 918828887084367916))) (node (node (node (lf 1122313) (lf 1026920779055136822) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 1130531061630828592) (lf 97318390292645) (lf 97318390292645)) (node (lf 105785658228184424664121374) (lf 8560181064089500958776) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3187075)) (node (node (lf 12013723795) (lf 8456503360) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 90169080578056) (lf 1499191) (lf 1499191)) (lf 16175145189) (lf 6641602571436743295004)) (node (node (lf 18143888187405) (lf 125352782151780) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356228129) (lf 8560289126291302236172) (lf 35738356228129) (lf 35738356228129)) (lf 1810621) (lf 981886979388424232)) (node (node (lf 99517413499043) (lf 1130491477735243802) (lf 99517413499043) (lf 99517413499043)) (node (lf 981897982089117834) (lf 7010591498306157215776) (lf 981897982089117834) (lf 981897982089117834)) (lf 3309873) (lf 819754096684089396)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080962874132398132) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1130511269347491872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731143) (lf 8191237164420267802660) (lf 7449731143) (lf 7449731143)) (lf 3260743)) (node (node (lf 81000833945388945089052676) (lf 8043699252721969889338) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 1130531063107223622) (lf 4228243495) (lf 4228243495)) (lf 13134550210374361710628) (lf 837769595577647158)) (node (node (lf 819742003734659206) (lf 125351439925320) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772813353) (lf 101164197019656) (lf 31339772813353) (lf 31339772813353)) (lf 131957436235982) (lf 918820090991345692)) (node (node (lf 6375612447) (lf 1130531058946473992) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 7305793440084505690132) (lf 46734412161093) (lf 46734412161093)) (lf 3350935) (lf 119852807929896))) (node (node (node (lf 1089541) (lf 100060390490166) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 1130525563267301412) (lf 57728185999399) (lf 57728185999399)) (node (lf 186922681647124) (lf 7305766428382346068006) (lf 186922681647124) (lf 186922681647124)) (lf 3539285)) (node (node (lf 1302667) (lf 5637734464) (lf 1302667) (lf 1302667)) (node (lf 16107577516) (lf 7010393326728413020168) (lf 16107577516) (lf 16107577516)) (lf 108203214782563847118798918) (lf 9060483136)) (node (node (lf 12416458889) (lf 131949851967572) (lf 12416458889) (lf 12416458889)) (node (lf 9224227824150620029098) (lf 6789068428839538032652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1666396739890462770) (lf 1080949679992864796)) (node (node (lf 14966841503) (lf 1130485979774369812) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821732469624815622) (lf 8191183113528157863958) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3293455) (lf 131949851967528))) (node (node (node (lf 13221601413) (lf 981884780365398070) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 1130512369530224682) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9224371956933029609626) (lf 7010591507102250238000) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3441003)) (node (node (lf 10805715081) (lf 131948912230464) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 84671522357256) (lf 1482805) (lf 1482805)) (lf 1908841) (lf 8456503307)) (node (node (lf 120407194820755) (lf 1035947768177016922) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705583) (lf 7010510422517748121612) (lf 69823216705583) (lf 69823216705583)) (lf 7986667575) (lf 98960341893160)) (node (node (lf 11476967587) (lf 1130493676490096662) (lf 11476967587) (lf 11476967587)) (node (lf 58829040083011) (lf 7305658335394219212826) (lf 58829040083011) (lf 58829040083011)) (lf 3244321) (lf 1026915279751872556))) (node (node (node (lf 9740205138888510980100) (lf 100064014712886) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460059277) (lf 1130514569493037112) (lf 103915460059277) (lf 103915460059277)) (node (lf 122610177917086) (lf 130854232637496) (lf 122610177917086) (lf 122610177917086)) (lf 102263909990407)) (node (node (lf 46732801187861) (lf 125352782102592) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 6494001586253917896712) (lf 34638307581975) (lf 34638307581975)) (lf 1630363545428901930) (lf 774704904928591900)) (node (node (lf 88521223397517) (lf 131949851967594) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592289) (lf 84672327663636) (lf 4362592289) (lf 4362592289)) (lf 8523604031) (lf 4832362536)) (node (node (lf 125906229502117) (lf 1130500273828397082) (lf 125906229502117) (lf 125906229502117)) (node (lf 182524098199564) (lf 8560145022098342395936) (lf 182524098199564) (lf 182524098199564)) (lf 3473717) (lf 98961818386484)))) (node (node (node (node (lf 1597573) (lf 1080962875072053300) (lf 1597573) (lf 1597573)) (node (lf 100066766635142) (lf 1130525562998865952) (lf 100066766635142) (lf 100066766635142)) (node (lf 16040714443) (lf 7010528451209908797478) (lf 16040714443) (lf 16040714443)) (lf 3195211)) (node (node (lf 112711552868493) (lf 981886979791339578) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622121) (lf 1130531063375659082) (lf 35737416622121) (lf 35737416622121)) (lf 125909316706469) (lf 1026920779927552054)) (node (node (lf 1237141) (lf 112156629188684) (lf 1237141) (lf 1237141)) (node (lf 12416639157) (lf 8191210127429340741640) (lf 12416639157) (lf 12416639157)) (lf 1974385) (lf 1035913683047809052)) (node (node (lf 4228112407) (lf 1130488178260787212) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 8560289130689348747284) (lf 125907840311491) (lf 125907840311491)) (lf 3227913) (lf 8456421416))) (node (node (node (lf 4630585349) (lf 981884780365217846) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 1130500274633703462) (lf 57727649128485) (lf 57727649128485)) (node (lf 52232641372183) (lf 8560145025396877279270) (lf 52232641372183) (lf 52232641372183)) (lf 3277151)) (node (node (lf 1695903) (lf 7114129472) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 7010429355525432049672) (lf 3959857203) (lf 3959857203)) (lf 128108608643239) (lf 9329000512)) (node (node (lf 828750302433935496) (lf 119855223881814) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224227823600260169882) (lf 8559964867118130970636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2023603) (lf 8855473069064303984668)) (node (node (lf 10625612834976808796176) (lf 1130494775867523092) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035941177349128326) (lf 8191210135125922136086) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3227927) (lf 6863008545114027376684))) (node (node (node (lf 73735) (lf 981884780768084022) (lf 73735) (lf 73735)) (node (lf 102266125508746) (lf 1130531061228175402) (lf 102266125508746) (lf 102266125508746)) (node (lf 14832853149) (lf 8560181059691454447664) (lf 14832853149) (lf 14832853149)) (lf 3309935)) (node (node (lf 1543675923) (lf 1035947767908483136) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112755220) (lf 6493974564656153624584) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 62129454243913) (lf 1080990363735162982)) (node (node (lf 8043492070650799079562) (lf 1080983765792981082) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251522628260181950494) (lf 6789167508031340363788) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 2023657) (lf 100059853537320)) (node (node (lf 15235080355) (lf 1130504671606538262) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 101165404979226) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3227943) (lf 918828888426643500))) (node (node (node (lf 1138699) (lf 102260353269818) (lf 1138699) (lf 1138699)) (node (lf 846773498580123812) (lf 1130511271360757822) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6913040483) (lf 122058542137406) (lf 6913040483) (lf 6913040483)) (lf 9328656424)) (node (node (lf 12147990677) (lf 131948912394304) (lf 12147990677) (lf 12147990677)) (node (lf 105015777091735) (lf 7453232278088559411208) (lf 105015777091735) (lf 105015777091735)) (lf 62129856929895) (lf 810733703289798684)) (node (node (lf 88521223348365) (lf 1130488177992351752) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 8560009907512451268628) (lf 4765294659) (lf 4765294659)) (lf 1040449) (lf 7114063912)) (node (node (lf 1026919682631049378) (lf 1130512368456482842) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 121509793849485) (lf 6494001601647080685604) (lf 121509793849485) (lf 121509793849485)) (lf 3408183) (lf 98963160563764))))) (node (node (node (node (node (lf 548869) (lf 98962489638964) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 1130534358689366042) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 6789194542823244169252) (lf 990904631520952460) (lf 990904631520952460)) (lf 3506491)) (node (node (lf 1155211) (lf 102261695447098) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 1130531062570352702) (lf 3288719403) (lf 3288719403)) (node (lf 15369789603) (lf 122058944790596) (lf 15369789603) (lf 15369789603)) (lf 837764098019508268)) (node (node (lf 47832446984211) (lf 6443155528) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 7305676339897124077576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 69826438324327) (lf 819740900531290140)) (node (node (lf 8117414157133615939724) (lf 1130500272620437512) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235326147) (lf 7010510426915794632724) (lf 15235326147) (lf 15235326147)) (lf 3187075) (lf 6443040808))) (node (node (node (lf 1204363) (lf 837769592020877366) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 1130500274499485732) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839167571) (lf 8560081975002093977638) (lf 5839167571) (lf 5839167571)) (lf 3490125)) (node (node (lf 7527046280383705464964) (lf 102263037886522) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446953) (lf 1130531064717836382) (lf 62126769446953) (lf 62126769446953)) (lf 127558718357668) (lf 918836587893719098)) (node (node (lf 1515671) (lf 1026932872340865100) (lf 1515671) (lf 1515671)) (node (lf 1414164371814629418) (lf 108860778528776) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 132507124957360) (lf 85770363273244)) (node (node (lf 12819112095) (lf 1130500272888872972) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 8560009908611962896406) (lf 1630279) (lf 1630279)) (lf 3244301) (lf 8456503336))) (node (node (node (lf 4630683653) (lf 1080963973643763766) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 16845684774) (lf 57727649128457) (lf 57727649128457)) (node (lf 1558297154224275482) (lf 8560181054193896308774) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457381)) (node (node (lf 3288473613) (lf 112158642372672) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 82472499068936) (lf 12148170899) (lf 12148170899)) (lf 131407143297191) (lf 126450683002891)) (node (node (lf 50031738707987) (lf 125352782102614) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685058205) (lf 6789122472035066576908) (lf 12685058205) (lf 12685058205)) (lf 1728691) (lf 94563771711528)) (node (node (lf 10805813393) (lf 1130512368053829652) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 127553416003606) (lf 40136939708425) (lf 40136939708425)) (lf 3277083) (lf 8043618180232095678508))) (node (node (node (lf 1237127) (lf 100062672453686) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 1130514568956166192) (lf 26941055131661) (lf 26941055131661)) (node (lf 69825498701915) (lf 8560145035292481929272) (lf 69825498701915) (lf 69825498701915)) (lf 3506547)) (node (node (lf 12013707411) (lf 126450683084864) (lf 12013707411) (lf 12013707411)) (node (lf 828761849185206420) (lf 6493992579054663139336) (lf 828761849185206420) (lf 828761849185206420)) (lf 132506789404901) (lf 85768349745180)) (node (node (lf 18143888236565) (lf 8456585312) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819284126) (lf 8560145011103226118156) (lf 12819284126) (lf 12819284126)) (lf 2056379) (lf 1035927976698888232)) (node (node (lf 29139809902597) (lf 16845553686) (lf 29139809902597) (lf 29139809902597)) (node (lf 927853687049044106) (lf 7305658338692754096160) (lf 927853687049044106) (lf 927853687049044106)) (lf 3260715) (lf 1026915281496997932)))) (node (node (node (node (lf 286739) (lf 1026919677798645812) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 1130500274231050272) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 101166076067876) (lf 6375989323) (lf 6375989323)) (lf 3162439)) (node (node (lf 1155085) (lf 981886979388538938) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 1130514570432561222) (lf 3154468903) (lf 3154468903)) (lf 1876069) (lf 98965375156276)) (node (node (lf 84023517546408279781031942) (lf 119855223881800) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 96766150443016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 69826438291535) (lf 8043618171436002656284)) (node (node (lf 2214846491) (lf 1130514566271811592) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 101165002326036) (lf 14161633475) (lf 14161633475)) (lf 3260675) (lf 1026932871938015272))) (node (node (node (lf 1597587) (lf 8486340043499488362550) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 1130512369127571492) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569875) (lf 101166210285606) (lf 14698569875) (lf 14698569875)) (lf 3424597)) (node (node (lf 1187979) (lf 1035930177333149754) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491159056) (lf 6051162634893771505672) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 61029942616103) (lf 102263910383674)) (node (node (lf 12416360585) (lf 131948912312404) (lf 12416360585) (lf 12416360585)) (node (lf 105016045559963) (lf 8191264170624869285896) (lf 105016045559963) (lf 105016045559963)) (lf 974899) (lf 1026906483659112476)) (node (node (lf 14966579355) (lf 16845471756) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 8560036930209727168534) (lf 56630687899719) (lf 56630687899719)) (lf 3211535) (lf 126452293746728))) (node (node (node (lf 13221568645) (lf 918834385984782390) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 1130504672948715562) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510733373595) (lf 101166478721066) (lf 121510733373595) (lf 121510733373595)) (lf 3457383)) (node (node (lf 9731940489) (lf 119852807929920) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 6493947543058389352456) (lf 12550824099) (lf 12550824099)) (lf 9076843046387410583718) (lf 119856096591962)) (node (node (lf 85232590957989897410068490) (lf 119855223930970) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 6125057699778824273932) (lf 69823350956091) (lf 69823350956091)) (lf 8523800631) (lf 94565113888808)) (node (node (lf 2885984291) (lf 1130534358286712852) (lf 2885984291) (lf 2885984291)) (node (lf 12101532526851584983048) (lf 87971265249306) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 3522845) (lf 94563771875372))) (node (node (node (lf 40134925950981) (lf 1035927976967716918) (lf 40134925950981) (lf 40134925950981)) (node (lf 103915728511147) (lf 1130534360165761072) (lf 103915728511147) (lf 103915728511147)) (node (lf 105785658223678075989245982) (lf 111063023042616) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3219847)) (node (node (lf 12013756563) (lf 1035953265466703936) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930791) (lf 8191093033839028895752) (lf 34638441930791) (lf 34638441930791)) (lf 131957033582820) (lf 774704902110019612)) (node (node (lf 1279039888305635348) (lf 1080989263351119972) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4362592313) (lf 8559964871516177481748) (lf 4362592313) (lf 4362592313)) (lf 16779018428) (lf 1035930175722176552)) (node (node (lf 125905692565667) (lf 1130493676758532122) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 101165807632416) (lf 1679437) (lf 1679437)) (lf 3375413) (lf 837768493180338228)))) (node (node (node (node (lf 1138821) (lf 98964503003188) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 1130512368859136032) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449862223) (lf 8560181053094384680996) (lf 7449862223) (lf 7449862223)) (lf 3342663)) (node (node (lf 81000834017446539126980612) (lf 102263037788218) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1130534361642156102) (lf 7449468967) (lf 7449468967)) (lf 1603336999258325028) (lf 100059853537291)) (node (node (lf 10805764245) (lf 125352782102600) (lf 10805764245) (lf 10805764245)) (node (lf 35737953558569) (lf 8560117987306438590472) (lf 35737953558569) (lf 35737953558569)) (lf 16108085454) (lf 981870486714056732)) (node (node (lf 2080595991) (lf 1130534357481406472) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 8191237155624174780436) (lf 55530505183301) (lf 55530505183301)) (lf 3547567) (lf 6443155496))) (node (node (node (lf 872488965) (lf 918834384642506806) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 1130531060825522212) (lf 57727112241161) (lf 57727112241161)) (node (lf 1531270608053633044) (lf 7453340380972290916390) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3490135)) (node (node (lf 1695883) (lf 5771952192) (lf 1695883) (lf 1695883)) (node (lf 16107577488) (lf 7305541231908302716936) (lf 16107577488) (lf 16107577488)) (lf 108203214782563847118798886) (lf 6442975243)) (node (node (lf 1319049) (lf 119853210615894) (lf 1319049) (lf 1319049)) (node (lf 9224227824150620029082) (lf 7010429357724455305228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2056439) (lf 85770363469852)) (node (node (lf 8191210140627843104918) (lf 1130488178797658132) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768226848774) (lf 8560117995003019984918) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3326223) (lf 810742495222071340))) (node (node (node (lf 11074183301) (lf 100062001283126) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431523) (lf 1130514568553513002) (lf 102815948431523) (lf 102815948431523)) (node (lf 9224362949183415074970) (lf 101166881374256) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457387)) (node (node (lf 11879456905) (lf 8456421440) (lf 11879456905) (lf 11879456905)) (node (lf 1387139475112869924) (lf 8191047997842755108872) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 62129454243941) (lf 1035953267949748324)) (node (node (lf 120409073901723) (lf 8855473103149164445786) (lf 120409073901723) (lf 120409073901723)) (node (lf 96111964126363120197550110) (lf 7305658327697637818380) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 2023655) (lf 98962489376808)) (node (node (lf 12013838499) (lf 1130494776001740822) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 7453232287984164061210) (lf 58829979623499) (lf 58829979623499)) (lf 3277089) (lf 1035922479140831276))) (node (node (node (lf 79791760605864921497911300) (lf 1080963974583681078) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915728511141) (lf 16845832248) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966964382) (lf 108864402407486) (lf 14966964382) (lf 14966964382)) (lf 94567328481320)) (node (node (lf 10182836931262867980292) (lf 126450951569472) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407855654) (lf 6789149491433807593480) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1630361895557480490) (lf 774704906270769180)) (node (node (lf 121506840682651) (lf 1130480481410842632) (lf 121506840682651) (lf 121506840682651)) (node (lf 35737953509409) (lf 6789122476433113088020) (lf 35737953509409) (lf 35737953509409)) (lf 69826438225983) (lf 6442975272)) (node (node (lf 125905692565637) (lf 1130504671874973722) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495237412451287052) (lf 8560181050895361425440) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3506485) (lf 98962489475124)))) (node (node (node (node (lf 1138823) (lf 837769590544482358) (lf 1138823) (lf 1138823)) (node (lf 126455045701766) (lf 1130531060557086752) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972615) (lf 7453250308979743342630) (lf 14966972615) (lf 14966972615)) (lf 3260747)) (node (node (lf 95118293049477) (lf 8486484160886587736122) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 1130534361910591562) (lf 35737416605737) (lf 35737416605737)) (lf 128108474179749) (lf 1035927979182309430)) (node (node (lf 10805764233) (lf 112158642454604) (lf 10805764233) (lf 10805764233)) (node (lf 1515703) (lf 8781505937789120135176) (lf 1515703) (lf 1515703)) (lf 62129856913457) (lf 85769021030428)) (node (node (lf 6375596055) (lf 1130491476795719692) (lf 6375596055) (lf 6375596055)) (node (lf 125358017388738) (lf 6125012669280108625942) (lf 125358017388738) (lf 125358017388738)) (lf 3260681) (lf 119855223881768))) (node (node (node (lf 1409392645) (lf 100062001102902) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 1130504672680280102) (lf 31338833158153) (lf 31338833158153)) (node (lf 12618104422856248672326) (lf 8781505954281794551846) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3318163)) (node (node (lf 927828394321723526) (lf 131948912115776) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3959873587) (lf 8191020976244990836744) (lf 3959873587) (lf 3959873587)) (lf 131407277777095) (lf 9060728896)) (node (node (lf 1269787) (lf 126450683084886) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 6125012663782550487052) (lf 12685107381) (lf 12685107381)) (lf 2056419) (lf 1035913684658733084)) (node (node (lf 10625756950164884652048) (lf 1130496974890811412) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126457193447558) (lf 8560145016600784257046) (lf 126457193447558) (lf 126457193447558)) (lf 3277079) (lf 819749694476828716))) (node (node (node (lf 188423) (lf 981884781439172662) (lf 188423) (lf 188423)) (node (lf 837764100167843978) (lf 1130534359763107882) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14832738461) (lf 7231979461982978293816) (lf 14832738461) (lf 14832738461)) (lf 3482023)) (node (node (lf 1812111379) (lf 119853881704512) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 8191075019440519381000) (lf 101716973625493) (lf 101716973625493)) (lf 57731273269289) (lf 126453166358630)) (node (node (lf 8043618172539944263818) (lf 1035953265466703968) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309471) (lf 6789194529629104635916) (lf 105015911309471) (lf 105015911309471)) (lf 2023609) (lf 918834384642424872)) (node (node (lf 15235113123) (lf 1130507970141470742) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385855918090) (lf 8560117997202043240474) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3260711) (lf 918828890439909420))) (node (node (node (lf 106507) (lf 981886979388473402) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 1130512370872401982) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7181475939) (lf 127556100358206) (lf 7181475939) (lf 7181475939)) (lf 9328721960)) (node (node (lf 12147925125) (lf 8456585280) (lf 12147925125) (lf 12147925125)) (node (lf 135802505339063) (lf 91268592222216) (lf 135802505339063) (lf 135802505339063)) (lf 69826572574827) (lf 6863008536317934354460)) (node (node (lf 121506572181645) (lf 1130491476527284232) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033746499) (lf 7010501419716539875348) (lf 5033746499) (lf 5033746499)) (lf 925793) (lf 131948912050216)) (node (node (lf 1026915284114751620) (lf 1130514567479771162) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 91270471270436) (lf 121509793800333) (lf 121509793800333)) (lf 3522871) (lf 1080962874132135988))))) (node (node (node (node (node (lf 286727) (lf 98964502904884) (lf 286727) (lf 286727)) (node (lf 30239321546787) (lf 1130493677161185312) (lf 30239321546787) (lf 30239321546787)) (node (lf 120960037978252) (lf 8560081973902582349860) (lf 120960037978252) (lf 120960037978252)) (lf 3244351)) (node (node (lf 1269899) (lf 1080966172667019322) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 1130534361105285182) (lf 3288719399) (lf 3288719399)) (node (lf 15504007363) (lf 127556503011396) (lf 15504007363) (lf 15504007363)) (lf 94562295316487)) (node (node (lf 10256632915856606773254) (lf 8456421448) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 8191120055436793167880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 61030076833871) (lf 819740902544556060)) (node (node (lf 8117414155484147122316) (lf 1130504670667014152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624729795) (lf 7305658332095684329492) (lf 13624729795) (lf 13624729795)) (lf 3195139) (lf 125351037042728))) (node (node (node (lf 1335435) (lf 8043618185729653817398) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 1130504672546062372) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107603027) (lf 8781442903887011250214) (lf 6107603027) (lf 6107603027)) (lf 3539277)) (node (node (lf 7527046286980976582794) (lf 1026922978078392378) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91880723694654925561987088) (lf 1130534363252768862) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1892455) (lf 981886982677020730)) (node (node (lf 10805747849) (lf 1026932873683042380) (lf 10805747849) (lf 10805747849)) (node (lf 1414164371814629402) (lf 8191246156226359771144) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 16175186096) (lf 918820094346887196)) (node (node (lf 14966595743) (lf 1130507969470382092) (lf 14966595743) (lf 14966595743)) (node (lf 43435608825923) (lf 8560027923010472411158) (lf 43435608825923) (lf 43435608825923)) (lf 3260685) (lf 1035953265466703912))) (node (node (node (lf 9463472261) (lf 100064014368822) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 1130525563401519142) (lf 57728185999369) (lf 57728185999369)) (node (lf 1558295504352788506) (lf 127554489745446) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506533)) (node (node (lf 2214731785) (lf 6443139136) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 8191029983444245594120) (lf 12550856883) (lf 12550856883)) (lf 9076870068535266394310) (lf 126453166162006)) (node (node (lf 85231410240267290920763402) (lf 126452293746774) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12684992669) (lf 7010483400919983849484) (lf 12684992669) (lf 12684992669)) (lf 1126035161941164210) (lf 981879282806915112)) (node (node (lf 88521290514576) (lf 1130514567077117972) (lf 88521290514576) (lf 88521290514576)) (node (lf 57729259986953) (lf 8560289131788860375062) (lf 57729259986953) (lf 57729259986953)) (lf 3293467) (lf 837764097147093036))) (node (node (node (lf 1368199) (lf 1080963973644025910) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 16845766704) (lf 24741897609229) (lf 24741897609229)) (node (lf 69825498701911) (lf 107764488110136) (lf 69825498701911) (lf 69825498701911)) (lf 3252619)) (node (node (lf 14161191059) (lf 7114326080) (lf 14161191059) (lf 14161191059)) (node (lf 846776247694688404) (lf 7010501413119470108680) (lf 846776247694688404) (lf 846776247694688404)) (lf 15638257893) (lf 1026906483658653724)) (node (node (lf 18143888236557) (lf 131949851967584) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015844192414) (lf 8560181039900245147660) (lf 105015844192414) (lf 105015844192414)) (lf 2056413) (lf 100064014286888)) (node (node (lf 55528894308389) (lf 1130525562327777302) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982156300426) (lf 8191102054232423186464) (lf 981897982156300426) (lf 981897982156300426)) (lf 3309867) (lf 8855473077860397006892)))) (node (node (node (node (lf 548883) (lf 1035926877187604532) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1130504672277626912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 8781478931584518651940) (lf 7449731147) (lf 7449731147)) (lf 3211591)) (node (node (lf 42334217805837) (lf 102261024423994) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 16845946950) (lf 4228243499) (lf 4228243499)) (lf 1603338648727339076) (lf 1026919680415924276)) (node (node (lf 12282159251) (lf 126450683084872) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 8560081958509419560968) (lf 1515577) (lf 1515577)) (lf 110621361578709332299202606) (lf 837755299711893532)) (node (node (lf 2214846487) (lf 16845438984) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 7231979442191768993812) (lf 15235375299) (lf 15235375299)) (lf 3285391) (lf 6443139112))) (node (node (node (lf 1597603) (lf 837769593363054646) (lf 1597603) (lf 1597603)) (node (lf 57727649128487) (lf 1130514568150859812) (lf 57727649128487) (lf 57727649128487)) (node (lf 119860928987282) (lf 8191183122324250886182) (lf 119860928987282) (lf 119860928987282)) (lf 3473749)) (node (node (lf 1302673) (lf 102263037968442) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 6124949611188743929864) (lf 132503030833297) (lf 132503030833297)) (lf 57731273252903) (lf 102263910547514)) (node (node (lf 1220745) (lf 8456503380) (lf 1220745) (lf 1220745)) (node (lf 105015911276715) (lf 127552476479496) (lf 105015911276715) (lf 105015911276715)) (lf 811091) (lf 1035913683048071196)) (node (node (lf 12819095703) (lf 1130525561656688652) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 7010591492808599076886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3244303) (lf 131948912394280))) (node (node (node (lf 10000375941) (lf 918834387998048310) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1130507971483648042) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9224371956933029675210) (lf 8560118005998136262698) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3539303)) (node (node (lf 10805715085) (lf 6443155520) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 7305604282303086018568) (lf 12550824083) (lf 12550824083)) (lf 9076870068535266164902) (lf 126453166162016)) (node (node (lf 102814874558611) (lf 1026940568922259546) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956087) (lf 6789140486433576091660) (lf 69823350956087) (lf 69823350956087)) (lf 7986798679) (lf 1080958476085461032)) (node (node (lf 2886000675) (lf 1130488178931875862) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 6272640667264605274138) (lf 1663051) (lf 1663051)) (lf 3178785) (lf 981879282807078956))) (node (node (node (lf 40134926016521) (lf 8855473083357955145782) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390292621) (lf 1130507972423172152) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967062734) (lf 122058139484216) (lf 14967062734) (lf 14967062734)) (lf 3416479)) (node (node (lf 14161240211) (lf 125351439925312) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930775) (lf 8560027915313891016712) (lf 34638441930775) (lf 34638441930775)) (lf 61030076604459) (lf 8043555121041219354652)) (node (node (lf 1279038238836817932) (lf 126452293779558) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356162593) (lf 6789095454835348815892) (lf 35738356162593) (lf 35738356162593)) (lf 8523735135) (lf 1080966172666970152)) (node (node (lf 125906229436579) (lf 1130494776270176282) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 8560118000500578123808) (lf 42336231399437) (lf 42336231399437)) (lf 3391797) (lf 98960878862388)))) (node (node (node (node (lf 1204357) (lf 1026919679543509044) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1130514567882424352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 127554355527716) (lf 13893198023) (lf 13893198023)) (lf 3408201)) (node (node (lf 81000834017453136398098442) (lf 981886979388653626) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 16845979722) (lf 7449600047) (lf 7449600047)) (lf 1603338648727093284) (lf 918834388870463542)) (node (node (lf 10134659209) (lf 8456585288) (lf 10134659209) (lf 10134659209)) (node (lf 35737953542185) (lf 7305766411889671651336) (lf 35737953542185) (lf 35737953542185)) (lf 131957436235982) (lf 85768349941788)) (node (node (lf 4228112411) (lf 1130484879725854732) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 8560181044298291658772) (lf 55531042054213) (lf 55531042054213)) (lf 3178761) (lf 7114244136))) (node (node (node (lf 1409359877) (lf 100061195796534) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061861) (lf 1130534359360454692) (lf 31339370061861) (lf 31339370061861)) (node (lf 186922681532436) (lf 104464745218086) (lf 186922681532436) (lf 186922681532436)) (lf 3359067)) (node (node (lf 1302663) (lf 6443040832) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 8190984947447971807240) (lf 1466419) (lf 1466419)) (lf 108203214755541699262988326) (lf 125353654517824)) (node (node (lf 1515681) (lf 1035947767908483158) (lf 1515681) (lf 1515681)) (node (lf 9224227824150619963546) (lf 81373255860236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2023651) (lf 1026906485403975708)) (node (node (lf 1318945) (lf 1130491477332590612) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 7305766419586253045782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3227925) (lf 810742497369554988))) (node (node (node (lf 13221666949) (lf 100062672371766) (lf 13221666949) (lf 13221666949)) (node (lf 837764100167843978) (lf 16845717546) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9224371956382669815962) (lf 8560118009296671146032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506539)) (node (node (lf 11879587985) (lf 119853210615872) (lf 11879587985) (lf 11879587985)) (node (lf 1387139475112869908) (lf 6051252706886319079432) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 57731273498697) (lf 125353654730852)) (node (node (lf 120409073868947) (lf 1035947769519194202) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251527134608856825886) (lf 8191102043237306908684) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 2023607) (lf 98964502642728)) (node (node (lf 11476983971) (lf 1130496975025029142) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 8191102050933888303130) (lf 58829979639883) (lf 58829979639883)) (lf 3162407) (lf 94566456229932))) (node (node (node (lf 9740205152083120300038) (lf 102259413745722) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318390243469) (lf 1130525564609478712) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610177917086) (lf 8560181067388035842110) (lf 122610177917086) (lf 122610177917086)) (lf 98965375057960)) (node (node (lf 12147925139) (lf 1080990361923141696) (lf 12147925139) (lf 12147925139)) (node (lf 93696104703966975552176150) (lf 7010510420318724866056) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 13355938164155175485482) (lf 810733699129049116)) (node (node (lf 86322065875085) (lf 1130484879457419272) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543153) (lf 7010483405318030360596) (lf 4362543153) (lf 4362543153)) (lf 1040497) (lf 125351036977192)) (node (node (lf 125906229436549) (lf 1130507970409906202) (lf 125906229436549) (lf 125906229436549)) (node (lf 121509793849541) (lf 127554087092256) (lf 121509793849541) (lf 121509793849541)) (lf 3522869) (lf 1026919677798383668)))) (node (node (node (node (lf 1204359) (lf 837769591081353270) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 1130534359092019232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 8191120071929467584550) (lf 16040714439) (lf 16040714439)) (lf 3375437)) (node (node (lf 112711552966797) (lf 981886980462428218) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672361) (lf 16846143582) (lf 62125695672361) (lf 62125695672361)) (lf 127558718603460) (lf 100064887128118)) (node (node (lf 1319063) (lf 981896876067078220) (lf 1319063) (lf 1319063)) (node (lf 1515701) (lf 7453367386077380771848) (lf 1515701) (lf 1515701)) (lf 7584210993) (lf 1080949679992602652)) (node (node (lf 6375858207) (lf 1130493675819008012) (lf 6375858207) (lf 6375858207)) (node (lf 112163408068740) (lf 7010456384819777716246) (lf 112163408068740) (lf 112163408068740)) (lf 3293449) (lf 125351037239336))) (node (node (node (lf 2483134469) (lf 1026920777310011446) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 1130507971215212582) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794139) (lf 107763280150566) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 1187857) (lf 8456306752) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 8559955857719852957704) (lf 12282405043) (lf 12282405043)) (lf 131407277777063) (lf 8456241163)) (node (node (lf 32437539397651) (lf 7114326102) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685107373) (lf 6789095450437302304780) (lf 12685107373) (lf 12685107373)) (lf 2056371) (lf 85770363551772)) (node (node (lf 87046201075363972919820304) (lf 1130500273425743892) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 126457663250566) (lf 107762206408726) (lf 126457663250566) (lf 126457663250566)) (lf 3293463) (lf 819749696624312364))) (node (node (node (lf 319495) (lf 981884782781349942) (lf 319495) (lf 319495)) (node (lf 102266058326154) (lf 1130504673351368752) (lf 102266058326154) (lf 102266058326154)) (node (lf 121510666272924) (lf 7305766438277950718008) (lf 121510666272924) (lf 121510666272924)) (lf 3359091)) (node (node (lf 1812127763) (lf 1080983764853276736) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 8560009900915381501960) (lf 103915996881045) (lf 103915996881045)) (lf 62129454227529) (lf 774704900767809564)) (node (node (lf 8043618171440365453450) (lf 125351439925344) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015844192414) (lf 101164465455116) (lf 105015844192414) (lf 105015844192414)) (lf 1908921) (lf 100061329932328)) (node (node (lf 1351717) (lf 1130511268676403222) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 8191210137324945391642) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3309863) (lf 981879283881033772))) (node (node (node (lf 221195) (lf 102261024358458) (lf 221195) (lf 221195)) (node (lf 846773498580123788) (lf 1130514569895690302) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7181492323) (lf 8560289153779092930622) (lf 7181492323) (lf 7181492323)) (lf 125353654517800)) (node (node (lf 99516339626117) (lf 131949851967552) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 8191102041038283653128) (lf 101717107859607) (lf 101717107859607)) (lf 62129856929871) (lf 819740898383806492)) (node (node (lf 6936696433977169445004) (lf 1130493675550572552) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13356277955) (lf 90169885884436) (lf 13356277955) (lf 13356277955)) (lf 925761) (lf 8456241192)) (node (node (lf 1026919682161262724) (lf 16845586458) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120960038027460) (lf 8191102056431446442020) (lf 120960038027460) (lf 120960038027460)) (lf 3359035) (lf 98964502741044))))))
set_option maxRecDepth 524288 in
private def p22858 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98c132899e941f0a2c50b89ab13fa2a6406587ab82ce105467843778ad2159c0c285631346288c4f88a0b14aa2964134816708821bba052c1af016633ac3d589d68013019c00481d1014a002455185651a0e339c0c581b3035e06ac0d2836105d60dda3cbc98b0155163e2c780aa8bd7199c2dd45e191fe23ec28288f686ef17ac0428d1f137207440288067043a299c1458a0f0bc213043cb84e503fa098453c805d0fbe0ddc50d8a91082634021bbc41500ba0a2c4dc8d0112fa03241bb8ce09a03032c1ba8ce094f327444ed89e701960dd420a80068f2f1dec3cb87990f3610ec4e8837513b51e6e50a837514e11e6650d837514ed1e5e3cb879b09fa1e622f0c9b90ac614f429a8525098e32bc3ef877b06ea282c50e8a170a3a17823bdc77b0efe13f43be4a0f80a2264e03380788fbf0a2c4ed8a0f13ea017406f80cb020e1f7c4c5c5bb119b199c2d745eb810a347c0e8805100ce087453385eb098201e44dc85650ac6344402e899312fa25ec4c58987130626441ba8413087621ec46681431a01264e02e828b019209044fa87df01be163e2c785b08bd701e42f589870486264a2f5c241048a29e2155c5b3055616462c885ea9a23276c12089788bc313bc3d74005800a0ec2003c28b0ac60a9c67085e9000e0174030858513ae27842f08caf049e13bc4f149b980fe02044f846878192263a004c56500120d8a0bdc08502f6335a2fec66b0b7100260048569010a347c13d8067154602bc0c581b3035e06ac0d285fd01020a444dc868704360be46908d03808e01e24dcca2513a627b45038a3301961054678808502c60594050804f13711a1e3438a6699e301746784cdb80ba00e40638cbf80e202ac66d85968d0f2a8c0428d1f001217f40e681a5035606bc0d9818b0ad209ec0338263014a32fc2b2836105d61a1a65fc0cb14311a1e14880810ac61a1c4f589d11436037c02e84150b1202ac50b85af195e162c50a85bb0edb10ec0864687852202043b685e90b0a16ac2f0824f0fbe0dd434387d70a1202aa3efc9db14ee017420a80aa8edb0a44153837514e917f60d281ab035e06cc0c58565149627c44eb8a5914160a2c03f80df00ba105406580ab0b5e162c2dd8d1106c104b603380a585f2086a004c569010a347c13d8aa30ace158c00c802b005e33bc2fe8ce7015e02ec0c581b3034a029405083eb03060fb40b18009035e1db2004c02b19de07242b48d1f04f602041488cbf00ba002409689f314d2299406f8415088213bc1ee8d030291171632c85c4825b08e411b82630b1229cc096898c8b130a440408563081e13bc3ef824f0bc616242d680ab019627ac2208a1a801328944f68a07146628bc06f80cb001134866908985047a297a690c239046e261a65fc5691a3e09ec2b287ab06ce0be418089db13b208dc4e947ab805633bc0178563017606cc0d783eb13b2274c4e789e313ce098c27784410fbd1db669089d68bfb00642b480851a3e09ec5518565197e0c0410c874b0f561db44eb8d07014a0fb42fe8085005e158c1f5802b19de347c4f881950032019c05080bd02c606cc0d28d208f571eac3d885010a4e1eba515ca2b12fe0f14516476d8aca092c3b885050ed91d2e3a687510a0a1d2a690ca0b149627c452c8a5501960a2c03f80df0013105422080089a3f15940eb825e9a3b129c1db4d1b83560d8a68cc56505f20d8268bc5dd0b1f163c2de81069a2b0bac1b04d1384363446175810682e705cc67e4d0f806e01c2686c66d0b81342e2b48d098aca09fc141861d81121872683c565198d3416141861d83a6097a1edc66d0b5900260a485c10b8a16242c785ad0c3a02ac00483da9a07171432c861c9a0302041428375019606ec0558cdb0b9d33fe08b818299fb15942b18cfb810e057266cccd902ce02144d84cf986c633de05782b099eb1594679c1a506c533c606f80ab0b5616b42d785850b12162c2e785c10b7606f40a48463021133be0d58cc499db041c03885b90cd6165a675c5650112096a674c5bf039e083c2c885de99c7177c05585910b65080e2b2856319c507ee0fd801904050bee2b282fb06c1339e2b2836299cb073c1074ce381d20582670c2a719bf02ac66ec5e919b719ac2d54cd982c605940b389cd1362335e02780a099ab158c208840d19a72a546578a9c8e8f333451b47458ea21d1c234874499a302bc1b34ccf80ce33360e8821a9993018c6644ccb80ce074410e4cc98aca01e4663c0af06c533162b285631987021c0b04cbf8aca0d822fec0bb06c516562ca85fc83b732fc2ff41d983b2076c2a345ef8cde17ba21ec54f075a10f2660c2bf05c517e633885f8997f19c42f646638cc614ca2e4c5c90c5b19a43164cbd8c7218fc3024cbb8c5218de33886368be319a42f84cb9884a10c265bc017005a0e7a65ac1d503a632aa659ccab196302240e98258995f022c20b838707d532b62eb866b0bd10ce62b2833f067132ae2b283389953184c653c6590b79329619e82c105c1328e05a80b90061328603484170771327e2918421017932763eb833f1111326e2b288ae9933018c06a8078992f018c03c4c9581ae0ad2238c98d08822642237c471017611ba0fbc1f703de00c2649c45d19230d1c2b64c8f88ba15b212bc1d704ad32362a0853904361332214c4630852110a645c3ad0795) (ReplayFast.packedGroup 6 0x2a4143828d14c2293c3a58d6d04be09844d3802b0122360e0b1815e9aff06ac0d08a11018e06b4541818b00b6158c6bf89c301b6042421d8a7d195e29fc0418d81881a02aa6bfc1ab0342284406381ad1506062c02d8177134e01f40558d7d881a10443cc4d7b94c20bcc4ec432784060c9c4e94d79851a073c04085b10bba02ac10b84a70a0e146466a8aa69aef037c0ca808106460bcc512c1471ac217ac2e147cf8f9e22121edc01301560f6c2c345e78c7a179a30ec565144a18745254d758156129c20a851919a935c66b88a049acb074c6b24d7387d628ba6b8c32314b935be1f58a649adb02142b2826f04b535ae29085149a5734ac0554d6994960c8c5304d678112347a6b2c565011209ac12e412d83a204b26b1c05b018202440398d4b9a9616926b0c0df020d357e191824c99df020412646bb8d7602aa0aec0870ad2159c2b18565056202bc068815d198a038c0c448ef93fe080c0ed853f0a6a33bc477831d03b5206618d82e28f631ec440c4cef83b627fc035831d040614fc29a813b19de0c1a6aec05b018e063c0dd81070bd6174a2d4c5e70c7a16a26adc9ed1937034413b82b092f715dc47e4051810a034413b805091df33d41834873840602ec0d6851510bb279c2ba89e88ff7005c023818902bd1aee32c85b083b7076c3e78cea8bff08e44f643278ad2159c05781a112f60ac20edc56503b6326c2bd888483b70c9c42183270aca0af42ff887303be0d8435d830f10ba076c3fd485d863e1aee4fb86bb0ad2158c29f856514de217447782e292f709dc0c44873864e15a429f887305ce158c2b283610d7627dc477c0f701f6057a439c5ff064e1e8c29e856506c21fec51481e711de1284275857711f521763d183130f6315e440845ff91fa0c9e3d1853d0aca0d843d88a6f12f60af419385ff0ce217b418f857b10320b540ef81e712d61284275897290af16044b247b18aca0d842b1831510e6217442b846f08d22a0a3d1c7a30f6135664fb820313b918ae337862a8f4715e43d14d5387d629fa4fac25f149d1f3e2b289f50f9e326a675c565110a27d64fa834b06a223f24fac873069a210a4bdc57b10e525ce2bf89728f9f0d3c41747cd8a3614423cdc2bb05a91e666a08a7e8e97021c2b2825a840706a41014177810e158c2b2817688e3021c2b18565006a00dc4d389c302ef038c0bb815e82f7033c0bd429b85320a6c551800908e21d2a3a2c9f109de27f2238c29905360024238822b148911c66a98a748537159414d8362854711c44bd429b9aa633ac2b185650176062c0d581af0366069428c89b91a22131425f836105d61f343cd87990e8a104414d82a30f9e276c4fa843b01be351a3e7c24306ea28723e6c5630fae1d0c3e787cd08d229dc1218aa48edb017452c8a5305f206743b64d5784722882677c0e319dd3556098818299af02bc0598cd6814f0284053801b00a60fac1ff49979aaa355c4cb81651335355e0b58167136935564db89eb02d2267216ec2dd03f134ee69d89cf031a2742286c05f0b621774055850d042d354e2b2831d06c135462b18a55195e294a6a7c05f19ca08542588a528e9f041c4eb474b8a7a14d43a8874b0e9a132427484fd0e9d25fe112822d12fd35362e98d4b8cce166a687c05f045a343a6a4c1630375351e02e80ab131604326a2c563087611dc52341db85aa076c1934d438702101a6a0c5631a7f32bc54748f5819603244be45e191ea178428088fc9a7b04cc4c14d3b831e06544f54d39948612c45464d378cda168a66fccdf055134d62b189ef13fa12c465789fa9a672a3c6978a9e9a6315bc4ac405180a2028208ec11d19fd17662ec866d0bc5233646685da9a43017c6904d2f883a3402696c18d02ce02ac0498d2b8b5619ac2d04cff810a011c05048ab8aca22b427e88a88e7715942b189551156050c39d411d8ad2159c08e8cfe830f15a42b380470092061a30ac4fd0fcd16d620784131519164e30a80ab0b2616d22c5c58b0b0b16bc0554005815616ac2d785850b16165c308800500e934a605583b10b5e349e33386109a4b017c0308a409a47072412f4d21839e0842688c5650a7e14d418483609a170df421d83b69a03158c23b4a798056097a3efc5651a291ebe0b98a0c8f57158c20784130b1f29946578a62851713bc1be844107bd080e0438202814b32bc54840098012342c6758aa30aca02944d18cf30515162602e858e85f3036406f8cef13e10a2e52580c500fa0a2c2b28a0b06c20d8c180818b036606ac4eb8a590f5627c2052caa30012029468585690ace1594040829105f233d41b0836305d60c040c581b3035606143d782651a0210543ef80c504ca16244e889cf06ea29e2680ca1b14021e6453cc1670dd9162602e8291010202ac2d7858b0b76041c2c480df1401162602e8563020e042c00680df08761624507c9fb195e27f23d7c99d133226bc4cd80cb00ba10541bb476f8f5e092c3b746ef80e2000408342ab855602aa17ccaa3001215944d28cf305f10dde06f858e85f30a440408565141a0d841b180c30602062c0d981ab13b229a43d589f2814b342c67580670ad2159c2b2856305f233d41b3821b016602ec0c581b3035600bc0e481d1030a0fac0528377141a27cc4d28a25149629a453281670882099c377437780ba26e41bb8a0f0b12)) (q (ReplayFast.packedGroup 6 0x103c5488aa71b2b131428c4aa58b3606b4175800b148e1a545198d6714b204f447780bb016e02cc2b1823f04362a9401780a907d62a9c6c9c4ef1531166e2cd8d85801629126c1c035006e26840bb89ba8b3702ec2cd8d7f882a104466a88738a321314547459b9ace0c9c0d081ab00b6166c30686110c2619ac33386590b2e16bc2de8d83007221cc5088a4f1afe031c1488071150e08fc0548a8490e7360c01c859b0c22199c2d7860d0cd6165c6b381a10316016c6c28a0b018e01c411f887314b6020c05480ab1b170a5c52e4d858b36184433385af0342062c02d8081051e36340554d838b36184433385af05d606840d5818b00b61a5468e8a29140e020414780c7015535d61b782ac953729fc1778a728b370bac19380b70b362a6c6668d23817602cc02d806b0ac628bc65783eb145a0de41c0843b14560eba68ecd670d2a288a54dc59b10e52a4e05d80b70166158c53f8caf07d629f401783790876347411148739ace0bac19381a10356062c05d80b70166016c2b1856504360884015802f02be0fac0b18a1714fe29540638081051e02ac66d85ab047e19ac54d85cf098206ec546834f069610ec44c459b9ace0bac193813d11de06840d5818b016e016c041859b09de293c50582970d2a288c66d823f0442296c25384c11a16294a34ac0b71999166e1758327016e016c2cd869510e6129c6858747098a3334516474785d602dc3a34873817602dc111851903a228da34ac0831ace0c9c0d081ab031602ec43985190106359c02d84a71a16131453e8a150d2a294a439ca87143e297434ac28f19b5166e05b805b043608840e884a71a16166c54a8a37098208fc554459b898a02a4516823f152516661e283b087a7129c10e432784062792054c0bb097e1462005c13d11de06840d681ab0406062c05d80b300b6158c29f85350aca081418680a9001627444ee89e7018e0a4c2cc859b1b0a0c9c05589990b5616b42d780350cd619b433385a10b0e176c34a822713a635944eb81cf07a6085c0af84a702c6146404889e9049615d4418469581661594672820f1a46275a2cdc2030356002c4ee82930342274406380a90a7e14d4102830d027a23bc02d89d9045a0dbc34a887280170684035800b0b36345e06388f51419166e00580a9040606ac29f8535040a0c3409e88ef034206b40c580bb00b6166c116822714c229a4506861d1af219642de85d51b2a3674350459b8152062c2cd8293143933b6059856519ca083c6918a0a943b016c377863d0bbe083c006800319d9002e05481ad031602cc02d8565143a166c1498d1700161bbc31e85df19ca083c6918a588ddf016c2cf85bf0ddd345e50e859b052602a40d0818b00b6031c060899d02ee35b44db8a0b01b6345c672400b943a166c14980a9031602ec02d8d830cb216c42ee820f042a002c6ba4d89882a33526c1c0a91b0636546c448cd919a08526c4c1a11431360e50e80a9040606ac29f8535040a0c342b187608b3702a410181ab0a7e14d4102830d034206b40c580b300b6158c2b2847114222a0c06380710b2e166c2ce866b0cce19642dc85d31b2a041c085885f01b2119c6c94a1d827a23bc0d58227046a36246c180af056a068411382351b1a02a410181ab0a7e14d4102830d027a23bc0d6818b0176016c6c58081039e35e432c8d9d143a13bc6cd8d99193628ca50ec1a1035a28746ca8aa70a422a9250eca1d0a42287a6cec5630aca217c1a688269b37016c0d082271b1a04f447780bb031606b40548d8b1af219640e780810166159c2b184ef1b32350c54c4d99852602a410181ab0a7e14d4102830d0342062c02d8563082a15d4055885f0b5e199c2ed8217096236546cbca17195e28526cac5d50b7a062c059805b0ac61594083810b01b2118c6c9c15f02c606f26c5cd931461360e05782b50342089c11a8d8d0152080c0d5853f0a6a081418681ad108e360c6c58d93146628d42ba8521146d364e6b28a569b2302ac1ac85b10cb218226c7ca0b1aca281a6c6c0c71431362e14980a9027a23bc0d081ad031602ec02d8d790cb216f42ea860906b21a8450d8a1d0aea35ac50f46a1831602cc02d85630aca1a826c1c0a9027a23bc0d081ad0356062c05d80b300b6158c2b28a111452031c6b28a4f1af219642de85d50d43041c0dd80d91b0502a609e88ef03561a8417980a9045a089c11a8a611b1328a45428d65149e02ec05780b30ace158c15a8c9b0a422a1c2778a7f1a870f9c6a183ea8d4304f447781a10356080c02d856513a2277406382931b1235ec116836f10e61a841a886be90e7080c0d089d1035627741b781ad13ce16640c58565015633842d582610cd61d2c2f489d7055a092c28d8873111136261018327133200d40d689e70b3206ac4ee829303422744063818b00b6361405585ad0cda161c2d5866b0b2e168409e88ef015e02cc2b1856500e2081c1e9815f02c602446c3c26105610f4e10181a113a202ec0598563005a036407183eb002626cc4f183d302d6024a193c203035a279c2cc81ab13ba0a4c0d089d1018e062c02d8d85015616ac335859702ee26cc01b8071044e274c19380509b0b020403e89d71ada26622ccc563081a10444f18caf13c102a60d081ab0166016c2b1856505e611c450880c700e2165c2cc866b0cda16ac2dc85a31afe) (q (ReplayFast.packedGroup 6 0xa4c2b28a5b14b20c8c3ac4a5b831602ec05985630aca097c12d802f04c20fac670840f153128d602d829305e6141c064850d0dde01fc0c58aa30aea10546c84a2584c2096a286c0bb0a321454253851b144a0852283c00b13fe089c11682f30526062c05d805b0aca01fc51a8a0d1b1a363c0e7832310620d5430386090cce19642ed850d042e141c50f4a3585e6069c54f8471108e119441e47df8ac615943ef88268bc30a5402d80c9015616ac2d7866b0cce17a42ed82ad0422146c27d84a70bc128ae14380bb0a321454253851b0422289665682ac9407069c0d98a108387070c337ca031501198633786610a65280e03589f599ea28620e1c2dd00d6040c005853f0a6a0d2418681c31076177454f49bb8aca1d9c2f2c34d0eb1177603f82f30526062c057805b034e35842de86590bba1794676822d044e28346c782b1039e0c8c4dbc261049920ee50081a713d5070e17986ef0692040c0058461036a36743ef834d0286070c38347df8aca20c4232882885bb01ac081800b017602cc2b1853f0a6a15944f78a0919ea069c1868a3f148e0b742d18441148632bc1f58a41005e10ec12f8a39064620941a788988b47158c2b28d9d06960d3c45142dd80d628240d38a47020633d451f853f0a6a0c3400589ef017602cc2b1856505ba28e412f802f07d6290c22084718ac6159441d88e106a221f216ec06b1412069c5238cf5147e002c4f785630aca0c8c444887d042711a443d407388822382035c06b05ba29143ef81b3018e002c0c580bb00b611c42d188ef042627cc4f68d6513e235e432c85d500e606ea3cbc05b044e00e403846ef801627fa2d1c0df1aba01ce0b180728b370c8c1aa42dd836e040c00584c5036901ae2b2806b05d60d842cd82dc8b3b02cc2b281c9039e27d22cdc2f3150113162b1846e85bb159403582eb06c206dc00585690ace28fc177834b069e28f46aa800b13de15943888165026226ea035c06b00e62912082c035098901ce063800b031602ec05780b30ace158c0398471020a27cc477821313da35944f8828d143a08d415a8a030a4228146a187448427031c005818b0176016c11381cb143a1bbc14a863d140a177c1094105831611c403980c700b601fc6b085b90b7a19ac32c85970b62177408289a505ba00d4113807088e3031c11682871439041602d818b1ac216f432c85dd0b7219ac2cb85a100e6031c05d810508e228740388295000600e41d982138426141e253851888e3031c057805b044e08d415882b504c2141c23882950766148452d8d651469141e03f80b30aca0724001825f134613160b3809088e316c403f818b0156177405d85630aca085c25385190766141c2868959115e050c39f43b394ba359451b410580b6062c6b085bd0cb217942ee85b100fe031c05d80af039e0a340558217094e0ac428c8261049e09346bc8507064606cc5434073818e062c057805b00e601fc6b085b90b7a19ac32c85970b6217742f28105045a089c11a82dd1ada0ac415a8c9b04c2288c51a81cf051a148412780ab042e141c51b42dd831602ec30e81cf051a02ac10b87ab094e060e28c8a6c80d706dc00585690ace0614522807300fe15a42b381b70016061402d818b00e635842dc866b0b2e16f432c85dd020a089c11685bb0cce170c06f816300d605240a38441030618745348249036635a20c1cd6d193628cc51181b31aee28a2082c0c7031602ec02d8a1d00e20a1c1468295000600e430e82131ada129c28c8a5c80e7031c005818b00e62874143828d13e635b44f84073801608b4113810480d7002c0c5805b0ac601ac32c85bd1ac2042c4fe8caf08de27ec21d8a0080d715a42b381b7001606140b180c70206062c02d859d00e601c41168227020a01ac06f8a24820b356c4f940738bba15a42b381b70016061405d80b30ac600ec03983e707f22a22039c039000628bc039822d05b901ce063818b0176016c50e8213052a129c28c8aa280d715a42b3800b030a060c02d806b00e201cc1168227020a28bc16ecc9b14c9041602780bb0166158c2b28caf07ce0fac1fc8a2b013e00bc64d825b05ba34446b4400b9b0a02ec6b38105064e35fc00543278102295a005c00b02bb359c52b400b8b36002c19381ab0316016c0ae800108e2041c147879682bb166c082800b064e06ac0c580bb016e02cc02d85630aca05740af802b005a03641f581070b7a19642d8861301560a3c148821d14fe2a1c25384c51a1629f20aec1a100d6057468b81ab02ba1a840b1810500160c9c09e88ef0342062c02d80ab0b5616bc2d885a30cd6199c32c83b30b9e16ec30482650496042c5068a61037a119c1ad46a1851e0a14530415d82c606ac0c5805b02ba166c2d180ab051e2a022d1c00b064e06840c5805b0b5616bc33586670b9e16ec08380db0b461a842c081bc8b4726740bb89b68b3706846c6415d82c606841d9826102b90ece060810500160c9c0d5818b017602dc02d80910b4a168c333866d0b7616b408580ab08760a3c1488a7d150e13141df4105835a2a7a005c327001606840d681ab031602ec05b80b300b6158c175859b148e2a0c50d8d67018e2964040828f0d2a28cc01c81cd154a336c03885970cd618342c18d99153232bc1f58a91005e0de41c0822300262a2c2538105078a0eca6ccc0bb0816) (ReplayFast.packedGroup 6 0x158c53f8a93195e0bac53e843b1a8d093e0358d67149e002c4dc80bb0166016c2b18039039a004c127837909de354a150c06b1ace02ec05985690ac6187428a800903861dbc15082dd06de0dd41528a87149e29bc28e8a8506ee00bc0e883eb04f629fc277874c86ef01ac00589f71ace26e40c580b700b6087410d84c105d60bfc53e89dd08260dda16ec61d00d602ec28a80090ede0a846b381c305ba2a8c005806b1ace26e40c580bb016e02cc02d856309fe338411c850304363474675802f03a213bc6b94503801601ac6b389b90316016c27f80ab0b62196430485ab0cd6173c2b182eb06b20d5427e89ff11ba050c0dd42dd801601ac6b389b90316016c4fb8a8709fe02ac67085af0472090416e44ff89fe140c47e42a181761454150829f0f321dec5434799853e0a842b28769053e0a8405d8515001601ac6b3877b1ae11dbe03580bb0c3a14540048d670016158c2b287990ede23fc46f888711f6092c52e89f1149e15d40a2814306a229640d88d5d13ad1dbe6b3856506de0a743b78a4e8f3301ac6b380bb0c3a145400481c30016062c02d87991372159415588ff110e23ec2848d71150d1e661b78a87141e103c2098798941f0dd41b7800b13ee01ac6b389b90316016c66f80ab047216bc16eca2905ba199c34a89dd0b760bac6b0461d8c3a149a2dac5b5152a102c54e499b950606c44ee461d8a0e01aa2f0c5ab015516761b783230f85141e054852a85bb28a453782ff0d29070e3508289149d01ce0558cdf0b5619ac2f48d75149e098c514406b948a0b7454f85e1017601cc28c84a70386068c005818b0166016c2b185650c3a01ac4f580c70a0e167412f802f03920fac337808313f916764dc89f1039e19ba283c563081a1044507406b8386068c50c807f0c3a178405d80730a32129c0c580b300b6158c29e85350aca031c03584d3099a0e9465785070392000c0e7825f1aa2103465f45078cde0ab62068a9680d7031c03f861d00d6178405d80730a2a146c0c5805b0a0e266c2ce80ab06de3374156499b817614640598565081a10443ef836f145607240e7825f1aa11f7e53584bd14c5187611682350b3b01cc53385078a0e2a82035c5e1017601cc28c84a70386068c0d782dd00d6062c02d8d5914221674541807f018e35f4337822d046a29842838a848bc3070c0d78a4505262a02039c1c3035e01cc082c105052a0a5c51f410594920a4c543407395461f7c0e181af05ba002c2b18073148e2a0c500810514b20c8c2f0840f082602960528a988bc3041452c81cf0016280403f818b017602cc02d8563015616b42d7866d0cce178c308825309de2a6465783eb15220de41c084b10b33166454541058016280403f818b017602dc059805b0ac6159412f802f0392074c1f58a331532089c207866f094e12c41dd8a9080e71f7c0e181a3035e062c02d8563082a04144cd8a5b00fe02ac2d786670c222a942f08a09147e290c51d857500e5178665685e1045a089c30e4cad835e068c05985630aca07240e5859d04be18742ba8a0b14aa01ce1b780728bc310540c5805b00fe02ac2d786670bb606bc0d1866f041e12c41758ce30aea32b42f08a170882168a671c4a7017602dc059856514fa293c12f802f078132b62ba85e106de32b42d145e180fe10542b188e10bc232b62208a6494b7070c0d781a3082a002c0c580b30aca27bc4fb89eb13e627c42ba822d06de097c35f81c90bc1266e0e181af0346041420a800b0316020452d89ef13ee27ac4f981cf045a0dbc2f04105882a1f7c005818b017602cc02d8563020a23bc4f7899b137227c43a280ab09de32bc1f585af1a6a27ec1bc83810cce27e430885989337002c0c580bb016e02cc02d856504be35b46b2802f0392266c4f6807d044e19bc25384b1077627ea082c4150fbe070c0d1818b00b601fc05585ab0cd6165c52d810514121e5c6c74105882a1f7c0c5805b00fe02ac2d786670c22296c55285ab0cd6165c2d081c3034606bc00580b30aca32b4674857519c6110452a825b1ada098408289aa99d301fc0598565149e096c6b68261020a269a671c7df0386068c52b800b0ad2159c2b18d6d1aca061439581670f2e267a656c5690ace158c51f8a43147215d42208d6d030a26840b3872a954b02ec059805b0ac615941e783eb005e0de41c0825f14a228e46568d5094b710543ef818b00b601fc05585b10cb218240e181a3035e158c29e853514b632bc2688aa4995b12c42cc4aa58386068c0d784150316016c03f80ab0b6219643048a5b0aca2a042ba8323115a35042588a4494b7062c2b186ef14b6177453f4a5b8aea0c8c1b983568ddf158c2b286ef142128d6277889e8fbf070c0d18d8c8ddf285c19184ef0882227a337cce304211776220850d89de34c2283c0bb1ad50b760d881c393ca01ae29f8535020601ac16e81c30cde0d2418685070dde143451a80c10bba0bcc149818b00b61f7c53489af1ada35846748a588fbf037c1798293017602cc02d85650fbe0c8c3038215041e129c0e4851904be29742ba88468c0f062c2ef85db0c7a199c2df8607021a0d642348470946b0bcc2838293031628723acc563081e104c6cb450d80d60b740e1866f05e6040c29f853506920c3428386ef0526016c064850d146a17743ac8aa68bbb1774377475980fe)))) (q (q (ReplayFast.packedGroup 6 0xa2e081818300d602ec05b80b30ac6279c22089e307d60ddc1c089de8207029c0c18005001601ac6b389b90316016c08181af1336293c5438291015616b4336861b05ba0a2c53f42dd801601ac6b389b90306062c02d80a7000a2a1c5278291015602ec05b80b30ac60fac1bb838114f504fe0538005001601ac6b389b900b6158c0a1813f02f606dc0d181a500ee27745278a8708760a4449c84ef05b905ee0bd81b3000a05ec55181af00d6359c2b1846d0a170a444eb8a59087624e4285893a88db05ec0d7800700d634640b180a70306002c6b389b90316016c05585ab0b5e19ac33385970b7611b40b385030b3210ec53b89af00a228cc283c23d19b5140e02d89db133201444e98039047a01c2236c18b00b601dc4e8824f887604220bdc163014e060c0028007001601ac6b389b90316016c5278a8714220a440b281670156270c4d385ad00a2335c3368a2904c2161c2f1824e814f060c002800b00d6359c4dc818b016e016c1a483b5015616b42d8866d0cb217042f1863b0d2a141c0d181a708da029c28181470e8e003406e80df049a26cc130874502f6274c13389988a0701ac6b3832314ad11b64dc85630aca11b4451814d01be2172236cd710646275c52c8575087611b2053c163001601ac6b389b90306062c02d8005076a02ac34a8507034e068c2d886590c1216bc33386110b5a19b42f185c1000e02dc0a187470e9a1dbc3bd8503014e09841268759039a274a053c0bb015e02cc2b38563014d140e2b2850313620d544cc477b9ace0ed40288ccd0a0626c4175857506b51dbe2b2808d02d2140c4e6835513651d66005806b1ace26e41268251039a28dc51984ef1a451d3603580050016359c4dc81830316016c1da80ab0d2a04ac28347478aca29744eb835514b11d1629f8535199a04a4183469583060014035800b017602dc059856308c20fac1bb838113f1141e0358d6714ae141c005806b1ace26e40c1818b00b600141da80ab0b5a19b42f185c10646147628e81468c3b282c0b289bc8a0f141c005806b1ace26e40c1818b00b600141da80ab0b5a19b42f185c10c1a0c8c0a6851d801a0934130851c8c1b057403545078ac611bc28345dd839a26da2ccc05b0211141e0058143069206d4283816502362722283c06b1ace00141da83490306001c00589b9031602ec05780b70166158c50f8a0b1436141c3778a1307020faa28eccf7000d141e02d80ab0b5e199c30885ad0cda178c1e2837b0762129c10e81c91b0e0932281c9e7139626bc06f8169028d11860358d6700161056477874514090f7e27783de87a7158c2ba84410e550ed61478d8a86ef16bc333861106f200bc02d83c507a60ec2150c2eb0435060e002800988262a8a002c0050822060a002c06b01522a8400480bb0a32129c005806b1ace02cc02d8563078e00141508377076a0ec421d837906fa0fac4f181a3142d0dde4dc818b0c22199c2d780ab051e295a150c2a105ff069c54f42a1943200160028183898a2a7a002c1b70176062c0358d67001626e428c84a700120f1c1a480b708c206d452b828f000a08fc1238a3114ea0bfc6664009801627fc03580a900122a8203bca031506069450d4009801206cc5404009878e02ec28c84a700d6016c0048a831a3229dc12380770b2e19ac30683b106fa1052004c3c701761464253818b150206bc4f280df00b60a82003c06b0016062c05d805b000e27cc0c18a61035e06cc00489d914d214640548d9501be129c5358a63078e1044150c43b021232a41da418380d6001c05d81830f560a84536418380d6359c0038a4b001627cc19180bb0ac615940c18a63195e29946ca8a6d04a713bc2b888ae80230a3c191800f002205341ec82528307002c0358d671372001c525828f0316016c05585af0cce184405d80b30ac60ddc53583c703060ec41bc837d1add060e05d84a70956060a1bbc5b10cb21824005800713e601ac0c580bb016e02cc0548a6d06ee131453443779ace292c14783230ac615942ba88a306b611041758a6507d60d66017821a86ab10ec2ba8898800f01ac05d80070543141c28a40a5848a0f1c002c05b0009001e150800b00d6359c4dc805b0ac600240e18007140628444fb8a87149e2a0c0d189dd01be177416e400786ee01ac6b3800903860a8400589b90316016c2b28599014a02ac00385af13d6282c33383231112221430884ef0a05029620780a4800f069c150806b0012359c0e183770b32002c4dc818b00b602ac2d585b10cd619642f48609000e15d441d8a5906460d5417586950a3a28ca003c00b00d6359c4dc80090386062c02d80ab0b621964304837706b20bac1ab85ab0cd6165c0d182a10b32001c68e85ff807208e40384007801601ac6b389b903160c8c477824b0d2a17fc0034599801601ac6b389b90316016c50f8a5d1ae2069c5538cd5015616ac2d8866b0cb217a430483550e8e147611c8263054d0dde02d800b00d60a840048d6703860dc41bb4503814a02ec059805b0ac615d42828415034e285c65783eb142a0de41c083b1078a284a20ac0bb0166016c2b18a99195e0fac548837907021662052c5630eb2105420981a7014913fe6578a9886ef359c4dc8563140628444fb8a87149e2a0c0d189dd01be0b7427784410af6256216ec18b1afa02ac2d786670c22) (q (ReplayFast.packedGroup 6 0x16c2088a31148a2864533822700e505162208a9680a32a7c0a2808b0ac6106c1f3856707d60e04203801b004600bc0358051000a145428c80bd0136034429584e503fa295c5188a8102f6299a053c0a7145a298c0bdc26305350516028813f888202a2081c00519cd02a6002856506c629fa035c5650112097c017856308360faa028c323001711042b18565152e022c20d83eb005e001e12f8a56800b002c4ff806b0176158c2b28005034a069c0038d4100a221cc30680a915062a645538323146902a63068051000e350400281a50ac61594054889f1146040c2ba817a820702ec035800710e62a8a054c005034a00443064051800e350454b800508820bfa007caa7087627a2003c007000a069c0d181a500d6359c52b89e515020c8c5518a9f0aca0d52003c06b1ace295c00281a515020c8c00281a313ca01ac05481a70aca2a7c550843b078e222a002cd8d00d6002c05d8563000a001c4fd8caf1b2a1182003c005001601ac6b389b9031602ec02d813f000e068c0d281a705ba06dc05585ad0b6219b432c85c10bc6186c31d81031b2a158c0818caf028a014400780df029a0c8c541850d14fd01464f48051150d05162b18a4f14b229742ba846b0b022382081c9e114a629f4028c0df06460532003c4c5000d00461918a80801f27744f1801107bd001e09f8005001601ac6b389b9031602ec02d85650206003c16e81af15460a444eb82f9000e05242e186670b760dda003c06b1ace003c08180bb000a0b745518291141606bc4eb80071a3229340c5805b0aca058c0b389a300a2288c01c823d00e2165c33585b906ed003e081806b000e00140db813f0016359c4dc818b00b6158c05585ad0cda170430d81451a3206bc55181830292003c06f89e113ae32bc1ef89e28307158c1ac8caf000e060c005806b1ace26e40c5805b015616b4336861b027e0f7450b828b07bd0f762b18caf02c6002c0358d671372062c02d80ab0b5a19b430d85ab0cd6165c09f800702ce140c14583df14e626ac0288507145d0a2e05d80b705150d660b18005000e002c0358d671372062c50a89e114e2059c4d480510a0e28b20c1c163001601ac6b389b90316282c4eb8a4d02ce268c0288507144505162d886590c7616b4336861b0bc617044dc818b0ac605140a58149001e295c1918a7d150e32bc1ef8a7e828b062c05780b30ac6058c0a28359030629f45088caf02ca059c53f89c3134e13bc02783dd07da028a0c1c5630aca0c8c0c188a3113e32bc285c5751b250d6650f8a8719b20c8c130814d001a09320a2c563149e282c52c8a5d0aea11ac0dc88e0827f0014005806b1ace26e40c580bb016e02cc02d8563028a06940d380a705ba01dc0db80ab0b6216cc32c863d0c12196c0818359195e04fc1918253153215d41ab835b05d615fc11084a70a1d094e191856504a511b64f3844113c504fe5538441027d0d666b380770646158c54a8a91088215d4546835b07d60bac1ac42dd85ba0a3c1488a7d1b2a2a1a16ecd67149e294c6ca83b485170de41dc41b5876a1d120a2c4c50289060e0b18a1502ca059c4e289a900a2335c2ee8a2c828b0014005806b1ace26e40c5805b0aca01dc0db8145036a040c5518291015616bc33385bb03060ddc4f34183830601ac6b3800500ee002c0a2810315460a440db89b90316158c220828b195e285c67889e285170014005806b1ace26e40c58a1519e227820c1c00b00d6359c4dc8005036e062c02d807702062a8c14880ab0b5a19b42f1856302c6050c145818315210a2e0a18163001601ac6b389b9000e00140db818b00b601dc0a2810315460a4405585af0cce16ec30885ad0cda178c2b18441051632bc50b89e302ca059c4e389ab00a2335c1308758851705040a1818b0aca27842cc846308d222920a2c06b000a06dc6b38077001626e40c5805b035e029c191828f015605142d6866d0b82178c28e41b78176158c4398d891522366427f414582c601ac6b3800500ee06bc053828f0646002c4dc818b00b6158c05585ad0b6219b432c85e30c12040c0a28a91154e060e50d8caf02ca059c54c89cb135e13bc66b826104a10516053828f0646158c220813f0aea0d5c0a28a15195e1bba0a2c16506d6049408d89c0827f158c6694103800a01ac05d8872814f158c53e8a83195e110453f40779aa2110452c4005801601ac6b389b90316016c002818300ee28144f88695052202aa03bc0a7000a01ac6b385630aca01dc09f8145113e040c0d98a4f150e0b740bdc4ef14fd040e03b81450206060c002800b00d6359c4dc818b00b6142c055876f0e9a05ea0a2c4c50206060c002800b00d6359c4dc818b00b62a8c0a280ab052211b406f89d6828b0a2c03bc103014e00140358d670ac606dc0d28077149e2a1c16e89dd087629fc2778441127104fe09f8103014e060c002800b00d6359c4dc818b00b605143b780ab0e8e142e2b1850b15451dbe081800b00d6359c4dc818b0b5a19b42e081490e9b037c4f241458206029c0c18005001601ac6b389b90316016c0a2828b015611b43a3c1b30e8b293c1488a8688db01ac6b3818b017602cc02d856315460a444eb8a59087611042cc8a550b7a0fac32c83790702184c1d783c514a10a2e2b1846f0b5e199c2dd81030016062c02d8565036a0a2c1bbcd151ac1) (ReplayFast.packedGroup 6 0x1cc52284d1096222744ab834d11b502a6522819700fe016c2dc80a9020a02ac00585630aca0d6c6578aa3027e0c8c44f850b114504fe2b18caf074a065c03f8a9f07a604fc6a843d380d2002c00285630aea1b3405e813d0ad2159c06880d7077628640c2816707a50d6e00580050ac614f429a856509a217741ad84b10d92254c44e8957064615d427e8a590bae2552054c005036e145403485d7148a295c14981cf015116e60cb800b00fe016c2b185650b72041405585ab0cd6165c54f8a45154615d4451832314ae35943cb8a3086b7002c2b18565154e0d6c30ec3230ae6228a2dcc197001601fc002805b0836107c54b8a9f148a2a3c14980ab0b5a16bc33686670b8218443068d0b0b722792306c4a7095e14442908aa08bff022405e43e781160f9a2eec5630a7a14d42b28a91152a13442ba89571146256436584fb0646256c52985d78aca022412d85c3855e02f22dcc11f017214fc29a85b90226049418245b9832e02d403f856500560364070825f029a0524191861c8b6702ac4c581088b3b04f42b2818d1a76284418083668b330344281458b99ea2a021bcc37906fa2a5c28ec5630a1f022c1f5428b8ac6001423b400b80160a2a286c2f30a0f13bc4174073883a2a3a005c00b000a158c03984728a07019c05e4073801610640394119952e2a8c2778118877726b46b68a56836f14f429a83ba80e701cc06080c90016025c54b8a67135a35b41298a5682330e9429e85350aca06dc52240758116158c20c83eb07020de400283b3051e01fc02d8a4514ce2a240e7822d00760f1403a85970cd6160c2eb801319ca037406f82ed1392279408c8a7480e7158c005800500e6140620c8476898b34bc547446b86de22121d9c53d0a6a145428c8d2f07650bee17d84768153016c28a85190a42129c0548aa085f710742108a9480e701cc17d846184a62a5a1eec0b105610f4628a8519097e14aa1ddc5150a320ece29084cc852f158c23b809788422a8a039c00b00e6158c20c808b07d600bc2b2800680e70bec039840f152d01ce0ae82fb052e065c52b8073012e002c0cb807f076600142b1837714810ece14b805b0156022400285630aca096c13083770b5619ac2f4829714c608b41b882a6812f0a5c0cb807f00b602ac04b8a3b011216ac335859700b6159412f81d30bfe288204bc08900b61594258825f14ce07240114073811201fc02d80ab001600142b28d651ada096c12f8261039201cc697809715190dde20e8476812f16b433685870b5619ac2d0807f00b628b44d48039012d01ce03f805b015616b433685870b5619ac2d0837700720ecc52189a106fa01ca1d9c05b0962089c33743778b5a19b42c385ab0cd6168403f805b145e267c1be803500e701cc04842fb80160bec551435b8b5619ac2cb8a5d0112347c524879707650d5e17f835686b308b41798a1c86af2a3c2058a9686ab0a241498a3a85ff145428c84bd0a550bee2b1800505f3108423b400b80162a7a16eca47154e14f429a8565152206de2688141896222a204bc1af01220f44039c1410025002e0058073012e06dc145429b9ac22792145c0050aca0d8c54041b7833201fc19181b7154615d42b2877100de22420dbc28f0492362402d80ab0b62196430481b7154615d41ab85650a4e299c45882a50ee106de6c4805b015616cc31e865b0b6219643048067154615d41ad82eb036e019c2b4850f0a360ad40688ccd05020aca0dbc4a70441062e05882b4812f025c0c580c713ea2a020c5c00b1b1201fc0cc8073012e2a8c148805b015616bc33385db0ac605146578a8f0522001402d8565148a2a040e784b106ce0bac10b4097801614d42b18145195e14f426880730aca0c8c551857505ba22b2039c0050aca025c0c58d6700e5062e145800b154605140028565036e062c1b181048317158c045856504be00bc1f483ed04b6098429a8caf0a7a13446c4819900fe016c05585ab0cd616840d789ad07f235b404f852703160a6c39d82dd948a12c4547429b89fa140445581430e710a2e04b8563028a32bc0058d89033201fc02d8a5d1472293c14a81b70b16176c2dd8295000a15941b382eb1a9e1db411889d705f629320c5c5670aca101c293809f0316050c45788ad09f622c204bc1b702ba025a0dbc0c90182295c5338d6d1359025e0058349020a14d42b18145195e14f4268808b1b12066403f805b0aca02ac2d5866b0b422a8c2ba8a5704b6097c130802f07d20fb404b8143115e22b427d88b10a4e35b44d681af806a025204bc3ed04c2016c05585ab0cd6168429a853d09a2025c4d68d6d013e149c0c5c7410e7e13ec39e413f80b615940448d1f04be290c010802f0392074c14a8a2f044e19bc25383bb1a710296064840b0149002e0058a9e815308d433740a7819203044d24051839e008e116866e8017002c02880050ace158c054818b0a2a146409f808b195e0f9c1f5802f0046006c1c080bd080e026c068852b09ca07f405381af078a2a220d7c56511221194447413f801604fa0c5c44108362a5a054c441000a1594054806b00e70d8c527400b869200142b38563001609241478145011632bc20d83e707d6145428c802f0046006c1c0851b017a101c05f8072830726ac13f817b84ca1672039c0cf0136034429584bf09ca07f4547819900fe))) (q (ReplayFast.packedGroup 6 0xac06c80e304be070c0528a63151a27844e28083015616ac2d7866b0cce165c2dd8d0f020e0a8452040a580ea159405a8563000a163c0b0802b04be070c0048421001602e406e821d094e12fc05241c38d42070c52540a59542295c54b8a670102029206ec565016a158c00280750b1e0584015825f01c6036410180090842002c1d9840900b60d5406e8081015616ac3358597076629144e48d0f14cd01d603a8a808777158c2b28087000a058406c8203001223bc02d8083081e13bc51c89d705e6041c2de86590b6202ac06380c1141605cc4d143018012002c2b18565010e00140b080d90406016c52e8aa70a4202046c485bd0cb216c41dd80aa80eb01d400283010b1d0f662b18565010e00140b080d90406002400589e9001e29241798d470777031c06083d8860315a42b385630aca0eea04bc009082901d603a800911de158c003800b012e359c1da859d07be295c27783008b3b02e46b3858f0406158c2b280b5000a058401580d9000e102410d82eb07662a7c4f28a57087602046a3458f801227fa04bc009000e002c05a8075000a158c2b281050b1e27fc10181610056036412f8d3f0766162a003c0b5001223bc00285630aca025c20c89ff152e0584277802b000d163e29a80750a7a0e942688009154627fc5228a9f0962080c2ba89e50876251a1a9c5350a7a0e942688a5906ae0d4a2c5c409001223bc02d80dd010202ac2d786670b7614842778a4308e2278a290c05b13d211c452440dd881202d402d80dd1472275c04182f30156262c3a7450b833627a44f184ff89de275a238c2f3020d0f6650f817313610d5e52e84b114710d4e52e8a3913ae15d4179887080eb2a0400480050ad2159c2b1856507b20d5c1d98009000a158c2b280b50812106c210800b00ea27fc2628a970406058404189e501b210ec49d889706a613fa03ac0090842002c20f8409017202d41d9800500b6158c2b2807513f60204147820302c202ac4f080d90b5e199c2dd810708e20bcc52044ff86a2351a1abca810766002400285690ace158c2b2835707b327fc1ddc08719fa058400f80e3077602f21d9c009000a031c0608a19135a05cc4ff435780121084005841f081202e405a8357051e0204002805b0ac6159405585af0cce16ec1d9847113fe1314101816107b22792238c009000a016c2b1856513f6080c0b089e10056036468943d981b2093a1d9c35701020a3c00484210016102402d80ab0b5a19b42c3841f083602d41ec8a4507662a5a1ecc081001223bc002805b0ac615944fd8a41151a05840e783d901b2038c009803713890d5e0ae83568777034406b818886af00141ab81b70a2a01a42eb8a5686af0eec00480b50836108420f835700ea0374005829307650eee06083ba8767020c204800900b602ac2d786670c2227fc262860d0406342c4f24075801200142b1856513f601d45294357801200142b1856513de01d451c40dd801200142b1856513fa295403aca7902c1002e0cd819f13ce080c50040098016002406389f48017002406080c90016158c2b28a6715020eec191876b0012002c2b1856500de2232004c10300120d5a039c36f10f9002606e8073000a158c5408009151e32bc54b840d1a650026004807308120f442058411152e01d454f435b8b4611c206ec0dd06af01cc2b18aa30826103c180ca8f195e2a5a06ec0730012295c035c40900d60d5a039c103150201cc06e800900160c8c2b285631146227c2938301154501ce0ae807281bb0d6c03f805b076600240398d67038602ac2d6866d0bc617040ae8a810012002c03f85630aca0c8c353814d0296003406e8163049a09841328263139226b451883d100aa02c405042a7811202ac2d5866b0bd21594054866f05d607242d1825d04c20a9a1e9c25d04c2337a1adc197150101ce1ad83b30016158c2b28a4500e62a021adc3b30aca291452b8a810526022412f825b032e0724130835a87670024533437986460bcc4134073845a01ca1b3c5630b1d0d6e03f805b015616bc33385db001608b4670820f05d6168a180c4fd11410a6e534843b13b106d625387cc80e70c8c3b54009800a00240398409053621cc6c481b48537102420881b58ac60f4a039c009000a01cc0cb858b0b3901ce0048d6700fe001402d8565036a01cc1b382eb06020d6c4398aa30536295a1adc07f00b6295c1ef829b852202ac2d786670b76016c14d4073836a00246b3800b00e621cc54083b314ae0ab62b1856506f101ce03982ad14ae0f7c540835b0ac61594191857511450f7e55182ad883e2a3a0dac103000a158c0da8a81055a0f4e2398a9e855b01fc0048d67036a0ab400585630aca0f4c1bcc323114615d455142ad80b6145428c852114ae129c540837915420a3c1e38d28836b00246b3807f00b60f7c26281b5015616b4336861b0012002c03f815d153e106404b82ad152d13162108a9e87bf2a0400585630aca18741e9c15d00110ece6b3800b000a158c23b835b8ac615945488a59154e32bc1918a3515310ab61be83de827f158c2b288a31136119c44b4009800a15941b180088153233405540099502002c00280a9081204fc1d98009098904fe2048563027e36245538413081e13fc2ee413f8812158c0db8caf055a2a7a054c0a90516002c2b1853d0a6a159420e8421012e) (q (ReplayFast.packedGroup 6 0x43203bc53f0a6a0c341d2807701720bcc12989e881b3110423682f3148d01de19185630aca209c417844109de0bec55340518046002c29f853500220c34002853d09a201444c48a7f147e29f455189dd096213bc43682f1027229ba028c535001614f4268802313fe14fc008830d0aca0c8c0288a4313c62a7469c82f310590146011800b13fe14fc29a8011061a014403b8d00814b1bf41a7870880ef0c8c03b85630aca0364052882681b314d429e84d10aca036452484ef0f9d03662b282f313c227a417f81408173094c52440a5816202e42b38565105e0f544108d03080501de0028565130225e4286899480a30c8c29f8535061a0d6c2208051154d008e00589ff0a7e14d4008830d149e28e44eb8a5d05e6008c1d28d2f0ac6296403b857510bd008e52e853d0a6a294c26883570ae221c2005c9ff0022008c0058069083e34bc05240a986461a4c357834f0d45029629f8535061a159c03a80d5017a02142018a810ac6159419186930d4e1ab4352846d07aa0bcc521400b8a7e14d41868a81001606dc19180a4814f275417689da814b029404b8a96814b158c2b28827027e291c17989e6812f110426240758a7e14d418680050ac615944c0897913120a8c1bc40238a7e14d418680050ace158c4c18a4f14aa28e44eb806301aa0bcc011841f017a021434f869908060f5434b402393ae158c0058a5314b210ec22088528023008c0088a8113fe1184551405189de0b72008c9ff004601440db8d2f153e0514008813e80a3008c5408a97098a11042b185650c3900de002898e804700140918982801f290c1768a72801710840db400582060012004c42107a1001e204840b1b2a29f2002ca8100ea00240028563000e003c6b381c30016158c6578a8f0ac6022c002805b0aca008c2c78161014e00b406c83eb0812106401b8327015500de02d85af0cce16ec4f2824f153d008e101858e801f158c0038009000a003c005c5010015003e03a83550ac6001c65783cf0012003c1b389fb148203241018358801f001c00785630116001429f85350aca163c1018161061a00b41f5841913ca29145518a9f05e615d421d8858801f0024002841b0a3a00b466289fe800f00244778051001e359c04b82030a162a5c028800f1ace025c2b18565010e00140b080e301b200b40158075014e080c00488ef01ba0ed4003805b0106008c10a80aa804700244778d6700ce016c2d786670b76008c27782a10e9d008e2d5866b0b2e019c02d89cd152a00dc0388245155213041de400f800e014403a8009000a158c082800f0406008c0cd800b06ee2782011c07500a2001c082800f014e080c011841506cd008e028810500ea001c00780870406029c2b18565000a058401580d9014a14fc29a830d004602a410ac40f154502a63a582610106158c2b28087000a058406c8cfd02c6029c101805b015616ac2d7866b0cce16842cb85bb0a4202a410a8d830122268403882711aad0856041805b015616bc33385db0b5619ac2f485a104c20024477822d0552338427d85a30cde08541ea800303960bcc04a89d304e22662054c05b13b211c451d402387760a2c180400f80120014502809713e627f44fd89ef0106103c0078d2f0015003e11680c901120024477805b0aca02ac2d585af0cd6199c2cb85db001e273c17980a9041e13ec0e483d2801f08b40648009001e038468789b4801f01a4044800900b61e5c03889ed006600ec0e9803106fe27e2003c05100ea002447780231ace025c10180a70a160ed40078563000a001c23b400f812e158c2b28087000a058406c8203074a16d400488ef00b60a6c04180ab0b5e199c2dd82ff06a613bc007810886a7016c1278a5885ff13fc4f4429b80b629544f18a99010210ec2d940dd94ca292c2778a6c80470024011800b000e0eca011c07500a204142c785630aca021c002816101b200ac10180a7014a11cc028810500ea163c0438203014e158c2b2800502c200ac06c80a5074a16d402d82ff015616bc33385bb07be014403a81050b1e080c17f85630aca021c002816101b214fc29a830d014e0e942da802301ba1d2c130829a85ff14d41d2853d09a2020c54e89e3153234e421d86c4853708b41d285350a7a134402d83d919c2337c25888ab069602a206eca651af6276414d80831a8d008e2c780870406029c2b18565000a058401580d9014a0e942da805b01ba0d4c1808a650102073c69c8022814b159412f858a80a301d405283d100ea029402882ff0406029c1aa85190a2a14ac26984bd0fbe29041d9835986b2278217fc00905fe27ea028c0a500ea0f44052858f040601d429f8535061a014220aca4306b2278a1d9c009000a158c239800a814f001406380c90f5e029a06ec37d0816020c1aa85630aca021c002816101b2080c02d80ab0b5616b42d7866b0cda199c2cb85870b76176c06e83b307bf27546a281088767158c2b28087000a058407180d90406016c0e78013006e26fc4d9822d05e6339206ec5630aca021c002816101c6292c4de8d0f147101462b18565010e00140b0801f0056080c28c80bd04be129c05f847306aa0024005805114ca290c4f18a99045a10ec179875e80a3016c041840b14ae29140288a66814b01d4004800500b6158c2b280b501721024210841f0766002c2c7820302c2) (ReplayFast.packedGroup 6 0x8c059800b001e14fc29a856500d606c418680cf04b6025c13880dd1412283450f89d1140e0bcc11289bb01b10376130853f0a6a0c341ad8355032e01fc06e836f019633ac1eb8105021a275402e851f05550436675805f0556338427e8225108e0bcc4e94105949228dc02f822519c1037629f8535061a28ec5368d7b06e60362067c53f0a6a0c341aa8565019e03745048a0b143e2744179810c81bb0d6c0cb807f06de032c67583d705fe017405585b10cb2182406e84ef020a28e206ec19714922974179859a819f159406e8d690f9d01ae005800500d606e44c240b78ac6159443e8885088213bc55340238016003c1aa819700fe158c0118a4314ca285c02f836f0196033c08c8a99012e11cc20480b68233285c54e819700fe158c2b28d890aea02ac47088890b56050c33585cf0375033e5328a1706de2a742b28a550646221444484fd0a4e221a011c00b0046299c0358097019e2862082c2f301b315c442340cf86aa2914065836f032e01fc14b840f016f017c044856504b609841388ce1044a28c2035c00f00d600142b1899512fa0a8c4c8836f0aea2382035c06b153d025e04485690aca341412d406b8a7e14d40db40238016003c011806b00ea018c04b8085019a02f420e8a57064602da04bc00b001e15a40118567030a025c035856308ee0c8c20e80b782322a3a04bc3551472282c4d1805f06de059c0df80778af21c8203ac0050aca26544c1897d09de0c8c235406b8016003c52b817b00e60d540828051148d008e525825314d9003e007806b152d003e2b4800b001e02242b2825b04be074c1418023019e072401083550a7e14d405d81a30a320c3425380751a06069c0d1800513020a8c4c8897f12f2017c2d1821101be0bcc303406b8ad2002c00780890aca096c12f81d30506008c067802106aa065c03f806b017a108420f8d25028a01dc0998097027d01de2b2808904be074c12d8261000a2604151868712fe0a9c0da8cde8047003c2b2808904be074c12d826100160d540cb807f0046290c5328a2f142e017c112836f019601ac67040238016003c044856504be074c0e480210032008c057807500f200144c0897d11ea25fc02f836f145501d60108019000a01e44c240238ad202242b2825b04be074c14181c9004209841aa819700fe00140358075084202f40668023130901d61aa819700fe299c01180cd017a107c6928a4500fe065c1aa811d0b5e199c2ed853f0a6a01d4186835b088203645198225041d01d603f819706aa04742d786670bb616ac33585e900ea129c288851b00ee1104090813e80ef286c51980cb044a35d203ac21704220bb41128121144d008e002898112fa23d44bf805f06de3382007c197001614fc29a800f0176146425380751486295403b81a3034e0c344f18023153101de002898d015e02dc50b8d03030501d600780af016e01dc0d181a70296084c6818074842702bc05b80051a06260a0a5c00b042a052c03a4077801e02bc05b800b0a7e14d410981b1061a01dc52b83231a0600142b28981130a25f44bc836f05e6207203bc53f0a6a003c05b80af042606c403b4213801601cc05ccd0302f5003e00580050a7e14d42b280b9131a299452a8323042604cc1828a73001e0da440e421394aa0c8c5328563142e0dbc17c85630aca21f444482131531060e52a8a650ad215940c14145800a26140a28a68842b2964220813f000a34f20dfc19700fe158c52589a31416059c062836f037e1c7438a85d507ae1aea0dcc53f0a6a29a40dbc441027e0d6c090830c82f715a42b3856504fe06140db8323037208542208a1b02f626ba10ac5630aca21f43e2836f04ca26720dcc5630aca28344d28a6902ce110438641b78ac6292c4d18a0b14b2059c1b784410e2901ce00285630aca260c4c2897d05460c8c03940b98ac600dc05c81b705f2051452341b7817228e4191800b1476158c2b28a0906de21f422082f9148d02e601b856301720be40a28a9e829715a42b1856504fe295c191814b14ce2a7c13284410f89052e4d78145888204cc09fc53f0a6a0c141ad40b9801600dc1aa856301720be4082c0cd00be065c03f8a570646073c08e85ad0cda17042f1824d04c233fc08281630296051c06f846c823b299c50c8a9f01963602082c0cd023902e62b4800b0ace158c201818505f202e203bc30d00ed02e62b4827f0ac6159452b8323153e11043868893113621f43e2808f03722672005c9ff00162a02028c4410559002e0058a9680470bcc06f829300be158c2b28323039e209c418821708d202e42ef400b801600142b485670a7e14d409f830d028a35b4201835b020a069c0c2802300a227544c082ef027228f2011c35b0282050c01141458a7e14d409f830d00ee295c1918a45000a051417982ed12f204e44ed41458ace05041ff8053193200da03bc5670806295c1918077028104fe00580af016e02cc2b2813f04be006403c8036827f002c52b8323027e06c454f413f888204fa0a0c5630aca20bc41383d5104104361918506820b110454f400b8aca002c044825f006e0354081c021003201e203bca4500a30bcc4f240238aca1c1c37e834d0dfd004669580948017004400589ff00460144540853f0a6a0c342b18565064601dc52189e3153a0bcc418857506ee2a6205cc63d0b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x6745ef42a38336065c0cf8ba0833306640cb8bba819f00f402e80c301ea033c2fe85a081eb05ac0484043808603d2150c09104ae06f214dc0ed058202aa06ac0d5052f013464b428b84f215b212fc38b0712151a12ec2bf05c103d60f080f484b30d8c1b2834104b1096e1b28259858e32aa070c0e101b9095e69b85d084a7087c1d042519a9a06f2127c2bb0649093601a8070849700bc0ff40138212329c009422386fe0e7a110c37f074106d60da8160843f0e141c18546843b0c0c29d830a843706646784217818634b2040c0811abd08562068d0a80fb01f46b140cf831e033a0d7c07d035d01c602d8070828f01fc0a3409580fa02520a4c07f0291084e03083b0812301f4048421180c20eba107c061076d042602e810882170174085409380fa024a101c6690cc5076e33486428387199c2db41c18cd617820aec66b02b906fe30585f68373182c2e641b78c7e18e20dac63f0c69068e31f8630834318fc31241878c7e172a0c1c65d0ca9060632e864c82ff1974311417b8cba18620bbc65d0c89057e338815e82e719c432841718ce2192a0b0c6650a65057e32f853280271634009415d8b06004a033c0670435056e04583e482b3022c1f4414d80ce087a0a5c0670439051603382208283022412f413f81120962090c08904ad0476044825c8233159419a41138ac61142086c56308a5041e2b18454820b158c22740dd80ca044a051c0850145028604280a081b3159419d40d78aca0cda05cc565066502de043815a8157021c0ac40a78ac6115a034c0690779025e03483be80f301a41dc4075870e3282039c04b193100160028986804700144c44011830215ac0bf400980d20f02003c0050ad214fc29a8565001204f410180b700220c1c0ed8007131a29fc5328a7313c62a6c0318369103a008c6b38a550496029c03a827e804714fc29a80090406004418380b7000e278c5328a7f14e60da404b8a42800f002409e853f0a6a080c008830703b602dc04380050ac615940418073034205cc67e816102c605c4015801f00f235644c48a61134e270c02e80d3018a00f40558d67149e13bc1328aa30122008c00385a5017a088c53e86670842129c3088d0b150502ae03c8a3f002201e453780b714c208ac004813d1ab20bc42b18073034205cc29f853504060c1c0ed80ab0ec20f543ae40a78aca1ef43dd834d0f8101e60048203002201cc0d0853f0a6a0c1c05385630aca021c0b0801f00f1029e004813d0a7e14d41018011060e076c03981a102e6159c05384030171025e178822b0eb501ce00480b7002201cc04b40798056086a039c00901b2018c03980af00f102ae2b3840280e7002406c8063010e15a42b385630aca33f40b080e300e6062204bc53f0a6a080c1838087000a26244c28979130e0a241b482ef01561d6c68f822b1301004604b8005020a001406b80b70022359c0e18009027202ae0418203000a261447a897912fa01740cd836f01ba25dc06d810d035a264420680ab0b5616bc33586670b9e16ec0e0810702120bac231835a821b0014101897900ba020c2b18cfd02c606ec2ea86590b6202ac204840d08ee264206ec005130626142b4817701c625d413f8cc504ca06b43eb8573132100460028105000a004406bc1391319004600482030a7e14d418680b702720d6c09e81db07ae020c1aa82030022021c00285630aca26044c288f512f225f4179819b06de02ac2d585af0cd6199c2e785bb019e25dc0718d4902bd033e06d8106816f02dc0338009010e00142b1856501ba068406b8161002e01e44c740b780120374101853f0a6a0c3454081a102e604f40ed8203016e029c09e81db0ace100c54b80b9819e0d6a053c0b9014d02de099835b000a159c4c0898d12f20bcc1ea8403016d041609c898881bb002401b8c9901b3012404385690ace158c2b287fa819f0f5405b40b985de0bcc51e40b7819e20d2008c05d00be2752004c9ff001204d401b400980122a02005c94d0af6235a004c0110016359c03380050012263450b818300eb011c039c0cd00f101460e881fc8013002c00880091ace01cc52b832300ea01444c98563015e02c4239405194ae01441918a6914360dbc05b40758ace158c2b28049008e061c0268997080a1c3438783d50e1501ce00580110012359c03383d10162108405c40099ace00144c28073001201d2008ca81152e0044005815d04a62a8a035c0d5056900465408a97001601ac0118d67137200dc06a82b102ba0c8c0828011143203540338d0301b90046191828f04c203640cb80ab0b5a19b42e085e304a2357c0068003039a05341ea8011146209dc4d64105804610842b2805d00c219cc4f081b10a05037606189ac81b3102c547406b95022a5c0058d67006e04e42b1856514322a7c52b8a7508820c8c1b5887c8047107c6ca400b93fe002c540400f80c6012c03c400b801e002c01185270a7e14d4551806b01b20c141b8810501ba2912082c565110e23fc1a8884481bb33ac27e8a7505da211a06cc097004501ae29f8535147601ac1828a5f05da0db406c40cf82820d344274097826600da035c00502662612011c00f00160d540cb807f0a7e14d42b28023016601ac5218a65153a285c02f836f0196046454c81b1061a278c67582f3103a211c191850909fa295451282aa80d7) (q (ReplayFast.packedGroup 6 0x1164648801e87c70ccc2bd858112c10cce479857911c509ce19984f4803f16a400f827307770eec465857711910eee2bd857f1265061e0c384f68653093c2bd8581125d093e4638579119506d61d684b2803f007c2d485b508b2044c2a0853908460f841f1856304920f3c2d5832904e614542d6814103a6128c1c8807909a209842b683bb0af615dc45e888711a6093c47b82bb0ae606d21ddc5bb0b7a15fc47c83bb193916f6458897107770aec65c847f0a9e0eea2ddc8d50afe252227bc47f0a0a13da2d6c24904c215b42dd857f0af622c44a4896d057616b423e897109ea153c0c345bb8b7615dc44388d311e20aec2a5847d0406194c27a45bb91e6327446a847d057613d42d6865311f2153c10145b38b6615fc2c085ba8b6716cc2bc857711d116ce47f857d11d516c646a8579119d0ca60b6827388b20f841f185630ada09b4139832885d716dc40a857b0fe9093e443824f05d632e22d7c397197116ae2d485aa8b5b01e426845ab88b20f841f185630ada09cc13683290b5615ec4b945ab92f623ea144c289066315ec42b42898512239a194c5af080e16cc1d042f986220ed2144c57911f9061e101865282db05b42bb857f0ffd05b640d857b0ff9007e1988289027a11641f0856301160f3c2d485ad0b66007c2d885ab0ada09b419485af049216fc2e082a70c02180c30285f10306061c0b682f90b7905b615d8733125a259c47480f3069a0b5c0b6837517151706452857b10fd16fe4b2857b11cd0ca63f687f5102209241e78815069a0ca4301818305f216bc40945ab8b6616aa2dec57f11d516ee4b3857b11d116e607984370b9205b2146c28d086d0cc62d485b3066116de2c085790ffd16d60eb81408b6700640a045ad815e050401580aa866311641f085630b5a15b413683308b63038c0804331866216be293852b09ca14622d6c2890b57116420383e3074116a622c84cb8ac60aaa144c45905110cc628a84ca803f0cc40d5801f01791676219830f0a620b5a265c5790afa160429388fe8513158c139856c84a3031c128400185120002150c0c305410fae1ca83ea833f017c0cf4215878e132a07ac03d01e90206147808080fb018410a4035806a01f2086c45b02190cde1a2833688ef117423b41af818206ba25dc2c10b390f9625d852086a70d0c1f240cd81f60d4a023c047019904360a8810c8b4f054408985451955169605885a3827e00bc0ad459d867a02e22cdc02b002e07fa2cbc1d10299163e2a184cc8b1b0154080458b87320db22c3c5590902131a2c1c399072e1e02244c489006115c60eb813e86170d0c1854535863e1582299c5330a6a1bac0f386f08a6b07840f186f88a671b7c37381e90dc1148629b853d0a8207660ec814a8a3f014c050450d845a0a1c65f4359884e10c2065c18f01960d62285c1f9094506ee0b580c3037514260ce843b0211141e64183c91911094612880708a07120424f428d8c6606fc16d41cd851a0732280c3b7092d13fe1468d2086bf0d7c58b44fb84a21e5a267c2271819132e1e18b20898b1204250446b88d62c0210bc07f042d12f62678537099512561e28c6685170ff41454477813e101a0dac47f036911ce0d18cb888e30c7c0ff446d88da1b442c086bc88db15e42bd86b288d708945874461845e2b9222bcbe715ba08d45fc445584d60ac2229c45b0ad9114617980ce889f2ff411a8aea888f08a411f8afc887b2cbc6238227182d0c2e0f9830b05c1105624084cc836b153c0da843c86d3050409f82c7028f0cfc08c4091883e0022006c0b10a31000e0ec806680030c8c1328003028e000400683688007171c2e285e70b4e02040018090881f0d046474369850a0da2202c38f0a8d03360668c968807106c1c7815a87ff0e5c1f8c47d091d0d4e18c8352834b06942ff43eb89ae11ec24783f10343068432343278942127c02c832687d311f424883250c910f96042808907bf07cc14043d9989e2d841328c5687af15542b043d598c62eec1788c3887a7009c03343c1872632121dfc161077b068c21843bb834605821dccb7516de059c59943a3874617d21dbc1770be50ed615c82d687670ecc0f081e90cfd0ece33b81e30d1d0ec623e8490875f0f5427a40dd837e18ca012c025016603721c5c177091d0e261c5838916ee05a45a3438b87162f2a1d1c1a308650e760b5816516850e2e5b8816b16810e260b2816716690e160eb814a85271e443c583950f05072e02f81cb02b9067e149819f0b090de607e82e8866306ac19880aa86ef107c04b437184d6074c08e436f86de2c3c1188c2486df090c115824116010db623e849486d70164129436984ca02442d48cee812717142d3809286cf065406f814686b703b4661435980ba16ca1abc059006107360e6826719dd0d562ac8546820702c4081814a835306a407480dc86a70afc1a282e286771094219433781f60b8a19ac55709d61582199c1db0ca50cae1ce801b07450c9e1c0839e864b06fc16a430b8a86128a181c4eb093d0c061608caa85ff1504250849f00b20e0c1cf42fb857e0b9217cc4fd09e50bae316860085bb116c0a88112855b1214241803085570cfc2b6416f81e605ba153c2bb0655095e23e84f48383109c22340838106103c0e041bb8376095c04842a380a6028a0ccc2a3032a0662151c2a3173e) (ReplayFast.packedGroup 6 0x11641f0815103b6044c2a085451966046425183f9027e061404c802103490e8e2ac830886770db417580f307460cec2bc84eb0b620fcc212854b107a10cc15c86290c66057c0df848a86770e8c17580f309d616c41f984250676211c31981a30572154c0df816109170b64225c47903be12821d1c2eb0af61604079894307e610941d184f4880b0e8c1da43f3863a0cd21b6c08f08b20db41f9807786e601dc38b43738af60dca0b9c47d09a613a4248872f0c8205cc24743f38aca0d042b64099813207140c2436d85120a9c04782eb08b20f8c1f9836d080a07a4079841705b20ae4423857910790db62bd85810fc607a42c0857b01e60db427a43f388fa03cc1e783f3080a07a42ab84230be605dc0c1844b092111362bc88b688470b6c16c830f0a621584269843304da124220bc5f503460cec2d844058aca0c842b68c9d0af21f421f9c57b0b021f8c0f487a5062e0b6c1b6c5f302ee0db41cb8910877713a42b0432d89d20be618e856085af0ae418882d4840b17c417c408f8652122c0ed808f040a168c39f4205854e1694153848b03b6023c10282d7079e0cb41dd857b0e3211f40f483990806162c0ad8641005e006c1c081730402304c2b784f087771c841b9c5810e690cb6393857b0e250b5e37a857b0dd9081637d857b0ded076e22d83410b4d06e620d817e811f023c14441a1871a1012047c2a70b4a023a0bfc4eb0a4505be2728429097a161c667408f83b603cc24583bb054e0f3c0dc816f0af205fc2b5844d01ae32ac1a482b70a76150c163832d011e0684430854d06e60b5c2f985ed030617e424782f512ba081427484cc86e70c4c3cf432d8af2132c426850b08fa15342f6815f084a246a0bfc1db02de06e41e780f302c605fc04781a107c505fe2bd88c303d2105c1538565080615b40ad802f00360e34080820102262e04196857316f905be0dc83cf054e122c0ed80f302de15ac2268cab056e0b1c1b9808f034221ac21182d70be605fc1f9442386261ea21b9c9270b3617d40d1833b123905be0dc83cf03b60dcc04781a102de0e4c48a4373918a160449141b9854e122c0ed80f30b5206e42b5844d19560adc16383730af21f843df842305ae17cc0bb858b086f079c3a4442386261d221b9c7e50f820e641b983f585ae10dc2fa437386261d420dcc2a703b616a40798163037215ec3e98399082e0a9c2b284030ada056c00d838d070204040898b95065a15cc5c741b9882e0a9c2d480f302c615943f2856d07321f5c201815b00360e341c08101022604f41968b8f06e616e20b7c0f307ea1884313862d037210d40b78423027a044a2d4c7dd0af61f2a0d0c1e9073206820edc2a703b61696181840302b50c0e017801b0605100e0588402891f11fc28284f083b70a9c1e785a508fa16a41cc85ad011e0fd4310861f03b605cc24745ad8f7215ec3da45a9900615ec3f845a58fee15ec40b448f891e112e22584f08b4715e4398459d8e6e15e4396450b8b3615e4426850b0fb5166e3ee884f0a1707a415c82d8899724842bc892689170a9c2d285a308070ac42594303871e0e0428542a7867e15942d482a7080615b422680d71956150c16682c706ca02bc05d815b00360e040518281060607fa225c4f909a6148a21bc1a3086d06862c581a107e9100e19485a9054e0cfc2b2856d08961134201828904920f3c17583e304ae194c31684cb09161cd42bd871689170f3c12483e304ae194c31685f101e6122c27485550b3a1582245c0f3079e09241f182570ca617c412a848b06d213d441e83b506261dd227ac57b05f221a21b4c255058e0da41ae85aa89170e3c24544cb8b0215e439088c501e60e6421b440389d614ac13584a10806148a214c48109ca128220bc42d02ae044a1fbc4e90b590eee1c3841702b50a9e22d84ca803f007c0ee83f709d6140c29181438836146200fc01f0b52050c19f81dd07f60a042cd82a682870cfc05c854303ba0fec1fb82810606050a155c4590ad90a9e12d80bb0356143c65a847684b702dc12d41438172035c166814303fd080e2c085790d7d07762b282aa82db02ec1b24143802e006c05b80bb0a1d007e00f8143038216cc2da82a6828707741dd81dd085209241e7816d040615fc2bb88e10e42050c4444203840615ec44388df02861c7a101c74112b6050c45841dd88520774194820309a609241e784f387c60bac144847d04ae09cc32981db0922079c221c7850b021dca214c3290b6609241758289067e15941e7856d07ee10a42bd8581129a1cd421380f3086618bc0c1825709ea0f8c23c8302885316c4212842911d61c5c46b844301e610ca214c5790e4223840798428888718bc31481830c6e13cc2b7844288ef006c0ff42a78282006401783a108ed070622e83470aca15b20c3c47f0a92061a0a1c143038232f415342038406148a136c1a30c8d080e20d820283bb050400c802f03ba074c28784a30162106c1fb8c970a4e09b401b856c8b770e3c1c0849e8b6b13ac27bc14103ba074c2504203828200bc28741b7884e11fc2a484f70ca6195c10181b7056e16d40e04429885232ec19d45b5827a051a281c4e70a0516b62aa84c68b5715942a381470aae0d92268c31706221d9a1ffc5650aaa13442a382c700cd09ce23e827307fd1456234893c8967106c293401f8ac6))) (q (ReplayFast.packedGroup 6 0x183c6938d0d0b0a0d9c061816915ba04a455e410981162cb41be840b0052005410983c307422c8a03ec4a7011600a400a8411087601f4084820f06f60e8458f4109810e022c56880df0c26329c284407d894e021c569819501be10ec084807c8603134c17c4289802a009c0ff8089010e0d3435b868d0cf6079c565832315c5073e0448087067e035a0e6c089010e0cf418040818512134c2aa8561063a129c013806715f2005421c8089160a08a404085d909fd02060448b05039e021c5678085156a02cc13381cd01020c841af428985120c6c26c84d70cf90c6e2d58015004e19fc0a58af904520834574869b063607fa2d5c4d30ac202d401385570a320534238cb2b095a2be221cc47115d10a2634086d509c21b0a12ac4391745055e19f815704aa095a0abc03102ae0a22051c28101a2028a0d7cd4b035d16a63aa880d03c61eda125c05904960e820dbc1b70fc207843cf45958b2a193a1c6c551071912466188bb505e6319217ac1e706260ae41f442c385860b820d9c1ad03650af610682bd05e911ae248846b15dd1246248822d044e301a248cc0104723092010c02f004e008400c834104ad0e062488381000d0f4e2d483d302d22f222d4c16b07a514e662f84af1851091e29c82468b4f23e4441835110810f4e5a28165167d02f61e980bc80e300e403845a5973610ec5cb45a3887e02da038c23900e116762ce8c2b05e6317a2cec2f105de30ca2cdc04b093e07fa2c5c31506261fd22bac48109ce12820ebc1d700cd15ce0c5851687cb0f9466584a2876b03cc1da456f858a00c407b82e289730c6c2b044538ac6114a032c065051203a40184419883212e41898317108d12e63ff83150fd50846205837d04210bde59d8aab046a2ce20afc4b902be0bda2a6c62b0c2d10e62af8ba482bf10e40af41098c26329c084454b878a321a299c2ef05da2eaa28ec2bb02bd142e0ff81fd09670d0c15f8818860b0d14182410788b6041a07ac0c301e9086e19e84b280ff01fc10d44fb818e13ea13ec04704f914161a1856c873f015c1cf45018a32148a17ec2fd0a8d0006062800082b3056400344f9890a07b425044f58062053c14444f3878e00d2278c141050109a60438089195507166258c0304d22d6a0c4c34501f607140c441b383660462272c34f069a1eea268c0ad0561132e02c849e896b003415844b385820b8a244c0d10911124628e8006891f0d3440f448b8ece1dc41a5877e886f10dc2f2875a885f10bc63742cb8942150c17040f981f200c2162c2c3058a00c2164c2c905951226006852685970b2c018445d959210ec5944437869e0d443b4442f98e615d4630442388620d64212893486df2c5462b822d18610c1607d82e8848f15141824243869a0d3c412423390f20d4441b40e786de091c121823315e5039607280e70a8d069e0d384748807100c61082351611106e2ab82f888331d5c268877e882f0aec15c8828881f157c6334403845e091457a41518a020b52083c151020d0ffe1bf806887f310943c943f78af61f621f8c48709110fae01781fc877715541dd43e181ba10d20b0c553057205821e7c85b069e25321e0c4d307ad0cb62aa832c877b155c18d83ba8763141430a438f85ae0edc1d8438d841a12d20d0c41b0342143a1b9c02f085d0db6136849686d323042bd892286230c443ba43558a9e10941df433b816211d2197c53b0ac10c0e1b28118859f0064017839e859b12041aa42a7883211d212bc25701710a2608c80d70112095a139c0870112035a12bc2cd059e00c2102c57f1079070627383d68373133426480a1883e01e2027c04f014106de0f48436834b08b458941878902139424f401f803e0ca20bcc565058e155c2a3417387e20ef4323408f83d2079c3a1401f811e007c10281b703720f9a00fc08f003e061c0bc81730b4609640d24173995e0f3c39f825907ce056420d838f07ee05ca0bcc08f003e32bc1e781dd04ae0f9c0ac841b071e0e041fb817302f2070412d8c8508d2119449f425b87320e5c48041c192be24944898465078105e64a7891f12a60fac485417392d624a44b783eb122d007e0c3808f079e05e412c801f06e608142ce847d02e613e427886530c5a07042bc871682e7167423e852309a614cc2488647034607042bc817283831cac3928427072e10c20bcc08f079e0f9c0ac80bb083600bc00d817f03fe100c29184d3067e077422f84f304920a040bc81c084b31594207425788ba007a0e0c25901ad06de0e0801e830f0a240c3808f036e081618184030a1d06de0c382eb01e606dc2bd857907c61f4423e81e9082e0b6421182b90aae20f20dbc18705d6023c0b184030a1e00bc016801b0402040407983e3036e07a45bf41b78fae16043f141a588060f9a0c3c2eb02c6023c65783cf067e007c1f381590176106c259802f005a006c1c6838f0702148c05b8101034a134c124826b094608142bd85ab07fe0adc19781b704e622d445c8425030d06de46c81b711d908160b183e702b200b419f80bb034a092426980b707020e3c1c6802f083603cc65783cf06d20ffc12d825704e6194c4258205117d096e493894512d224541d683931725076e20d8522834b02dc12d80d6830b0ae42a8815e827f11fc28281b4811f023c194409985720b52047c08f054e0db419d80770682) (q (ReplayFast.packedGroup 6 0x16745db82ed17510aee597854b19110a1623d84e1097d098e24281d1094106de15d85ef0f36112c3304169836e16a20b2c16502d2059c5bc4165966e05945a4400182ce000208bcbf716d2033c5cc40c596be031462a40ad978e2fe45b580cf1735018e1318b4e80a3012c0e88c9700ce02c466580510012130c1428559015a012c031848707a20afc08b82df09aa03f4683825e87a3127c28540518096325c028807301620f42028c04b192e332c03180ad03a2019c028812f09ce142a272c0b3039a0d8a26fc33f017113562ac8307857e0c6418344c78ac6151c215c42d085600c2243c04b03fe12042cd40518ab207442c384c700a207fc243834301f913361a182e2898b163408084a2897f05dc0bd818109260f3411384b689730ff4151445d88ba2cc2004c009098200bc0a543219092218c1d68854814b0294190871088c311ec0f38460891f1194231890688e3064c0ce8ba485fb0bc45de42c985920bf208fc11f17d911ae13a852a88c31364249437d833222421afc0d3001d088602c849d04410296052832186421c841a886fe849b03041264321869a0d2c38342d985760df206ec0dd05b1071e190835e832f071c09d4001832e0002227c0850b3111361a084f4888f240c4868467121110f629b85430a7a0f0a21cc4e10aa60eb423d820d096d0af62a882bc871716bc1c5862e881b13741068c4481fb0c642b780fd1981102e1a0845281d703ac168440389d612821fbc1d906110fa61fb87c88483090457e415185760542149c4bf028909961f482930f190236046826503890e4e12f807884a3063c128429385260fa41c9878684a7015c12943e98b060a4a146c0f305190f4e1a58351117d016e02d850c871b0af42ca838c8787097c03443b3848620e20a4c14909aa136c3c341498f12137c3d3409383ce0ecc16d40418082030c0b38093029107f6015801703f90f0621e8447089d0ee65ff823515d90ede15f831901fa0b921d9c3b709250c8e6328c4f06462f721bec1e707d10b766528cc6854f24dc233894a820f0d0416e810703660a9a142c37f00f1056e14282630551044e287815b08b2044a06cc1470ae20362038c0c900e1040e1a18cc080131304081800886af087c1ab436f87a60ee21b3c5a7115a0d2c438435f90d623cc1a588a686430c8441f835111010c861a7834d10550c6e2d3834f069a20b2180c3010f7a1f0c1a887d6860313943e0834b0f8d0be641e835110fd08be19f822e851f05ac01a428981b61622085c18f0215040602b8100848b0c3c29983d4845f0ce40d580b881cf039c201836e84271eb42bd8778842308445f0823515ad084611f822915b107a61a6834f105103b610080818b0215e43bf407d81da02aa03dc46b00fa020403d81e884031dd42bd87a483d311ac03e808115c906661a7848e817b214444a834b119502a644c885906962352045c753011e1dda03ec46b047608fc1148af280f708bc5704029805222fc2c08910805315ec2264027803200bc1d0402586320bea00ac0b5005201e400a401d89a60f1c283401580fa00542ab8300802b005433d857b0d05005600e80b3016a02b405e8015004e0d9401281cd039e0ac40fc8080804b02cc05a8475048a08d400e80b3016a02b405e808b004e021c2698201004a029c646851900f602a461384ab184502a605680b503d101ee36e86c708ce1b3a012c01d016602d405680bd046a08041b2808b0112021c0128bcf183a306c22086a70d620d2c34c4025803a02cc05a80ad017a08d41008025010e0d940cc805b0116021403d80a917aa2f4c59e8b9d17a210341e380c108760a3c2c98210815302cc1b28235003a02d405680bd011602a461a8c3308820f1c360420181660d940448087183e30e40548bd6810308d4122823f17f501f626982010a5601f41008081016a144c013814b04261a0436d86b9054a2c32109c28904262c0a144c4ad09563102109c4af1655083e0448087058e0ce2100c10900fa02d42698500821302b415a407d80fa1564180407d80fa134c08480b50166007405680bd0aaa1052084c109016a02b426981e98a020ad2084c10901660d92084c07d0102134c0f4819502121ae20f4c07d010202d426981950a32042429281e8821302d428c8027029a042423841e9816a146436d86dd0d3a1b6427e834f163904262578108832b12042aa84cd199e1312094c53b0b1d01f603e8081815a005464b407d825201f4059819501021b7435583630d720d342ab8015004e134c25c814b0d0207fc57b822915cd02060ca812900fa020426984af03d2136405980270aae0d8c25c814b0d0619e41448af683d302cc01386d70d520d8c35b834d02962bda0cac12900fa020400a8089004e021c0e682c7067208040ca84af03d21a241d9814b15c107a604084af002a009c100807d09b2009c0a586770cea07a45704195802a009c0e68089010e0b1c19c8201015a1b54348868b03d2052c34082b108c22b82094c07d0102042425786dd0af61ae2084c0b50a32009c0a6808b15f602240848b0309561b62084caf109de2c0a03ec0b300fa04242ac8364821301f405984d305f20d9203ec08107820494084807d1589042605a80b308e901f61e08b190336129c030808b010a01ec044808700fa2cb455b8ad5160e102c191828f0212) (ReplayFast.packedGroup 6 0x14aa060c36102da0cfc28c826901810b7e0d682518696258a0dac54f09ba06d2117c1c300821d8c1888754838701042c5883d062e1fa20dec30f05bd031e18f8304818308bc29240438086031c0608b4a8087010c5fc8b6b178e30640b5818f09f6052c624404388e2112421d80db16ce2fd460a816b037a094415085d30386010a224cb3b04aa2e9c0b584fb02962eb2223c4cb094108a61148aae887b2d445ac8227157110de21e84a2800331945ee8bef189e315c0008b6085070a0c3b343d1844e0f42206c30f0ac10fde0208579108d0d9e05d80b1016a135415a435f98fa31d41e38b18850715e43b1427b867a11541fb42238a0615d40ca8059044506b629c8c6481e302cc0d680f1006109c6295807309410256130809484c7098c03340f981f2100a04dcb83157e089c5c440378a7a026c24f8271008e00da138c569006e0354684409b8ace026c13d849d04e2101a13dc5690a7a128c1418036813714f42b4809b094609ec06a80368137159c24e84070136003c01b413383460d9a093c35f024e04cc17443f7858206aa078c5410a8603c217ec55f17850bb624882ed05f90fae21f846e876f1124237421d803600dc2b28047192e02c46688380837312042738555199e06e20f6c3b7192d05a627f88b4811705a404541e1824608720eac1f503da00c2075c1d501d5023e27585008117023c04587f703c21f4a029c05900a613c21f4c0910a450f3e472857911f10ece00e8028873b136423d84b6872b02bc15a438b886e122a1b6c5810efd075e0eb81aa85bb0ecc63f428598722c6c11a8c7e82cb0594052426d82fe12d4295425d812e0ddc1e7423d868607cc12e416582ca2f340b2839d16e5078e20686e8822f045c5e24041861e010419a85b2808301041f14103887a0ffc24f40ff8f6615ec3be404180820c3c07f8103068608642d98557065a046c15f83ea825723ac18b87a481ff155c18785b3065a1584269812b01fe078c11e8801062e22da11ec397047a2024407804f8b5e0eb42a7804e847b0e5c18b88e5119e08de230826d0b5d078e3d0879507161e1207fc0ff0f1d04ae014832901020bac18785570ac2134c18b848f03ce0db207fc805062e231a020c0410836134c24a846300520ca41b6857b1285037e2d7804f850a18ba020c30f088e033415f8557091a077c12e8ca505f615a4129812b023604bc183830905ba33e40278d1b0b660cb41fb814b01fe10fc07681e3046e08f41f48ab115b62c2c5608acd072a037c0204447888e0c3c2ab856109a6121423b849580521604194836d091f15e446a448581021e143c7836d0f2911de2318317100220241b6880488c722dc463836d119d111e246808f02d316040b444358afa15e43d9440d8af21b921fcc9410b02234a047c48d011d0fae665830887cf02ec28c40c981922c4a1f0c02f08ed0f5663b84b11875063601680b682ab02cc0aa4041831a01020d9c1b308e90e661cc849681cb039426243b588ea108429343a3868e114a126c0f307c20ed20d7c1af0499091e0548199075a0b9a0a0cc091852089462940a38282028a10cc31904b903e61a285430906121407c411184320e8c123811106c50f3e1ee852687732e1455d822716f90ece1dc823f04522bfa17cc42707f10b0e0a68597058508ce1d6840c83d308cc0f482f886cb0f3c46b435b88b60d6a0d5c0b906ca02e40d58caa86a30ddc291434d871201da1a5c57b11c90a9e6288c1104ce2d8a121c4ad095630ca119c8a511d60d2c43440a981520ecc1a8824310f5076e15383d48147028c13d40bd817a08cc1a6834f1045044e05381db02250a9e153895708c6251a1eac2a712c50e8661f8bbf05e2103a1c0c5670ac6001c1c083e685e701641d04245848a0f545d982f3185d0e861f583a087cf101c1f3437d84be328c1c942bb86fa111c2478910803b007415d442b8a0e31c21e4cc69092a2c4a1cdcc7318da13bc626417182e218a21b6c39706da16ba1c6cc7116260f2463343678a5e10d2141c04701aa0a0a162c2c505c1023e047808b03c61ed218dc4830735073e2a8838c80b7032402d419589ce0652046c29901190196139806482af073c0ab425784e6095a0aac15508550b2e1a182ca845f13d4135822e85cf0c6c1b342a7854e119428a40f981f20b9a1fac0f307e9085613b8528803b007410a8b248a0f2c4c1e38c688607038c18144ff8af6241a06ec2b901b913262bc884887e30fc4264439b8736127a20ac481082a0dfc0dc443387ba14020f7c1ef01f910ae21580a6867702bc19d43d383be1e6a06ec42501e60374219437d888e11942348904833306641be883284a300e4128437d83320f4c43b419986fa0d2c0cc884a86e70dcc45c43ef96be31b41f78c66850309ec14084c781a20ad2236c46d098d10ae236842a859311b416440fd88da03f21f8c46d07e10d5e236835682af11b40ab42ad88da0ab212bc46d04ad13f6236856e889b11b422642c588da0b1227ac46d0b8513562368c9e83ef11b40fb403188da00c2261c5a516d90dce2c0890e81ff00ac1b940f988da03fc07c42cb83e60b2a25fcc4905e62f1a1c5c39708f60e2a108c21117c62b7c1138be8895f320461e84af18f1121e07d821a87a30f44605444b8b3a2eda1e8c4b1181d0bb617782ed17590bf617e8c3a85bf)))) (q (q (ReplayFast.packedGroup 6 0x14dc23c85410aca13ac27c8c93020e113401981f5013a12940ec8069072215b41cf804d07e605d4005818305d60b5c194842306ca18a42138637030a11140f4886883070f04040400b89d612941c882610016160404082dd0772084411481930375002e19484230c5e06040c1819700160da41d78330832f23943ba88b7119e05740da416782ce0fcc0b641678902023a0afc32905d60a340f1414d801e065a092c489054503760f28946806b077c01a83290ff2234442080dd0e35045e2bd813e80b313ac1b3808e806b0bac2bd821d0455008600e839109d60334011802107160d0420581ab056e0ca414182f90aa20efc23f87a28043007402c8c9b09d60334011814502c6045c0cc840b097600840fc8261018211bc10682bb16ae00d457f411789ba013c64d84eb019a0d440a2842b04da049409b813104c2311c1068116803b13ac066802306a2127c29e8543029a15ac05c801d0331008e275835100460d7c221415d84860f52011c4eb06a20514011845b08de0a141af82ba804713ac0118c9104d905362758c91086504865b28b53046a2aca08acaf7187613cc6194111867e1594087c45f0ad903f6431824d0e5d01ee11988bb00f622ca04cc54f057202642f985ed030217e40af40cd80e6035425240cb996e0b3c16840138406004a044c2030511016e101805a810b080c1ed40578406032a020c20303950096101819e802b080c0ae400798ce12746064001800200a2002c1f30949000618c80410002001c1e481ed000a0144097821b198e0782002c2fb025e000400380410791000602b802500ae046c00084b305e5000602b81230632000415f8041000a155c10f400180ae010418c823d021e000419e8015004b046c0124015893a03340fb4001863208f415f804105c608640f78115093a021c0448085002a13942688000819b1394268825080af155c18c82bf060e0c2427280570aca0cf4652821f03a203f202bc30706320afc18484e5019a01046638d1b19e607b409d800500ae094c07b821f029a07dc11e80310a8e044467c81210a3e100c2888c7317b62fb45af8167011a1bcc1d886f4800f07ac15f83870462001c102423183d6006c15f8041063209bc102c55704bd07c60588d07070107ae2d983bd00d1069e21081a6809f013c2d94189815e0cdc243835b0311070e08d821a82e3037c1a182c503d613f206fc34303e20de2027c0df07c60c3c1dd804f062a0f3c02783150b62013c18a824f009e00a421c81710b5d037e0278315046e010418780df077613ac3fc81450fe6040c11987ee81bf013c18a8041061e0eec27581450596097406f857905be239206fc8bf11f208cc46a404f809e0104060404f808208dc06f87eb01be0814020830f10ea211c1dd887109ba013c275853505960514081853710b21f0424f83ad0461013e02080df10a20c3c1028875077621c44358397009e216206fc20500820c3c0e1857910ce0ca441e83bb10c613742a4826710c20e5c42a832101bd099e18783bb008213ac29a82cb028a040c29b83210f7e127c118cc45053a08c462d80d51651070e11b85b703850816020857d040908de11b8313062e0fda11bc2d3045d07a6232846910a906360c685790015063648681e90aaa24ac11b832d09d2024429a8951031a238211bc23712b507a64ab826712a224ec1d6854f0f3a07a4495426792ae1e7411b895b09d6106c0a2885f1276040c11942378afe2382099c343063e04ca0c6c80b0f3a24341cb818d10be0cb44ab8237127506363ce84e103ce0e3c4ac408d838a02341338c04816f33ec05b8017031907b600781ec8407080c35a857b0da5075e16081d6831b095c0c680d684df3324002426381ce0e342214251802a0214044808706460f643424229887a08a45568235169908a611f8228848312741b5422b928e21c449887ad084a0c4c202421d8e7a03cc49841e9872e037a0f2c57b11a106960f2822b034907961208c2c83bb133c58941cf868607cc17041b786360f82099c2c31859024e07981e705b6024c09985f4832b15542ae81030855061e2bb80fe82b30a4c131414d8902148209fc041083104462a281108233158c10e8158818313244254043845e010c048c187085206541bf81b88087094427582eb00860ca4048854f0aa22152048c5c101220d4420b84f9029a03041b081b7023204fc3ca84dd07a906de23c852f0806127c0db81df072217ec3cd82bd0bea11cc3ca413f82321e5426e81ce823310941aa851d072217b41e984a4818317040488763064213741b08c76812321243c28169121e154415e85fb036e1094194404389d6010c252849f03ea120c1a481e904d60cfc12b404380860dfc048817e80870bac275804280f711fc1aa404387220d2406084f9029a07a419f81dd064a100c23c85430652049409c8131026e137c08c83b7027e0b5c188834b0ec6212442a84dd00f60794261845d04de010a1a5c2b9069e0d544a142d790c6258c1a788e4827f0a341a5862f0c6606040df813f10c60b5c472413f86220b5c16a876310ca21a442488550a5a137409f432583d20e441a481df04d6137c15b8329051a0d2c1928632869707a41ac8cb906ca102c39443118eea20f416fc8b70466233a060c4f9029a158429d85370806040c06082df03d20c1626f826b84d6) (q (ReplayFast.packedGroup 6 0x28e18f805500020cf40eb8b1115f20284561408f863e0154000833d03ae023c6208bc118d2028617880a280ab0c7c160833d05c2086c02a80c10002075c0e680a10aaa025c1ff8377016202ec0b681ab001e09ec0708cb101ce098c29481cf01fe052417680a28143159412f83c30726028405d830307e1030619e82c10aca00042af855b05c2086c02a80f701820df40e981aa8183157c10d812f05820cf42b282e10ab6090406080b2818712642a340c181461594160833d061e0b8410d855b048200040eb811b07420c3c10d811b025e03dc2ad833d0002075c06082f10186024457e40c38ab60c3c10d80f7025e046c000856505820cf40eb80c105de0bc461b816d07263102060c2c1067a0c3c170821b00aa00040eb8565158a024406081bd0976074c1be40c1858200042b2816d07262f02051c04f00020a0a011ccb90a9a021c01180a2817302b41eb40b7865a16ca05acc71011e2c4a059cc671626024463440ad89d216ca053c0a718d9005600a85a0814f31bc2208bda810302343b2808110dd0236011808d01fd00a61e6802881470f2c014409d875200a204dc3ab005102661d3802881230f14014406d80da00a2037c06f0051023e1e38028811b1374014408989c200a2043c3ad00510206271802880f710fc67d4065885a063202ec04f05b1004e02e801280c7013c1e84059809e0502029c4d70051013602687e7054a1f52026c29d053e23da021cc8b005100de19f8280806b317462c837517e100ce2bf85b0806311640c6402588ce318a011c4db005100861cb8028803b04bc09a804706dd002e0e2808d00c62d72002c4eb0836002c00283dd09d60244280401786da1e92006c15d095d002e275852a800b002c00b84eb0a56033400684f90902052c0c18004801b005c00684eb0a56126c27b817f09020f9c1b183f30039003600b849b0a7a150c29b800d02fe0684275852b04ee100413a810e801b13ac00b853d0a820e8c01082ab001614ac01181f3093600340bf8033010e00c40a984f5083e03341d9402389f2129402980a28043005c2a0856b004a041400b8481028605fa00bc4eb094211ac1f980170ac60aac010800b09d6127c17f8327196e088c0bf852b00b2029c1f380aa802f008400584eb094207cc24f800504c20fcc13880230ace117c18d83fd06c205fc0ac804d0942005c2aa83e9006a15740ca81990359005e250852b06e205fc0ac856101ca04dc0dc80a101020f9c05b8165002d008e1f9800b0ada0d8401b81188043002c275841b012213ac1388361094213dc295802105ce008a002c4eb0016001425081f300c9001600584eb090213dc03d804306a60d0c0f980f9000a04941ef404389d614dc2b0800b008500c624184f903aa00c402984a480f7002c27584f70a6e158429e807b00870c74021407b89d60d0c002850507fa0f7a005c4eb00f614dc2b0831f001501ee27584a103e6002a032c3f3008501360278081045d00ce08985bb014d003600584eb09f200cc05d80b3004a003423785630ada01340fa850109021554236403389d600cc23a404d836202bc27c84a1094a13c42418053097205f4078402589d600942148501006702ec1b383b4804b13ac235400d801a13ac2a1846b0941007e01e85810375005e090835f07121c041b9820d0229003600f846f067613ac2a184a1093e14ec29f800b001a0a5c00b833501d5005e09d845301c900362758543093e14fc005831d0556032a005c00b001a00942a18016804b0cfc27584f903661074210816f0295007e0d3817e801b13ac19f800b001a009428080b5003d009609484bd084206ca00fc00b067613ac28080bb09a9003619f84eb083a06cc29d8543093e1054081400b89d6002c24f8017001a155420a400d8016005c275849f072212840ef8447003e0cfc27c8261020600340198273009a06dc13582710a5602e406b8c9b056e14ec0d48561081a04c409b806500f60084088815f02aa13d42048c47041a082c06080ad08e2023c012812117222fcc0618088811f095417e8b6d05ee0eb40b58702804b02b40128abf1572033c56f402588e201bc01280890bd62dec261810a80f7326c01a810d0046076c25f80ac80cb326c00f8065042600d40b1810d0046076c22b807b011e2d5c2798afe811f08d455b8ac708a22af203dcc43046a2c9a032cc9b03be00840af84dd02d20304106807b00ca2f945c38af9051e2d52032c4ab095202642bd8355100d013619f84eb088e12841358256806700340b6808e801b13ac005849f006600341c18178801b0d74163820f09d6111c250833f0aca07540268339029e03bc07480e305920534157800d042a09fa026c4eb04d61282019c2c709d6002c18284a0802f13ac27c814b09d613e403384eb0942127c2b284f9041e0b1c2ac82cd06ae03bc06c812d0775002e2a1848102ce002c29b85650a82137c0ec84eb0ac204e413581828017120c24080690016150c0b384df028e0cfc13485370a82159427584f903b208bc00b82ad00ca055c071830d0ac209ac09c84a506520e4401981db05ae31ea00bc4eb03ea12941948017020201341c8822f05d60fcc01980dd084a03f2019c2eb006603cc1fa82b901820a0c26e809a80671c8c372872904661c12005c54302ce137c1248147027a0cfc13484810906) (ReplayFast.packedGroup 5 0x2c4c1c2827c8023000c019800507f1002e001800501fe00cc0018005038203fc00683290f42021c0118c69072210da001cc0d0002022c6068261000631540058b5f007e00445898123025e04d45d88b8d17da05ac0c7801f0541004611c8028801709840238b130472002c05c80ff09da0524638400b962601c42cf85910472032428d83bb02b60aa46268287070a30b2001c00b16be011c068801103ba30b415a83bb0032052c195802f000500460238011098e006604f827914ea0eec2b6828b00620fec05983eb012e01a405380bb005a168a005c261181a00fc00583bb055e009c091812f026a035464b8bb1171a2fb463380190036036c07a814b00d216846168c6906f60102013cb1300520774616814b005e009c001400b84c230340358b13005208fc0ee8c71185a13b426080b3016e002a014c01107da06ba012c5810b6600144b0802501121e92012c01d05d604ac2d9800512c20ca401080250f4a079c049873504b2248c1cc86470c92068c0df82d50a6210c2012c5b3003a0bac2e087a5000a258402e8964803b0c7c000401186560994633400d800a10d2001c06901650006000800d000615e4027836c801b000c02782008017019c0e080268007002c0018c60801701541b040038002002c0e08003001a002c00280550716013c173801102120acc2b9817103e60c2c099837f00c5004602a838b000600340a2804f185a08b462a400d80aa0e2c0278b128017015400580b905cd002e02a81c7071602a42a784a7048e11ec04480bd00421094218862f02ee05ec0c084930052089c1ce4003863e011c0018345018e03ec093800f03120042001c047000201541b08003001e325c14b80190092037c17482e50ad6150c20384a3026a003403e8cf700ce047400e838b0602013c005401d80b2099415380350e8500360018c97009204d4023805500020d8400e834c8007034c02381f1017e02bc00680550ab604bc19d807300060b942668051004a01ec0558065018607f2012c33b025e000409180d3017e011c02a83610049000e09780010246011c02a83610a8a0a6c0018025803a0e240128245089610440f1804f185a2f645f58baf041201fa012c00100aa0d8438187050dc61c1c0278024803b0154000838b014a013c00e4073816202b404b400d825e0cbc000805506c20b94028800f00e614ac2b080b10676048c2aa8517012e02340408c71009e0e2c0068764811b000402a836105da091404680dd05ce112c21d8bb880ab0c7c10d81c3025e0c7c02a80c100020cf40eb808f188e2f1405080b518d5023e18f80c100020cf40eb808f014602d457e80a11589))) (q (ReplayFast.packedGroup 4 0x2c4c20d822118ce00ec005805b18aa11540c58c9b0736001420083ef1232096c492400b833a064c0054011801230b402f8003001a02c40078b13000e31a403a841d083e31b4639829502da31842178011002e0694037806d046a31540418c7119360ac42d0822116be0fbc04a400780060034058800f1626077c00083a5016a024405980070495003600180150382025c634800d0166127405a400d801200540e0809718d20014616805f024604bc023813500d62ec45c68b5f018a2fb462a80db007a063c143800d0026026404e8056801b048c5d8813517da063c0978b8d008e2d7c01e816b0006012c0048c2d000207240fc8261019e0a84103800c8027021404d8012802b0024616805f0006000412583e103f6319c03c826118d202cc1bd8123025e011c09a804b17622e345af8bed03fe036c02280f503920052008c19b0322002e08f8bb08013000c05c8cca8007000c00281c10016002462a818b012e31a403581dd016a30b400181c1000a002462a818b012e31a4030851318e6104c1598395181a01ac1c283e5089e2c4c64a82810296313401b8b5f00722fb41a3802b059e0a4405583ed042e2f6a004c0110016000c0e08005181a08ec1128239003231c46168b13009a00240438c688033002c00181c1181a0a641128239185a) (q (ReplayFast.packedGroup 3 0xca419980ed00020084044800300ed0006003833304b20bac07681e70652008404480091112221417a80010019001e1958333065200840038c870112002c0078016800f0cac19983290042001a002c0050b65003e2d883290042109465c81a3001e1ec43a9808902e5003e0b0847d0af2239a006c2eb0af620743ad884301120172005c0010eb5000e00180928013000c0a840078006103a000c31d0001000e1878001800e000c0008116800f001c0018001009e061c09f4007800a0eec2d8832907c6008465c862f02f60f3c02980428007000c0038c68800701d40088009185a000c00680b10812107420f800f18de) (ReplayFast.packedGroup 0 0xe8005000215ec012400185d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22858 : (runProg 6 (evenMask 217) (s22858,get4 s22858 0) p22858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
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
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h40 h64 h76 h84 h87 h96 h104 h108 h117 h118 h124 h127
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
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
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s22858 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5356 u100 100) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,Z6284,Z915,Z915⟩,⟨(R (R Z1973 u104 104) u118 118),Z7499,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3593⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5515 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z6584 u40 40) u104 104),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2535 121),Z7796,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4172 u84 84)⟩,⟨⟨(R Z491 u106 106),(R (R Z5659 u100 100) u117 117),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1384,Z6816,Z1384,Z1384⟩,Z2830,(R Z4954 u100 100)⟩,⟨⟨Z700,Z5980,Z700,Z700⟩,⟨(R u65 Z1692 65),Z7092,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u64 (R u62 Z3280 62) 64),(R (R Z5127 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5420,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z6352,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2023 71),Z7578,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3674⟩,⟨⟨Z294,Z5563,Z294,Z294⟩,⟨Z1197,(R (R Z6684 u40 40) u104 104),Z1197,Z1197⟩,(R (R Z2608 u118 118) u122 122),(R Z4371 u96 96)⟩,⟨⟨(R u76 Z580 76),(R Z5732 u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1447,(R (R Z6858 u40 40) u104 104),Z1447,Z1447⟩,Z2911,(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R u71 Z733 71),Z6052,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1762 u100 100) u106 106),Z7185,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3372,(R (R Z5173 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5438 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z987,Z6424,Z987,Z987⟩,⟨Z2310,(R (R Z7613 u40 40) u104 104),Z2310,Z2310⟩,Z3775⟩,⟨⟨(R u7 Z335 7),(R (R Z5601 u96 96) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),Z6753,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2649,(R Z4484 u100 100)⟩,⟨⟨Z606,(R (R Z5799 u107 107) u112 112),Z606,Z606⟩,⟨(R u126 Z1536 126),Z6923,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2961 121),(R Z5055 u127 127)⟩,⟨⟨(R Z783 u12 12),Z6132,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1817 u107 107),(R (R Z7273 u40 40) u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3443,(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5488 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z6500,Z1076,Z1076⟩,⟨Z2401,(R (R Z7736 u40 40) u104 104),Z2401,Z2401⟩,Z3835⟩,⟨⟨(R u65 Z415 65),(R (R Z5631 u96 96) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1336 u122 122),Z6793,(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2682,(R Z4905 u84 84)⟩,⟨⟨Z651,(R (R Z5842 u112 112) u127 127),Z651,Z651⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z6999,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,(R (R u124 (R Z3119 u122 122) 124) u128 128),(R Z5094 u84 84)⟩,⟨⟨Z875,Z6208,Z875,Z875⟩,⟨Z1899,Z7398,Z1899,Z1899⟩,Z3517,(R Z5292 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5383 u107 107) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z922,Z6300,Z922,Z922⟩,⟨Z1977,Z7522,Z1977,Z1977⟩,Z3610⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5520 u96 96) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z6612 u40 40) u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2548 121),(R (R Z7825 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4232⟩,⟨⟨(R Z515 u12 12),(R (R Z5680 u100 100) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1391,Z6829,Z1391,Z1391⟩,Z2839,(R Z4966 u96 96)⟩,⟨⟨Z704,Z5996,Z704,Z704⟩,⟨(R u65 Z1700 65),Z7105,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3320,(R (R Z5133 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5424 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z974,Z6368,Z974,Z974⟩,⟨(R u57 Z2095 57),Z7588,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3707⟩,⟨⟨(R u7 Z309 7),(R Z5577 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1205,Z6712,Z1205,Z1205⟩,Z2616,Z4400⟩,⟨⟨(R u76 Z584 76),(R (R Z5749 u117 117) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6867,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z2929 u104 104) u128 128),(R (R Z5022 u107 107) u112 112)⟩,⟨⟨(R u71 Z742 71),Z6076,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1767,Z7220,Z1767,Z1767⟩,Z3378,(R (R Z5182 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5447 u100 100) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z6448,Z1023,Z1023⟩,⟨Z2325,Z7630,Z2325,Z2325⟩,Z3783⟩,⟨⟨(R u7 Z340 7),(R (R Z5614 u96 96) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),Z6762,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2661,Z4630⟩,⟨⟨Z621,(R (R Z5815 u107 107) u127 127),Z621,Z621⟩,⟨Z1553,(R (R Z6941 u40 40) u104 104),Z1553,Z1553⟩,(R u57 Z3029 57),(R (R Z5066 u84 84) u112 112)⟩,⟨⟨Z811,(R (R Z6152 u40 40) u104 104),Z811,Z811⟩,⟨Z1834,Z7297,Z1834,Z1834⟩,Z3454,(R (R Z5235 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5493 u112 112) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,Z6524,Z1088,Z1088⟩,⟨Z2413,(R (R Z7749 u40 40) u104 104),Z2413,Z2413⟩,Z3861⟩,⟨⟨(R u65 Z424 65),(R (R Z5635 u96 96) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1340 u122 122),Z6799,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u124 Z2697 124),(R (R Z4920 u84 84) u127 127)⟩,⟨⟨Z657,(R Z5856 u127 127),Z657,Z657⟩,⟨Z1611,(R (R Z7029 u40 40) u104 104),Z1611,Z1611⟩,(R u126 Z3199 126),(R (R Z5102 u84 84) u96 96)⟩,⟨⟨Z882,Z6232,Z882,Z882⟩,⟨(R Z1922 u117 117),Z7421,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3545,(R Z5320 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5399 u112 112) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,Z6316,Z940,Z940⟩,⟨(R u7 Z1995 7),Z7531,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3645⟩,⟨⟨Z268,(R (R Z5531 u100 100) u127 127),Z268,Z268⟩,⟨(R u7 Z1145 7),Z6644,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2582 u54 54) u58 58),Z4296⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5692 u100 100) u112 112) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1395,Z6841,Z1395,Z1395⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z4978 u127 127)⟩,⟨⟨(R u7 Z713 7),Z6020,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z7143,Z1712,Z1712⟩,Z3326,(R (R Z5151 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5430 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z978,(R (R Z6384 u40 40) u104 104),Z978,Z978⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7595,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3713⟩,⟨⟨(R u71 Z322 71),(R Z5585 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z6720,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,Z2632,(R Z4440 u96 96)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5782 u106 106) u127 127),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1487,Z6881,Z1487,Z1487⟩,(R u57 Z2947 57),(R (R Z5038 u112 112) u117 117)⟩,⟨⟨(R u71 Z749 71),Z6100,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R (R Z7252 u40 40) u104 104),Z1788,Z1788⟩,Z3386,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5472 u106 106) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1047,Z6464,Z1047,Z1047⟩,⟨Z2344,Z7652,Z2344,Z2344⟩,Z3801⟩,⟨⟨(R u71 Z363 71),(R (R Z5620 u96 96) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1282,Z6773,Z1282,Z1282⟩,Z2665,(R (R Z4670 u112 112) u127 127)⟩,⟨⟨Z635,(R Z5827 u127 127),Z635,Z635⟩,⟨Z1566,Z6957,Z1566,Z1566⟩,(R u57 Z3033 57),(R (R Z5072 u84 84) u127 127)⟩,⟨⟨(R u65 Z840 65),Z6176,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1876,Z7323,Z1876,Z1876⟩,Z3470,(R (R Z5240 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5502 u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1108,Z6544,Z1108,Z1108⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z7761 u40 40) u104 104),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3881⟩,⟨⟨Z436,(R Z5640 u96 96),Z436,Z436⟩,⟨Z1349,Z6806,Z1349,Z1349⟩,(R (R Z2740 u54 54) u61 61),Z4931⟩,⟨⟨Z679,(R Z5867 u127 127),Z679,Z679⟩,⟨(R u64 Z1615 64),Z7059,(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u64 Z3220 64),(R (R Z5114 u84 84) u127 127)⟩,⟨⟨Z907,Z6248,Z907,Z907⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z7453,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3566,(R Z5341 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5414 u117 117) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R (R Z6332 u40 40) u104 104),Z958,Z958⟩,⟨(R u71 Z2018 71),Z7564,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3656⟩,⟨⟨Z288,(R (R Z5558 u107 107) u127 127),Z288,Z288⟩,⟨Z1182,Z6664,Z1182,Z1182⟩,Z2590,Z4340⟩,⟨⟨(R u76 Z575 76),(R (R Z5713 u106 106) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1423 76),(R (R Z6851 u40 40) u104 104),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z4985 u96 96)⟩,⟨⟨(R u7 Z720 7),Z6036,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R (R Z7165 u40 40) u104 104),Z1729,Z1729⟩,Z3352,(R (R Z5162 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5434 u96 96) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,Z6404,Z982,Z982⟩,⟨Z2204,Z7602,Z2204,Z2204⟩,Z3739⟩,⟨⟨(R u71 Z329 71),(R (R Z5593 u96 96) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),Z6729,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2639,(R Z4452 u96 96)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5792 u107 107) u117 117),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1498,Z6904,Z1498,Z1498⟩,(R u121 Z2956 121),(R Z5047 u117 117)⟩,⟨⟨Z774,Z6116,Z774,Z774⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z7260 u40 40) u104 104),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3422,(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5480 u107 107) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z6484,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u126 Z2382 126),Z7697,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3823⟩,⟨⟨Z387,(R Z5626 u96 96),Z387,Z387⟩,⟨(R (R Z1313 u30 30) u58 58),Z6780,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2670,(R Z4696 u117 117)⟩,⟨⟨Z646,(R (R Z5834 u117 117) u127 127),Z646,Z646⟩,⟨Z1578,Z6969,Z1578,Z1578⟩,(R u121 Z3059 121),(R Z5088 u84 84)⟩,⟨⟨(R u65 Z851 65),Z6192,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,Z7353,Z1888,Z1888⟩,Z3500,(R (R Z5257 u100 100) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5511 u96 96) u106 106),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1116,Z6564,Z1116,Z1116⟩,⟨Z2507,Z7781,Z2507,Z2507⟩,(R Z4136 u84 84)⟩,⟨⟨Z472,(R (R Z5646 u96 96) u127 127),Z472,Z472⟩,⟨Z1372,Z6811,Z1372,Z1372⟩,Z2825,Z4946⟩,⟨⟨Z687,Z5964,Z687,Z687⟩,⟨Z1659,(R (R Z7077 u40 40) u104 104),Z1659,Z1659⟩,(R u64 (R u62 Z3267 62) 64),(R (R Z5122 u84 84) u96 96)⟩,⟨⟨(R Z911 u84 84),Z6264,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1957,Z7486,Z1957,Z1957⟩,Z3572,(R Z5347 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5372 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z916 u84 84),Z6288,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1974 u104 104) u118 118),Z7502,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3594⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5516 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u118 118),Z6592,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2541 121),(R (R Z7798 u40 40) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4188 u84 84) u127 127)⟩,⟨⟨Z493,(R (R Z5672 u100 100) u107 107),Z493,Z493⟩,⟨Z1388,Z6817,Z1388,Z1388⟩,Z2833,(R Z4957 u107 107)⟩,⟨⟨Z701,Z5984,Z701,Z701⟩,⟨(R u65 Z1694 65),Z7093,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3317,(R (R (R Z5128 u84 84) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5421 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z969 u87 87),Z6356,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2083,Z7581,Z2083,Z2083⟩,Z3675⟩,⟨⟨Z295,(R Z5565 u127 127),Z295,Z295⟩,⟨Z1199,(R (R Z6688 u40 40) u104 104),Z1199,Z1199⟩,(R (R Z2611 u118 118) u122 122),(R Z4372 u96 96)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5737 u112 112) u127 127),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1461,Z6860,Z1461,Z1461⟩,(R (R (R Z2925 u104 104) u118 118) u128 128),(R (R Z4995 u100 100) u112 112)⟩,⟨⟨(R u71 Z736 71),Z6056,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1764 u100 100) u106 106),Z7192,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,Z3373,(R (R (R Z5174 u84 84) u112 112) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5439 u96 96) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,Z6428,Z988,Z988⟩,⟨(R (R Z2316 u46 46) u61 61),Z7615,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3778⟩,⟨⟨(R u7 Z336 7),(R Z5602 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),Z6757,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2655,(R Z4496 u100 100)⟩,⟨⟨Z609,(R (R (R Z5801 u107 107) u112 112) u127 127),Z609,Z609⟩,⟨(R u126 Z1544 126),(R (R Z6927 u40 40) u104 104),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2962 121),(R (R Z5060 u84 84) u96 96)⟩,⟨⟨(R u76 Z785 76),Z6136,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1821,Z7276,Z1821,Z1821⟩,Z3445,(R Z5222 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5489 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,Z6508,Z1077,Z1077⟩,⟨Z2402,Z7738,Z2402,Z2402⟩,Z3837⟩,⟨⟨(R u65 Z418 65),(R (R Z5632 u96 96) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1337 u122 122),Z6794,(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2685,(R Z4906 u84 84)⟩,⟨⟨Z652,(R (R Z5846 u112 112) u127 127),Z652,Z652⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z7001,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5095 u84 84) u112 112)⟩,⟨⟨Z877,Z6212,Z877,Z877⟩,⟨Z1902,Z7409,Z1902,Z1902⟩,Z3519,(R (R Z5297 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5396 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z924,Z6304,Z924,Z924⟩,⟨(R u7 Z1990 7),Z7524,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3620⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5523 u100 100) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),Z6620,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2556 u117 117),Z4236⟩,⟨⟨(R Z518 u12 12),(R (R Z5683 u100 100) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1392,Z6831,Z1392,Z1392⟩,Z2840,Z4968⟩,⟨⟨Z705,Z6004,Z705,Z705⟩,⟨(R u65 Z1701 65),Z7119,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3322,(R (R Z5138 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5425,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z6372,Z975,Z975⟩,⟨(R u121 Z2126 121),Z7590,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3708⟩,⟨⟨(R u7 Z317 7),Z5578,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1206,Z6714,Z1206,Z1206⟩,Z2619,Z4404⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z5767 u106 106) u127 127),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6868,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R (R Z2930 u104 104) u118 118) u128 128),(R Z5035 u127 127)⟩,⟨⟨(R u71 Z745 71),Z6080,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1770,Z7224,Z1770,Z1770⟩,Z3382,(R (R Z5183 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5453 u100 100) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,Z6452,Z1032,Z1032⟩,⟨Z2326,Z7633,Z2326,Z2326⟩,Z3784⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5616 u96 96) u106 106) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),Z6765,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2662,(R Z4646 u127 127)⟩,⟨⟨Z623,(R Z5818 u112 112),Z623,Z623⟩,⟨Z1554,Z6944,Z1554,Z1554⟩,(R u57 Z3030 57),(R Z5068 u84 84)⟩,⟨⟨(R u1 Z814 1),Z6160,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1839 u40 40) u44 44),Z7298,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,Z3456,(R Z5236 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5498 u127 127),Z141,Z141⟩,⟨Z1103,Z6528,Z1103,Z1103⟩,⟨Z2425,Z7752,Z2425,Z2425⟩,Z3866⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5637 u96 96) u112 112) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R (R Z6801 u40 40) u104 104),Z1341,Z1341⟩,(R u124 Z2703 124),Z4921⟩,⟨⟨Z663,(R (R Z5859 u117 117) u127 127),Z663,Z663⟩,⟨Z1612,Z7034,Z1612,Z1612⟩,(R u126 Z3209 126),(R Z5107 u84 84)⟩,⟨⟨Z895,Z6236,Z895,Z895⟩,⟨(R Z1923 u117 117),Z7444,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3550,(R Z5326 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5400 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,Z6320,Z941,Z941⟩,⟨(R u7 Z1996 7),Z7543,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3647⟩,⟨⟨Z269,Z5534,Z269,Z269⟩,⟨(R u7 Z1146 7),Z6648,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2584 u58 58),Z4316⟩,⟨⟨(R Z545 u107 107),(R (R Z5694 u100 100) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1396,(R (R Z6843 u40 40) u104 104),Z1396,Z1396⟩,(R (R Z2874 u87 87) u117 117),(R Z4980 u96 96)⟩,⟨⟨(R u7 Z714 7),Z6024,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,Z7145,Z1723,Z1723⟩,Z3328,(R (R Z5157 u84 84) u107 107)⟩⟩,⟨⟨⟨Z35,(R (R Z5431 u96 96) u100 100),Z35,Z35⟩,⟨Z979,Z6392,Z979,Z979⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7598,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3715⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5588 u96 96) u100 100) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z6722,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,Z2634,(R (R Z4442 u96 96) u112 112)⟩,⟨⟨(R u76 Z589 76),(R (R Z5787 u106 106) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1495,Z6891,Z1495,Z1495⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5039 u112 112)⟩,⟨⟨(R u71 Z751 71),Z6104,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1789,Z7254,Z1789,Z1789⟩,Z3388,(R (R Z5191 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5473 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,Z6468,Z1049,Z1049⟩,⟨Z2345,Z7688,Z2345,Z2345⟩,Z3805⟩,⟨⟨(R u71 Z365 71),(R (R Z5622 u96 96) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,(R (R Z6774 u40 40) u104 104),Z1288,Z1288⟩,Z2666,(R (R Z4671 u112 112) u127 127)⟩,⟨⟨Z638,(R Z5828 u117 117),Z638,Z638⟩,⟨Z1568,Z6962,Z1568,Z1568⟩,(R u57 Z3034 57),(R (R Z5075 u84 84) u96 96)⟩,⟨⟨(R u65 Z843 65),Z6180,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1877,Z7325,Z1877,Z1877⟩,Z3471,(R Z5241 u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5505 u117 117) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1110,Z6548,Z1110,Z1110⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z7762 u40 40) u104 104),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3918⟩,⟨⟨Z459,(R (R Z5642 u96 96) u127 127),Z459,Z459⟩,⟨Z1358,Z6807,Z1358,Z1358⟩,(R (R Z2743 u54 54) u61 61),(R Z4933 u117 117)⟩,⟨⟨Z680,(R (R Z5870 u117 117) u127 127),Z680,Z680⟩,⟨(R u64 Z1616 64),(R (R Z7063 u40 40) u104 104),(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u64 Z3221 64),(R (R (R Z5115 u84 84) u96 96) u100 100)⟩,⟨⟨Z908,Z6252,Z908,Z908⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z7459,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3568,(R (R Z5343 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5416 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z6340,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2019 71),Z7569,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3663⟩,⟨⟨Z289,(R Z5559 u112 112),Z289,Z289⟩,⟨Z1187,Z6668,Z1187,Z1187⟩,Z2596,Z4348⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5718 u107 107) u112 112),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u124 Z1424 124),Z6853,(R u124 Z1424 124),(R u124 Z1424 124)⟩,Z2878,(R Z4986 u96 96)⟩,⟨⟨(R u7 Z722 7),Z6040,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,Z7170,Z1744,Z1744⟩,Z3353,(R (R (R Z5164 u84 84) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5435 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,Z6408,Z983,Z983⟩,⟨Z2207,Z7603,Z2207,Z2207⟩,Z3754⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5594 u96 96) u100 100) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),Z6739,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2643,(R (R Z4456 u96 96) u117 117)⟩,⟨⟨(R u76 Z593 76),(R (R Z5795 u107 107) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1499,Z6915,Z1499,Z1499⟩,(R u121 Z2957 121),Z5048⟩,⟨⟨(R Z779 u12 12),Z6120,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1814 u100 100),Z7262,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3425,Z5208⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5481 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1073 u87 87) u117 117),Z6488,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u126 Z2384 126),Z7716,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3824⟩,⟨⟨(R u1 Z389 1),(R Z5627 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6782,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2672,Z4700⟩,⟨⟨Z647,(R Z5836 u127 127),Z647,Z647⟩,⟨Z1579,Z6972,Z1579,Z1579⟩,(R u124 (R u108 Z3105 108) 124),(R (R Z5089 u84 84) u96 96)⟩,⟨⟨(R u65 Z853 65),Z6196,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,(R (R Z7357 u40 40) u104 104),Z1893,Z1893⟩,Z3501,(R Z5261 u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z5512 u96 96) u107 107),Z194,Z194⟩,⟨(R Z1124 u118 118),Z6572,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2509 57),(R (R Z7788 u40 40) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4140 u84 84) u96 96)⟩,⟨⟨(R u76 Z478 76),(R (R Z5647 u96 96) u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1373,Z6812,Z1373,Z1373⟩,Z2826,(R Z4951 u127 127)⟩,⟨⟨Z689,Z5968,Z689,Z689⟩,⟨(R u1 Z1663 1),Z7080,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u64 (R u62 Z3268 62) 64),(R (R (R Z5123 u84 84) u96 96) u117 117)⟩,⟨⟨(R Z912 u84 84),Z6268,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1959,Z7490,Z1959,Z1959⟩,Z3574,(R (R Z5348 u96 96) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5375 u106 106) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z6292,Z917,Z917⟩,⟨(R Z1975 u118 118),Z7512,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3595⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5517 u96 96) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z6596,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2542 121),(R (R Z7809 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4200⟩,⟨⟨Z509,(R (R (R Z5673 u100 100) u107 107) u112 112),Z509,Z509⟩,⟨Z1389,Z6822,Z1389,Z1389⟩,Z2836,(R Z4959 u112 112)⟩,⟨⟨Z702,Z5988,Z702,Z702⟩,⟨(R u65 Z1695 65),Z7098,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3318,(R (R (R Z5131 u84 84) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5422 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,Z6360,Z971,Z971⟩,⟨(R u57 Z2086 57),Z7586,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3677⟩,⟨⟨Z296,(R (R Z5571 u112 112) u127 127),Z296,Z296⟩,⟨Z1200,Z6704,Z1200,Z1200⟩,(R (R Z2612 u118 118) u122 122),Z4380⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5739 u117 117),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z6864 u40 40) u104 104),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2926 u118 118) u128 128),(R (R Z5001 u100 100) u127 127)⟩,⟨⟨(R u71 Z739 71),Z6060,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,Z7200,Z1765,Z1765⟩,Z3375,(R (R (R Z5177 u84 84) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5440 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R (R Z6432 u40 40) u104 104),Z989,Z989⟩,⟨(R (R Z2318 u46 46) u61 61),Z7616,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3780⟩,⟨⟨(R u7 Z337 7),(R (R Z5607 u96 96) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),(R (R Z6759 u40 40) u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2658,(R Z4603 u107 107)⟩,⟨⟨Z618,(R (R Z5806 u107 107) u127 127),Z618,Z618⟩,⟨(R u126 Z1545 126),Z6936,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2963 121),(R (R Z5064 u84 84) u107 107)⟩,⟨⟨(R u76 Z795 76),Z6144,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1822,(R (R Z7285 u40 40) u104 104),Z1822,Z1822⟩,Z3446,Z5227⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5490 u112 112) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z6512,Z1079,Z1079⟩,⟨Z2404,Z7739,Z2404,Z2404⟩,Z3840⟩,⟨⟨(R u65 Z421 65),(R (R Z5633 u96 96) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1338 u122 122),Z6795,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2693,(R (R Z4914 u84 84) u112 112)⟩,⟨⟨Z653,(R (R (R Z5849 u112 112) u117 117) u127 127),Z653,Z653⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z7007,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,(R u126 (R u121 Z3157 121) 126),(R Z5097 u84 84)⟩,⟨⟨Z878,(R (R Z6216 u40 40) u104 104),Z878,Z878⟩,⟨(R Z1920 u117 117),Z7416,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3522,(R Z5302 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5397 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z6308,Z926,Z926⟩,⟨(R u7 Z1992 7),(R (R Z7526 u40 40) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3642⟩,⟨⟨Z247,(R Z5524 u100 100),Z247,Z247⟩,⟨(R u7 Z1141 7),Z6632,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2560,(R Z4264 u96 96)⟩,⟨⟨Z519,(R (R Z5686 u100 100) u127 127),Z519,Z519⟩,⟨Z1393,(R (R Z6834 u40 40) u104 104),Z1393,Z1393⟩,Z2842,Z4971⟩,⟨⟨(R u7 Z707 7),Z6008,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R (R Z7132 u40 40) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3323,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5426,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z6376,Z976,Z976⟩,⟨(R u121 Z2128 121),(R (R Z7592 u40 40) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3710⟩,⟨⟨(R u71 Z318 71),(R Z5580 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1207,Z6717,Z1207,Z1207⟩,Z2620,(R Z4408 u117 117)⟩,⟨⟨(R u76 Z586 76),(R (R Z5771 u106 106) u112 112),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1476,Z6871,Z1476,Z1476⟩,(R u57 Z2941 57),(R Z5036 u112 112)⟩,⟨⟨(R u71 Z746 71),(R (R Z6084 u40 40) u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,Z7225,Z1773,Z1773⟩,Z3384,(R (R Z5186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5457 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z6456,Z1044,Z1044⟩,⟨Z2330,(R (R Z7647 u40 40) u104 104),Z2330,Z2330⟩,Z3789⟩,⟨⟨(R u71 Z361 71),(R (R Z5617 u96 96) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),Z6768,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2663,(R Z4648 u127 127)⟩,⟨⟨Z625,(R (R Z5822 u112 112) u127 127),Z625,Z625⟩,⟨Z1557,Z6946,Z1557,Z1557⟩,(R u57 Z3031 57),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u1 Z817 1),Z6168,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1842 u44 44),(R (R Z7302 u40 40) u104 104),(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z3458,(R (R Z5238 u96 96) u107 107)⟩⟩,⟨⟨⟨Z157,(R Z5499 u117 117),Z157,Z157⟩,⟨Z1104,Z6532,Z1104,Z1104⟩,⟨Z2427,(R (R Z7754 u40 40) u104 104),Z2427,Z2427⟩,Z3868⟩,⟨⟨(R u65 Z430 65),(R Z5638 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1346,Z6803,Z1346,Z1346⟩,(R (R Z2715 u84 84) u100 100),(R Z4924 u96 96)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5861 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u64 Z1613 64),Z7051,(R u64 Z1613 64),(R u64 Z1613 64)⟩,(R (R u126 (R (R Z3210 u118 118) u122 122) 126) u128 128),(R Z5110 u84 84)⟩,⟨⟨Z897,Z6240,Z897,Z897⟩,⟨Z1924,(R (R Z7448 u40 40) u104 104),Z1924,Z1924⟩,Z3563,(R Z5333 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5402 u112 112) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z942,Z6324,Z942,Z942⟩,⟨(R u7 Z1997 7),Z7550,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3651⟩,⟨⟨Z270,(R (R Z5550 u106 106) u127 127),Z270,Z270⟩,⟨(R u7 Z1148 7),Z6652,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2585 u54 54) u58 58),(R Z4319 u96 96)⟩,⟨⟨(R u76 Z573 76),(R (R Z5697 u100 100) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1399,Z6846,Z1399,Z1399⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z4983 u96 96)⟩,⟨⟨(R u7 Z716 7),Z6028,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,Z7149,Z1724,Z1724⟩,Z3339,(R (R (R Z5158 u84 84) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5432 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,Z6396,Z980,Z980⟩,⟨(R (R Z2161 u46 46) u58 58),Z7599,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3722⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5589 u96 96) u100 100) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),Z6724,(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,Z2635,(R (R Z4443 u96 96) u112 112)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5789 u107 107) u112 112),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1496,Z6892,Z1496,Z1496⟩,(R u121 Z2954 121),(R (R Z5041 u112 112) u127 127)⟩,⟨⟨Z754,Z6108,Z754,Z754⟩,⟨Z1790,Z7255,Z1790,Z1790⟩,Z3390,(R Z5195 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5474 u107 107) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1054,Z6472,Z1054,Z1054⟩,⟨Z2346,(R (R Z7692 u40 40) u104 104),Z2346,Z2346⟩,Z3806⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5624 u96 96) u107 107) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6776,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2667,Z4676⟩,⟨⟨Z641,Z5829,Z641,Z641⟩,⟨Z1574,Z6964,Z1574,Z1574⟩,(R u124 (R u121 Z3046 121) 124),(R (R Z5081 u84 84) u112 112)⟩,⟨⟨(R u65 Z845 65),Z6184,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z7326,Z1879,Z1879⟩,Z3472,(R Z5242 u96 96)⟩⟩,⟨⟨⟨Z164,(R Z5507 u127 127),Z164,Z164⟩,⟨Z1113,(R (R Z6552 u40 40) u104 104),Z1113,Z1113⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R Z7777 u40 40) u104 104),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,(R Z4124 u84 84)⟩,⟨⟨(R Z461 u12 12),(R (R Z5643 u96 96) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1363,Z6808,Z1363,Z1363⟩,(R (R Z2744 u54 54) u61 61),(R Z4936 u127 127)⟩,⟨⟨Z682,Z5956,Z682,Z682⟩,⟨Z1623,Z7072,Z1623,Z1623⟩,Z3231,(R (R (R Z5120 u84 84) u96 96) u112 112)⟩,⟨⟨Z909,Z6256,Z909,Z909⟩,⟨(R (R Z1949 u46 46) u54 54),Z7472,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3569,(R (R Z5345 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5418 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z6344,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),Z7572,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3666⟩,⟨⟨Z290,Z5561,Z290,Z290⟩,⟨Z1193,Z6672,Z1193,Z1193⟩,Z2602,Z4352⟩,⟨⟨(R u76 Z577 76),(R (R Z5724 u107 107) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u124 (R u76 Z1430 76) 124),Z6855,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,Z2885,(R (R Z4987 u96 96) u117 117)⟩,⟨⟨(R u7 Z723 7),Z6044,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1759 u100 100) u106 106),Z7175,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,Z3355,(R (R Z5171 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5436 u96 96) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z984,Z6412,Z984,Z984⟩,⟨(R Z2210 u44 44),Z7604,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3756⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5595 u96 96) u100 100),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u57 Z1248 57),Z6745,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2645,(R (R Z4466 u96 96) u127 127)⟩,⟨⟨Z599,(R (R Z5797 u107 107) u112 112),Z599,Z599⟩,⟨(R u126 Z1533 126),Z6919,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u121 Z2958 121),(R Z5050 u127 127)⟩,⟨⟨(R Z780 u12 12),Z6124,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7263,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3427,(R Z5209 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5484 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u117 117),Z6492,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u126 Z2394 126),Z7733,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3830⟩,⟨⟨(R u1 Z392 1),(R (R Z5628 u96 96) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,Z6790,Z1328,Z1328⟩,Z2676,(R Z4708 u127 127)⟩,⟨⟨Z649,(R Z5838 u112 112),Z649,Z649⟩,⟨Z1591,Z6982,Z1591,Z1591⟩,(R u124 (R u108 Z3107 108) 124),(R Z5091 u84 84)⟩,⟨⟨(R u65 Z856 65),Z6200,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1895,Z7360,Z1895,Z1895⟩,Z3503,(R Z5267 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5513 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),Z6576,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2512 57),(R (R Z7789 u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R u76 Z480 76),(R (R (R Z5649 u96 96) u117 117) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1374,(R (R Z6813 u40 40) u104 104),Z1374,Z1374⟩,Z2827,Z4952⟩,⟨⟨Z696,Z5972,Z696,Z696⟩,⟨(R u1 Z1672 1),Z7086,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u64 (R u62 Z3278 62) 64),(R (R Z5124 u84 84) u96 96)⟩,⟨⟨(R Z913 u84 84),Z6272,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1968,(R (R Z7496 u40 40) u104 104),Z1968,Z1968⟩,Z3579,(R Z5349 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5381 u106 106) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z919,Z6296,Z919,Z919⟩,⟨(R (R Z1976 u104 104) u118 118),Z7520,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3609⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5518 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z6600,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2547 121),(R (R Z7810 u40 40) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4201 u96 96)⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5679 u100 100) u107 107) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1390,Z6826,Z1390,Z1390⟩,Z2837,(R Z4965 u127 127)⟩,⟨⟨Z703,Z5992,Z703,Z703⟩,⟨(R u65 Z1698 65),Z7100,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3319,(R (R Z5132 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5423,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,Z6364,Z973,Z973⟩,⟨(R u57 Z2089 57),Z7587,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3679⟩,⟨⟨Z297,(R Z5576 u127 127),Z297,Z297⟩,⟨Z1203,Z6708,Z1203,Z1203⟩,Z2613,Z4392⟩,⟨⟨(R u76 Z583 76),(R Z5742 u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6866,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z5011 u127 127)⟩,⟨⟨(R u71 Z740 71),Z6068,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1766,Z7213,Z1766,Z1766⟩,Z3376,(R Z5178 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5442 u96 96) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z990,Z6440,Z990,Z990⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7625 u40 40) u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3782⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5610 u96 96) u106 106) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),Z6761,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2660,(R Z4604 u107 107)⟩,⟨⟨Z620,(R (R Z5810 u107 107) u127 127),Z620,Z620⟩,⟨(R u126 Z1546 126),Z6937,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R u121 Z2964 121) u122 122),(R Z5065 u84 84)⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z6148,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1828,Z7290,Z1828,Z1828⟩,Z3447,(R Z5234 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5491 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z6516 u40 40) u104 104),Z1082,Z1082⟩,⟨Z2407,(R (R Z7743 u40 40) u104 104),Z2407,Z2407⟩,Z3854⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5634 u96 96) u112 112) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1339 u122 122),Z6797,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u124 Z2694 124),(R Z4915 u84 84)⟩,⟨⟨Z654,(R (R Z5851 u112 112) u127 127),Z654,Z654⟩,⟨(R (R Z1605 u87 87) u127 127),Z7020,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,(R u126 Z3198 126),(R (R Z5101 u84 84) u127 127)⟩,⟨⟨Z879,Z6224,Z879,Z879⟩,⟨(R Z1921 u117 117),Z7420,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3524,Z5304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5398 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,Z6312,Z938,Z938⟩,⟨(R u7 Z1993 7),Z7530,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3644⟩,⟨⟨Z267,(R (R Z5525 u100 100) u112 112),Z267,Z267⟩,⟨(R u7 Z1143 7),(R (R Z6636 u40 40) u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2581 u54 54) u58 58),Z4292⟩,⟨⟨(R u76 Z522 76),(R (R Z5688 u100 100) u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1394,Z6837,Z1394,Z1394⟩,Z2850,(R Z4975 u117 117)⟩,⟨⟨(R u7 Z710 7),(R (R Z6012 u40 40) u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z7137,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3324,(R (R (R Z5150 u84 84) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5427 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z6380,Z977,Z977⟩,⟨(R (R Z2131 u106 106) u107 107),Z7594,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3712⟩,⟨⟨(R u71 Z320 71),(R (R Z5583 u117 117) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,Z6718,Z1224,Z1224⟩,Z2623,(R Z4420 u127 127)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1484,(R (R Z6876 u40 40) u104 104),Z1484,Z1484⟩,(R u57 Z2945 57),(R Z5037 u112 112)⟩,⟨⟨(R u71 Z748 71),Z6092,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,Z7248,Z1787,Z1787⟩,Z3385,(R (R Z5187 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5463 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,Z6460,Z1046,Z1046⟩,⟨Z2342,Z7650,Z2342,Z2342⟩,Z3792⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5618 u96 96) u107 107) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),Z6772,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2664,(R Z4656 u112 112)⟩,⟨⟨Z631,(R Z5824 u117 117),Z631,Z631⟩,⟨Z1560,Z6949,Z1560,Z1560⟩,(R u57 Z3032 57),(R Z5070 u84 84)⟩,⟨⟨(R u1 Z823 1),Z6172,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z7320,Z1871,Z1871⟩,Z3469,(R Z5239 u96 96)⟩⟩,⟨⟨⟨Z160,Z5500,Z160,Z160⟩,⟨Z1105,Z6536,Z1105,Z1105⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z7760 u40 40) u104 104),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3875⟩,⟨⟨(R u65 Z431 65),(R (R Z5639 u96 96) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1347,Z6804,Z1347,Z1347⟩,Z2735,Z4929⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5865 u117 117) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1614,Z7058,Z1614,Z1614⟩,(R u64 Z3219 64),(R Z5112 u84 84)⟩,⟨⟨Z899,Z6244,Z899,Z899⟩,⟨Z1931,Z7451,Z1931,Z1931⟩,Z3564,(R (R Z5340 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5407 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,Z6328,Z943,Z943⟩,⟨(R u71 Z2016 71),(R (R Z7559 u40 40) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3653⟩,⟨⟨Z271,(R Z5551 u107 107),Z271,Z271⟩,⟨(R u7 Z1149 7),(R (R Z6656 u40 40) u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2586 u54 54) u58 58),Z4328⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1405,Z6849,Z1405,Z1405⟩,(R (R Z2876 u87 87) u127 127),(R (R Z4984 u96 96) u112 112)⟩,⟨⟨(R u7 Z719 7),Z6032,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,Z7156,Z1726,Z1726⟩,Z3351,(R (R (R Z5161 u84 84) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5433 u96 96) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z981,Z6400,Z981,Z981⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7600 u40 40) u104 104),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3733⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5591 u96 96) u100 100) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z6728,Z1235,Z1235⟩,Z2637,(R Z4448 u96 96)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5791 u107 107),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1497,(R (R Z6896 u40 40) u104 104),Z1497,Z1497⟩,(R u121 Z2955 121),(R Z5046 u127 127)⟩,⟨⟨Z758,Z6112,Z758,Z758⟩,⟨Z1791,Z7258,Z1791,Z1791⟩,Z3415,(R Z5201 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5477 u107 107) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1070 u87 87),(R (R Z6476 u40 40) u104 104),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2347,Z7695,Z2347,Z2347⟩,Z3808⟩,⟨⟨(R u71 Z368 71),(R (R Z5625 u96 96) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6779,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2669,(R Z4692 u127 127)⟩,⟨⟨Z644,(R Z5831 u127 127),Z644,Z644⟩,⟨Z1577,Z6968,Z1577,Z1577⟩,(R u124 (R u121 Z3048 121) 124),(R (R Z5087 u84 84) u127 127)⟩,⟨⟨(R u65 Z849 65),Z6188,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z7329,Z1885,Z1885⟩,Z3498,(R (R Z5246 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5509 u96 96) u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1114,Z6560,Z1114,Z1114⟩,⟨(R (R Z2453 u107 107) u127 127),Z7780,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R Z4128 u84 84)⟩,⟨⟨(R u76 Z469 76),(R Z5644 u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1365,Z6809,Z1365,Z1365⟩,(R Z2745 u61 61),(R Z4939 u96 96)⟩,⟨⟨Z683,Z5960,Z683,Z683⟩,⟨(R u64 Z1624 64),Z7073,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u64 (R u62 Z3266 62) 64),(R (R Z5121 u84 84) u96 96)⟩,⟨⟨Z910,Z6260,Z910,Z910⟩,⟨Z1955,(R (R Z7481 u40 40) u104 104),Z1955,Z1955⟩,Z3570,(R Z5346 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5419 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),Z6348,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),Z7575,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3671⟩,⟨⟨Z293,(R Z5562 u117 117),Z293,Z293⟩,⟨Z1195,(R (R Z6680 u40 40) u104 104),Z1195,Z1195⟩,(R (R Z2607 u118 118) u122 122),(R Z4356 u117 117)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5728 u117 117),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u124 (R u76 Z1436 76) 124),Z6857,(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,(R u64 Z2887 64),(R Z4988 u96 96)⟩,⟨⟨(R u7 Z725 7),Z6048,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1760 u100 100) u106 106),Z7179,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,Z3357,(R (R Z5172 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5437 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,Z6416,Z986,Z986⟩,⟨Z2295,(R (R Z7607 u40 40) u104 104),Z2295,Z2295⟩,Z3763⟩,⟨⟨Z334,(R (R (R Z5597 u96 96) u100 100) u127 127),Z334,Z334⟩,⟨(R u121 Z1265 121),Z6746,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2646,(R (R Z4467 u96 96) u127 127)⟩,⟨⟨Z605,(R (R (R Z5798 u107 107) u112 112) u117 117),Z605,Z605⟩,⟨(R u126 Z1535 126),Z6922,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2960 121),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨Z782,Z6128,Z782,Z782⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z7267 u40 40) u104 104),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z3428,(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5487 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1075 u87 87) u117 117),Z6496,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R (R Z2396 u106 106) u112 112),Z7734,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3833⟩,⟨⟨(R u1 Z398 1),(R Z5629 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,Z6791,Z1331,Z1331⟩,Z2678,(R Z4904 u84 84)⟩,⟨⟨Z650,(R (R Z5839 u112 112) u117 117),Z650,Z650⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z6996 u40 40) u104 104),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,(R u124 (R u108 Z3117 108) 124),(R (R Z5093 u84 84) u107 107)⟩,⟨⟨Z864,Z6204,Z864,Z864⟩,⟨Z1897,Z7367,Z1897,Z1897⟩,Z3505,(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5514 u96 96) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u118 118),Z6580,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2518 57),Z7794,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4168 u84 84)⟩,⟨⟨Z483,(R (R Z5651 u96 96) u127 127),Z483,Z483⟩,⟨Z1375,Z6815,Z1375,Z1375⟩,Z2828,(R Z4953 u96 96)⟩,⟨⟨Z699,Z5976,Z699,Z699⟩,⟨(R u65 Z1689 65),(R (R Z7090 u40 40) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u64 (R u62 Z3279 62) 64),(R (R (R Z5126 u84 84) u96 96) u127 127)⟩,⟨⟨(R Z914 u84 84),(R (R Z6276 u40 40) u104 104),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),Z7498,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3589,(R (R Z5351 u96 96) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22858 ok22858)
